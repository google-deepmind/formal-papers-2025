module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.OrthogonalReflection

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Parity

/-!
# Weyl's First Fundamental Theorem on Index Tensors

Proves Weyl's first fundamental theorem for $O(D)$ on real index tensors
$T : (I \to \mathrm{Fin}\, D) \to \mathbb{R}$ (`oDInvariant_eq_sum_pairTensor0`): every
$O(D)$-invariant tensor expands as a linear combination of metric pair tensors
`pairTensor0 ℝ π D` indexed by `PairPartition0 I`.

## Main declarations

* `oDInvariant_eq_sum_pairTensor0`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(`\label{PGP}`, lines 475--478), Section 5 (`\label{AGP}`, lines 568--585), and Section 6
(`\label{fGcomps}`, lines 713--736).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open scoped RealInnerProductSpace

/-! ### `MvPolynomial` Laplacian identity for Weyl FFT -/

private def mvLaplacian {D : ℕ} (P : MvPolynomial (Fin D) ℝ) :
    MvPolynomial (Fin D) ℝ :=
  ∑ μ : Fin D, MvPolynomial.pderiv μ (MvPolynomial.pderiv μ P)

private lemma mvLaplacian_zero {D : ℕ} : mvLaplacian (0 : MvPolynomial (Fin D) ℝ) = 0 := by
  simp [mvLaplacian]

private lemma mvLaplacian_iterate_zero {D : ℕ} (k : ℕ) :
    mvLaplacian^[k] (0 : MvPolynomial (Fin D) ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, mvLaplacian_zero, ih]

private lemma smul_real_mv {D : ℕ} (r : ℝ) (p : MvPolynomial (Fin D) ℝ) :
    r • p = MvPolynomial.C r * p := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma mvLaplacian_add {D : ℕ} (P Q : MvPolynomial (Fin D) ℝ) :
    mvLaplacian (P + Q) = mvLaplacian P + mvLaplacian Q := by
  simp only [mvLaplacian, map_add, Finset.sum_add_distrib]

private lemma mvLaplacian_smul {D : ℕ} (c : ℝ) (P : MvPolynomial (Fin D) ℝ) :
    mvLaplacian (c • P) = c • mvLaplacian P := by
  simp only [mvLaplacian, Derivation.map_smul, Finset.smul_sum]

private lemma mvLaplacian_sum {J : Type*} (s : Finset J) {D : ℕ}
    (F : J → MvPolynomial (Fin D) ℝ) :
    mvLaplacian (∑ j ∈ s, F j) = ∑ j ∈ s, mvLaplacian (F j) := by
  simp only [mvLaplacian, map_sum]; rw [Finset.sum_comm]

private lemma mvLaplacian_iterate_add {D : ℕ} (k : ℕ) (P Q : MvPolynomial (Fin D) ℝ) :
    mvLaplacian^[k] (P + Q) = mvLaplacian^[k] P + mvLaplacian^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, mvLaplacian_add, ih]

private lemma mvLaplacian_iterate_smul {D : ℕ} (k : ℕ) (r : ℝ) (P : MvPolynomial (Fin D) ℝ) :
    mvLaplacian^[k] (r • P) = r • mvLaplacian^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, mvLaplacian_smul, ih]

private lemma mvLaplacian_iterate_sum {A : Type*} (u : Finset A) {D : ℕ} (k : ℕ)
    (F : A → MvPolynomial (Fin D) ℝ) :
    mvLaplacian^[k] (∑ a ∈ u, F a) = ∑ a ∈ u, mvLaplacian^[k] (F a) := by
  induction k generalizing F with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, mvLaplacian_sum, ih]

private lemma mvLaplacian_linear {D : ℕ} (c : Fin D → ℝ) :
    mvLaplacian (∑ μ : Fin D, c μ • (MvPolynomial.X μ : MvPolynomial (Fin D) ℝ)) = 0 := by
  simp only [mvLaplacian]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have h1 : (∑ μ : Fin D,
        c μ • MvPolynomial.pderiv ν (MvPolynomial.X μ : MvPolynomial (Fin D) ℝ)) =
      MvPolynomial.C (c ν) := by
    rw [Finset.sum_eq_single ν]
    · rw [MvPolynomial.pderiv_X, Pi.single_eq_same, Algebra.smul_def, mul_one]; rfl
    · intro μ _ hμν; rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hμν, smul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ ν))
  rw [map_sum]
  simp only [Derivation.map_smul]
  rw [h1, MvPolynomial.pderiv_C]

private lemma pderiv_prod_X {J : Type*} [DecidableEq J] {D : ℕ} (T : Finset J)
    (f : J → Fin D) (μ : Fin D) :
    MvPolynomial.pderiv μ (∏ j ∈ T, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ)) =
      ∑ a ∈ T, (if f a = μ then (1 : ℝ) else 0) •
        ∏ j ∈ T.erase a, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, ih, Finset.sum_insert hx]
    have h1 : MvPolynomial.pderiv μ (MvPolynomial.X (f x) : MvPolynomial (Fin D) ℝ) =
        MvPolynomial.C (if f x = μ then (1 : ℝ) else 0) := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : f x = μ <;> simp [h]
    rw [h1, smul_eq_mul, smul_eq_mul, mul_comm _ (MvPolynomial.C _),
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, Finset.erase_insert hx, add_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : x ≠ a := fun h ↦ hx (h ▸ ha)
    have hnx : x ∉ s.erase a := fun hmem ↦ hx (Finset.mem_of_mem_erase hmem)
    calc MvPolynomial.X (f x) *
          ((if f a = μ then (1 : ℝ) else 0) •
            ∏ j ∈ s.erase a, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ))
        = (if f a = μ then (1 : ℝ) else 0) •
            (MvPolynomial.X (f x) *
              ∏ j ∈ s.erase a, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ)) :=
          mul_smul_comm _ _ _
      _ = (if f a = μ then (1 : ℝ) else 0) •
            ∏ j ∈ (insert x s).erase a, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ) := by
          congr 1; rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnx]

private lemma euler_prod_X {J : Type*} {D : ℕ} (T : Finset J)
    (f : J → Fin D) :
    (∑ μ : Fin D, MvPolynomial.X μ *
        MvPolynomial.pderiv μ (∏ j ∈ T, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ))) =
      (T.card : ℝ) • ∏ j ∈ T, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ) := by
  classical
  simp_rw [pderiv_prod_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ a ∈ T, (∑ μ : Fin D, MvPolynomial.X μ *
      ((if f a = μ then (1 : ℝ) else 0) •
        ∏ j ∈ T.erase a, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ))) =
      ∏ j ∈ T, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ) := fun a ha ↦ by
    rw [Finset.sum_eq_single (f a)]
    · rw [ite_eq_left rfl, one_smul]
      exact Finset.mul_prod_erase T (fun j ↦ (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ)) ha
    · intro μ _ hμ; rw [ite_eq_right hμ.symm, zero_smul, mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]

private lemma mvLaplacian_prod_X {J : Type*} [DecidableEq J] {D : ℕ} (T : Finset J)
    (f : J → Fin D) :
    mvLaplacian (∏ j ∈ T, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ)) =
      ∑ a ∈ T, ∑ b ∈ T.erase a, (if f a = f b then (1 : ℝ) else 0) •
        ∏ j ∈ (T.erase a).erase b, (MvPolynomial.X (f j) : MvPolynomial (Fin D) ℝ) := by
  simp_rw [mvLaplacian, pderiv_prod_X, map_sum, Derivation.map_smul, pderiv_prod_X,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp [eq_comm]
  · intro μ _ hμ; simp [hμ.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private def polyR2 (D : ℕ) : MvPolynomial (Fin D) ℝ :=
  ∑ μ : Fin D, MvPolynomial.X μ ^ 2

private lemma pderiv_polyR2 (D : ℕ) (μ : Fin D) :
    MvPolynomial.pderiv μ (polyR2 D) = (2 : ℝ) • MvPolynomial.X μ := by
  simp only [polyR2, map_sum, Derivation.leibniz_pow]
  rw [Finset.sum_eq_single μ]
  · simp [MvPolynomial.pderiv_X, smul_real_mv, map_ofNat]
  · intro ν _ hνμ; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hνμ]
  · exact fun h ↦ False.elim (h (Finset.mem_univ μ))

private lemma mvLaplacian_polyR2_pow_mul {D : ℕ} (s d : ℕ)
    {Q : MvPolynomial (Fin D) ℝ}
    (heuler : (∑ μ : Fin D, MvPolynomial.X μ * MvPolynomial.pderiv μ Q) = (d : ℝ) • Q) :
    mvLaplacian (polyR2 D ^ (s + 1) * Q) =
      (2 * ((s : ℝ) + 1) * ((D : ℝ) + 2 * (s : ℝ) + 2 * (d : ℝ))) •
        (polyR2 D ^ s * Q) + polyR2 D ^ (s + 1) * mvLaplacian Q := by
  have hp1 : ∀ μ : Fin D, MvPolynomial.pderiv μ (polyR2 D ^ (s + 1) * Q) =
      (2 * ((s : ℝ) + 1)) • (polyR2 D ^ s * MvPolynomial.X μ * Q) +
        polyR2 D ^ (s + 1) * MvPolynomial.pderiv μ Q := fun μ ↦ by
    rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_polyR2]
    simp only [Nat.add_sub_cancel, smul_eq_mul, smul_real_mv, map_mul, map_add,
      map_natCast, map_one, map_ofNat]
    ring
  have hp2 : ∀ μ : Fin D,
      MvPolynomial.pderiv μ (MvPolynomial.pderiv μ (polyR2 D ^ (s + 1) * Q)) =
        (2 * ((s : ℝ) + 1)) • (polyR2 D ^ s * Q) +
          (4 * ((s : ℝ) + 1) * (s : ℝ)) •
            (polyR2 D ^ (s - 1) * MvPolynomial.X μ ^ 2 * Q) +
          (4 * ((s : ℝ) + 1)) • (polyR2 D ^ s * (MvPolynomial.X μ * MvPolynomial.pderiv μ Q)) +
          polyR2 D ^ (s + 1) * MvPolynomial.pderiv μ (MvPolynomial.pderiv μ Q) := fun μ ↦ by
    rw [hp1, map_add, Derivation.map_smul, Derivation.leibniz, Derivation.leibniz,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_polyR2, MvPolynomial.pderiv_X, Pi.single_eq_same]
    simp only [smul_eq_mul, smul_real_mv, map_mul, map_add, map_natCast, map_one, map_ofNat]
    rcases s with _ | s'
    · simp; ring
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hp1' : polyR2 D ^ (s' + 1) = polyR2 D ^ s' * polyR2 D := pow_succ _ _
      have hp2' : polyR2 D ^ (s' + 2) = polyR2 D ^ s' * polyR2 D * polyR2 D := by
        rw [pow_succ, hp1']
      rw [hp2', hp1']; ring
  simp only [mvLaplacian, hp2, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs_sum : (4 * ((s : ℝ) + 1) * (s : ℝ)) •
      (∑ μ : Fin D, polyR2 D ^ (s - 1) * MvPolynomial.X μ ^ 2 * Q) =
      (4 * ((s : ℝ) + 1) * (s : ℝ)) • (polyR2 D ^ s * Q) := by
    rcases s with _ | s'
    · simp
    · rw [← Finset.sum_mul, ← Finset.mul_sum]
      change _ • (polyR2 D ^ s' * polyR2 D * Q) = _; rw [← pow_succ]
  have heu_sum : (∑ μ : Fin D, MvPolynomial.X μ * MvPolynomial.pderiv μ Q) = (d : ℝ) • Q :=
    heuler
  rw [hs_sum, heu_sum]
  simp only [smul_real_mv, map_add, map_mul, map_natCast, map_one, map_ofNat]
  ring

private lemma mvLaplacian_iterate_polyR2_linear {D : ℕ} (n : ℕ) (c : Fin D → ℝ) :
    mvLaplacian^[n] (polyR2 D ^ n * ∑ μ : Fin D, c μ • MvPolynomial.X μ) =
      (∏ m ∈ Finset.Ico 0 n, (2 * ((m : ℝ) + 1) * ((D : ℝ) + 2 * (m : ℝ) + 2))) •
        (∑ μ : Fin D, c μ • MvPolynomial.X μ) := by
  let Q : MvPolynomial (Fin D) ℝ := ∑ μ : Fin D, c μ • MvPolynomial.X μ
  have heuler : (∑ μ : Fin D, MvPolynomial.X μ * MvPolynomial.pderiv μ Q) =
      ((1 : ℕ) : ℝ) • Q := by
    simp only [Q, map_sum, Derivation.map_smul, MvPolynomial.pderiv_X, Finset.mul_sum]
    have hterm : ∀ μ : Fin D, (∑ ν : Fin D, MvPolynomial.X μ *
        (c ν • Pi.single (M := fun _ : Fin D ↦ MvPolynomial (Fin D) ℝ) μ 1 ν)) =
        c μ • MvPolynomial.X μ := fun μ ↦ by
      rw [Finset.sum_eq_single μ]
      · simp [Algebra.smul_def, mul_comm]
      · intro ν _ hνμ; rw [Pi.single_eq_of_ne hνμ, smul_zero, mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ μ))
    rw [Nat.cast_one, one_smul]
    exact show (∑ μ : Fin D, ∑ ν : Fin D, MvPolynomial.X μ *
        (c ν • Pi.single (M := fun _ : Fin D ↦ MvPolynomial (Fin D) ℝ) μ 1 ν)) =
        ∑ μ : Fin D, c μ • MvPolynomial.X μ from
      Finset.sum_congr rfl fun μ _ ↦ hterm μ
  have hlap0 : mvLaplacian Q = 0 := mvLaplacian_linear c
  induction n with
  | zero => simp
  | succ k ih =>
    change mvLaplacian^[k + 1] (polyR2 D ^ (k + 1) * Q) = _
    rw [Function.iterate_succ_apply, mvLaplacian_polyR2_pow_mul k 1 heuler, hlap0, mul_zero,
      add_zero, Nat.cast_one, mul_one, mvLaplacian_iterate_smul, ih, smul_smul,
      Finset.prod_Ico_succ_top (Nat.zero_le k)]
    congr 1; ring

private def fixSet {J : Type*} [Fintype J] [DecidableEq J]
    (σ : Equiv.Perm J) : Finset J :=
  Finset.univ.filter fun j ↦ σ j = j

private lemma fixSet_swap_mul {J : Type*} [Fintype J] [DecidableEq J]
    (σ : Equiv.Perm J) (hσ : Function.Involutive σ) {a b : J}
    (ha : σ a = a) (hb : σ b = b) (hab : a ≠ b) :
    Function.Involutive (σ * Equiv.swap a b) ∧
      fixSet (σ * Equiv.swap a b) = ((fixSet σ).erase a).erase b := by
  have hinv : Function.Involutive (σ * Equiv.swap a b) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hb, ha]
    · by_cases hxb : x = b
      · subst hxb; simp [ha, hb]
      · have hsxa : σ x ≠ a := fun h ↦ hxa (by have h' := congrArg σ h; rwa [hσ x, ha] at h')
        have hsxb : σ x ≠ b := fun h ↦ hxb (by have h' := congrArg σ h; rwa [hσ x, hb] at h')
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hsxa hsxb, hσ x]
  refine ⟨hinv, ?_⟩
  ext x
  simp only [fixSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.Perm.mul_apply]
  constructor
  · intro hx
    by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right, ha] at hx; exact False.elim (hab hx)
    · by_cases hxa : x = a
      · subst hxa; rw [Equiv.swap_apply_left, hb] at hx; exact False.elim (hab hx.symm)
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hx; exact ⟨hxb, hxa, hx⟩
  · rintro ⟨hxb, hxa, hx⟩; rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx]

private lemma pairTensor_mul_swap {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    (σ : Equiv.Perm J) (hσ : Function.Involutive σ) (α : J → Fin D) {a b : J}
    (ha : σ a = a) (hb : σ b = b) (hab : a ≠ b) :
    let σ' := σ * Equiv.swap a b
    let hσ' := (fixSet_swap_mul σ hσ ha hb hab).1
    pairTensor ℝ σ' hσ' D α =
      pairTensor ℝ σ hσ D α * (if α a = α b then (1 : ℝ) else 0) := by
  intro σ' hσ'
  rw [pairTensor_eq_ite, pairTensor_eq_ite]
  by_cases h1 : ∀ x : J, α (σ' x) = α x
  · rw [ite_eq_left h1]
    have h2 : ∀ x : J, α (σ x) = α x := fun x ↦ by
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · by_cases hxb : x = b
        · subst hxb; simp [hb]
        · have hx' := h1 x
          simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb] at hx'
          exact hx'
    have hab_eq : α a = α b := by
      have ha' := h1 a
      simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, hb] at ha'
      exact ha'.symm
    rw [ite_eq_left h2, ite_eq_left hab_eq, mul_one]
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ x : J, α (σ x) = α x
    · rw [ite_eq_left h2]
      by_cases hab_eq : α a = α b
      · have heq : ∀ x : J, α (σ' x) = α x := fun x ↦ by
          by_cases hxa : x = a
          · subst hxa; simp [σ', hb, hab_eq.symm]
          · by_cases hxb : x = b
            · subst hxb; simp [σ', ha, hab_eq]
            · simp [σ', Equiv.swap_apply_of_ne_of_ne hxa hxb, h2 x]
        exact False.elim (h1 heq)
      · rw [ite_eq_right hab_eq, mul_zero]
    · rw [ite_eq_right h2, zero_mul]

private lemma mvLaplacian_iterate_invTerm {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    [Fintype {τ : Equiv.Perm J // Function.Involutive τ ∧ (fixSet τ).card = 1}]
    (m : ℕ) : ∀ (s : ℕ) (σ : Equiv.Perm J) (hσ : Function.Involutive σ),
      2 * s + (fixSet σ).card = 2 * m + 1 →
      ∃ c : {τ : Equiv.Perm J // Function.Involutive τ ∧ (fixSet τ).card = 1} → ℝ,
        ∀ α : J → Fin D,
          mvLaplacian^[m] ((pairTensor ℝ σ hσ D α) • (polyR2 D ^ s *
              ∏ j ∈ fixSet σ, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ))) =
            ∑ τ, c τ • ((pairTensor ℝ τ.1 τ.2.1 D α) •
              ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)) := by
  classical
  induction m with
  | zero =>
    intro s σ hσ hm
    have hs0 : s = 0 := by omega
    have hcard : (fixSet σ).card = 1 := by omega
    subst hs0
    refine ⟨fun τ ↦ if τ.1 = σ then 1 else 0, fun α ↦ ?_⟩
    rw [Finset.sum_eq_single ⟨σ, hσ, hcard⟩]
    · simp
    · intro τ _ hne; have hne1 : τ.1 ≠ σ := fun h ↦ hne (Subtype.ext h); simp [hne1]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  | succ k ih =>
    intro s σ hσ hm
    let stepS : {τ : Equiv.Perm J // Function.Involutive τ ∧ (fixSet τ).card = 1} → ℝ :=
      if hs : s = 0 then fun _ ↦ 0 else
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
        (2 * (s : ℝ) * ((D : ℝ) + 2 * ((s - 1 : ℕ) : ℝ) + 2 * ((fixSet σ).card : ℝ))) •
          (ih (s - 1) σ hσ (by omega)).choose
    let stepPair : (a : J) → (b : J) →
        {τ : Equiv.Perm J // Function.Involutive τ ∧ (fixSet τ).card = 1} → ℝ := fun a b ↦
      if h : a ∈ fixSet σ ∧ b ∈ (fixSet σ).erase a then
        let ha : σ a = a := (Finset.mem_filter.mp h.1).2
        let hb : σ b = b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h.2)).2
        let hab : a ≠ b := (Finset.ne_of_mem_erase h.2).symm
        let hmul := fixSet_swap_mul σ hσ ha hb hab
        (ih s (σ * Equiv.swap a b) hmul.1 (by
          have hc1 := Finset.card_erase_of_mem h.1
          have hc2 := Finset.card_erase_of_mem h.2
          have hpos1 : 0 < (fixSet σ).card := Finset.card_pos.mpr ⟨a, h.1⟩
          have hpos2 : 0 < ((fixSet σ).erase a).card := Finset.card_pos.mpr ⟨b, h.2⟩
          rw [hmul.2]; omega)).choose
      else fun _ ↦ 0
    refine ⟨fun τ ↦ stepS τ + ∑ a ∈ fixSet σ, ∑ b ∈ (fixSet σ).erase a, stepPair a b τ,
      fun α ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    have hlap_one : mvLaplacian ((pairTensor ℝ σ hσ D α) • (polyR2 D ^ s *
          ∏ j ∈ fixSet σ, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ))) =
        (if hs : s = 0 then 0 else
          (2 * (s : ℝ) * ((D : ℝ) + 2 * ((s - 1 : ℕ) : ℝ) + 2 * ((fixSet σ).card : ℝ))) •
            ((pairTensor ℝ σ hσ D α) • (polyR2 D ^ (s - 1) *
              ∏ j ∈ fixSet σ, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)))) +
          ∑ a ∈ fixSet σ, ∑ b ∈ (fixSet σ).erase a,
            (if ha : σ a = a then if hb : σ b = b then if hab : a ≠ b then
              (pairTensor ℝ (σ * Equiv.swap a b)
                  (fixSet_swap_mul σ hσ ha hb hab).1 D α) •
                (polyR2 D ^ s *
                  ∏ j ∈ fixSet (σ * Equiv.swap a b),
                    (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ))
            else 0 else 0 else 0) := by
      rw [mvLaplacian_smul]
      rcases s with _ | s'
      · simp only [pow_zero, one_mul, ↓reduceDIte, zero_add, mvLaplacian_prod_X,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha_mem ↦ Finset.sum_congr rfl fun b hb_mem ↦ ?_
        have ha : σ a = a := (Finset.mem_filter.mp ha_mem).2
        have hb : σ b = b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_mem)).2
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb_mem).symm
        rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab,
          pairTensor_mul_swap σ hσ α ha hb hab, smul_smul, mul_comm,
          (fixSet_swap_mul σ hσ ha hb hab).2]
      · rw [dite_eq_right (Nat.succ_ne_zero s'),
          mvLaplacian_polyR2_pow_mul s' (fixSet σ).card (euler_prod_X (fixSet σ) α)]
        simp only [Nat.add_sub_cancel, smul_add, smul_smul, Nat.cast_add, Nat.cast_one]
        congr 1
        · rw [mul_comm (pairTensor ℝ σ hσ D α)]
        · rw [mvLaplacian_prod_X, Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a ha_mem ↦ ?_
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b hb_mem ↦ ?_
          have ha : σ a = a := (Finset.mem_filter.mp ha_mem).2
          have hb : σ b = b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_mem)).2
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb_mem).symm
          rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab,
            pairTensor_mul_swap σ hσ α ha hb hab]
          have hfix_b : (∏ j ∈ fixSet (σ * Equiv.swap a b),
              (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)) =
              ∏ j ∈ ((fixSet σ).erase a).erase b,
                (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ) := by
            rw [(fixSet_swap_mul σ hσ ha hb hab).2]
          rw [hfix_b]
          simp only [Algebra.smul_def, map_mul]
          ring
    rw [hlap_one, mvLaplacian_iterate_add]
    have hS_eq : mvLaplacian^[k] (if hs : s = 0 then 0 else
        (2 * (s : ℝ) * ((D : ℝ) + 2 * ((s - 1 : ℕ) : ℝ) + 2 * ((fixSet σ).card : ℝ))) •
          ((pairTensor ℝ σ hσ D α) • (polyR2 D ^ (s - 1) *
            ∏ j ∈ fixSet σ, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)))) =
        ∑ τ, stepS τ • ((pairTensor ℝ τ.1 τ.2.1 D α) •
          ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)) := by
      by_cases hs : s = 0
      · rw [dite_eq_left hs]
        have hzero : mvLaplacian^[k] (0 : MvPolynomial (Fin D) ℝ) = 0 := mvLaplacian_iterate_zero k
        rw [hzero]; symm; refine Finset.sum_eq_zero fun τ _ ↦ ?_
        dsimp only [stepS]; rw [dite_eq_left hs, zero_smul]
      · rw [dite_eq_right hs, mvLaplacian_iterate_smul,
          (ih (s - 1) σ hσ (by omega)).choose_spec α, Finset.smul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only [stepS]; rw [dite_eq_right hs, Pi.smul_apply, smul_eq_mul, smul_smul]
    have hP_eq : mvLaplacian^[k] (∑ a ∈ fixSet σ, ∑ b ∈ (fixSet σ).erase a,
          (if ha : σ a = a then if hb : σ b = b then if hab : a ≠ b then
            (pairTensor ℝ (σ * Equiv.swap a b)
                (fixSet_swap_mul σ hσ ha hb hab).1 D α) •
              (polyR2 D ^ s *
                ∏ j ∈ fixSet (σ * Equiv.swap a b),
                  (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ))
          else 0 else 0 else 0)) =
        ∑ τ, (∑ a ∈ fixSet σ, ∑ b ∈ (fixSet σ).erase a, stepPair a b τ) •
          ((pairTensor ℝ τ.1 τ.2.1 D α) •
            ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)) := by
      rw [mvLaplacian_iterate_sum]
      simp_rw [mvLaplacian_iterate_sum]
      have hsub : ∀ a ∈ fixSet σ, ∀ b ∈ (fixSet σ).erase a,
          mvLaplacian^[k] (if ha : σ a = a then if hb : σ b = b then if hab : a ≠ b then
            (pairTensor ℝ (σ * Equiv.swap a b)
                (fixSet_swap_mul σ hσ ha hb hab).1 D α) •
              (polyR2 D ^ s *
                ∏ j ∈ fixSet (σ * Equiv.swap a b),
                  (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ))
          else 0 else 0 else 0) =
          ∑ τ, stepPair a b τ • ((pairTensor ℝ τ.1 τ.2.1 D α) •
            ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j) : MvPolynomial (Fin D) ℝ)) :=
        fun a ha_m b hb_m ↦ by
          have ha : σ a = a := (Finset.mem_filter.mp ha_m).2
          have hb : σ b = b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_m)).2
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb_m).symm
          have hca : 0 < (fixSet σ).card := Finset.card_pos.mpr ⟨a, ha_m⟩
          have hcb : 0 < ((fixSet σ).erase a).card := Finset.card_pos.mpr ⟨b, hb_m⟩
          have hc1 := Finset.card_erase_of_mem ha_m
          have hc2 := Finset.card_erase_of_mem hb_m
          rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab]
          dsimp only [stepPair]; rw [dite_eq_left (And.intro ha_m hb_m)]
          exact (ih s (σ * Equiv.swap a b) (fixSet_swap_mul σ hσ ha hb hab).1 (by
            rw [(fixSet_swap_mul σ hσ ha hb hab).2]; omega)).choose_spec α
      rw [Finset.sum_congr rfl fun a ha_m ↦ Finset.sum_congr rfl fun b hb_m ↦
        hsub a ha_m b hb_m]
      simp_rw [Finset.sum_comm (s := (fixSet σ).erase _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp_rw [Finset.sum_smul]
    rw [hS_eq, hP_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [add_smul]

private def extendInvWithPair {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I)
    (τ : Equiv.Perm {i : I // i ≠ i₀}) (hτ : Function.Involutive τ)
    (j₀ : {i : I // i ≠ i₀}) (hfix : fixSet τ = {j₀}) : PairPartition0 I :=
  let lift : Equiv.Perm I :=
    { toFun := fun i ↦ if h : i = i₀ then j₀.1 else
        if ⟨i, h⟩ = j₀ then i₀ else (τ ⟨i, h⟩).1
      invFun := fun i ↦ if h : i = i₀ then j₀.1 else
        if ⟨i, h⟩ = j₀ then i₀ else (τ ⟨i, h⟩).1
      left_inv := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp [j₀.2]
        · by_cases hj : (⟨i, h⟩ : {x : I // x ≠ i₀}) = j₀
          · subst hj; simp
          · have hτ_ne : τ ⟨i, h⟩ ≠ j₀ := fun h2 ↦ by
              have h3 : τ (τ ⟨i, h⟩) = τ j₀ := congrArg τ h2
              rw [hτ] at h3
              have hmem : j₀ ∈ fixSet τ := by rw [hfix]; exact Finset.mem_singleton_self j₀
              rw [(Finset.mem_filter.mp hmem).2] at h3; exact hj h3
            simp [h, hj, (τ ⟨i, h⟩).2, hτ_ne, hτ ⟨i, h⟩]
      right_inv := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp [j₀.2]
        · by_cases hj : (⟨i, h⟩ : {x : I // x ≠ i₀}) = j₀
          · subst hj; simp
          · have hτ_ne : τ ⟨i, h⟩ ≠ j₀ := fun h2 ↦ by
              have h3 : τ (τ ⟨i, h⟩) = τ j₀ := congrArg τ h2
              rw [hτ] at h3
              have hmem : j₀ ∈ fixSet τ := by rw [hfix]; exact Finset.mem_singleton_self j₀
              rw [(Finset.mem_filter.mp hmem).2] at h3; exact hj h3
            simp [h, hj, (τ ⟨i, h⟩).2, hτ_ne, hτ ⟨i, h⟩] }
  ⟨TauCeti.PerfectMatching.mk lift (fun i ↦ lift.left_inv i) (fun i hi ↦ by
    change (if h : i = i₀ then j₀.1 else if ⟨i, h⟩ = j₀ then i₀ else (τ ⟨i, h⟩).1) = i at hi
    by_cases h : i = i₀
    · rw [dite_eq_left h] at hi; rw [h] at hi; exact j₀.2 hi
    · rw [dite_eq_right h] at hi
      by_cases hj : (⟨i, h⟩ : {x : I // x ≠ i₀}) = j₀
      · rw [ite_eq_left hj] at hi; exact h hi.symm
      · rw [ite_eq_right hj] at hi
        have hmem : ⟨i, h⟩ ∈ fixSet τ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hi⟩
        rw [hfix, Finset.mem_singleton] at hmem; exact hj hmem)⟩

private lemma pairTensor0_extendInvWithPair {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (i₀ : I) (τ : Equiv.Perm {i : I // i ≠ i₀}) (hτ : Function.Involutive τ)
    (j₀ : {i : I // i ≠ i₀}) (hfix : fixSet τ = {j₀}) (α : I → Fin D) :
    pairTensor0 ℝ (extendInvWithPair i₀ τ hτ j₀ hfix) D α =
      pairTensor ℝ τ hτ D (fun j ↦ α j.1) * (if α j₀.1 = α i₀ then 1 else 0) := by
  have hmem : j₀ ∈ fixSet τ := by rw [hfix]; exact Finset.mem_singleton_self j₀
  have hfix_j0 : τ j₀ = j₀ := (Finset.mem_filter.mp hmem).2
  rw [pairTensor0_def, pairTensor_eq_ite, pairTensor_eq_ite]
  by_cases h1 : ∀ x : I, α ((extendInvWithPair i₀ τ hτ j₀ hfix).toPerfectMatching.val x) = α x
  · rw [ite_eq_left h1]
    have h2 : ∀ j : {i : I // i ≠ i₀}, α (τ j).1 = α j.1 := fun j ↦ by
      by_cases hjj₀ : j = j₀
      · rw [hjj₀, hfix_j0]
      · have h1j := h1 j.1
        simp only [extendInvWithPair, TauCeti.PerfectMatching.val_mk, Equiv.coe_fn_mk] at h1j
        rw [dite_eq_right j.2, ite_eq_right hjj₀] at h1j
        exact h1j
    have hj0_eq : α j₀.1 = α i₀ := by
      have h1i := h1 i₀
      simp only [extendInvWithPair, TauCeti.PerfectMatching.val_mk,
        Equiv.coe_fn_mk, dite_true] at h1i
      exact h1i
    rw [ite_eq_left h2, ite_eq_left hj0_eq, mul_one]
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ j : {i : I // i ≠ i₀}, α (τ j).1 = α j.1
    · rw [ite_eq_left h2]
      by_cases hj0_eq : α j₀.1 = α i₀
      · have heq : ∀ x : I,
            α ((extendInvWithPair i₀ τ hτ j₀ hfix).toPerfectMatching.val x) = α x := fun x ↦ by
          simp only [extendInvWithPair, TauCeti.PerfectMatching.val_mk, Equiv.coe_fn_mk]
          by_cases h : x = i₀
          · rw [dite_eq_left h, h, hj0_eq]
          · rw [dite_eq_right h]
            by_cases hj : (⟨x, h⟩ : {y : I // y ≠ i₀}) = j₀
            · rw [ite_eq_left hj]
              have hxj0 : x = j₀.1 := congrArg Subtype.val hj
              rw [hxj0, hj0_eq]
            · rw [ite_eq_right hj]; exact h2 ⟨x, h⟩
        exact False.elim (h1 heq)
      · rw [ite_eq_right hj0_eq, mul_zero]
    · rw [ite_eq_right h2, zero_mul]

private def mkStepInv {I' : Type*} [DecidableEq I']
    (S : Finset I') (π' : PairPartition0 {j : I' // j ∉ S})
    (Q : Finset {j : I' // j ∉ S}) : Equiv.Perm I' :=
  let M' := π'.toPerfectMatching.val
  { toFun := fun j ↦ if hj : j ∈ S then j else
      if ⟨j, hj⟩ ∈ Q ∨ M' ⟨j, hj⟩ ∈ Q then (M' ⟨j, hj⟩).1 else j
    invFun := fun j ↦ if hj : j ∈ S then j else
      if ⟨j, hj⟩ ∈ Q ∨ M' ⟨j, hj⟩ ∈ Q then (M' ⟨j, hj⟩).1 else j
    left_inv := fun j ↦ by
      dsimp only
      by_cases hj : j ∈ S
      · rw [dite_eq_left hj, dite_eq_left hj]
      · by_cases hq : ⟨j, hj⟩ ∈ Q ∨ M' ⟨j, hj⟩ ∈ Q
        · have hM_notS : (M' ⟨j, hj⟩).1 ∉ S := (M' ⟨j, hj⟩).2
          have hM_eq : (⟨(M' ⟨j, hj⟩).1, hM_notS⟩ : {j : I' // j ∉ S}) = M' ⟨j, hj⟩ :=
            Subtype.ext rfl
          have hq2 : M' ⟨j, hj⟩ ∈ Q ∨ M' (M' ⟨j, hj⟩) ∈ Q := by
            rw [π'.apply_apply]; exact hq.symm
          rw [dite_eq_right hj, ite_eq_left hq, dite_eq_right hM_notS, hM_eq, ite_eq_left hq2]
          exact congrArg Subtype.val (π'.apply_apply ⟨j, hj⟩)
        · rw [dite_eq_right hj, ite_eq_right hq, dite_eq_right hj, ite_eq_right hq]
    right_inv := fun j ↦ by
      dsimp only
      by_cases hj : j ∈ S
      · rw [dite_eq_left hj, dite_eq_left hj]
      · by_cases hq : ⟨j, hj⟩ ∈ Q ∨ M' ⟨j, hj⟩ ∈ Q
        · have hM_notS : (M' ⟨j, hj⟩).1 ∉ S := (M' ⟨j, hj⟩).2
          have hM_eq : (⟨(M' ⟨j, hj⟩).1, hM_notS⟩ : {j : I' // j ∉ S}) = M' ⟨j, hj⟩ :=
            Subtype.ext rfl
          have hq2 : M' ⟨j, hj⟩ ∈ Q ∨ M' (M' ⟨j, hj⟩) ∈ Q := by
            rw [π'.apply_apply]; exact hq.symm
          rw [dite_eq_right hj, ite_eq_left hq, dite_eq_right hM_notS, hM_eq, ite_eq_left hq2]
          exact congrArg Subtype.val (π'.apply_apply ⟨j, hj⟩)
        · rw [dite_eq_right hj, ite_eq_right hq, dite_eq_right hj, ite_eq_right hq] }

private lemma mkStepInv_invol {I' : Type*} [DecidableEq I']
    (S : Finset I') (π' : PairPartition0 {j : I' // j ∉ S})
    (Q : Finset {j : I' // j ∉ S}) : Function.Involutive (mkStepInv S π' Q) :=
  fun j ↦ (mkStepInv S π' Q).left_inv j

private lemma pairPartition0_half_card {K : Type*} [Fintype K]
    (π' : PairPartition0 K) :
    let eK := Fintype.equivFin K
    let M' := π'.toPerfectMatching.val
    let P_half := Finset.univ.filter fun p ↦ eK p < eK (M' p)
    Fintype.card K = 2 * P_half.card := by
  classical
  intro eK M' P_half
  have hmem_iff : ∀ p, M' p ∈ P_half ↔ p ∉ P_half := fun p ↦ by
    simp only [P_half, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [show M' (M' p) = p from π'.apply_apply p]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦
      π'.apply_ne p (eK.injective heq)⟩
  have hdisj : Disjoint P_half (P_half.image M') := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨p, hp, rfl⟩; exact (hmem_iff p).mp hy1 hp
  have hunion : P_half ∪ P_half.image M' = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hp : p ∈ P_half; · exact Or.inl hp
    · exact Or.inr ⟨M' p, (hmem_iff p).mpr hp, π'.apply_apply p⟩
  rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ π'.toPerfectMatching.val.injective]; ring

private lemma mkStepInv_props {I' : Type*} [Fintype I'] [DecidableEq I'] {D n : ℕ}
    (hcard' : Fintype.card I' = 2 * n + 1)
    (S : Finset I') (π' : PairPartition0 {j : I' // j ∉ S})
    (Q : Finset {j : I' // j ∉ S})
    (hQ : Q ⊆ Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p))
    (α' : I' → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    let M' := π'.toPerfectMatching.val
    let P_half := Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (M' p)
    (2 * Q.card + (fixSet (mkStepInv S π' Q)).card = 2 * n + 1) ∧
    (pairTensor ℝ (mkStepInv S π' Q) (mkStepInv_invol S π' Q) D α' =
      ∏ p ∈ Q, if α' p.1 = α' (M' p).1 then 1 else 0) ∧
    ((∏ j ∈ fixSet (mkStepInv S π' Q), x (α' j)) =
      (∏ j ∈ S, x (α' j)) *
        ∏ p ∈ P_half \ Q, (x (α' p.1) * x (α' (M' p).1))) := by
  intro M' P_half
  let eK := Fintype.equivFin {j : I' // j ∉ S}
  have hmem_iff : ∀ p, M' p ∈ P_half ↔ p ∉ P_half := fun p ↦ by
    simp only [P_half, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [show M' (M' p) = p from π'.apply_apply p]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦
      π'.apply_ne p (eK.injective heq)⟩
  have hcard_half : S.card + 2 * P_half.card = 2 * n + 1 := by
    have hc := pairPartition0_half_card π'
    have hcompl := Fintype.card_subtype_compl (p := fun j : I' ↦ j ∈ S)
    have hSle : S.card ≤ Fintype.card I' := by simpa using S.card_le_univ
    rw [Fintype.card_coe] at hcompl; dsimp only [P_half, M'] at hc ⊢; omega
  have hfix_eq : fixSet (mkStepInv S π' Q) =
      S ∪ (P_half \ Q).image Subtype.val ∪ (P_half \ Q).image (fun p ↦ (M' p).1) := by
    ext j
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    dsimp only [mkStepInv, Equiv.coe_fn_mk]
    by_cases hj : j ∈ S
    · simp [hj]
    · rw [dite_eq_right hj]; simp only [hj, false_or]; constructor
      · intro hf
        have hnq : ¬(⟨j, hj⟩ ∈ Q ∨ M' ⟨j, hj⟩ ∈ Q) := by
          intro hq; rw [ite_eq_left hq] at hf; exact π'.apply_ne ⟨j, hj⟩ (Subtype.ext hf)
        push Not at hnq
        by_cases hp : ⟨j, hj⟩ ∈ P_half
        · exact Or.inl ⟨⟨j, hj⟩, ⟨hp, hnq.1⟩, rfl⟩
        · exact Or.inr ⟨M' ⟨j, hj⟩, ⟨(hmem_iff ⟨j, hj⟩).mpr hp, hnq.2⟩,
            congrArg Subtype.val (π'.apply_apply ⟨j, hj⟩)⟩
      · rintro (⟨p, ⟨hp, hpQ⟩, rfl⟩ | ⟨p, ⟨hp, hpQ⟩, rfl⟩)
        · have hm : M' p ∉ Q := fun h ↦ (hmem_iff p).mp (hQ h) hp
          rw [ite_eq_right (by tauto)]
        · have hm : M' p ∉ Q := fun h ↦ (hmem_iff p).mp (hQ h) hp
          have hmm : M' (M' p) ∉ Q := by rw [π'.apply_apply]; exact hpQ
          have hsub : (⟨(M' p).1, (M' p).2⟩ : {j : I' // j ∉ S}) = M' p := Subtype.ext rfl
          have hnot : ¬(⟨(M' p).1, (M' p).2⟩ ∈ Q ∨ M' ⟨(M' p).1, (M' p).2⟩ ∈ Q) := by
            rw [hsub]; exact not_or.mpr ⟨hm, hmm⟩
          rw [ite_eq_right hnot]
  have hd1 : Disjoint S ((P_half \ Q).image Subtype.val) := by
    rw [Finset.disjoint_left]; intro y hyS hyIm
    rcases Finset.mem_image.mp hyIm with ⟨p, _, rfl⟩; exact p.2 hyS
  have hd2 : Disjoint (S ∪ (P_half \ Q).image Subtype.val)
      ((P_half \ Q).image (fun p ↦ (M' p).1)) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨p, hp, rfl⟩
    rcases Finset.mem_union.mp hy1 with hyS | hyIm
    · exact (M' p).2 hyS
    · rcases Finset.mem_image.mp hyIm with ⟨q, hq, hEq⟩
      have hqp : q = M' p := Subtype.ext hEq
      subst hqp; exact (hmem_iff p).mp (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hp).1
  have hle : Q.card ≤ P_half.card := Finset.card_le_card hQ
  have hcard_fix : (fixSet (mkStepInv S π' Q)).card = 2 * n + 1 - 2 * Q.card := by
    rw [hfix_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _
        (fun a b h ↦ π'.toPerfectMatching.val.injective (Subtype.ext h)),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hQ]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [pairTensor_eq_ite]
    by_cases h1 : ∀ j : I', α' (mkStepInv S π' Q j) = α' j
    · rw [ite_eq_left h1]
      refine (Finset.prod_eq_one fun p hpQ ↦ ite_eq_left ?_).symm
      have h1p := h1 p.1
      dsimp only [mkStepInv, Equiv.coe_fn_mk] at h1p
      rw [dite_eq_right p.2] at h1p
      have hsub_p : (⟨p.1, p.2⟩ : {j : I' // j ∉ S}) = p := Subtype.ext rfl
      rw [hsub_p, ite_eq_left (Or.inl hpQ)] at h1p; exact h1p.symm
    · rw [ite_eq_right h1]
      by_cases h2 : ∀ p ∈ Q, α' p.1 = α' (M' p).1
      · have hall : ∀ j : I', α' (mkStepInv S π' Q j) = α' j := fun j ↦ by
          dsimp only [mkStepInv, Equiv.coe_fn_mk]
          by_cases hj : j ∈ S
          · rw [dite_eq_left hj]
          · rw [dite_eq_right hj]; by_cases hq : ⟨j, hj⟩ ∈ Q ∨ M' ⟨j, hj⟩ ∈ Q
            · rw [ite_eq_left hq]
              rcases hq with hq1 | hq2
              · exact (h2 ⟨j, hj⟩ hq1).symm
              · have h3 := h2 (M' ⟨j, hj⟩) hq2; rw [π'.apply_apply] at h3; exact h3
            · rw [ite_eq_right hq]
        exact False.elim (h1 hall)
      · push Not at h2; obtain ⟨p, hpQ, hpne⟩ := h2
        exact (Finset.prod_eq_zero hpQ (ite_eq_right hpne)).symm
  · rw [hfix_eq, Finset.prod_union hd2, Finset.prod_union hd1,
      Finset.prod_image (fun _ _ _ _ h ↦ Subtype.val_injective h),
      Finset.prod_image (fun a _ b _ h ↦ π'.toPerfectMatching.val.injective (Subtype.ext h)),
      mul_assoc, ← Finset.prod_mul_distrib]

private lemma step_poly_eval_eq {I : Type*} [Fintype I] [DecidableEq I] {D n : ℕ}
    (hD : 1 ≤ D) {T : (I → Fin D) → ℝ} (hT : IsODInvariant T)
    (i₀ : I) (hcard' : Fintype.card {i : I // i ≠ i₀} = 2 * n + 1)
    (cS : (S : Finset {i : I // i ≠ i₀}) →
      PairPartition0 {j : {i : I // i ≠ i₀} // j ∉ S} → ℝ)
    (hcS : ∀ S β, multilinEval T (fun i ↦ if h : i = i₀ then
        EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) else
        if hs : ⟨i, h⟩ ∈ S then EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) else
          embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ))) =
      ∑ π' : PairPartition0 {j : {i : I // i ≠ i₀} // j ∉ S},
        cS S π' * pairTensor0 ℝ π' (D - 1) β)
    (α : I → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    ‖x‖ ^ (2 * n) * (∑ μ : Fin D, x μ * T (fun i ↦ if i = i₀ then μ else α i)) =
      ∑ S : Finset {i : I // i ≠ i₀},
        ∑ π' : PairPartition0 {j : {i : I // i ≠ i₀} // j ∉ S},
          let P_half := Finset.univ.filter fun p ↦
            Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
          ∑ Q ∈ P_half.powerset,
            (cS S π' * (-1 : ℝ) ^ (P_half.card - Q.card) *
              pairTensor ℝ (mkStepInv S π' Q) (mkStepInv_invol S π' Q) D (fun j ↦ α j.1)) *
              ((∑ μ : Fin D, x μ ^ 2) ^ Q.card *
                ∏ j ∈ fixSet (mkStepInv S π' Q), x (α j.1)) := by
  let I' := {i : I // i ≠ i₀}
  let u₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)
  have hu₀ : ‖u₀‖ = 1 := by
    have h1 : ‖u₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [u₀]
    nlinarith [norm_nonneg u₀]
  let P_half := fun (S : Finset I') (π' : PairPartition0 {j : I' // j ∉ S}) ↦
    Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
    symm; refine Finset.sum_eq_zero fun S _ ↦ Finset.sum_eq_zero fun π' _ ↦
      Finset.sum_eq_zero fun Q hQ ↦ ?_
    have hdeg := (mkStepInv_props hcard' S π' Q (Finset.mem_powerset.mp hQ)
      (fun j ↦ α j.1) 0).1
    by_cases hQ0 : Q.card = 0
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (fixSet (mkStepInv S π' Q)).card)
      rw [Finset.prod_eq_zero hj₀ (by simp), mul_zero, mul_zero]
    · simp [hQ0]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin D) := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    let U := householderEquiv u₀ u
    have hUu₀ : U u₀ = u := householderEquiv_apply u₀ u hu₀ hu
    let y : I' → EuclideanSpace ℝ (Fin D) := fun j ↦ EuclideanSpace.single (α j.1) (1 : ℝ)
    have hL_eval : ‖x‖ ^ (2 * n) *
        (∑ μ : Fin D, x μ * T (fun i ↦ if i = i₀ then μ else α i)) =
        ‖x‖ ^ (2 * n + 1) *
          multilinEval T (fun i ↦ if h : i = i₀ then U u₀ else y ⟨i, h⟩) := by
      have hlin : (∑ μ : Fin D, x μ * T (fun i ↦ if i = i₀ then μ else α i)) =
          multilinEval T (fun i ↦ if h : i = i₀ then x else y ⟨i, h⟩) := by
        rw [multilinEval_def]
        have hexp : ∀ β : I → Fin D,
            (∏ i : I, (if h : i = i₀ then x else y ⟨i, h⟩) (β i)) * T β =
              if ∀ j : I', β j.1 = α j.1 then x (β i₀) * T β else 0 := fun β ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), dite_eq_left rfl]
          by_cases hβ : ∀ j : I', β j.1 = α j.1
          · rw [ite_eq_left hβ]
            have hp1 : (∏ i ∈ Finset.univ.erase i₀,
                (if h : i = i₀ then x else y ⟨i, h⟩) (β i)) = 1 :=
              Finset.prod_eq_one fun i hi ↦ by
                have hne := Finset.ne_of_mem_erase hi
                rw [dite_eq_right hne]; simp [y, (hβ ⟨i, hne⟩).symm]
            rw [hp1, mul_one]
          · rw [ite_eq_right hβ]; push Not at hβ; obtain ⟨j₀, hj₀⟩ := hβ
            have hj_mem : j₀.1 ∈ Finset.univ.erase i₀ :=
              Finset.mem_erase.mpr ⟨j₀.2, Finset.mem_univ _⟩
            rw [Finset.prod_eq_zero hj_mem
              (by rw [dite_eq_right j₀.2]; simp [y, Ne.symm hj₀]),
              mul_zero, zero_mul]
        simp_rw [hexp, ← Finset.sum_filter]
        refine Finset.sum_bij (fun (μ : Fin D) _ (i : I) ↦ if i = i₀ then μ else α i)
          (fun μ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by simp [j.2]⟩)
          (fun μ₁ _ μ₂ _ h ↦ by simpa using congr_fun h i₀)
          (fun (β : I → Fin D) hβ ↦ ⟨β i₀, Finset.mem_univ _, funext fun i ↦ by
            by_cases h : i = i₀
            · rw [ite_eq_left h, h]
            · rw [ite_eq_right h]; exact ((Finset.mem_filter.mp hβ).2 ⟨i, h⟩).symm⟩)
          (fun μ _ ↦ by simp)
      have hL_vec : (fun i : I ↦ if h : i = i₀ then x else y ⟨i, h⟩) =
          fun i : I ↦ if h : i = i₀ then ‖x‖ • U u₀ else y ⟨i, h⟩ := by
        funext i; by_cases h : i = i₀
        · rw [dite_eq_left h, dite_eq_left h, hUu₀, smul_inv_smul₀ hnx.ne']
        · rw [dite_eq_right h, dite_eq_right h]
      have hsmul_i0 : multilinEval T (fun i ↦ if h : i = i₀ then ‖x‖ • U u₀ else y ⟨i, h⟩) =
          ‖x‖ * multilinEval T (fun i ↦ if h : i = i₀ then U u₀ else y ⟨i, h⟩) := by
        rw [multilinEval_def, multilinEval_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hp_eq : (∏ j ∈ Finset.univ.erase i₀,
            (if h : j = i₀ then ‖x‖ • U u₀ else y ⟨j, h⟩) (β j)) =
            ∏ j ∈ Finset.univ.erase i₀, (if h : j = i₀ then U u₀ else y ⟨j, h⟩) (β j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hne := Finset.ne_of_mem_erase hj
            rw [dite_eq_right hne, dite_eq_right hne]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          dite_eq_left rfl, dite_eq_left rfl, PiLp.smul_apply, smul_eq_mul, hp_eq]; ring
      rw [hlin, hL_vec, hsmul_i0, pow_succ]; ring
    have hU_inv : multilinEval T (fun i ↦ if h : i = i₀ then U u₀ else y ⟨i, h⟩) =
        multilinEval T (fun i ↦ if h : i = i₀ then u₀ else U.symm (y ⟨i, h⟩)) := by
      have heq : (fun i : I ↦ if h : i = i₀ then U u₀ else y ⟨i, h⟩) =
          fun i : I ↦ U (if h : i = i₀ then u₀ else U.symm (y ⟨i, h⟩)) := by
        funext i; split_ifs <;> simp [U.apply_symm_apply]
      rw [heq]; exact multilinEval_orth hT U _
    have hdecomp := multilinEval_decomp_finset T i₀ u₀ u₀ (fun j ↦ U.symm (y j))
      (fun j ↦ (U.symm (y j)) ⟨0, hD⟩) (fun j ↦ embPerp0 hD (projPerp0 hD (U.symm (y j))))
      (fun j ↦ eq_single0_add_embPerp0 hD (U.symm (y j)))
    rw [hL_eval, hU_inv, hdecomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    let subTS : ({j : I' // j ∉ S} → Fin (D - 1)) → ℝ := fun β ↦
      multilinEval T fun i ↦ if h : i = i₀ then u₀ else
        if hs : ⟨i, h⟩ ∈ S then u₀ else
          embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ))
    have hfn_eq : (fun i : I ↦ if h : i = i₀ then u₀ else
        if ⟨i, h⟩ ∈ S then u₀ else embPerp0 hD (projPerp0 hD (U.symm (y ⟨i, h⟩)))) =
        fun i : I ↦ if h : i = i₀ then u₀ else
          if hs : ⟨i, h⟩ ∈ S then u₀ else
            embPerp0 hD (projPerp0 hD (U.symm (y (⟨⟨i, h⟩, hs⟩ : {j : I' // j ∉ S}).1))) := by
      funext i; by_cases h : i = i₀
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]
        by_cases hs : ⟨i, h⟩ ∈ S
        · rw [ite_eq_left hs, dite_eq_left hs]
        · rw [ite_eq_right hs, dite_eq_right hs]
    rw [hfn_eq, multilinEval_embPerp0_eq hD T i₀ u₀ S subTS (fun _ ↦ rfl)
      (fun k ↦ projPerp0 hD (U.symm (y k.1)))]
    have hsub_eval : multilinEval subTS (fun k ↦ projPerp0 hD (U.symm (y k.1))) =
        ∑ π' : PairPartition0 {j : I' // j ∉ S}, cS S π' *
          multilinEval (pairTensor0 ℝ π' (D - 1)) (fun k ↦ projPerp0 hD (U.symm (y k.1))) := by
      have hsubTS : ∀ β, subTS β = ∑ π' : PairPartition0 {j : I' // j ∉ S},
          cS S π' * pairTensor0 ℝ π' (D - 1) β := fun β ↦ hcS S β
      rw [multilinEval_def]
      simp_rw [hsubTS, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      rw [multilinEval_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hsub_eval, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    have hP_eq : multilinEval (pairTensor0 ℝ π' (D - 1))
        (fun k ↦ projPerp0 hD (U.symm (y k.1))) =
        ∏ p ∈ P_half S π', ⟪projPerp0 hD (U.symm (y p.1)),
          projPerp0 hD (U.symm (y (π'.toPerfectMatching.val p).1))⟫ := by
      rw [multilinEval_pairTensor0_eq]
    have ha_val : ∀ j : I', (U.symm (y j)) ⟨0, hD⟩ = ‖x‖⁻¹ * x (α j.1) := fun j ↦ by
      have h1 : (U.symm (y j)) ⟨0, hD⟩ = ⟪U.symm (y j), u₀⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      have hiso := U.inner_map_map (U.symm (y j)) u₀
      rw [U.apply_symm_apply, hUu₀] at hiso
      rw [h1, ← hiso, real_inner_smul_right, EuclideanSpace.inner_single_left]; simp
    have hpair_val : ∀ p : {j : I' // j ∉ S},
        ⟪projPerp0 hD (U.symm (y p.1)),
          projPerp0 hD (U.symm (y (π'.toPerfectMatching.val p).1))⟫ =
        ‖x‖⁻¹ ^ 2 * ((∑ μ : Fin D, x μ ^ 2) *
            (if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0) -
          x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)) := fun p ↦ by
      rw [inner_projPerp0, U.symm.inner_map_map, ha_val, ha_val]
      have hy_in : ⟪y p.1, y (π'.toPerfectMatching.val p).1⟫ =
          if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0 := by
        simp [y, EuclideanSpace.inner_single_left, PiLp.single_apply]
      have hR2 : (∑ μ : Fin D, x μ ^ 2) = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ by change x μ ^ 2 = x μ * x μ; ring
      rw [hy_in, hR2]; field_simp [hnx.ne']
    have hprod_S : (∏ j ∈ S, (U.symm (y j)) ⟨0, hD⟩) =
        ‖x‖⁻¹ ^ S.card * ∏ j ∈ S, x (α j.1) := by
      simp_rw [ha_val, Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_P : (∏ p ∈ P_half S π',
        ⟪projPerp0 hD (U.symm (y p.1)),
          projPerp0 hD (U.symm (y (π'.toPerfectMatching.val p).1))⟫) =
        (‖x‖⁻¹ ^ 2) ^ (P_half S π').card *
          ∏ p ∈ P_half S π', ((∑ μ : Fin D, x μ ^ 2) *
              (if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0) -
            x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)) := by
      simp_rw [hpair_val, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard_half : S.card + 2 * (P_half S π').card = 2 * n + 1 := by
      have hc : 2 * (P_half S π').card = Fintype.card {j : I' // j ∉ S} :=
        (pairPartition0_half_card π').symm
      have hsub_compl : Fintype.card {j : I' // j ∉ S} = Sᶜ.card := by
        rw [Fintype.card_subtype]
        exact congrArg Finset.card (by ext j; simp)
      have hcompl := Finset.card_add_card_compl S
      omega
    have hnx_pow :
        ‖x‖ ^ (2 * n + 1) * (‖x‖⁻¹ ^ S.card * (‖x‖⁻¹ ^ 2) ^ (P_half S π').card) = 1 := by
      rw [← pow_mul, ← pow_add, inv_pow, ← hcard_half, mul_inv_cancel₀ (pow_ne_zero _ hnx.ne')]
    have hpow_cancel : (∏ j ∈ S, (U.symm (y j)) ⟨0, hD⟩) * (‖x‖ ^ (2 * n + 1) *
        (cS S π' * multilinEval (pairTensor0 ℝ π' (D - 1))
          (fun k ↦ projPerp0 hD (U.symm (y k.1))))) =
        cS S π' * ((∏ j ∈ S, x (α j.1)) * ∏ p ∈ P_half S π',
          ((∑ μ : Fin D, x μ ^ 2) *
              (if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0) +
            -(x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)))) := by
      rw [hP_eq, hprod_S, hprod_P]
      calc (‖x‖⁻¹ ^ S.card * ∏ j ∈ S, x (α j.1)) * (‖x‖ ^ (2 * n + 1) *
            (cS S π' * ((‖x‖⁻¹ ^ 2) ^ (P_half S π').card *
              ∏ p ∈ P_half S π', ((∑ μ : Fin D, x μ ^ 2) *
                  (if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0) -
                x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1))))) =
          cS S π' * ((‖x‖ ^ (2 * n + 1) *
              (‖x‖⁻¹ ^ S.card * (‖x‖⁻¹ ^ 2) ^ (P_half S π').card)) *
            ((∏ j ∈ S, x (α j.1)) * ∏ p ∈ P_half S π', ((∑ μ : Fin D, x μ ^ 2) *
                (if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0) -
              x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)))) := by ring
        _ = _ := by rw [hnx_pow, one_mul]; simp only [sub_eq_add_neg]
    rw [hpow_cancel, Finset.prod_add, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQp := mkStepInv_props hcard' S π' Q (Finset.mem_powerset.mp hQ) (fun j ↦ α j.1) x
    have hQp1 : pairTensor ℝ (mkStepInv S π' Q) (mkStepInv_invol S π' Q) D (fun j ↦ α j.1) =
        ∏ p ∈ Q, if α p.1.1 = α (π'.toPerfectMatching.val p).1.1 then 1 else 0 := hQp.2.1
    have hQp2 : ∏ j ∈ fixSet (mkStepInv S π' Q), x (α j.1) =
        (∏ j ∈ S, x (α j.1)) * ∏ p ∈ P_half S π' \ Q,
          x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1) := hQp.2.2
    have hneg_prod : (∏ p ∈ P_half S π' \ Q,
        -(x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1))) =
        (-1 : ℝ) ^ ((P_half S π').card - Q.card) *
          ∏ p ∈ P_half S π' \ Q, (x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)) := by
      have h1 : ∀ p, -(x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)) =
          (-1 : ℝ) * (x (α p.1.1) * x (α (π'.toPerfectMatching.val p).1.1)) := fun _ ↦ by ring
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_sdiff_of_subset (show Q ⊆ P_half S π' from Finset.mem_powerset.mp hQ)]
    rw [hneg_prod, Finset.prod_mul_distrib, Finset.prod_const, hQp1, hQp2]
    dsimp only [P_half]; ring

private lemma step_laplacian_extract {I : Type*} [Fintype I] [DecidableEq I] {D n : ℕ}
    (hD : 1 ≤ D) {T : (I → Fin D) → ℝ} (hT : IsODInvariant T)
    (i₀ : I) (hcard' : Fintype.card {i : I // i ≠ i₀} = 2 * n + 1)
    (cS : (S : Finset {i : I // i ≠ i₀}) →
      PairPartition0 {j : {i : I // i ≠ i₀} // j ∉ S} → ℝ)
    (hcS : ∀ S β, multilinEval T (fun i ↦ if h : i = i₀ then
        EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) else
        if hs : ⟨i, h⟩ ∈ S then EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) else
          embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ))) =
      ∑ π' : PairPartition0 {j : {i : I // i ≠ i₀} // j ∉ S},
        cS S π' * pairTensor0 ℝ π' (D - 1) β) :
    ∃ c : PairPartition0 I → ℝ, ∀ α : I → Fin D,
      T α = ∑ π : PairPartition0 I, c π * pairTensor0 ℝ π D α := by
  classical
  let I' := {i : I // i ≠ i₀}
  let TauType := {τ : Equiv.Perm I' // Function.Involutive τ ∧ (fixSet τ).card = 1}
  let Cn : ℝ := ∏ m ∈ Finset.Ico 0 n, (2 * ((m : ℝ) + 1) * ((D : ℝ) + 2 * (m : ℝ) + 2))
  have hCn_pos : 0 < Cn := Finset.prod_pos fun m _ ↦ by
    have : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; positivity
  let stepPoly : (S : Finset I') → (π' : PairPartition0 {j : I' // j ∉ S}) →
      (Q : Finset {j : I' // j ∉ S}) → TauType → ℝ := fun S π' Q ↦
    let P_half := Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
    if hQ : Q ⊆ P_half then
      have hdeg : 2 * Q.card + (fixSet (mkStepInv S π' Q)).card = 2 * n + 1 :=
        (mkStepInv_props hcard' S π' Q hQ (fun _ ↦ ⟨0, hD⟩) 0).1
      (cS S π' * (-1 : ℝ) ^ (P_half.card - Q.card)) •
        (@mvLaplacian_iterate_invTerm I' _ _ D _ n Q.card (mkStepInv S π' Q)
          (mkStepInv_invol S π' Q) hdeg).choose
    else fun _ ↦ 0
  let dTau : TauType → ℝ := fun τ ↦ ∑ S : Finset I', ∑ π' : PairPartition0 {j : I' // j ∉ S},
    ∑ Q ∈ (Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)).powerset,
      stepPoly S π' Q τ
  have hdTau : ∀ α : I → Fin D, Cn * T α = ∑ τ : TauType, dTau τ *
      (pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1) *
        if α (Finset.card_eq_one.mp τ.2.2).choose.1 = α i₀ then 1 else 0) := fun α ↦ by
    let P_lhs : MvPolynomial (Fin D) ℝ :=
      polyR2 D ^ n * ∑ μ : Fin D, T (fun i ↦ if i = i₀ then μ else α i) • MvPolynomial.X μ
    let P_rhs : MvPolynomial (Fin D) ℝ :=
      ∑ S : Finset I', ∑ π' : PairPartition0 {j : I' // j ∉ S},
        let P_half := Finset.univ.filter fun p ↦
          Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
        ∑ Q ∈ P_half.powerset,
          (cS S π' * (-1 : ℝ) ^ (P_half.card - Q.card)) •
            ((pairTensor ℝ (mkStepInv S π' Q) (mkStepInv_invol S π' Q) D (fun j ↦ α j.1)) •
              (polyR2 D ^ Q.card *
                ∏ j ∈ fixSet (mkStepInv S π' Q),
                  (MvPolynomial.X (α j.1) : MvPolynomial (Fin D) ℝ)))
    have hpoly_eq : P_lhs = P_rhs := by
      refine MvPolynomial.funext fun x_fn ↦ ?_
      let x : EuclideanSpace ℝ (Fin D) := (WithLp.equiv 2 (Fin D → ℝ)).symm x_fn
      have hev := step_poly_eval_eq hD hT i₀ hcard' cS hcS α x
      have hl : MvPolynomial.eval x_fn P_lhs =
          ‖x‖ ^ (2 * n) * (∑ μ : Fin D, x μ * T (fun i ↦ if i = i₀ then μ else α i)) := by
        have hR2 : MvPolynomial.eval x_fn (polyR2 D) = ‖x‖ ^ 2 := by
          simp only [polyR2, map_sum, map_pow, MvPolynomial.eval_X,
            ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun μ _ ↦ by change x_fn μ ^ 2 = x_fn μ * x_fn μ; ring
        simp only [P_lhs, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow,
          map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, hR2, ← pow_mul]
        congr 1; refine Finset.sum_congr rfl fun μ _ ↦ by change _ = x_fn μ * _; ring
      have hr : MvPolynomial.eval x_fn P_rhs =
          ∑ S : Finset I', ∑ π' : PairPartition0 {j : I' // j ∉ S},
            let P_half := Finset.univ.filter fun p ↦
              Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
            ∑ Q ∈ P_half.powerset,
              (cS S π' * (-1 : ℝ) ^ (P_half.card - Q.card) *
                pairTensor ℝ (mkStepInv S π' Q) (mkStepInv_invol S π' Q) D (fun j ↦ α j.1)) *
                ((∑ μ : Fin D, x μ ^ 2) ^ Q.card *
                  ∏ j ∈ fixSet (mkStepInv S π' Q), x (α j.1)) := by
        simp only [P_rhs, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sum, map_mul,
          map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, polyR2]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun π' _ ↦
          Finset.sum_congr rfl fun Q _ ↦ ?_
        have hx_eq : ∀ μ : Fin D, x_fn μ = x μ := fun _ ↦ rfl
        simp_rw [hx_eq]; ring
      rw [hl, hr]; exact hev
    have hlap_eq := congrArg (mvLaplacian^[n]) hpoly_eq
    have hlap_L : mvLaplacian^[n] P_lhs =
        Cn • ∑ μ : Fin D, T (fun i ↦ if i = i₀ then μ else α i) • MvPolynomial.X μ :=
      mvLaplacian_iterate_polyR2_linear n _
    have hlap_R : mvLaplacian^[n] P_rhs =
        ∑ τ : TauType, dTau τ • ((pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1)) •
          ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j.1) : MvPolynomial (Fin D) ℝ)) := by
      simp only [P_rhs, dTau, mvLaplacian_iterate_sum, mvLaplacian_iterate_smul]
      have hterm : ∀ (S : Finset I') (π' : PairPartition0 {j : I' // j ∉ S})
          (Q : Finset {j : I' // j ∉ S}),
          Q ∈ (Finset.univ.filter fun p ↦ Fintype.equivFin _ p <
            Fintype.equivFin _ (π'.toPerfectMatching.val p)).powerset →
          (cS S π' * (-1 : ℝ) ^ ((Finset.univ.filter fun p ↦
            Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)).card -
            Q.card)) • (pairTensor ℝ (mkStepInv S π' Q)
              (mkStepInv_invol S π' Q) D (fun j ↦ α j.1)) •
              mvLaplacian^[n] (polyR2 D ^ Q.card * ∏ j ∈ fixSet (mkStepInv S π' Q),
                (MvPolynomial.X (α j.1) : MvPolynomial (Fin D) ℝ)) =
          ∑ τ : TauType, stepPoly S π' Q τ •
            ((pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1)) •
              ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j.1) : MvPolynomial (Fin D) ℝ)) :=
        fun S π' Q hQ ↦ by
          have hQsub := Finset.mem_powerset.mp hQ
          dsimp only [stepPoly]; rw [dite_eq_left hQsub]
          have hdeg : 2 * Q.card + (fixSet (mkStepInv S π' Q)).card = 2 * n + 1 :=
            (mkStepInv_props hcard' S π' Q hQsub (fun _ ↦ ⟨0, hD⟩) 0).1
          have hch := (@mvLaplacian_iterate_invTerm I' _ _ D _ n Q.card (mkStepInv S π' Q)
            (mkStepInv_invol S π' Q) hdeg).choose_spec (fun j ↦ α j.1)
          rw [mvLaplacian_iterate_smul] at hch
          rw [hch, Finset.smul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun π' _ ↦
        Finset.sum_congr rfl fun Q hQ ↦ hterm S π' Q hQ]
      simp_rw [Finset.sum_comm (s := (Finset.univ.filter _).powerset)]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PairPartition0 _)))]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp_rw [Finset.sum_smul]
    rw [hlap_L, hlap_R] at hlap_eq
    have hcoeff := congrArg (fun p : MvPolynomial (Fin D) ℝ ↦
      p.coeff (Finsupp.single (α i₀) 1)) hlap_eq
    have hcL : (Cn • ∑ μ : Fin D, T (fun i ↦ if i = i₀ then μ else α i) •
          (MvPolynomial.X μ : MvPolynomial (Fin D) ℝ)).coeff (Finsupp.single (α i₀) 1) =
        Cn * T α := by
      have hα_eq : (fun i ↦ if i = i₀ then α i₀ else α i) = α := funext fun i ↦ by
        by_cases h : i = i₀
        · simp [h]
        · simp [h]
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, Finset.sum_eq_single (α i₀)]
      · simp [MvPolynomial.coeff_X, hα_eq]
      · intro μ _ hμ
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
        simp [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), hμ]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    have hcR : (∑ τ : TauType, dTau τ • ((pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1)) •
          ∏ j ∈ fixSet τ.1, (MvPolynomial.X (α j.1) : MvPolynomial (Fin D) ℝ))).coeff
            (Finsupp.single (α i₀) 1) =
        ∑ τ : TauType, dTau τ * (pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1) *
          if α (Finset.card_eq_one.mp τ.2.2).choose.1 = α i₀ then 1 else 0) := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      have hsing : fixSet τ.1 = {(Finset.card_eq_one.mp τ.2.2).choose} :=
        (Finset.card_eq_one.mp τ.2.2).choose_spec
      conv_lhs => rw [hsing, Finset.prod_singleton, MvPolynomial.coeff_X]
      by_cases hc : α (Finset.card_eq_one.mp τ.2.2).choose.1 = α i₀
      · simp [hc]
      · simp [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), hc]
    rw [hcL, hcR] at hcoeff; exact hcoeff
  let extOf : TauType → PairPartition0 I := fun τ ↦
    extendInvWithPair i₀ τ.1 τ.2.1 (Finset.card_eq_one.mp τ.2.2).choose
      (Finset.card_eq_one.mp τ.2.2).choose_spec
  refine ⟨fun π ↦ Cn⁻¹ * ∑ τ ∈ Finset.univ.filter (fun τ : TauType ↦ extOf τ = π), dTau τ,
    fun α ↦ ?_⟩
  have hT_eq : T α = Cn⁻¹ * (Cn * T α) := by
    rw [← mul_assoc, inv_mul_cancel₀ hCn_pos.ne', one_mul]
  have hgroup : (∑ τ : TauType, dTau τ * (pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1) *
        if α (Finset.card_eq_one.mp τ.2.2).choose.1 = α i₀ then 1 else 0)) =
      ∑ π : PairPartition0 I, (∑ τ ∈ Finset.univ.filter (fun τ : TauType ↦ extOf τ = π),
        dTau τ) * pairTensor0 ℝ π D α := by
    have hterm : ∀ τ : TauType, dTau τ * (pairTensor ℝ τ.1 τ.2.1 D (fun j ↦ α j.1) *
          if α (Finset.card_eq_one.mp τ.2.2).choose.1 = α i₀ then 1 else 0) =
        dTau τ * pairTensor0 ℝ (extOf τ) D α := fun τ ↦ by
      dsimp only [extOf]; rw [pairTensor0_extendInvWithPair]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise Finset.univ extOf (fun τ ↦ dTau τ * pairTensor0 ℝ (extOf τ) D α)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [(Finset.mem_filter.mp hτ).2]
  rw [hT_eq, hdTau α, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ by ring

private lemma oDInvariant_eq_sum_pairTensor0_card (k : ℕ) :
    ∀ {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
      {T : (I → Fin D) → ℝ}, Fintype.card I = k → IsODInvariant T →
      ∃ c : PairPartition0 I → ℝ, ∀ α : I → Fin D,
        T α = ∑ π : PairPartition0 I, c π * pairTensor0 ℝ π D α := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I _ _ D T hk hT
    rcases Nat.even_or_odd k with heven | hodd
    · rcases eq_or_ne k 0 with rfl | hk0
      · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hk
        let π₀ : PairPartition0 I := ⟨TauCeti.PerfectMatching.mk 1 (fun x ↦ hEmpty.elim x)
          (fun x ↦ hEmpty.elim x)⟩
        refine ⟨fun _ ↦ T (fun i ↦ hEmpty.elim i), fun α ↦ ?_⟩
        have huniq : ∀ π : PairPartition0 I, π = π₀ := fun π ↦
          PairPartition0.ext (Subtype.ext (by ext x; exact hEmpty.elim x))
        rw [Finset.sum_eq_single π₀]
        · rw [pairTensor0_def, pairTensor_eq_ite]
          simp [show α = fun i ↦ hEmpty.elim i from funext fun i ↦ hEmpty.elim i]
        · intro π _ hne; exact False.elim (hne (huniq π))
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · rcases Nat.eq_zero_or_pos D with rfl | hD
        · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
          exact ⟨fun _ ↦ 0, fun α ↦ False.elim ((α i₀).elim0)⟩
        · obtain ⟨n, hn⟩ : ∃ n, k = 2 * n + 2 := by
            obtain ⟨m, hm⟩ := heven; refine ⟨m - 1, by omega⟩
          obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
          let I' := {i : I // i ≠ i₀}
          have hcard' : Fintype.card I' = 2 * n + 1 := by
            have hc : Fintype.card I' = Fintype.card I - 1 := by
              simp [I', Fintype.card_subtype_compl]
            omega
          let u₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)
          let subTS : (S : Finset I') → ({j : I' // j ∉ S} → Fin (D - 1)) → ℝ := fun S β ↦
            multilinEval T fun i ↦ if h : i = i₀ then u₀ else
              if hs : ⟨i, h⟩ ∈ S then u₀ else
                embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ))
          have hsub_inv : ∀ S : Finset I', IsODInvariant (subTS S) := fun S ↦ by
            rw [isODInvariant_def]
            intro V β
            let U := liftOrthPerp0 hD V
            let w : {j : I' // j ∉ S} → EuclideanSpace ℝ (Fin (D - 1)) :=
              fun k ↦ V.symm (EuclideanSpace.single (β k) (1 : ℝ))
            have hw_coeff : ∀ (k : {j : I' // j ∉ S}) (c : Fin (D - 1)),
                w k c = V (EuclideanSpace.single c (1 : ℝ)) (β k) := fun k c ↦ by
              have h1 : ⟪EuclideanSpace.single c (1 : ℝ), w k⟫ = w k c := by
                rw [EuclideanSpace.inner_single_left]; simp
              have h2 : ⟪V (EuclideanSpace.single c (1 : ℝ)), EuclideanSpace.single (β k) (1 : ℝ)⟫ =
                  V (EuclideanSpace.single c (1 : ℝ)) (β k) := by
                rw [EuclideanSpace.inner_single_right]; simp
              have hiso := V.symm.inner_map_map (V (EuclideanSpace.single c (1 : ℝ)))
                (EuclideanSpace.single (β k) (1 : ℝ))
              rw [V.symm_apply_apply] at hiso; exact h1.symm.trans (hiso.trans h2)
            have hL : (∑ γ : {j : I' // j ∉ S} → Fin (D - 1),
                (∏ k, V (EuclideanSpace.single (γ k) (1 : ℝ)) (β k)) * subTS S γ) =
                multilinEval (subTS S) w := by
              rw [multilinEval_def]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
              congr 1; refine Finset.prod_congr rfl fun k _ ↦ (hw_coeff k (γ k)).symm
            rw [hL, ← multilinEval_embPerp0_eq hD T i₀ u₀ S (subTS S) (fun _ ↦ rfl) w]
            have hU_vec : (fun i : I ↦ U (if h : i = i₀ then u₀ else
                if hs : ⟨i, h⟩ ∈ S then u₀ else embPerp0 hD (w ⟨⟨i, h⟩, hs⟩))) =
                fun i : I ↦ if h : i = i₀ then u₀ else
                  if hs : ⟨i, h⟩ ∈ S then u₀ else
                    embPerp0 hD (EuclideanSpace.single (β ⟨⟨i, h⟩, hs⟩) (1 : ℝ)) := by
              funext i; by_cases h : i = i₀
              · rw [dite_eq_left h, dite_eq_left h]; exact liftOrthPerp0_single0 hD V
              · rw [dite_eq_right h, dite_eq_right h]
                by_cases hs : ⟨i, h⟩ ∈ S
                · rw [dite_eq_left hs, dite_eq_left hs]; exact liftOrthPerp0_single0 hD V
                · rw [dite_eq_right hs, dite_eq_right hs, liftOrthPerp0_embPerp0]
                  dsimp only [w]; rw [V.apply_symm_apply]
            have horth := multilinEval_orth hT U fun i ↦ if h : i = i₀ then u₀ else
              if hs : ⟨i, h⟩ ∈ S then u₀ else embPerp0 hD (w ⟨⟨i, h⟩, hs⟩)
            rw [hU_vec] at horth; exact horth.symm
          have hsub_ih : ∀ S : Finset I', ∃ cS : PairPartition0 {j : I' // j ∉ S} → ℝ,
              ∀ β, subTS S β = ∑ π' : PairPartition0 {j : I' // j ∉ S},
                cS π' * pairTensor0 ℝ π' (D - 1) β := fun S ↦ by
            have hcardS : Fintype.card {j : I' // j ∉ S} < k := by
              have h1 := Fintype.card_subtype_compl (p := fun j : I' ↦ j ∈ S)
              rw [Fintype.card_coe] at h1; omega
            exact ih _ hcardS rfl (hsub_inv S)
          exact step_laplacian_extract hD hT i₀ hcard' (fun S ↦ (hsub_ih S).choose)
            (fun S ↦ (hsub_ih S).choose_spec)
    · exact ⟨fun _ ↦ 0, fun α ↦ by simp [oDInvariant_eq_of_odd hT (hk ▸ hodd) α]⟩

/-- Weyl's first fundamental theorem for $O(D)$ on index tensors (`\label{PGP}`,
`gft2.tex:475--478`): every $O(D)$-invariant tensor $T : (I \to \mathrm{Fin}\, D) \to \mathbb{R}$
is a linear combination of metric pair tensors `pairTensor0 ℝ π D`. -/
theorem oDInvariant_eq_sum_pairTensor0 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    {T : (I → Fin D) → ℝ} (hT : IsODInvariant T) :
    ∃ c : PairPartition0 I → ℝ, ∀ α : I → Fin D,
      T α = ∑ π : PairPartition0 I, c π * pairTensor0 ℝ π D α :=
  oDInvariant_eq_sum_pairTensor0_card (Fintype.card I) rfl hT

end Papers.arxiv_2504_05850
end
