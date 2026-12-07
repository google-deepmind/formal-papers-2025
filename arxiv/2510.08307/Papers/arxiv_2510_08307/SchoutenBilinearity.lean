module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.SchoutenBracket

/-!
# Bilinearity and Cofactor-Unshuffle Expansion for the Schouten–Nijenhuis Bracket

Bilinearity of `SmoothMultivector.schoutenBracket` and determinant cofactor/unshuffle identities
supporting the decomposable wedge expansion formula (Section 2, `main.tex:207-212`) in
C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*
(`arXiv:2510.08307v1`).

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_add_left`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_add_right`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_smul_left`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_smul_right`.
- `Papers.«arxiv-2510.08307».SmoothMultivector.complCard`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.permOfCard`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.vectorFieldDerivation_det_apply`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, `main.tex:184-213`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

namespace SmoothMultivector

section Bilinearity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma cons_eq_update_zero' {q : ℕ} {α : Type*} [Zero α] (g : Fin q → α) (u : α) :
    Fin.cons u g = Function.update (Fin.cons (0 : α) g : Fin (q + 1) → α) 0 u := by
  ext k; cases k using Fin.cases <;> simp

private lemma halfSchouten_add_left {p q : ℕ} (P₁ P₂ : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    halfSchouten (P₁ + P₂) Q f = halfSchouten P₁ Q f + halfSchouten P₂ Q f := by
  rw [halfSchouten_def, halfSchouten_def, halfSchouten_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, halfSchoutenSummand_def, bracket_add,
    cons_eq_update_zero' _ (P₁.bracket _ + P₂.bracket _),
    cons_eq_update_zero' _ (P₁.bracket _),
    cons_eq_update_zero' _ (P₂.bracket _),
    Q.bracket_update_add, smul_add]

private lemma halfSchouten_add_right {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q₁ Q₂ : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    halfSchouten P (Q₁ + Q₂) f = halfSchouten P Q₁ f + halfSchouten P Q₂ f := by
  rw [halfSchouten_def, halfSchouten_def, halfSchouten_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, halfSchoutenSummand_def, bracket_add]
  exact smul_add _ _ _

private lemma halfSchouten_smul_left {p q : ℕ} (c : ℝ) (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    halfSchouten (c • P) Q f = c • halfSchouten P Q f := by
  rw [halfSchouten_def, halfSchouten_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, bracket_smul_real,
    cons_eq_update_zero' _ (c • P.bracket _),
    cons_eq_update_zero' _ (P.bracket _),
    Q.bracket_update_smul, smul_comm]

private lemma halfSchouten_smul_right {p q : ℕ} (c : ℝ) (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    halfSchouten P (c • Q) f = c • halfSchouten P Q f := by
  rw [halfSchouten_def, halfSchouten_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, bracket_smul_real, smul_comm]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- Additivity of the Schouten–Nijenhuis bracket in its first argument. -/
theorem schoutenBracket_add_left {p q : ℕ} (P₁ P₂ : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) :
    (P₁ + P₂).schoutenBracket Q = P₁.schoutenBracket Q + P₂.schoutenBracket Q := by
  refine ext_of_bracket_eq fun f ↦ ?_
  simp only [bracket_add, bracket_schoutenBracket, halfSchouten_add_left, halfSchouten_add_right,
    smul_add, neg_add]
  abel

/-- Additivity of the Schouten–Nijenhuis bracket in its second argument. -/
theorem schoutenBracket_add_right {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q₁ Q₂ : SmoothMultivector I M (q + 1)) :
    P.schoutenBracket (Q₁ + Q₂) = P.schoutenBracket Q₁ + P.schoutenBracket Q₂ := by
  refine ext_of_bracket_eq fun f ↦ ?_
  simp only [bracket_add, bracket_schoutenBracket, halfSchouten_add_left, halfSchouten_add_right,
    smul_add, neg_add]
  abel

/-- Scalar homogeneity of the Schouten–Nijenhuis bracket in its first argument. -/
theorem schoutenBracket_smul_left {p q : ℕ} (c : ℝ) (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) :
    (c • P).schoutenBracket Q = c • P.schoutenBracket Q := by
  refine ext_of_bracket_eq fun f ↦ ?_
  simp only [bracket_smul_real, bracket_schoutenBracket, halfSchouten_smul_left,
    halfSchouten_smul_right, smul_neg, smul_add, smul_comm _ c]

/-- Scalar homogeneity of the Schouten–Nijenhuis bracket in its second argument. -/
theorem schoutenBracket_smul_right {p q : ℕ} (c : ℝ) (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) :
    P.schoutenBracket (c • Q) = c • P.schoutenBracket Q := by
  refine ext_of_bracket_eq fun f ↦ ?_
  simp only [bracket_smul_real, bracket_schoutenBracket, halfSchouten_smul_left,
    halfSchouten_smul_right, smul_neg, smul_add, smul_comm _ c]

@[simp]
theorem schoutenBracket_zero_left {p q : ℕ} (Q : SmoothMultivector I M (q + 1)) :
    (0 : SmoothMultivector I M (p + 1)).schoutenBracket Q = 0 := by
  have h := schoutenBracket_smul_left (0 : ℝ) (0 : SmoothMultivector I M (p + 1)) Q
  simpa using h

@[simp]
theorem schoutenBracket_zero_right {p q : ℕ} (P : SmoothMultivector I M (p + 1)) :
    P.schoutenBracket (0 : SmoothMultivector I M (q + 1)) = 0 := by
  have h := schoutenBracket_smul_right (0 : ℝ) P (0 : SmoothMultivector I M (q + 1))
  simpa using h

@[simp]
theorem schoutenBracket_neg_left {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) :
    (-P).schoutenBracket Q = -(P.schoutenBracket Q) := by
  have h := schoutenBracket_smul_left (-1 : ℝ) P Q
  simpa using h

@[simp]
theorem schoutenBracket_neg_right {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) :
    P.schoutenBracket (-Q) = -(P.schoutenBracket Q) := by
  have h := schoutenBracket_smul_right (-1 : ℝ) P Q
  simpa using h

end Bilinearity

/-! ### Combinatorial determinant identities for decomposable Schouten brackets -/

section DecomposableDeterminants

/-- Permutation sending `0 ↦ l` and `k.succ ↦ l.succAbove k`. -/
private def insertPerm {n : ℕ} (l : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases l l.succAbove)
    ⟨fun a b h ↦ by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd h (Fin.succAbove_ne l j).symm
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne l i)
        | succ j => exact congrArg Fin.succ (Fin.succAbove_right_injective h),
     fun x ↦ by
      by_cases hxl : x = l
      · exact ⟨0, hxl.symm⟩
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxl
        exact ⟨i.succ, hi⟩⟩

private lemma insertPerm_zero {n : ℕ} (l : Fin (n + 1)) : insertPerm l 0 = l := rfl

private lemma insertPerm_succ {n : ℕ} (l : Fin (n + 1)) (k : Fin n) :
    insertPerm l k.succ = l.succAbove k := rfl

private lemma insertPerm_symm_self {n : ℕ} (l : Fin (n + 1)) :
    (insertPerm l).symm l = 0 :=
  (Equiv.symm_apply_eq _).mpr rfl

private lemma insertPerm_symm_succAbove {n : ℕ} (l : Fin (n + 1)) (k : Fin n) :
    (insertPerm l).symm (l.succAbove k) = k.succ :=
  (Equiv.symm_apply_eq _).mpr rfl

/-- Restriction of a permutation `σ : Equiv.Perm (Fin (n + 1))` to `Fin n` by deleting `l` from the
domain and `σ l` from the codomain. -/
private def extractPerm {n : ℕ} (l : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun k : Fin n ↦
      ⟨if (σ (l.succAbove k)).1 < (σ l).1 then (σ (l.succAbove k)).1
       else (σ (l.succAbove k)).1 - 1, by
        have hne : (σ (l.succAbove k)).1 ≠ (σ l).1 :=
          fun h ↦ Fin.succAbove_ne l k (σ.injective (Fin.ext h))
        have h1 : (σ (l.succAbove k)).1 < n + 1 := (σ (l.succAbove k)).2
        have h2 : (σ l).1 < n + 1 := (σ l).2
        split_ifs <;> omega⟩)
    ⟨fun a b h ↦ by
      have hne_a : (σ (l.succAbove a)).1 ≠ (σ l).1 :=
        fun h' ↦ Fin.succAbove_ne l a (σ.injective (Fin.ext h'))
      have hne_b : (σ (l.succAbove b)).1 ≠ (σ l).1 :=
        fun h' ↦ Fin.succAbove_ne l b (σ.injective (Fin.ext h'))
      have hval := congrArg Fin.val h
      dsimp only at hval
      have heq : (σ (l.succAbove a)).1 = (σ (l.succAbove b)).1 := by
        split_ifs at hval <;> omega
      exact Fin.succAbove_right_injective (σ.injective (Fin.ext heq)),
     fun r ↦ by
      have hne : (σ l).succAbove r ≠ σ l := Fin.succAbove_ne _ _
      have hne' : σ.symm ((σ l).succAbove r) ≠ l := fun h ↦ hne (σ.symm_apply_eq.mp h)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne'
      refine ⟨k, ?_⟩
      have hsk : σ (l.succAbove k) = (σ l).succAbove r := by
        have := congrArg σ hk
        rwa [Equiv.apply_symm_apply] at this
      ext
      dsimp only [Equiv.ofBijective_apply]
      rw [hsk]
      simp only [Fin.succAbove]
      by_cases hr : r.castSucc < σ l
      · simp only [hr, ↓reduceIte, Fin.val_castSucc]
        have hr' : (r : ℕ) < (σ l : ℕ) := hr
        simp [hr']
      · simp only [hr, ↓reduceIte, Fin.val_succ]
        have hr' : ¬ ((r : ℕ) < (σ l : ℕ)) := hr
        have hr'' : ¬ ((r : ℕ) + 1 < (σ l : ℕ)) := by omega
        simp only [hr'', ↓reduceIte]
        omega⟩

private lemma extractPerm_apply_val {n : ℕ} (l : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin n) :
    (extractPerm l σ k : ℕ) =
      if (σ (l.succAbove k)).1 < (σ l).1 then (σ (l.succAbove k)).1
      else (σ (l.succAbove k)).1 - 1 := rfl

/-- Bijection `(b, τ) : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1))` fixing
`σ l = b` and restricting on `Fin.succAbove l` to `Fin.succAbove b ∘ τ`. -/
private def permInsertEquiv {n : ℕ} (l : Fin (n + 1)) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p :=
    let e_sum : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    insertPerm p.1 * (e_sum.permCongr ((Equiv.refl (Fin 1)).sumCongr p.2)) * (insertPerm l).symm
  invFun σ := ⟨σ l, extractPerm l σ⟩
  left_inv := by
    rintro ⟨b, τ⟩
    have hself :
        (insertPerm b *
          ((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
            ((Equiv.refl (Fin 1)).sumCongr τ)) * (insertPerm l).symm) l = b := by
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        insertPerm_symm_self]
      have h00 :
          (((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
            ((Equiv.refl (Fin 1)).sumCongr τ))) 0 = 0 := by
        have hfl : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inl 0) = 0 := by
          apply Fin.ext; rfl
        rw [← hfl, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rfl
      rw [h00, insertPerm_zero]
    have hsucc : ∀ k : Fin n,
        (insertPerm b *
          ((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
            ((Equiv.refl (Fin 1)).sumCongr τ)) * (insertPerm l).symm) (l.succAbove k) =
        b.succAbove (τ k) := by
      intro k
      have hmid :
          (((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
            ((Equiv.refl (Fin 1)).sumCongr τ))) k.succ = (τ k).succ := by
        apply Fin.ext
        have hfr : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inr k) = k.succ := by
          apply Fin.ext; simp
        rw [Equiv.permCongr_apply, ← hfr, Equiv.symm_apply_apply]
        simp
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        insertPerm_symm_succAbove, hmid, insertPerm_succ]
    ext1
    · exact hself
    · ext k
      dsimp only
      rw [extractPerm_apply_val, hself, hsucc]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      by_cases hlt : (τ k).1 < b.1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hnot : ¬ ((τ k).1 + 1 < b.1) := by omega
        simp [hnot]
  right_inv σ := by
    ext x
    by_cases hxl : x = l
    · rw [hxl]
      dsimp only
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        insertPerm_symm_self]
      have h00 :
          (((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
            ((Equiv.refl (Fin 1)).sumCongr (extractPerm l σ)))) 0 = 0 := by
        have hfl : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inl 0) = 0 := by
          apply Fin.ext; rfl
        rw [← hfl, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rfl
      rw [h00, insertPerm_zero]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxl
      dsimp only
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        insertPerm_symm_succAbove]
      have hmid :
          (((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
            ((Equiv.refl (Fin 1)).sumCongr (extractPerm l σ)))) k.succ =
            Fin.succ (extractPerm l σ k) := by
        apply Fin.ext
        have hfr : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inr k) = k.succ := by
          apply Fin.ext; simp
        rw [Equiv.permCongr_apply, ← hfr, Equiv.symm_apply_apply]
        simp
      rw [hmid, insertPerm_succ]
      have hne_k : (σ (l.succAbove k)).1 ≠ (σ l).1 :=
        fun h' ↦ Fin.succAbove_ne l k (σ.injective (Fin.ext h'))
      rw [Fin.succAbove]
      split_ifs with h1
      · rw [Fin.lt_def, Fin.val_castSucc, extractPerm_apply_val] at h1
        rw [Fin.val_castSucc, extractPerm_apply_val]
        split_ifs at h1 ⊢ <;> omega
      · rw [Fin.lt_def, Fin.val_castSucc, extractPerm_apply_val] at h1
        rw [Fin.val_succ, extractPerm_apply_val]
        split_ifs at h1 ⊢ <;> omega

private lemma permInsertEquiv_apply_self {n : ℕ} (l b : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    permInsertEquiv l (b, τ) l = b := by
  simp only [permInsertEquiv, Equiv.coe_fn_mk]
  rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    insertPerm_symm_self]
  have h00 :
      (((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
        ((Equiv.refl (Fin 1)).sumCongr τ))) 0 = 0 := by
    have hfl : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inl 0) = 0 := by
      apply Fin.ext; rfl
    rw [← hfl, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  rw [h00, insertPerm_zero]

private lemma permInsertEquiv_apply_succAbove {n : ℕ} (l b : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    permInsertEquiv l (b, τ) (l.succAbove k) = b.succAbove (τ k) := by
  simp only [permInsertEquiv, Equiv.coe_fn_mk]
  rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    insertPerm_symm_succAbove]
  have hmid :
      (((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).permCongr
        ((Equiv.refl (Fin 1)).sumCongr τ))) k.succ = (τ k).succ := by
    apply Fin.ext
    have hfr : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inr k) = k.succ := by
      apply Fin.ext; simp
    rw [Equiv.permCongr_apply, ← hfr, Equiv.symm_apply_apply]
    simp
  rw [hmid, insertPerm_succ]

private lemma sign_insertPerm {n : ℕ} (j : Fin (n + 1)) :
    Equiv.Perm.sign (insertPerm j) = (-1 : ℤˣ) ^ (j : ℕ) := by
  let B := Pi.basisFun ℝ (Fin (n + 1))
  have h := (exteriorPower.ιMulti ℝ (n + 1)).map_perm B (insertPerm j)
  have hdet := congrArg (multivectorEval (n + 1) · B.dualBasis) h
  rw [multivectorEval_ιMulti] at hdet
  have hcomp :
      ⇑B ∘ ⇑(insertPerm j) = Fin.cons (B j) (j.removeNth ⇑B) := by
    ext i; cases i using Fin.cases <;> rfl
  rw [hcomp] at hdet
  have hrhs :
      multivectorEval (n + 1)
        ((Equiv.Perm.sign (insertPerm j)) • exteriorPower.ιMulti ℝ (n + 1) B)
        B.dualBasis =
      (Equiv.Perm.sign (insertPerm j) : ℝ) := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, multivectorEval_smul, multivectorEval_ιMulti]
    have h1 :
        (Matrix.of fun r c : Fin (n + 1) ↦ B.dualBasis r (B c)) = 1 := by
      ext r c
      simp [B, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    rw [h1, Matrix.det_one, mul_one]
  rw [hrhs] at hdet
  have hlhs :
      (Matrix.of fun r c : Fin (n + 1) ↦
        B.dualBasis r ((Fin.cons (B j) (j.removeNth ⇑B) : Fin (n + 1) → Fin (n + 1) → ℝ) c)).det =
      (-1 : ℝ) ^ (j : ℕ) := by
    rw [Matrix.det_succ_column_zero]
    have hcol0 :
        ∀ r : Fin (n + 1),
          (Matrix.of fun r c : Fin (n + 1) ↦
            B.dualBasis r
              ((Fin.cons (B j) (j.removeNth ⇑B) : Fin (n + 1) → Fin (n + 1) → ℝ) c)) r 0 =
          if r = j then 1 else 0 := by
      intro r
      simp [B, Matrix.of_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    simp_rw [hcol0]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsub :
        (Matrix.of fun r c : Fin (n + 1) ↦
          B.dualBasis r
            ((Fin.cons (B j) (j.removeNth ⇑B) : Fin (n + 1) → Fin (n + 1) → ℝ) c)).submatrix
          j.succAbove Fin.succ = 1 := by
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.removeNth,
        Module.Basis.dualBasis_apply_self, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : j.succAbove c ≠ j.succAbove r :=
          fun h ↦ hrc (j.succAbove_right_injective h.symm)
        simp [hrc, hne]
    rw [hsub, Matrix.det_one, mul_one]
  rw [hlhs] at hdet
  have hunit :
      (((Equiv.Perm.sign (insertPerm j) : ℤ) : ℝ)) =
      ((((-1 : ℤˣ) ^ (j : ℕ) : ℤˣ) : ℤ) : ℝ) := by
    push_cast; exact hdet.symm
  exact Units.ext (Int.cast_injective hunit)

private lemma sign_permInsertEquiv {n : ℕ} (l b : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permInsertEquiv l (b, τ)) =
      (-1 : ℤˣ) ^ ((b : ℕ) + (l : ℕ)) * Equiv.Perm.sign τ := by
  simp only [permInsertEquiv, Equiv.coe_fn_mk]
  rw [map_mul, map_mul, Equiv.Perm.sign_symm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_refl, one_mul, sign_insertPerm, sign_insertPerm, pow_add]
  ac_rfl

/-- Leibniz expansion of the derivative of a `(q + 1) × (q + 1)` determinant along a smooth vector
field `W`. -/
lemma vectorFieldDerivation_det_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {q : ℕ}
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Fin (q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (g : Fin (q + 1) → C^∞⟮I, M; ℝ⟯) (x : M) :
    vectorFieldDerivation W
        (Matrix.of fun l b : Fin (q + 1) ↦ vectorFieldDerivation (Y b) (g l)).det x =
      ∑ b : Fin (q + 1), ∑ l : Fin (q + 1),
        (-1 : ℝ) ^ ((b : ℕ) + (l : ℕ)) *
          vectorFieldDerivation W (vectorFieldDerivation (Y b) (g l)) x *
          (Matrix.of fun r c : Fin q ↦
            vectorFieldDerivation (Y (b.succAbove c)) (g (l.succAbove r))).det x := by
  set D := vectorFieldDerivation W
  have hprod : ∀ (s : Finset (Fin (q + 1))) (h : Fin (q + 1) → C^∞⟮I, M; ℝ⟯),
      D (∏ l ∈ s, h l) = ∑ l ∈ s, (∏ l' ∈ s.erase l, h l') * D (h l) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
        Finset.erase_insert ha]
      simp only [smul_eq_mul]
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hla : l ≠ a := fun h' ↦ ha (h' ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun hmem ↦ ha (Finset.mem_of_mem_erase hmem))]
      ring
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, map_zsmul, hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ l : Fin (q + 1),
      (∑ σ : Equiv.Perm (Fin (q + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          ((∏ l' ∈ Finset.univ.erase l, vectorFieldDerivation (Y (σ l')) (g l')) *
            D (vectorFieldDerivation (Y (σ l)) (g l)))) x =
      ∑ b : Fin (q + 1),
        (-1 : ℝ) ^ ((b : ℕ) + (l : ℕ)) *
          D (vectorFieldDerivation (Y b) (g l)) x *
          (Matrix.of fun r c : Fin q ↦
            vectorFieldDerivation (Y (b.succAbove c)) (g (l.succAbove r))).det x := by
    intro l
    rw [← Equiv.sum_comp (permInsertEquiv l), Fintype.sum_prod_type]
    rw [ContMDiffMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ContMDiffMap.coe_sum, Finset.sum_apply, ← Matrix.det_transpose, Matrix.det_apply,
      ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul, Pi.smul_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply, sign_permInsertEquiv, Units.val_mul, Int.cast_mul,
      permInsertEquiv_apply_self]
    have hprod_eval :
        (∏ l' ∈ Finset.univ.erase l,
          vectorFieldDerivation (Y (permInsertEquiv l (b, τ) l')) (g l')) x =
        (∏ r : Fin q,
          vectorFieldDerivation (Y (b.succAbove (τ r))) (g (l.succAbove r))) x := by
      have herase : Finset.univ.erase l = Finset.univ.image l.succAbove := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun h ↦ Fin.exists_succAbove_eq h, by rintro ⟨r, rfl⟩; exact Fin.succAbove_ne l r⟩
      rw [herase, Finset.prod_image (fun r₁ _ r₂ _ h ↦ Fin.succAbove_right_injective h)]
      simp_rw [permInsertEquiv_apply_succAbove]
    rw [hprod_eval]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    push_cast
    ring
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [ContMDiffMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  rw [Finset.sum_comm]

/-- Complement of a `q`-subset inside `Fin (p + q)`, viewed as a `p`-subset. -/
@[expose]
def complCard {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) q) :
    Set.powersetCard (Fin (p + q)) p :=
  ⟨Finset.univ \ s.val, by
    change (Finset.univ \ s.val).card = p
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, s.prop]
    omega⟩

lemma disjoint_complCard {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) q) :
    Disjoint (complCard s).val s.val :=
  Finset.sdiff_disjoint

/-- `(p, q)`-unshuffle permutation associated with `s : Set.powersetCard (Fin (p + q)) q`. -/
def permOfCard {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) q) :
    Equiv.Perm (Fin (p + q)) :=
  Set.powersetCard.permOfDisjoint (disjoint_complCard s)

private lemma orderEmb_fin_eq_id' {N : ℕ} (g : Fin N ↪o Fin N) (x : Fin N) : g x = x := by
  apply Fin.ext
  apply le_antisymm
  · suffices h : ∀ d (k : Fin N), N - 1 - k.1 = d → (g k).1 ≤ k.1 from h (N - 1 - x.1) x rfl
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_bound : k.1 < N := k.2
      have hgk : (g k).1 < N := (g k).2
      omega
    | succ d ih =>
      intro k hk
      have hk_lt : k.1 + 1 < N := by have := k.2; omega
      let k' : Fin N := ⟨k.1 + 1, hk_lt⟩
      have hlt : (g k).1 < (g k').1 := g.lt_iff_lt.mpr (Nat.lt_succ_self k.1)
      have hle : (g k').1 ≤ k.1 + 1 := ih k' (by dsimp [k']; omega)
      omega
  · suffices h : ∀ n (k : Fin N), k.1 = n → k.1 ≤ (g k).1 from h x.1 x rfl
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      let k' : Fin N := ⟨n, by have := k.2; omega⟩
      have hlt : (g k').1 < (g k).1 := g.lt_iff_lt.mpr (by change k'.1 < k.1; dsimp [k']; omega)
      have hle : n ≤ (g k').1 := ih k' rfl
      omega

lemma permOfCard_apply {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) q)
    (y : Fin (p + q)) :
    (permOfCard s y : ℕ) =
      Fin.addCases
        (fun i ↦ (Set.powersetCard.ofFinEmbEquiv.symm (complCard s) i : ℕ))
        (fun j ↦ (Set.powersetCard.ofFinEmbEquiv.symm s j : ℕ)) y := by
  have h1 := Set.powersetCard.orderEmbOfFin_permOfDisjoint
    (complCard s) s (disjoint_complCard s) y
  have hd_id : ∀ z : Fin (p + q),
      ((Set.powersetCard.disjUnion (disjoint_complCard s)).val.orderEmbOfFin
        (Set.powersetCard.disjUnion (disjoint_complCard s)).prop z : ℕ) = (z : ℕ) := by
    intro z
    let g : Fin (p + q) ↪o Fin (p + q) :=
      ((Set.powersetCard.disjUnion (disjoint_complCard s)).val.orderEmbOfFin
        (Set.powersetCard.disjUnion (disjoint_complCard s)).prop).trans
        (Fin.castOrderIso (by omega : p + q = p + q)).toOrderEmbedding
    exact congrArg Fin.val (orderEmb_fin_eq_id' g z)
  dsimp only [permOfCard]
  rw [← hd_id (Set.powersetCard.permOfDisjoint (disjoint_complCard s) y), h1]
  cases y using Fin.addCases with
  | left i =>
    simp [Fin.addCases_left, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  | right j =>
    simp [Fin.addCases_right, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- Laplace expansion of a `(p + q) × (p + q)` determinant along its first `p` rows vs. its last
`q` rows. -/
lemma det_laplace_add {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :
    A.det =
      ∑ s : Set.powersetCard (Fin (p + q)) q,
        (Equiv.Perm.sign (permOfCard s) : ℝ) *
          (Matrix.of fun k r : Fin p ↦
            A (Fin.castAdd q k) (Set.powersetCard.ofFinEmbEquiv.symm (complCard s) r)).det *
          (Matrix.of fun l c : Fin q ↦
            A (Fin.natAdd p l) (Set.powersetCard.ofFinEmbEquiv.symm s c)).det := by
  let e_split (s : Set.powersetCard (Fin (p + q)) q) :
      Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ≃
        {σ : Equiv.Perm (Fin (p + q)) //
          ∀ l : Fin q, σ (Fin.natAdd p l) ∈ s.val} :=
    { toFun := fun ⟨π_L, π_R⟩ ↦
        ⟨permOfCard s * (finSumFinEquiv.permCongr (π_L.sumCongr π_R)),
          fun l ↦ by
            rw [Equiv.Perm.coe_mul, Function.comp_apply]
            have hfr0 : finSumFinEquiv (Sum.inr l) = Fin.natAdd p l := rfl
            have hfr : finSumFinEquiv (Sum.inr (π_R l)) = Fin.natAdd p (π_R l) := rfl
            rw [← hfr0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
              Equiv.sumCongr_apply, Sum.map_inr, hfr]
            have hp : permOfCard s (Fin.natAdd p (π_R l)) =
                Set.powersetCard.ofFinEmbEquiv.symm s (π_R l) := by
              apply Fin.ext
              rw [permOfCard_apply, Fin.addCases_right]
            rw [hp]
            exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨π_R l, rfl⟩⟩
      invFun := fun σ ↦
        ⟨Equiv.ofBijective
          (fun k : Fin p ↦
            (Set.powersetCard.orderIsoOfFin (complCard s)).symm
              ⟨σ.1 (Fin.castAdd q k), by
                rw [complCard, Finset.mem_sdiff]
                refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
                have hsub :
                    Finset.image (fun l : Fin q ↦ σ.1 (Fin.natAdd p l)) Finset.univ ⊆ s.val := by
                  intro x hx
                  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
                  exact σ.2 l
                have heq :
                    Finset.image (fun l : Fin q ↦ σ.1 (Fin.natAdd p l)) Finset.univ = s.val := by
                  refine Finset.eq_of_subset_of_card_le hsub ?_
                  rw [Finset.card_image_of_injective _ (fun a b h ↦ by
                    have := σ.1.injective h
                    exact Fin.ext
                      (by have := congrArg Fin.val this
                          simp only [Fin.val_natAdd] at this; omega)),
                    Finset.card_univ, Fintype.card_fin, s.prop]
                have hmem' : σ.1 (Fin.castAdd q k) ∈
                    Finset.image (fun l : Fin q ↦ σ.1 (Fin.natAdd p l)) Finset.univ := by
                  rw [heq]; exact hmem
                obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem'
                have hval := congrArg Fin.val (σ.1.injective hl)
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
                omega⟩)
          ⟨fun a b h ↦ by
            have h1 := congrArg (Set.powersetCard.orderIsoOfFin (complCard s)) h
            rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h1
            have h2 := σ.1.injective (Subtype.ext_iff.mp h1)
            exact Fin.ext
              (by have := congrArg Fin.val h2; simp only [Fin.val_castAdd] at this; exact this),
           fun r ↦ by
            let u := σ.1.symm ((Set.powersetCard.orderIsoOfFin (complCard s) r).1)
            have hne : ∀ l : Fin q, u ≠ Fin.natAdd p l := by
              intro l hl
              have h1 := congrArg σ.1 hl
              rw [Equiv.apply_symm_apply] at h1
              have h2 := σ.2 l
              rw [← h1] at h2
              exact (Finset.mem_sdiff.mp (Set.powersetCard.orderIsoOfFin (complCard s) r).2).2 h2
            have hlt : u.1 < p := by
              by_contra hge
              push Not at hge
              have hbound : u.1 < p + q := u.2
              exact hne ⟨u.1 - p, by omega⟩ (Fin.ext (by simp; omega))
            refine ⟨⟨u.1, hlt⟩, ?_⟩
            apply (Set.powersetCard.orderIsoOfFin (complCard s)).injective
            rw [OrderIso.apply_symm_apply]
            ext
            exact congrArg Fin.val
              (Equiv.apply_symm_apply σ.1 ((Set.powersetCard.orderIsoOfFin (complCard s) r).1))⟩,
         Equiv.ofBijective
          (fun l : Fin q ↦
            (Set.powersetCard.orderIsoOfFin s).symm ⟨σ.1 (Fin.natAdd p l), σ.2 l⟩)
          ⟨fun a b h ↦ by
            have h1 := congrArg (Set.powersetCard.orderIsoOfFin s) h
            rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h1
            have h2 := σ.1.injective (Subtype.ext_iff.mp h1)
            exact Fin.ext
              (by have := congrArg Fin.val h2; simp only [Fin.val_natAdd] at this; omega),
           fun r ↦ by
            let u := σ.1.symm ((Set.powersetCard.orderIsoOfFin s r).1)
            have hmem : (Set.powersetCard.orderIsoOfFin s r).1 ∈ s.val :=
              (Set.powersetCard.orderIsoOfFin s r).2
            have hge : p ≤ u.1 := by
              by_contra hlt
              push Not at hlt
              let k : Fin p := ⟨u.1, hlt⟩
              have hsub :
                  Finset.image (fun l : Fin q ↦ σ.1 (Fin.natAdd p l)) Finset.univ ⊆ s.val := by
                intro x hx
                obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
                exact σ.2 l
              have heq :
                  Finset.image (fun l : Fin q ↦ σ.1 (Fin.natAdd p l)) Finset.univ = s.val := by
                refine Finset.eq_of_subset_of_card_le hsub ?_
                rw [Finset.card_image_of_injective _ (fun a b h ↦ by
                  have := σ.1.injective h
                  exact Fin.ext
                      (by have := congrArg Fin.val this
                          simp only [Fin.val_natAdd] at this; omega)),
                  Finset.card_univ, Fintype.card_fin, s.prop]
              have hmem' : (Set.powersetCard.orderIsoOfFin s r).1 ∈
                  Finset.image (fun l : Fin q ↦ σ.1 (Fin.natAdd p l)) Finset.univ := by
                rw [heq]; exact hmem
              obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem'
              have hk_eq : σ.1 (Fin.castAdd q k) = σ.1 (Fin.natAdd p l) := by
                rw [hl]
                exact Equiv.apply_symm_apply σ.1 ((Set.powersetCard.orderIsoOfFin s r).1)
              have hval := congrArg Fin.val (σ.1.injective hk_eq)
              simp only [Fin.val_castAdd, Fin.val_natAdd, k] at hval
              omega
            have hbound : u.1 < p + q := u.2
            refine ⟨⟨u.1 - p, by omega⟩, ?_⟩
            dsimp only
            have hsub_eq :
                (⟨σ.1 (Fin.natAdd p ⟨u.1 - p, by omega⟩), σ.2 ⟨u.1 - p, by omega⟩⟩ : s.val) =
                Set.powersetCard.orderIsoOfFin s r := by
              apply Subtype.ext
              have hu_eq : Fin.natAdd p ⟨u.1 - p, by omega⟩ = u := by
                apply Fin.ext
                simp only [Fin.val_natAdd]
                omega
              dsimp only
              rw [hu_eq]
              exact Equiv.apply_symm_apply σ.1 ((Set.powersetCard.orderIsoOfFin s r).1)
            rw [hsub_eq, OrderIso.symm_apply_apply]⟩⟩
      left_inv := by
        rintro ⟨π_L, π_R⟩
        ext1
        · refine Equiv.ext fun k ↦ ?_
          change (Set.powersetCard.orderIsoOfFin (complCard s)).symm
            ⟨(permOfCard s * finSumFinEquiv.permCongr (π_L.sumCongr π_R))
              (Fin.castAdd q k), _⟩ = π_L k
          apply (Set.powersetCard.orderIsoOfFin (complCard s)).injective
          rw [OrderIso.apply_symm_apply]
          ext
          dsimp only
          rw [Equiv.Perm.coe_mul, Function.comp_apply]
          have hfl0 : finSumFinEquiv (Sum.inl k) = Fin.castAdd q k := rfl
          have hfl : finSumFinEquiv (Sum.inl (π_L k)) = Fin.castAdd q (π_L k) := rfl
          rw [← hfl0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inl, hfl,
            permOfCard_apply, Fin.addCases_left,
            Set.powersetCard.ofFinEmbEquiv_symm_apply]
          rfl
        · refine Equiv.ext fun l ↦ ?_
          change (Set.powersetCard.orderIsoOfFin s).symm
            ⟨(permOfCard s * finSumFinEquiv.permCongr (π_L.sumCongr π_R))
              (Fin.natAdd p l), _⟩ = π_R l
          apply (Set.powersetCard.orderIsoOfFin s).injective
          rw [OrderIso.apply_symm_apply]
          ext
          dsimp only
          rw [Equiv.Perm.coe_mul, Function.comp_apply]
          have hfr0 : finSumFinEquiv (Sum.inr l) = Fin.natAdd p l := rfl
          have hfr : finSumFinEquiv (Sum.inr (π_R l)) = Fin.natAdd p (π_R l) := rfl
          rw [← hfr0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inr, hfr,
            permOfCard_apply, Fin.addCases_right,
            Set.powersetCard.ofFinEmbEquiv_symm_apply]
          rfl
      right_inv σ := by
        apply Subtype.ext
        ext x
        by_cases hxp : x.1 < p
        · let k : Fin p := ⟨x.1, hxp⟩
          have hx_eq : x = Fin.castAdd q k := Fin.ext rfl
          rw [hx_eq]
          rw [Equiv.Perm.coe_mul, Function.comp_apply]
          have hfl : ∀ k' : Fin p, finSumFinEquiv (Sum.inl k') = Fin.castAdd q k' := fun _ ↦ rfl
          rw [← hfl k, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inl, hfl, permOfCard_apply, Fin.addCases_left,
            Set.powersetCard.ofFinEmbEquiv_symm_apply]
          exact congrArg (fun z : (complCard s).val ↦ (z.1 : ℕ))
            (OrderIso.apply_symm_apply (Set.powersetCard.orderIsoOfFin (complCard s)) _)
        · let l : Fin q := ⟨x.1 - p, by omega⟩
          have hx_eq : x = Fin.natAdd p l := Fin.ext (by simp [l]; omega)
          rw [hx_eq]
          rw [Equiv.Perm.coe_mul, Function.comp_apply]
          have hfr : ∀ l' : Fin q, finSumFinEquiv (Sum.inr l') = Fin.natAdd p l' := fun _ ↦ rfl
          rw [← hfr l, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inr, hfr, permOfCard_apply, Fin.addCases_right,
            Set.powersetCard.ofFinEmbEquiv_symm_apply]
          exact congrArg (fun z : s.val ↦ (z.1 : ℕ))
            (OrderIso.apply_symm_apply (Set.powersetCard.orderIsoOfFin s) _) }
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hpart :
      ∑ σ : Equiv.Perm (Fin (p + q)),
        (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin (p + q), A r (σ r) =
      ∑ s : Set.powersetCard (Fin (p + q)) q,
        ∑ σ : {σ : Equiv.Perm (Fin (p + q)) // ∀ l : Fin q, σ (Fin.natAdd p l) ∈ s.val},
          (Equiv.Perm.sign σ.1 : ℝ) * ∏ r : Fin (p + q), A r (σ.1 r) := by
    let imgSet (σ : Equiv.Perm (Fin (p + q))) : Set.powersetCard (Fin (p + q)) q :=
      ⟨Finset.image (fun l : Fin q ↦ σ (Fin.natAdd p l)) Finset.univ, by
        change (Finset.image (fun l : Fin q ↦ σ (Fin.natAdd p l)) Finset.univ).card = q
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          have := σ.injective h
          exact Fin.ext
                      (by have := congrArg Fin.val this
                          simp only [Fin.val_natAdd] at this; omega)),
          Finset.card_univ, Fintype.card_fin]⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := imgSet) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_bij (fun σ hσ ↦ ⟨σ, fun l ↦ by
        have hmem := (Finset.mem_filter.mp hσ).2
        rw [← hmem]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext_iff.mp h)
      (fun σ _ ↦ ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
          exact σ.2 l
        · have hcard : (imgSet σ.1).val.card = q := (imgSet σ.1).prop
          rw [hcard, s.prop])⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  simp only [Matrix.transpose_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  rw [hpart]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp (e_split s), Fintype.sum_prod_type, Finset.sum_comm,
    ← Matrix.det_transpose, Matrix.det_apply, ← Matrix.det_transpose, Matrix.det_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π_R _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π_L _ ↦ ?_
  have hto : (e_split s (π_L, π_R)).1 =
      permOfCard s * (finSumFinEquiv.permCongr (π_L.sumCongr π_R)) := rfl
  have hsign :
      (Equiv.Perm.sign (e_split s (π_L, π_R)).1 : ℝ) =
      (Equiv.Perm.sign (permOfCard s) : ℝ) *
        (Equiv.Perm.sign π_L : ℝ) * (Equiv.Perm.sign π_R : ℝ) := by
    rw [hto, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    push_cast
    ring
  have hprod_split :
      (∏ r : Fin (p + q), A r ((e_split s (π_L, π_R)).1 r)) =
      (∏ k : Fin p,
        A (Fin.castAdd q k) (Set.powersetCard.ofFinEmbEquiv.symm (complCard s) (π_L k))) *
      (∏ l : Fin q,
        A (Fin.natAdd p l) (Set.powersetCard.ofFinEmbEquiv.symm s (π_R l))) := by
    rw [hto, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Equiv.Perm.coe_mul, Function.comp_apply]
      have hfl0 : finSumFinEquiv (Sum.inl k) = Fin.castAdd q k := rfl
      have hfl : finSumFinEquiv (Sum.inl (π_L k)) = Fin.castAdd q (π_L k) := rfl
      rw [← hfl0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inl, hfl]
      congr 1
      apply Fin.ext
      rw [permOfCard_apply, Fin.addCases_left]
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [Equiv.Perm.coe_mul, Function.comp_apply]
      have hfr0 : finSumFinEquiv (Sum.inr l) = Fin.natAdd p l := rfl
      have hfr : finSumFinEquiv (Sum.inr (π_R l)) = Fin.natAdd p (π_R l) := rfl
      rw [← hfr0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inr, hfr]
      congr 1
      apply Fin.ext
      rw [permOfCard_apply, Fin.addCases_right]
  rw [hsign, hprod_split]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  ring

end DecomposableDeterminants


end SmoothMultivector

end

end Papers.arxiv_2510_08307
