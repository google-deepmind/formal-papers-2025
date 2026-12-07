module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Perminov, "Fast Matrix Multiplication
   via Ternary Meta Flip Graphs", arXiv:2511.20317, https://arxiv.org/abs/2511.20317. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20317.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sign Symmetry Breaking for Ternary Matrix Multiplication Schemes

This module formalizes Section 3.6 (`main.tex`, lines 482–566) of
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`).

Each rank-one summand `(U l, V l, W l)` of a scheme can be rescaled by signs
`α l, β l, γ l ∈ {-1, 1}` satisfying `α l * β l * γ l = 1` so that the first non-zero entry (in
row-major order) of `U l` and of `V l` is positive, while `W l` absorbs `γ l = α l * β l`.
This eliminates inverse-equality flip checks (`uᵢ = -uⱼ`, `vᵢ = -vⱼ`) on `U` and `V` while
leaving `W` unconstrained.

## Main definitions

* `Papers.arxiv_2511_20317.flattenMat`: row-major flattening of an `m × n` matrix into
  `Fin (m * n) → ℤ`.
* `Papers.arxiv_2511_20317.firstNonzeroIdx`, `firstNonzeroSign`: computable search for the least
  non-zero coordinate of a vector and its sign (`1` or `-1`).
* `Papers.arxiv_2511_20317.IsSignNormalizedVec`, `IsSignNormalizedMat`,
  `Scheme.IsSignNormalized`: sign-symmetry-breaking normalization predicates (`main.tex:485, 556`).
* `Scheme.signNormalize`: canonical sign-normalization operator enforcing positive first non-zero
  entries in `U` and `V` while compensating signs in `W`.

## Main results

* `Scheme.signNormalize_satisfiesBrent_iff`, `Scheme.signNormalize_isTernary_iff`,
  `Scheme.signNormalize_naiveAddCost`: sign normalization preserves Brent validity, ternarity,
  and naive additive complexity.
* `Scheme.signNormalize_isSignNormalized`, `Scheme.signNormalize_idempotent`: `signNormalize`
  produces a sign-normalized scheme and is idempotent.
* `ne_neg_of_isSignNormalizedVec`, `eq_or_eq_neg_iff_eq_of_isSignNormalizedMat`: any two
  sign-normalized factor matrices satisfy `(M₁ = M₂ ∨ M₁ = -M₂) ↔ M₁ = M₂`, proving that
  inverse-equality checks are redundant on `U` and `V` (`main.tex:483–485, 563`).
-/

public section

namespace Papers.arxiv_2511_20317

section VectorSignNormalization

/-- Row-major flattening of a `Matrix (Fin m) (Fin n) ℤ` into `Fin (m * n) → ℤ`, matching
`main.tex:233–238, 556–558`. -/
@[expose]
def flattenMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (k : Fin (m * n)) : ℤ :=
  let idx := finProdFinEquiv.symm k
  M idx.1 idx.2

/-- Flattening is injective on `m × n` matrices. -/
theorem flattenMat_injective {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : flattenMat A = flattenMat B) : A = B := by
  ext i j
  have hk := congrFun h (finProdFinEquiv (i, j))
  simpa [flattenMat] using hk

/-- Flattening commutes with negation. -/
@[simp]
theorem flattenMat_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    flattenMat (-M) = -flattenMat M := by
  funext k
  rfl

/-- Flattening commutes with scalar multiplication. -/
@[simp]
theorem flattenMat_smul {m n : ℕ} (c : ℤ) (M : Matrix (Fin m) (Fin n) ℤ) :
    flattenMat (c • M) = c • flattenMat M := by
  funext k
  rfl

/-- Flattening the zero matrix gives the zero vector. -/
@[simp]
theorem flattenMat_zero {m n : ℕ} : flattenMat (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by
  funext k
  rfl

/-- Computable search for the least index `i : Fin k` with `v i ≠ 0`. -/
@[expose]
def firstNonzeroIdx : ∀ {k : ℕ}, (Fin k → ℤ) → Option (Fin k)
  | 0, _ => none
  | _ + 1, v =>
    if v 0 ≠ 0 then some 0
    else (firstNonzeroIdx fun i ↦ v i.succ).map Fin.succ

/-- `firstNonzeroIdx v = none` iff every entry of `v` is zero. -/
theorem firstNonzeroIdx_eq_none_iff : ∀ {k : ℕ} (v : Fin k → ℤ),
    firstNonzeroIdx v = none ↔ ∀ i : Fin k, v i = 0
  | 0, _ => by simp [firstNonzeroIdx]
  | k + 1, v => by
    simp only [firstNonzeroIdx]
    split_ifs with h0
    · simp only [false_iff, not_forall]
      exact ⟨0, h0⟩
    · have h0' : v 0 = 0 := not_not.mp h0
      simp only [Option.map_eq_none_iff, firstNonzeroIdx_eq_none_iff, Fin.forall_fin_succ,
        h0', true_and]

/-- If `firstNonzeroIdx v = some i`, then `v i ≠ 0` and all earlier entries vanish. -/
theorem firstNonzeroIdx_spec : ∀ {k : ℕ} {v : Fin k → ℤ} {i : Fin k},
    firstNonzeroIdx v = some i → v i ≠ 0 ∧ ∀ j : Fin k, j < i → v j = 0
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, v, i, h => by
    simp only [firstNonzeroIdx] at h
    split_ifs at h with h0
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨h0, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
    · have h0' : v 0 = 0 := not_not.mp h0
      rcases Option.map_eq_some_iff.mp h with ⟨i', hi', rfl⟩
      obtain ⟨hne, hmin⟩ := firstNonzeroIdx_spec hi'
      refine ⟨hne, fun j ↦ ?_⟩
      refine Fin.cases (fun _ ↦ h0') (fun j' hlt ↦ ?_) j
      exact hmin j' (Fin.succ_lt_succ_iff.mp hlt)

/-- If `i` is the least index where `v i ≠ 0`, then `firstNonzeroIdx v = some i`. -/
theorem firstNonzeroIdx_eq_some {k : ℕ} {v : Fin k → ℤ} {i : Fin k}
    (hi : v i ≠ 0) (hmin : ∀ j : Fin k, j < i → v j = 0) :
    firstNonzeroIdx v = some i := by
  cases h : firstNonzeroIdx v with
  | none =>
    exact absurd ((firstNonzeroIdx_eq_none_iff v).mp h i) hi
  | some i₀ =>
    obtain ⟨hi₀, hmin₀⟩ := firstNonzeroIdx_spec h
    have heq : i₀ = i := by
      rcases lt_trichotomy i₀ i with h1 | h2 | h3
      · exact absurd (hmin i₀ h1) hi₀
      · exact h2
      · exact absurd (hmin₀ i h3) hi
    exact congrArg some heq

/-- Sign of the first non-zero coordinate of `v : Fin k → ℤ` (`1` if `v = 0` or the first non-zero
entry is positive; `-1` if the first non-zero entry is negative). -/
@[expose]
def firstNonzeroSign {k : ℕ} (v : Fin k → ℤ) : ℤ :=
  match firstNonzeroIdx v with
  | none => 1
  | some i => if 0 < v i then 1 else -1

/-- `firstNonzeroSign v` always equals `1` or `-1`. -/
theorem firstNonzeroSign_eq_one_or_neg_one {k : ℕ} (v : Fin k → ℤ) :
    firstNonzeroSign v = 1 ∨ firstNonzeroSign v = -1 := by
  simp only [firstNonzeroSign]
  cases firstNonzeroIdx v with
  | none => exact Or.inl rfl
  | some i =>
    by_cases h : 0 < v i
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])

/-- `(firstNonzeroSign v) ^ 2 = 1`. -/
@[simp]
theorem firstNonzeroSign_mul_self {k : ℕ} (v : Fin k → ℤ) :
    firstNonzeroSign v * firstNonzeroSign v = 1 := by
  rcases firstNonzeroSign_eq_one_or_neg_one v with h | h <;> simp [h]

/-- `firstNonzeroSign v ≠ 0`. -/
theorem firstNonzeroSign_ne_zero {k : ℕ} (v : Fin k → ℤ) : firstNonzeroSign v ≠ 0 := by
  rcases firstNonzeroSign_eq_one_or_neg_one v with h | h <;> simp [h]

/-- `firstNonzeroSign v` belongs to `Z_T = {-1, 0, 1}`. -/
theorem firstNonzeroSign_isTernaryVal {k : ℕ} (v : Fin k → ℤ) :
    Scheme.IsTernaryVal (firstNonzeroSign v) := by
  rcases firstNonzeroSign_eq_one_or_neg_one v with h | h <;> simp [h]

/-- A vector `v : Fin k → ℤ` is sign-normalized if its first non-zero entry (if any) is strictly
positive (`main.tex:485, 556–558`). -/
def IsSignNormalizedVec {k : ℕ} (v : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, v i ≠ 0 → (∀ j : Fin k, j < i → v j = 0) → 0 < v i

/-- Characterization of `IsSignNormalizedVec` by its first-nonzero-entry condition. -/
theorem isSignNormalizedVec_iff {k : ℕ} (v : Fin k → ℤ) :
    IsSignNormalizedVec v ↔
      ∀ i : Fin k, v i ≠ 0 → (∀ j : Fin k, j < i → v j = 0) → 0 < v i :=
  Iff.rfl

/-- `IsSignNormalizedVec v` holds iff `firstNonzeroSign v = 1`. -/
theorem isSignNormalizedVec_iff_firstNonzeroSign {k : ℕ} (v : Fin k → ℤ) :
    IsSignNormalizedVec v ↔ firstNonzeroSign v = 1 := by
  rw [isSignNormalizedVec_iff, firstNonzeroSign]
  cases hfind : firstNonzeroIdx v with
  | none =>
    simp only [iff_true]
    intro i hi _
    exact absurd ((firstNonzeroIdx_eq_none_iff v).mp hfind i) hi
  | some i₀ =>
    obtain ⟨hi₀, hmin⟩ := firstNonzeroIdx_spec hfind
    constructor
    · intro hnorm
      have hpos : 0 < v i₀ := hnorm i₀ hi₀ hmin
      simp [hpos]
    · intro hEq i hi hlt
      have hpos : 0 < v i₀ := by
        by_contra hnp
        simp [hnp] at hEq
      have hi_eq : i = i₀ := by
        rcases lt_trichotomy i i₀ with h1 | h2 | h3
        · exact absurd (hmin i h1) hi
        · exact h2
        · exact absurd (hlt i₀ h3) hi₀
      rwa [hi_eq]

/-- Rescaling `v` by `firstNonzeroSign v` always produces a sign-normalized vector. -/
theorem isSignNormalizedVec_smul_firstNonzeroSign {k : ℕ} (v : Fin k → ℤ) :
    IsSignNormalizedVec (firstNonzeroSign v • v) := by
  rw [isSignNormalizedVec_iff]
  intro i hi hmin
  have hsne : firstNonzeroSign v ≠ 0 := firstNonzeroSign_ne_zero v
  have hvi : v i ≠ 0 := fun h0 ↦ hi (by simp [h0])
  have hvmin : ∀ j : Fin k, j < i → v j = 0 := by
    intro j hj
    have h0 := hmin j hj
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hsne
  have hfind : firstNonzeroIdx v = some i := firstNonzeroIdx_eq_some hvi hvmin
  simp only [Pi.smul_apply, smul_eq_mul, firstNonzeroSign, hfind]
  by_cases hpos : 0 < v i
  · simp [hpos]
  · have hneg : v i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvi
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
    omega

/-- **Sign symmetry breaking elimination of inverse equality** (`main.tex:483–485`): two non-zero
sign-normalized vectors can never be negatives of each other. -/
theorem ne_neg_of_isSignNormalizedVec {k : ℕ} {v₁ v₂ : Fin k → ℤ}
    (hv₁ : v₁ ≠ 0) (hn₁ : IsSignNormalizedVec v₁) (hn₂ : IsSignNormalizedVec v₂) :
    v₁ ≠ -v₂ := by
  intro heq
  cases hfind : firstNonzeroIdx v₁ with
  | none =>
    exact hv₁ (funext ((firstNonzeroIdx_eq_none_iff v₁).mp hfind))
  | some i₀ =>
    obtain ⟨hi₀, hmin⟩ := firstNonzeroIdx_spec hfind
    have hpos₁ : 0 < v₁ i₀ := (isSignNormalizedVec_iff v₁).mp hn₁ i₀ hi₀ hmin
    have h2ne : v₂ i₀ ≠ 0 := by
      intro h0
      have hEq := congrFun heq i₀
      simp only [Pi.neg_apply, h0, neg_zero] at hEq
      exact hi₀ hEq
    have h2min : ∀ j : Fin k, j < i₀ → v₂ j = 0 := by
      intro j hj
      have h1j := hmin j hj
      have hEqj := congrFun heq j
      simp only [Pi.neg_apply, h1j] at hEqj
      omega
    have hpos₂ : 0 < v₂ i₀ := (isSignNormalizedVec_iff v₂).mp hn₂ i₀ h2ne h2min
    have hEq₀ := congrFun heq i₀
    simp only [Pi.neg_apply] at hEq₀
    omega

/-- For sign-normalized vectors, equality up to sign (`v₁ = ±v₂`) reduces strictly to
exact equality (`v₁ = v₂`). -/
theorem eq_or_eq_neg_iff_eq_of_isSignNormalizedVec {k : ℕ} {v₁ v₂ : Fin k → ℤ}
    (hn₁ : IsSignNormalizedVec v₁) (hn₂ : IsSignNormalizedVec v₂) :
    (v₁ = v₂ ∨ v₁ = -v₂) ↔ v₁ = v₂ := by
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    exact ⟨fun h ↦ h.elim id (fun hneg ↦ by simp at hneg; exact hneg.symm), Or.inl⟩
  · exact ⟨fun h ↦ h.resolve_right (ne_neg_of_isSignNormalizedVec hv₁ hn₁ hn₂), Or.inl⟩

/-- A matrix `M : Matrix (Fin m) (Fin n) ℤ` is sign-normalized if its row-major flattening has
positive first non-zero entry (`main.tex:485, 556–558`). -/
def IsSignNormalizedMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsSignNormalizedVec (flattenMat M)

/-- Characterization of `IsSignNormalizedMat` via `firstNonzeroSign`. -/
theorem isSignNormalizedMat_iff_firstNonzeroSign {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    IsSignNormalizedMat M ↔ firstNonzeroSign (flattenMat M) = 1 :=
  isSignNormalizedVec_iff_firstNonzeroSign (flattenMat M)

/-- For sign-normalized matrices, `(A = B ∨ A = -B) ↔ A = B`. -/
theorem eq_or_eq_neg_iff_eq_of_isSignNormalizedMat {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hnA : IsSignNormalizedMat A) (hnB : IsSignNormalizedMat B) :
    (A = B ∨ A = -B) ↔ A = B := by
  by_cases hA : A = 0
  · subst hA
    exact ⟨fun h ↦ h.elim id (fun hneg ↦ by simp at hneg; exact hneg.symm), Or.inl⟩
  · refine ⟨fun h ↦ h.resolve_right fun hneg ↦ ?_, Or.inl⟩
    have hflatA : flattenMat A ≠ 0 := fun h0 ↦ hA (flattenMat_injective (by simpa using h0))
    have hflatNeg : flattenMat A = -flattenMat B := by
      rw [hneg, flattenMat_neg]
    exact ne_neg_of_isSignNormalizedVec hflatA hnA hnB hflatNeg

end VectorSignNormalization

namespace Scheme

section SchemeSignSymmetry

variable {m n p r : ℕ}

/-- A scheme `S` satisfies the sign-symmetry-breaking convention (`main.tex:485, 556–565`) if
every `U l` and every `V l` has positive first non-zero entry (in row-major order), while `W l`
absorbs the compensating signs. -/
def IsSignNormalized (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) : Prop :=
  (∀ l, IsSignNormalizedMat (S.U l)) ∧ (∀ l, IsSignNormalizedMat (S.V l))

/-- Characterization of `Scheme.IsSignNormalized` by `U` and `V` component normalization. -/
theorem isSignNormalized_iff (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    S.IsSignNormalized ↔
      (∀ l, IsSignNormalizedMat (S.U l)) ∧ (∀ l, IsSignNormalizedMat (S.V l)) := by
  rcases S with ⟨U, V, W⟩
  rfl

/-- Canonical sign-symmetry-breaking normalization (`main.tex:485–565`): rescales each component
`(U l, V l, W l)` by `(α l, β l, α l * β l)` where `α l = firstNonzeroSign (flattenMat (U l))`
and `β l = firstNonzeroSign (flattenMat (V l))`. -/
@[expose]
def signNormalize (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    Scheme ℤ (Fin m) (Fin n) (Fin p) r :=
  S.rescale
    (fun l ↦ firstNonzeroSign (flattenMat (S.U l)))
    (fun l ↦ firstNonzeroSign (flattenMat (S.V l)))
    (fun l ↦ firstNonzeroSign (flattenMat (S.U l)) * firstNonzeroSign (flattenMat (S.V l)))

@[simp]
theorem signNormalize_U (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) (l : Fin r) :
    S.signNormalize.U l = firstNonzeroSign (flattenMat (S.U l)) • S.U l := rfl

@[simp]
theorem signNormalize_V (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) (l : Fin r) :
    S.signNormalize.V l = firstNonzeroSign (flattenMat (S.V l)) • S.V l := rfl

@[simp]
theorem signNormalize_W (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) (l : Fin r) :
    S.signNormalize.W l =
      (firstNonzeroSign (flattenMat (S.U l)) * firstNonzeroSign (flattenMat (S.V l))) •
        S.W l := rfl

/-- Sign normalization preserves the trilinear tensor (`α l * β l * (α l * β l) = 1`). -/
theorem tensorEntry_signNormalize (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r)
    (i₁ : Fin m) (i₂ : Fin n) (j₁ : Fin n) (j₂ : Fin p) (k₁ : Fin p) (k₂ : Fin m) :
    S.signNormalize.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  refine tensorEntry_rescale S _ _ _ (fun l ↦ ?_) i₁ i₂ j₁ j₂ k₁ k₂
  have ha := firstNonzeroSign_mul_self (flattenMat (S.U l))
  have hb := firstNonzeroSign_mul_self (flattenMat (S.V l))
  calc
    firstNonzeroSign (flattenMat (S.U l)) * firstNonzeroSign (flattenMat (S.V l)) *
        (firstNonzeroSign (flattenMat (S.U l)) * firstNonzeroSign (flattenMat (S.V l)))
      = (firstNonzeroSign (flattenMat (S.U l)) * firstNonzeroSign (flattenMat (S.U l))) *
          (firstNonzeroSign (flattenMat (S.V l)) * firstNonzeroSign (flattenMat (S.V l))) := by
        ring
    _ = 1 := by rw [ha, hb, mul_one]

/-- Sign normalization preserves Brent-equation validity (both directions, `main.tex:485, 561`). -/
theorem signNormalize_satisfiesBrent_iff (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    S.signNormalize.SatisfiesBrent ↔ S.SatisfiesBrent :=
  satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_signNormalize S)

/-- Sign normalization preserves ternarity (both directions). -/
theorem signNormalize_isTernary_iff (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    S.signNormalize.IsTernary ↔ S.IsTernary := by
  constructor
  · intro h
    rw [isTernary_iff] at h ⊢
    refine ⟨fun l i j ↦ ?_, fun l j k ↦ ?_, fun l k i ↦ ?_⟩
    · have ha := firstNonzeroSign_mul_self (flattenMat (S.U l))
      have h1 := isTernaryVal_mul (firstNonzeroSign_isTernaryVal (flattenMat (S.U l))) (h.1 l i j)
      simpa [signNormalize_U, ← mul_assoc, ha] using h1
    · have hb := firstNonzeroSign_mul_self (flattenMat (S.V l))
      have h1 := isTernaryVal_mul (firstNonzeroSign_isTernaryVal (flattenMat (S.V l)))
        (h.2.1 l j k)
      simpa [signNormalize_V, ← mul_assoc, hb] using h1
    · have ha := firstNonzeroSign_mul_self (flattenMat (S.U l))
      have hb := firstNonzeroSign_mul_self (flattenMat (S.V l))
      have hab : IsTernaryVal
          (firstNonzeroSign (flattenMat (S.U l)) * firstNonzeroSign (flattenMat (S.V l))) :=
        isTernaryVal_mul (firstNonzeroSign_isTernaryVal _) (firstNonzeroSign_isTernaryVal _)
      have h1 := isTernaryVal_mul hab (h.2.2 l k i)
      let a := firstNonzeroSign (flattenMat (S.U l))
      let b := firstNonzeroSign (flattenMat (S.V l))
      have hsq : (a * b) * (a * b) = 1 := by
        calc
          (a * b) * (a * b) = (a * a) * (b * b) := by ring
          _ = 1 := by rw [ha, hb, mul_one]
      simpa [signNormalize_W, a, b, ← mul_assoc, hsq] using h1
  · intro h
    exact isTernary_rescale
      (fun _ ↦ firstNonzeroSign_isTernaryVal _)
      (fun _ ↦ firstNonzeroSign_isTernaryVal _)
      (fun _ ↦ isTernaryVal_mul (firstNonzeroSign_isTernaryVal _) (firstNonzeroSign_isTernaryVal _))
      h

/-- Sign normalization preserves naive additive complexity. -/
theorem signNormalize_naiveAddCost (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    S.signNormalize.naiveAddCost = S.naiveAddCost :=
  naiveAddCost_rescale_pm_one S _ _ _
    (fun _ ↦ firstNonzeroSign_ne_zero _)
    (fun _ ↦ firstNonzeroSign_ne_zero _)
    (fun _ ↦ mul_ne_zero (firstNonzeroSign_ne_zero _) (firstNonzeroSign_ne_zero _))

/-- `S.signNormalize` always satisfies the sign-symmetry-breaking convention (`main.tex:521`). -/
theorem signNormalize_isSignNormalized (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    S.signNormalize.IsSignNormalized := by
  rw [isSignNormalized_iff]
  refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
  · simpa [IsSignNormalizedMat, signNormalize_U] using
      isSignNormalizedVec_smul_firstNonzeroSign (flattenMat (S.U l))
  · simpa [IsSignNormalizedMat, signNormalize_V] using
      isSignNormalizedVec_smul_firstNonzeroSign (flattenMat (S.V l))

/-- A scheme is fixed by `signNormalize` iff it is already sign-normalized (in particular,
`signNormalize` is idempotent). -/
theorem signNormalize_eq_self_of_isSignNormalized {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : S.IsSignNormalized) : S.signNormalize = S := by
  rw [isSignNormalized_iff] at h
  have hU : ∀ l, firstNonzeroSign (flattenMat (S.U l)) = 1 := fun l ↦
    (isSignNormalizedMat_iff_firstNonzeroSign _).mp (h.1 l)
  have hV : ∀ l, firstNonzeroSign (flattenMat (S.V l)) = 1 := fun l ↦
    (isSignNormalizedMat_iff_firstNonzeroSign _).mp (h.2 l)
  ext l i j <;> simp [signNormalize_U, signNormalize_V, signNormalize_W, hU l, hV l]

/-- `signNormalize` is idempotent. -/
@[simp]
theorem signNormalize_idempotent (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) :
    S.signNormalize.signNormalize = S.signNormalize :=
  signNormalize_eq_self_of_isSignNormalized (signNormalize_isSignNormalized S)

/-- In any sign-normalized scheme, `U`-components satisfy
`(U i = U j ∨ U i = -U j) ↔ U i = U j` (`main.tex:483–485, 563`). -/
theorem eq_or_eq_neg_U_iff_eq_of_isSignNormalized {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : S.IsSignNormalized) {i j : Fin r} :
    (S.U i = S.U j ∨ S.U i = -S.U j) ↔ S.U i = S.U j := by
  rw [isSignNormalized_iff] at h
  exact eq_or_eq_neg_iff_eq_of_isSignNormalizedMat (h.1 i) (h.1 j)

/-- In any sign-normalized scheme, `V`-components satisfy
`(V i = V j ∨ V i = -V j) ↔ V i = V j` (`main.tex:483–485, 563`). -/
theorem eq_or_eq_neg_V_iff_eq_of_isSignNormalized {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : S.IsSignNormalized) {i j : Fin r} :
    (S.V i = S.V j ∨ S.V i = -S.V j) ↔ S.V i = S.V j := by
  rw [isSignNormalized_iff] at h
  exact eq_or_eq_neg_iff_eq_of_isSignNormalizedMat (h.2 i) (h.2 j)

end SchemeSignSymmetry

end Scheme

end Papers.arxiv_2511_20317
