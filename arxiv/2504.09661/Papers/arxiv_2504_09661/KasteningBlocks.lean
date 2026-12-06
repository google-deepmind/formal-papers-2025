module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2504_09661.KasteningAlgebra

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Kastening's Simplification: Fundamental `2n × 2n` Representation `𝒥_{αβ}` and `𝒱^±` Blocks

Formalization of the fundamental $2n \times 2n$ `so(2n, ℂ)` representation and block-circulant
matrices $\mathcal{V}^\pm$ in Subsection 7.3 (`chapter:6`, lines 5210–5327) of "Ising 100: review
of solutions" (`arXiv:2504.09661v1`):

1. **Fundamental `2n × 2n` generators `fundJ` and plane exponentials `fundJExp`**:
   - Generators $(\mathcal{J}_{\alpha\beta})_{ij} = -i(\delta_{\alpha i}\delta_{\beta j} -
     \delta_{\beta i}\delta_{\alpha j})$ (`fundJ`), antisymmetry, Hermiticity, and identical
     `so(2n, ℂ)` commutation relations (`commutator_fundJ`, eq. 5252).
   - Closed-form plane exponentials `fundJExp` coinciding with `NormedSpace.exp`
     (`fundJExp_eq_exp`, eq. 5256), orthogonality $S^{\mathsf{T}} = S^{-1}$ (`fundJExp_transpose`),
     determinant identity $(\det S)^2 = 1$ (`det_fundJExp_sq`), and exact spinor-lift bridge
     `isKaufmanSpinLift_kastExpJ`.
2. **Transfer matrices $\mathcal{V}_{a/2}$, $\mathcal{V}_b^\pm$, and $\mathcal{V}^\pm$**:
   - $2 \times 2$ block decompositions (`kastCalVaHalf_block`, `kastCalVb_block`, `kastCalV_block`,
     eqs. 5281–5327) with blocks `kastBlockA` and `kastBlockB`, and the exact spinor lift
     `isKaufmanSpinLift_kastVUnproj`.

## Source correspondence
- Section 7 (`chapter:6`, lines 5210–5327) of `arXiv:2504.09661v1`.

## Formalization notes
- Line 5276 omits the coupling factor $2b$ inside the bulk product
  $\prod_{\nu=1}^{n-1} \exp(2b \mathcal{J}_{2\nu+1, 2\nu})$ (matching eq. 5295).
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation ProbabilityTheory

/-! ### 3. Fundamental `2n × 2n` Representation `𝒥_{αβ}` & `𝒱^±` Block Matrices (L5210–5327) -/

/-- Fundamental $2n \times 2n$ generator $(\mathcal{J}_{\alpha\beta})_{ij} =
-i(\delta_{\alpha i}\delta_{\beta j} - \delta_{\beta i}\delta_{\alpha j})$ (eq. 5214). -/
noncomputable def fundJ (n : ℕ) (α β : Fin (2 * n)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    -I * ((if α = i ∧ β = j then (1 : ℂ) else 0) - (if β = i ∧ α = j then 1 else 0))

/-- Entrywise evaluation of `fundJ`. -/
@[simp]
theorem fundJ_apply (n : ℕ) (α β i j : Fin (2 * n)) :
    fundJ n α β i j =
      -I * ((if α = i ∧ β = j then (1 : ℂ) else 0) - (if β = i ∧ α = j then 1 else 0)) := by
  rfl

/-- Antisymmetry $\mathcal{J}_{\alpha\beta} = -\mathcal{J}_{\beta\alpha}$ (L5226). -/
theorem fundJ_antisymm (n : ℕ) (α β : Fin (2 * n)) : fundJ n α β = -fundJ n β α := by
  ext i j; simp only [fundJ_apply, Matrix.neg_apply]; ring

/-- Diagonal vanishing $\mathcal{J}_{\alpha\alpha} = 0$ (L5226). -/
@[simp]
theorem fundJ_self (n : ℕ) (α : Fin (2 * n)) : fundJ n α α = 0 := by
  ext i j; simp [fundJ_apply]

/-- Skew-symmetry $\mathcal{J}_{\alpha\beta}^{\mathsf{T}} = -\mathcal{J}_{\alpha\beta}$ (L5260). -/
theorem fundJ_transpose (n : ℕ) (α β : Fin (2 * n)) : (fundJ n α β)ᵀ = -fundJ n α β := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, fundJ_apply, and_comm]; ring

/-- Hermiticity $\mathcal{J}_{\alpha\beta}^\dagger = \mathcal{J}_{\alpha\beta}$ (L5278). -/
theorem fundJ_conjTranspose (n : ℕ) (α β : Fin (2 * n)) : (fundJ n α β)ᴴ = fundJ n α β := by
  ext i j
  simp only [Matrix.conjTranspose_apply, fundJ_apply, star_mul', Complex.star_def, map_neg,
    Complex.conj_I, neg_neg, map_sub, and_comm]
  split_ifs <;> simp

/-- **Exact `so(2n, ℂ)` commutation relations** for `fundJ` (eq. 5252):
$[\mathcal{J}_{\alpha\beta}, \mathcal{J}_{\gamma\delta}] =
i(\delta_{\alpha\gamma}\mathcal{J}_{\beta\delta} + \delta_{\beta\delta}\mathcal{J}_{\alpha\gamma}
- \delta_{\alpha\delta}\mathcal{J}_{\beta\gamma} -
\delta_{\beta\gamma}\mathcal{J}_{\alpha\delta})$. -/
theorem commutator_fundJ (n : ℕ) (α β γ δ : Fin (2 * n)) :
    fundJ n α β * fundJ n γ δ - fundJ n γ δ * fundJ n α β =
      I • ((if α = γ then fundJ n β δ else 0) + (if β = δ then fundJ n α γ else 0) -
        (if α = δ then fundJ n β γ else 0) - (if β = γ then fundJ n α δ else 0)) := by
  let δc : Fin (2 * n) → Fin (2 * n) → ℂ := fun a b ↦ if a = b then 1 else 0
  have hJ : ∀ p q i j, fundJ n p q i j = -I * (δc p i * δc q j - δc q i * δc p j) := by
    intro p q i j
    rw [fundJ_apply]
    dsimp only [δc]
    have hmulδ : ∀ a b c d : Fin (2 * n),
        (if a = b ∧ c = d then (1 : ℂ) else 0) =
          (if a = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0) := by
      intro a b c d; by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]
    rw [hmulδ p i q j, hmulδ q i p j]
  have hsumδ : ∀ (a b : Fin (2 * n)), (∑ k : Fin (2 * n), δc a k * δc b k) = δc a b := by
    intro a b
    have h : ∀ k : Fin (2 * n), δc a k * δc b k = if k = a then δc a b else 0 := fun k ↦ by
      dsimp only [δc]
      by_cases hka : k = a
      · subst hka; by_cases hab : k = b <;> simp [hab, Ne.symm]
      · simp [hka, Ne.symm hka]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmul : ∀ p q r t i j, (fundJ n p q * fundJ n r t) i j =
      -(δc p i * δc q r * δc t j - δc p i * δc q t * δc r j -
        δc q i * δc p r * δc t j + δc q i * δc p t * δc r j) := by
    intro p q r t i j
    rw [Matrix.mul_apply]
    have hI2 : (-I) * (-I) = (-1 : ℂ) := by
      have := Complex.I_mul_I; linear_combination this
    have hexp : ∀ k : Fin (2 * n),
        fundJ n p q i k * fundJ n r t k j =
          -(δc p i * δc t j * (δc q k * δc r k) - δc p i * δc r j * (δc q k * δc t k) -
            δc q i * δc t j * (δc p k * δc r k) + δc q i * δc r j * (δc p k * δc t k)) := by
      intro k; rw [hJ, hJ]
      calc (-I * (δc p i * δc q k - δc q i * δc p k)) *
            (-I * (δc r k * δc t j - δc t k * δc r j)) =
          ((-I) * (-I)) * ((δc p i * δc q k - δc q i * δc p k) *
            (δc r k * δc t j - δc t k * δc r j)) := by ring
        _ = _ := by rw [hI2]; ring
    simp only [hexp, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsumδ]
    ring
  have hI2 : I * (-I) = (1 : ℂ) := by
    have := Complex.I_mul_I; linear_combination -this
  have hδsymm : ∀ a b, δc a b = δc b a := fun a b ↦ by
    dsimp only [δc]; by_cases h : a = b <;> simp [h, Ne.symm]
  have hrhs_term : ∀ (a b p q i j : Fin (2 * n)),
      I * (if a = b then fundJ n p q else 0) i j =
        δc a b * (δc p i * δc q j - δc q i * δc p j) := by
    intro a b p q i j
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, hJ, δc, one_mul]
      calc I * (-I * ((if p = i then 1 else 0) * (if q = j then 1 else 0) -
            (if q = i then 1 else 0) * (if p = j then 1 else 0))) =
          (I * (-I)) * ((if p = i then 1 else 0) * (if q = j then 1 else 0) -
            (if q = i then 1 else 0) * (if p = j then 1 else 0)) := by ring
        _ = _ := by rw [hI2, one_mul]
    · simp [hab, δc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hmul,
    mul_sub, mul_add, hrhs_term]
  rw [hδsymm γ α, hδsymm δ β, hδsymm δ α, hδsymm γ β]
  ring

/-- Closed-form $2n \times 2n$ plane exponential $\exp(c \, \mathcal{J}_{\alpha\beta})$. -/
noncomputable def fundJExp (n : ℕ) (α β : Fin (2 * n)) (c : ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  if α = β then 1
  else Matrix.of fun i j ↦
    (if i = j then (if i = α ∨ i = β then Complex.cosh c else 1) else 0) +
      Complex.sinh c * fundJ n α β i j

/-- Definitional entry formula for `fundJExp` when $\alpha \ne \beta$. -/
theorem fundJExp_apply_of_ne {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β) (c : ℂ)
    (i j : Fin (2 * n)) :
    fundJExp n α β c i j =
      (if i = j then (if i = α ∨ i = β then Complex.cosh c else 1) else 0) +
        Complex.sinh c * fundJ n α β i j := by
  simp [fundJExp, hαβ]

/-- Algebraic addition law
$\exp(c_1 \mathcal{J}_{\alpha\beta}) \exp(c_2 \mathcal{J}_{\alpha\beta}) =
\exp((c_1 + c_2) \mathcal{J}_{\alpha\beta})$. -/
theorem fundJExp_mul_add (n : ℕ) (α β : Fin (2 * n)) (c₁ c₂ : ℂ) :
    fundJExp n α β c₁ * fundJExp n α β c₂ = fundJExp n α β (c₁ + c₂) := by
  by_cases hαβ : α = β
  · subst hαβ; simp [fundJExp]
  · ext i j
    rw [Matrix.mul_apply, fundJExp_apply_of_ne hαβ]
    have hsplit : ∀ k : Fin (2 * n),
        fundJExp n α β c₁ i k * fundJExp n α β c₂ k j =
          (if k = i then fundJExp n α β c₁ i i * fundJExp n α β c₂ i j else 0) +
          (if k = β ∧ i = α then (-I * Complex.sinh c₁) * fundJExp n α β c₂ β j else 0) +
          (if k = α ∧ i = β then (I * Complex.sinh c₁) * fundJExp n α β c₂ α j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have h1 : ¬(k = β ∧ k = α) := fun h ↦ hαβ (h.2.symm.trans h.1)
        have h2 : ¬(k = α ∧ k = β) := fun h ↦ hαβ (h.1.symm.trans h.2)
        simp [h1, h2]
      · simp only [hki, ↓reduceIte, zero_add]
        rw [fundJExp_apply_of_ne hαβ c₁ i k, fundJ_apply]
        simp only [Ne.symm hki, ↓reduceIte, zero_add]
        by_cases hia : i = α
        · subst hia
          by_cases hkb : k = β
          · subst hkb
            simp only [hαβ, Ne.symm hαβ, and_self, ↓reduceIte, add_zero, sub_zero, mul_one]
            ring
          · simp [hαβ, Ne.symm hαβ, hkb, Ne.symm hkb]
        · by_cases hib : i = β
          · subst hib
            by_cases hka : k = α
            · subst hka
              simp only [hαβ, Ne.symm hαβ, and_self, ↓reduceIte, zero_add, zero_sub]
              ring
            · simp [hαβ, Ne.symm hαβ, hka, Ne.symm hka]
          · simp [hia, Ne.symm hia, hib, Ne.symm hib]
    have hsum : (∑ k : Fin (2 * n), fundJExp n α β c₁ i k * fundJExp n α β c₂ k j) =
        fundJExp n α β c₁ i i * fundJExp n α β c₂ i j +
        (if i = α then (-I * Complex.sinh c₁) * fundJExp n α β c₂ β j else 0) +
        (if i = β then (I * Complex.sinh c₁) * fundJExp n α β c₂ α j else 0) := by
      have hsum_eq : (∑ k : Fin (2 * n), fundJExp n α β c₁ i k * fundJExp n α β c₂ k j) =
          (∑ k : Fin (2 * n),
            if k = i then fundJExp n α β c₁ i i * fundJExp n α β c₂ i j else 0) +
          (∑ k : Fin (2 * n),
            if k = β ∧ i = α then (-I * Complex.sinh c₁) * fundJExp n α β c₂ β j else 0) +
          (∑ k : Fin (2 * n),
            if k = α ∧ i = β then (I * Complex.sinh c₁) * fundJExp n α β c₂ α j else 0) := by
        rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hsum_eq]
      have hs1 : (∑ k : Fin (2 * n),
          if k = i then fundJExp n α β c₁ i i * fundJExp n α β c₂ i j else 0) =
          fundJExp n α β c₁ i i * fundJExp n α β c₂ i j := by simp
      have hs2 : (∑ k : Fin (2 * n),
          if k = β ∧ i = α then (-I * Complex.sinh c₁) * fundJExp n α β c₂ β j else 0) =
          if i = α then (-I * Complex.sinh c₁) * fundJExp n α β c₂ β j else 0 := by
        by_cases h : i = α <;> simp [h]
      have hs3 : (∑ k : Fin (2 * n),
          if k = α ∧ i = β then (I * Complex.sinh c₁) * fundJExp n α β c₂ α j else 0) =
          if i = β then (I * Complex.sinh c₁) * fundJExp n α β c₂ α j else 0 := by
        by_cases h : i = β <;> simp [h]
      rw [hs1, hs2, hs3]
    rw [hsum]
    simp only [fundJExp_apply_of_ne hαβ, fundJ_apply, Complex.cosh_add, Complex.sinh_add]
    have hI2 : I * I = -1 := Complex.I_mul_I
    by_cases hia : i = α
    · subst hia
      by_cases hja : j = i
      · subst hja; simp [hαβ, Ne.symm hαβ]
        linear_combination -(Complex.sinh c₁ * Complex.sinh c₂) * hI2
      · by_cases hjb : j = β
        · subst hjb; simp [hαβ, Ne.symm hαβ]; ring
        · simp [hαβ, Ne.symm hαβ, Ne.symm hja, Ne.symm hjb]
    · by_cases hib : i = β
      · subst hib
        by_cases hjb : j = i
        · subst hjb; simp [hαβ, Ne.symm hαβ]
          linear_combination -(Complex.sinh c₁ * Complex.sinh c₂) * hI2
        · by_cases hja : j = α
          · subst hja; simp [hαβ, Ne.symm hαβ]; ring
          · simp [hαβ, Ne.symm hαβ, Ne.symm hja, Ne.symm hjb]
      · by_cases hij : i = j
        · subst hij; simp [hia, Ne.symm hia, hib, Ne.symm hib]
        · simp [hij, hia, Ne.symm hia, hib, Ne.symm hib]

/-- Inversion identity
$\exp(c \mathcal{J}_{\alpha\beta}) \exp(-c \mathcal{J}_{\alpha\beta}) = I$. -/
theorem fundJExp_mul_neg (n : ℕ) (α β : Fin (2 * n)) (c : ℂ) :
    fundJExp n α β c * fundJExp n α β (-c) = 1 := by
  rw [fundJExp_mul_add, add_neg_cancel]
  by_cases hαβ : α = β
  · subst hαβ; simp [fundJExp]
  · ext i j; rw [fundJExp_apply_of_ne hαβ]; simp [Matrix.one_apply]

/-- Orthogonality property $S^{\mathsf{T}} = S^{-1}$ for $S = \exp(c \mathcal{J}_{\alpha\beta})$
(eq. 5260). -/
theorem fundJExp_transpose (n : ℕ) (α β : Fin (2 * n)) (c : ℂ) :
    (fundJExp n α β c)ᵀ = fundJExp n α β (-c) := by
  by_cases hαβ : α = β
  · subst hαβ; simp [fundJExp]
  · ext i j
    rw [Matrix.transpose_apply, fundJExp_apply_of_ne hαβ, fundJExp_apply_of_ne hαβ,
      Complex.cosh_neg, Complex.sinh_neg]
    have htr : fundJ n α β j i = -fundJ n α β i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (fundJ_transpose n α β) i) j
    rw [htr]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- Determinant-squared identity $(\det S)^2 = 1$ for $S = \exp(c \mathcal{J}_{\alpha\beta})$
(eq. 5264). -/
theorem det_fundJExp_sq (n : ℕ) (α β : Fin (2 * n)) (c : ℂ) :
    (fundJExp n α β c).det ^ 2 = 1 := by
  calc (fundJExp n α β c).det ^ 2 = (fundJExp n α β c).det * (fundJExp n α β c)ᵀ.det := by
        rw [Matrix.det_transpose, sq]
    _ = (fundJExp n α β c * fundJExp n α β (-c)).det := by
        rw [← Matrix.det_mul, fundJExp_transpose]
    _ = 1 := by rw [fundJExp_mul_neg, Matrix.det_one]

/-- Exact identification of `fundJExp n α β c` with the matrix exponential
`NormedSpace.exp (c • fundJ n α β)` (eq. 5256). -/
theorem fundJExp_eq_exp (n : ℕ) (α β : Fin (2 * n)) (c : ℂ) :
    fundJExp n α β c = NormedSpace.exp (c • fundJ n α β) := by
  by_cases hαβ : α = β
  · subst hαβ; simp [fundJExp, NormedSpace.exp_zero]
  · let J := fundJ n α β
    let P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
      Matrix.of fun i j ↦ if i = j ∧ (i = α ∨ i = β) then 1 else 0
    have hJ2 : J * J = P := by
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (2 * n),
          J i k * J k j =
            (if k = β ∧ i = α ∧ j = α then 1 else 0) +
            (if k = α ∧ i = β ∧ j = β then 1 else 0) := by
        intro k
        simp only [J, fundJ_apply]
        by_cases hka : k = α
        · subst hka
          by_cases hib : i = β
          · subst hib
            by_cases hjb : j = i
            · subst hjb; simp [hαβ, Ne.symm hαβ]
            · simp [hαβ, Ne.symm hαβ, hjb, Ne.symm hjb]
          · simp [hαβ, Ne.symm hαβ, hib, Ne.symm hib]
        · by_cases hkb : k = β
          · subst hkb
            by_cases hia : i = α
            · subst hia
              by_cases hja : j = i
              · subst hja; simp [hαβ, Ne.symm hαβ]
              · simp [hαβ, Ne.symm hαβ, hja, Ne.symm hja]
            · simp [hαβ, Ne.symm hαβ, hia, Ne.symm hia]
          · simp [hka, Ne.symm hka, hkb, Ne.symm hkb]
      simp only [hterm, Finset.sum_add_distrib]
      have s1 : (∑ k : Fin (2 * n), if k = β ∧ i = α ∧ j = α then (1 : ℂ) else 0) =
          if i = α ∧ j = α then 1 else 0 := by
        by_cases h : i = α ∧ j = α <;> simp [h]
      have s2 : (∑ k : Fin (2 * n), if k = α ∧ i = β ∧ j = β then (1 : ℂ) else 0) =
          if i = β ∧ j = β then 1 else 0 := by
        by_cases h : i = β ∧ j = β <;> simp [h]
      rw [s1, s2]
      simp only [P, Matrix.of_apply]
      by_cases hia : i = α
      · subst hia
        by_cases hji : i = j
        · subst hji; simp [hαβ]
        · simp [hji, Ne.symm hji, hαβ]
      · by_cases hib : i = β
        · subst hib
          by_cases hji : i = j
          · subst hji; simp [Ne.symm hαβ]
          · simp [hji, Ne.symm hji, Ne.symm hαβ]
        · simp [hia, hib]
    have hPJ : P * J = J := by
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (2 * n),
          P i k * J k j = if k = i then (if i = α ∨ i = β then J i j else 0) else 0 := by
        intro k; simp only [P, Matrix.of_apply]; split_ifs <;> simp_all
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [J, fundJ_apply]
      by_cases hia : i = α
      · subst hia; simp
      · by_cases hib : i = β
        · subst hib; simp
        · simp [hia, hib, Ne.symm hia, Ne.symm hib]
    have hJpow : ∀ k : ℕ, J ^ (2 * k + 1) = J ∧ J ^ (2 * k + 2) = P := by
      intro k
      induction k with
      | zero => exact ⟨pow_one J, by rw [pow_two]; exact hJ2⟩
      | succ k ih =>
        have hodd : J ^ (2 * (k + 1) + 1) = J := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ, ih.2, hPJ]
        exact ⟨hodd, by
          rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, pow_succ, hodd, hJ2]⟩
    have hpow_smul : ∀ m : ℕ, (c • J) ^ (m + 1) =
        if Even (m + 1) then c ^ (m + 1) • P else c ^ (m + 1) • J := by
      intro m
      rw [smul_pow]
      rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        have hm : m + 1 = 2 * r + 2 := by omega
        have hev : Even (m + 1) := ⟨r + 1, by omega⟩
        simp only [hev, ↓reduceIte]
        rw [hm, (hJpow r).2]
      · have hm : m + 1 = 2 * k + 1 := by omega
        have hnev : ¬Even (m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, hm⟩
        simp only [hnev, ↓reduceIte]
        rw [hm, (hJpow k).1]
    have hsum_c : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • c ^ k) :=
      NormedSpace.expSeries_summable' (𝕂 := ℂ) c
    have hsum_neg : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (-c) ^ k) :=
      NormedSpace.expSeries_summable' (𝕂 := ℂ) (-c)
    have hs1 : Summable fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) := by
      simpa [smul_eq_mul] using (summable_nat_add_iff 1).mpr hsum_c
    have hs2 : Summable fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * (-c) ^ (k + 1) := by
      simpa [smul_eq_mul] using (summable_nat_add_iff 1).mpr hsum_neg
    have hsum_ev : Summable fun k : ℕ ↦
        if Even (k + 1) then ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) else 0 :=
      Summable.of_norm_bounded (g := fun k ↦ ‖((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)‖)
        hs1.norm fun k ↦ by
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
    have hsum_od : Summable fun k : ℕ ↦
        if Even (k + 1) then (0 : ℂ) else ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) :=
      Summable.of_norm_bounded (g := fun k ↦ ‖((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)‖)
        hs1.norm fun k ↦ by
          split_ifs
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl
    have hexp_shift : ∀ z : ℂ,
        Complex.exp z = 1 + ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1) := by
      intro z
      have hsz : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • z ^ k) :=
        NormedSpace.expSeries_summable' (𝕂 := ℂ) z
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      dsimp only
      rw [← hsz.sum_add_tsum_nat_add 1]
      simp [smul_eq_mul]
    have htail_hasSum : HasSum
        (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ • (c • J) ^ (k + 1))
        ((Complex.cosh c - 1) • P + Complex.sinh c • J) := by
      have hcosh_tsum : HasSum
          (fun k : ℕ ↦ if Even (k + 1) then ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) else 0)
          (Complex.cosh c - 1) := by
        have heq : Complex.cosh c - 1 =
            ∑' k : ℕ, if Even (k + 1) then ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) else 0 := by
          rw [Complex.cosh, hexp_shift c, hexp_shift (-c),
            show (1 + ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) +
              (1 + ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * (-c) ^ (k + 1))) / 2 - 1 =
              (1 / 2 : ℂ) * ((∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) +
                (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * (-c) ^ (k + 1))) by ring,
            ← hs1.tsum_add hs2, ← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rcases Nat.even_or_odd (k + 1) with hev | hodd
          · simp only [hev, ↓reduceIte, hev.neg_pow]; ring
          · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, hodd.neg_pow]; ring
        rw [heq]; exact hsum_ev.hasSum
      have hsinh_tsum : HasSum
          (fun k : ℕ ↦ if Even (k + 1) then (0 : ℂ) else ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1))
          (Complex.sinh c) := by
        have heq : Complex.sinh c =
            ∑' k : ℕ,
              if Even (k + 1) then (0 : ℂ) else ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) := by
          rw [Complex.sinh, hexp_shift c, hexp_shift (-c),
            show (1 + ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) -
              (1 + ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * (-c) ^ (k + 1))) / 2 =
              (1 / 2 : ℂ) * ((∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) -
                (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * (-c) ^ (k + 1))) by ring,
            ← hs1.tsum_sub hs2, ← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rcases Nat.even_or_odd (k + 1) with hev | hodd
          · simp only [hev, ↓reduceIte, hev.neg_pow]; ring
          · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, hodd.neg_pow]; ring
        rw [heq]; exact hsum_od.hasSum
      have hcomb := (hcosh_tsum.smul_const P).add (hsinh_tsum.smul_const J)
      refine hcomb.congr_fun fun k ↦ ?_
      rw [hpow_smul k]
      split_ifs <;> simp [smul_smul]
    have hfull : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (c • J) ^ k)
        (1 + ((Complex.cosh c - 1) • P + Complex.sinh c • J)) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one] using htail_hasSum
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [hfull.tsum_eq]
    ext i j
    rw [fundJExp_apply_of_ne hαβ]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, P,
      Matrix.of_apply, J]
    by_cases hij : i = j
    · subst hij; by_cases h : i = α ∨ i = β <;> simp [h]; ring
    · simp [hij]

private lemma kaufmanLinearGamma_eq_sum (n : ℕ) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (k : Fin (2 * n)) :
    kaufmanLinearGamma n O k = ∑ j : Fin (2 * n), O k j • kaufmanGamma n j := rfl

/-- **Spinor-lift bridge for individual `so(2n, ℂ)` generators**: `kastExpJ n α β c` is an exact
`IsKaufmanSpinLift` of `fundJExp n α β c`. -/
theorem isKaufmanSpinLift_kastExpJ (n : ℕ) (α β : Fin (2 * n)) (c : ℂ) :
    IsKaufmanSpinLift n (fundJExp n α β c) (kastExpJ n α β c) (kastExpJ n α β (-c)) := by
  by_cases hαβ : α = β
  · subst hαβ
    refine ⟨by simp [kastExpJ_def], by simp [kastExpJ_def], fun k ↦ ?_⟩
    rw [kaufmanLinearGamma_eq_sum]
    simp [kastExpJ_def, fundJExp, Matrix.one_apply]
  · refine ⟨?_, ?_, fun k ↦ ?_⟩
    · rw [kastExpJ_of_ne hαβ, kastExpJ_of_ne hαβ, mul_neg, kaufmanPlaneRot_mul_neg hαβ]
    · rw [kastExpJ_of_ne hαβ, kastExpJ_of_ne hαβ, mul_neg]
      simpa using kaufmanPlaneRot_mul_neg hαβ (I * c)
    · rw [kastExpJ_of_ne hαβ, kastExpJ_of_ne hαβ, mul_neg,
        show -(-I * c) = I * c by ring, show -I * c = -(I * c) by ring]
      have hcos : Complex.cos (I * c) = Complex.cosh c := by
        rw [show I * c = c * I by ring, Complex.cos_mul_I]
      have hsin : Complex.sin (I * c) = I * Complex.sinh c := by
        rw [show I * c = c * I by ring, Complex.sin_mul_I, mul_comm]
      by_cases hkα : k = α
      · subst hkα
        have h := kaufmanPlaneRot_conj_first hαβ (I * c)
        rw [hcos, hsin] at h
        rw [h, kaufmanLinearGamma_eq_sum]
        have hterm : ∀ j : Fin (2 * n),
            fundJExp n k β c k j • kaufmanGamma n j =
              (if j = k then Complex.cosh c • kaufmanGamma n k else 0) +
              (if j = β then (-(I * Complex.sinh c)) • kaufmanGamma n β else 0) := by
          intro j
          rw [fundJExp_apply_of_ne hαβ, fundJ_apply]
          by_cases hjk : j = k
          · subst hjk; simp [hαβ]
          · by_cases hjb : j = β
            · subst hjb; simp [hαβ, Ne.symm hαβ]; congr 1; ring
            · simp [hjk, hjb, Ne.symm hjk, Ne.symm hjb]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          neg_smul, sub_eq_add_neg]
      · by_cases hkβ : k = β
        · subst hkβ
          have h := kaufmanPlaneRot_conj_second hαβ (I * c)
          rw [hcos, hsin] at h
          rw [h, kaufmanLinearGamma_eq_sum]
          have hterm : ∀ j : Fin (2 * n),
              fundJExp n α k c k j • kaufmanGamma n j =
                (if j = α then (I * Complex.sinh c) • kaufmanGamma n α else 0) +
                (if j = k then Complex.cosh c • kaufmanGamma n k else 0) := by
            intro j
            rw [fundJExp_apply_of_ne hαβ, fundJ_apply]
            by_cases hja : j = α
            · subst hja; simp [hαβ, Ne.symm hαβ]; congr 1; ring
            · by_cases hjk : j = k
              · subst hjk; simp [hαβ, Ne.symm hαβ]
              · simp [hja, hjk, Ne.symm hja, Ne.symm hjk]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · have h := kaufmanPlaneRot_conj_other hαβ hkα hkβ (I * c)
          rw [h, kaufmanLinearGamma_eq_sum]
          have hterm : ∀ j : Fin (2 * n),
              fundJExp n α β c k j • kaufmanGamma n j =
                if j = k then kaufmanGamma n k else 0 := by
            intro j
            rw [fundJExp_apply_of_ne hαβ, fundJ_apply]
            by_cases hjk : j = k
            · subst hjk; simp [hkα, hkβ, Ne.symm hkα, Ne.symm hkβ]
            · simp [hjk, Ne.symm hjk, Ne.symm hkα, Ne.symm hkβ]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- $2n \times 2n$ half-step matrix $\mathcal{V}_{a/2} = \prod_{r=0}^{n-1}
\exp(\bar a \mathcal{J}_{2r+1, 2r})$ (eqs. 5275, 5281). -/
noncomputable def kastCalVaHalf (n : ℕ) (aDual : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (List.ofFn fun r : Fin n ↦
    fundJExp n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (aDual : ℂ)).prod

/-- $2n \times 2n$ sector intra-row matrix $\mathcal{V}_b^\pm = \exp(\mp 2b \mathcal{J}_{0, 2n-1})
\prod_{r=0}^{n-2} \exp(2b \mathcal{J}_{2(r+1), 2r+1})$ (eqs. 5276, 5295). -/
noncomputable def kastCalVb (n : ℕ) (s : Bool) (b : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  if hn : 1 ≤ n then
    fundJExp n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ ((if s then (-2 : ℂ) else 2) * (b : ℂ)) *
      (List.ofFn fun r : Fin (n - 1) ↦
        fundJExp n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod
  else 1

/-- $2n \times 2n$ sector transfer matrix $\mathcal{V}^\pm = \mathcal{V}_{a/2} \mathcal{V}_b^\pm
\mathcal{V}_{a/2}$ (eq. 5271). -/
noncomputable def kastCalV (n : ℕ) (s : Bool) (aDual b : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  kastCalVaHalf n aDual * kastCalVb n s b * kastCalVaHalf n aDual

/-- Definitional formula for `kastCalV`. -/
theorem kastCalV_def (n : ℕ) (s : Bool) (aDual b : ℝ) :
    kastCalV n s aDual b = kastCalVaHalf n aDual * kastCalVb n s b * kastCalVaHalf n aDual := by rfl

/-- Diagonal $2 \times 2$ block $A$ of $\mathcal{V}^\pm$ (eq. 5321). -/
noncomputable def kastBlockA (aDual b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cosh (2 * b) : ℂ) •
    !![(Real.cosh (2 * aDual) : ℂ), I * (Real.sinh (2 * aDual) : ℂ);
       -I * (Real.sinh (2 * aDual) : ℂ), (Real.cosh (2 * aDual) : ℂ)]

/-- Definitional formula for `kastBlockA`. -/
theorem kastBlockA_def (aDual b : ℝ) :
    kastBlockA aDual b =
      (Real.cosh (2 * b) : ℂ) •
        !![(Real.cosh (2 * aDual) : ℂ), I * (Real.sinh (2 * aDual) : ℂ);
           -I * (Real.sinh (2 * aDual) : ℂ), (Real.cosh (2 * aDual) : ℂ)] := by rfl

/-- Off-diagonal $2 \times 2$ block $B$ of $\mathcal{V}^\pm$ (eq. 5324). -/
noncomputable def kastBlockB (aDual b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sinh (2 * b) : ℂ) •
    !![-((1 / 2 : ℂ) * (Real.sinh (2 * aDual) : ℂ)), -I * (Real.sinh aDual : ℂ) ^ 2;
       I * (Real.cosh aDual : ℂ) ^ 2, -((1 / 2 : ℂ) * (Real.sinh (2 * aDual) : ℂ))]

/-- Definitional formula for `kastBlockB`. -/
theorem kastBlockB_def (aDual b : ℝ) :
    kastBlockB aDual b =
      (Real.sinh (2 * b) : ℂ) •
        !![-((1 / 2 : ℂ) * (Real.sinh (2 * aDual) : ℂ)), -I * (Real.sinh aDual : ℂ) ^ 2;
           I * (Real.cosh aDual : ℂ) ^ 2, -((1 / 2 : ℂ) * (Real.sinh (2 * aDual) : ℂ))] := by rfl

private lemma fundJExp_block_disjoint_prod {n : ℕ}
    (l : List (Fin (2 * n) × Fin (2 * n) × ℂ))
    (hne : ∀ t ∈ l, t.1 ≠ t.2.1)
    (hpw : l.Pairwise fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) :
    ∀ i j : Fin (2 * n),
      (l.map fun t ↦ fundJExp n t.1 t.2.1 t.2.2).prod i j =
        if h : ∃ t ∈ l, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1) then
          fundJExp n h.choose.1 h.choose.2.1 h.choose.2.2 i j
        else if i = j then 1 else 0 := by
  induction l with
  | nil => intro i j; simp [Matrix.one_apply]
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    have hhd : hd.1 ≠ hd.2.1 := hne hd List.mem_cons_self
    have hne_tl : ∀ t ∈ tl, t.1 ≠ t.2.1 := fun t ht ↦ hne t (List.mem_cons_of_mem hd ht)
    have ih' := ih hne_tl hpw.2
    intro i j
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    have hhd_act : ∀ k : Fin (2 * n),
        fundJExp n hd.1 hd.2.1 hd.2.2 i k ≠ 0 →
          (i = hd.1 ∨ i = hd.2.1) ∧ (k = hd.1 ∨ k = hd.2.1) ∨ k = i := by
      intro k hk
      rw [fundJExp_apply_of_ne hhd, fundJ_apply] at hk
      by_cases hki : k = i
      · exact Or.inr hki
      · left
        have hik : i ≠ k := Ne.symm hki
        simp only [hik, ↓reduceIte, zero_add] at hk
        by_cases h1 : hd.1 = i ∧ hd.2.1 = k
        · exact ⟨Or.inl h1.1.symm, Or.inr h1.2.symm⟩
        · by_cases h2 : hd.2.1 = i ∧ hd.1 = k
          · exact ⟨Or.inr h2.1.symm, Or.inl h2.2.symm⟩
          · exfalso; simp [h1, h2] at hk
    have htl_hd : ∀ x : Fin (2 * n), (x = hd.1 ∨ x = hd.2.1) → ∀ k : Fin (2 * n),
        (tl.map fun t ↦ fundJExp n t.1 t.2.1 t.2.2).prod x k = if x = k then 1 else 0 := by
      intro x hx k
      rw [ih' x k]
      have hno : ¬∃ t ∈ tl, (x = t.1 ∨ x = t.2.1) ∧ (k = t.1 ∨ k = t.2.1) := by
        rintro ⟨t, ht, hx', _⟩
        have hdis := hpw.1 t ht
        rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
      simp only [hno, ↓reduceDIte]
    by_cases hi_hd : i = hd.1 ∨ i = hd.2.1
    · have hsum : (∑ k : Fin (2 * n),
          fundJExp n hd.1 hd.2.1 hd.2.2 i k *
            (tl.map fun t ↦ fundJExp n t.1 t.2.1 t.2.2).prod k j) =
          fundJExp n hd.1 hd.2.1 hd.2.2 i j := by
        have hterm : ∀ k : Fin (2 * n),
            fundJExp n hd.1 hd.2.1 hd.2.2 i k *
              (tl.map fun t ↦ fundJExp n t.1 t.2.1 t.2.2).prod k j =
              if k = j then fundJExp n hd.1 hd.2.1 hd.2.2 i j else 0 := by
          intro k
          by_cases hk : fundJExp n hd.1 hd.2.1 hd.2.2 i k = 0
          · by_cases hkj : k = j
            · subst hkj; simp [hk]
            · simp [hk, hkj]
          · have hk_hd : k = hd.1 ∨ k = hd.2.1 := by
              rcases hhd_act k hk with ⟨_, h2⟩ | rfl
              · exact h2
              · exact hi_hd
            rw [htl_hd k hk_hd j]
            split_ifs with hkj
            · subst hkj; simp
            · simp
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      by_cases hj_hd : j = hd.1 ∨ j = hd.2.1
      · have hex : ∃ t ∈ hd :: tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1) :=
          ⟨hd, List.mem_cons_self, hi_hd, hj_hd⟩
        simp only [hex, ↓reduceDIte]
        have hch : hex.choose = hd := by
          rcases List.mem_cons.mp hex.choose_spec.1 with h | htl_mem
          · exact h
          · exfalso
            have hdis := hpw.1 hex.choose htl_mem
            rcases hi_hd with h1 | h1 <;> rcases hex.choose_spec.2.1 with h2 | h2
            · exact hdis.1 (h1.symm.trans h2)
            · exact hdis.2.1 (h1.symm.trans h2)
            · exact hdis.2.2.1 (h1.symm.trans h2)
            · exact hdis.2.2.2 (h1.symm.trans h2)
        rw [hch]
      · have hno : ¬∃ t ∈ hd :: tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1) := by
          rintro ⟨t, ht, hi', hj'⟩
          rcases List.mem_cons.mp ht with rfl | htl_mem
          · exact hj_hd hj'
          · have hdis := hpw.1 t htl_mem
            rcases hi_hd with h1 | h1 <;> rcases hi' with h2 | h2
            · exact hdis.1 (h1.symm.trans h2)
            · exact hdis.2.1 (h1.symm.trans h2)
            · exact hdis.2.2.1 (h1.symm.trans h2)
            · exact hdis.2.2.2 (h1.symm.trans h2)
        simp only [hno, ↓reduceDIte]
        have hij : i ≠ j := fun h ↦ hj_hd (h ▸ hi_hd)
        have h1 : ¬(hd.1 = i ∧ hd.2.1 = j) := fun h ↦ hj_hd (Or.inr h.2.symm)
        have h2 : ¬(hd.2.1 = i ∧ hd.1 = j) := fun h ↦ hj_hd (Or.inl h.2.symm)
        simp only [hij, ↓reduceIte]
        rw [fundJExp_apply_of_ne hhd, fundJ_apply]
        simp [hij, h1, h2]
    · have hrow : ∀ k : Fin (2 * n),
          fundJExp n hd.1 hd.2.1 hd.2.2 i k = if k = i then 1 else 0 := by
        intro k
        have hnot1 : i ≠ hd.1 := fun h ↦ hi_hd (Or.inl h)
        have hnot2 : i ≠ hd.2.1 := fun h ↦ hi_hd (Or.inr h)
        rw [fundJExp_apply_of_ne hhd, fundJ_apply]
        by_cases hki : k = i
        · subst hki; simp [hnot1, hnot2, Ne.symm hnot1, Ne.symm hnot2]
        · simp [hki, Ne.symm hki, Ne.symm hnot1, Ne.symm hnot2]
      simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ih' i j]
      have hiff : (∃ t ∈ hd :: tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1)) ↔
          (∃ t ∈ tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1)) := by
        constructor
        · rintro ⟨t, ht, hi', hj'⟩
          rcases List.mem_cons.mp ht with rfl | htl_mem
          · exact absurd hi' hi_hd
          · exact ⟨t, htl_mem, hi', hj'⟩
        · rintro ⟨t, ht, hi', hj'⟩; exact ⟨t, List.mem_cons_of_mem hd ht, hi', hj'⟩
      by_cases hex : ∃ t ∈ tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1)
      · have hex' : ∃ t ∈ hd :: tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1) := hiff.mpr hex
        simp only [hex, hex', ↓reduceDIte]
        have hch : hex'.choose = hex.choose := by
          have hmem' : hex'.choose ∈ tl := by
            rcases List.mem_cons.mp hex'.choose_spec.1 with h | h
            · exfalso
              have hi' := hex'.choose_spec.2.1
              rw [h] at hi'
              exact hi_hd hi'
            · exact h
          have hmem := hex.choose_spec.1
          have hi1 := hex'.choose_spec.2.1
          have hi2 := hex.choose_spec.2.1
          have huniq : ∀ xs : List (Fin (2 * n) × Fin (2 * n) × ℂ),
              xs.Pairwise (fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) →
              ∀ a ∈ xs, ∀ b ∈ xs, (i = a.1 ∨ i = a.2.1) → (i = b.1 ∨ i = b.2.1) → a = b := by
            intro xs hxs
            induction xs with
            | nil => intro _ ha; nomatch ha
            | cons x ts ihts =>
              rw [List.pairwise_cons] at hxs
              intro a ha b hb hia hib
              rcases List.mem_cons.mp ha with rfl | hat <;>
                rcases List.mem_cons.mp hb with rfl | hbt
              · rfl
              · exfalso; have hdis := hxs.1 b hbt
                rcases hia with h1 | h1 <;> rcases hib with h2 | h2
                · exact hdis.1 (h1.symm.trans h2)
                · exact hdis.2.1 (h1.symm.trans h2)
                · exact hdis.2.2.1 (h1.symm.trans h2)
                · exact hdis.2.2.2 (h1.symm.trans h2)
              · exfalso; have hdis := hxs.1 a hat
                rcases hia with h1 | h1 <;> rcases hib with h2 | h2
                · exact hdis.1 (h2.symm.trans h1)
                · exact hdis.2.2.1 (h2.symm.trans h1)
                · exact hdis.2.1 (h2.symm.trans h1)
                · exact hdis.2.2.2 (h2.symm.trans h1)
              · exact ihts hxs.2 a hat b hbt hia hib
          exact huniq tl hpw.2 _ hmem' _ hmem hi1 hi2
        rw [hch]
      · have hno' : ¬∃ t ∈ hd :: tl, (i = t.1 ∨ i = t.2.1) ∧ (j = t.1 ∨ j = t.2.1) :=
          fun h ↦ hex (hiff.mp h)
        simp only [hex, hno', ↓reduceDIte]

/-- Explicit $2 \times 2$ block-diagonal form of $\mathcal{V}_{a/2}$ (eqs. 5281–5291). -/
theorem kastCalVaHalf_block (n : ℕ) (aDual : ℝ) (r s : Fin n) (p q : Fin 2) :
    kastCalVaHalf n aDual ⟨2 * r.val + p.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
      if r = s then kaufmanRot2 aDual p q else 0 := by
  let l : List (Fin (2 * n) × Fin (2 * n) × ℂ) :=
    (List.finRange n).map fun t : Fin n ↦
      (⟨2 * t.val + 1, by omega⟩, ⟨2 * t.val, by omega⟩, (aDual : ℂ))
  have hcast : kastCalVaHalf n aDual = (l.map fun t ↦ fundJExp n t.1 t.2.1 t.2.2).prod := by
    unfold kastCalVaHalf
    rw [List.ofFn_eq_map, List.map_map]; rfl
  have hne : ∀ t ∈ l, t.1 ≠ t.2.1 := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨u, _, rfl⟩
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hpw : l.Pairwise fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp_of_mem fun {u v} _ _ huv ↦ ?_
    have hval : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  rw [hcast, fundJExp_block_disjoint_prod l hne hpw]
  by_cases hrs : r = s
  · subst hrs
    have hex : ∃ t ∈ l, (⟨2 * r.val + p.val, by omega⟩ = t.1 ∨
        ⟨2 * r.val + p.val, by omega⟩ = t.2.1) ∧
        (⟨2 * r.val + q.val, by omega⟩ = t.1 ∨ ⟨2 * r.val + q.val, by omega⟩ = t.2.1) := by
      refine ⟨(⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val, by omega⟩, (aDual : ℂ)),
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, ?_, ?_⟩
      · fin_cases p <;> simp [Fin.ext_iff]
      · fin_cases q <;> simp [Fin.ext_iff]
    simp only [hex, ↓reduceDIte, ↓reduceIte]
    have hch : hex.choose = (⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val, by omega⟩, (aDual : ℂ)) := by
      rcases List.mem_map.mp hex.choose_spec.1 with ⟨u, _, hu⟩
      have hur : u = r := by
        have hi := hex.choose_spec.2.1
        rw [← hu] at hi
        rcases hi with h | h <;>
          (have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
      rw [← hu, hur]
    rw [hch]
    have hne0 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [fundJExp_apply_of_ne hne0, fundJ_apply, kaufmanRot2_def,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    fin_cases p <;> fin_cases q <;> simp [Fin.ext_iff] <;> ring
  · have hno : ¬∃ t ∈ l, (⟨2 * r.val + p.val, by omega⟩ = t.1 ∨
        ⟨2 * r.val + p.val, by omega⟩ = t.2.1) ∧
        (⟨2 * s.val + q.val, by omega⟩ = t.1 ∨ ⟨2 * s.val + q.val, by omega⟩ = t.2.1) := by
      rintro ⟨t, ht, hi, hj⟩
      rcases List.mem_map.mp ht with ⟨u, _, rfl⟩
      have hur : u.val = r.val := by
        rcases hi with h | h <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)
      have hus : u.val = s.val := by
        rcases hj with h | h <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)
      exact hrs (Fin.ext (hur.symm.trans hus))
    simp only [hno, ↓reduceDIte, hrs, ↓reduceIte]
    have hne_ij :
        (⟨2 * r.val + p.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * s.val + q.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv
      exact hrs (Fin.ext (by omega))
    simp [hne_ij]

/-- Explicit entry formula for $\mathcal{V}_b^\pm$ for all $n \ge 1$ (eqs. 5295–5306). -/
theorem kastCalVb_block {n : ℕ} (hn : 1 ≤ n) (s : Bool) (b : ℝ) (r t : Fin n) (p q : Fin 2) :
    kastCalVb n s b ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
      (if r = t ∧ p = q then (Real.cosh (2 * b) : ℂ) else 0) +
      (if p = 1 ∧ q = 0 ∧ r.val + 1 = t.val then I * (Real.sinh (2 * b) : ℂ) else 0) +
      (if p = 0 ∧ q = 1 ∧ t.val + 1 = r.val then -I * (Real.sinh (2 * b) : ℂ) else 0) +
      (if p = 0 ∧ q = 1 ∧ r.val = 0 ∧ t.val + 1 = n then
        (if s then I else -I) * (Real.sinh (2 * b) : ℂ) else 0) +
      (if p = 1 ∧ q = 0 ∧ r.val + 1 = n ∧ t.val = 0 then
        (if s then -I else I) * (Real.sinh (2 * b) : ℂ) else 0) := by
  let hd : Fin (2 * n) × Fin (2 * n) × ℂ :=
    (⟨0, by omega⟩, ⟨2 * n - 1, by omega⟩, (if s then (-2 : ℂ) else 2) * (b : ℂ))
  let tl : List (Fin (2 * n) × Fin (2 * n) × ℂ) :=
    (List.finRange (n - 1)).map fun u : Fin (n - 1) ↦
      (⟨2 * (u.val + 1), by omega⟩, ⟨2 * u.val + 1, by omega⟩, 2 * (b : ℂ))
  let l := hd :: tl
  have hcast : kastCalVb n s b = (l.map fun u ↦ fundJExp n u.1 u.2.1 u.2.2).prod := by
    unfold kastCalVb
    simp only [hn, ↓reduceDIte, l, hd, tl, List.map_cons, List.prod_cons, List.ofFn_eq_map,
      List.map_map]
    rfl
  have hne : ∀ u ∈ l, u.1 ≠ u.2.1 := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | htl
    · intro h; have := congrArg Fin.val h; dsimp only [hd] at this; omega
    · rcases List.mem_map.mp htl with ⟨v, _, rfl⟩
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hpw : l.Pairwise fun u v ↦ u.1 ≠ v.1 ∧ u.1 ≠ v.2.1 ∧ u.2.1 ≠ v.1 ∧ u.2.1 ≠ v.2.1 := by
    rw [List.pairwise_cons]
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := congrArg Fin.val h; dsimp only [hd] at this; omega)
    · rw [List.pairwise_map]
      refine (List.nodup_finRange (n - 1)).imp_of_mem fun {u v} _ _ huv ↦ ?_
      have hval : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  rw [hcast, fundJExp_block_disjoint_prod l hne hpw]
  set i : Fin (2 * n) := ⟨2 * r.val + p.val, by omega⟩
  set j : Fin (2 * n) := ⟨2 * t.val + q.val, by omega⟩
  have hch_sh : Complex.cosh (((if s then (-2 : ℂ) else 2) * (b : ℂ))) = (Real.cosh (2 * b) : ℂ) ∧
      Complex.sinh (((if s then (-2 : ℂ) else 2) * (b : ℂ))) =
        (if s then -(Real.sinh (2 * b) : ℂ) else (Real.sinh (2 * b) : ℂ)) := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2b : (2 : ℂ) * (b : ℂ) = ((2 * b : ℝ) : ℂ) := by push_cast; ring
      rw [h2b, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte]
      have h2b : (-2 : ℂ) * (b : ℂ) = -((2 * b : ℝ) : ℂ) := by push_cast; ring
      rw [h2b, Complex.cosh_neg, Complex.sinh_neg, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      exact ⟨rfl, rfl⟩
  have hch_bulk : Complex.cosh (2 * (b : ℂ)) = (Real.cosh (2 * b) : ℂ) ∧
      Complex.sinh (2 * (b : ℂ)) = (Real.sinh (2 * b) : ℂ) := by
    have h2b : (2 : ℂ) * (b : ℂ) = ((2 * b : ℝ) : ℂ) := by push_cast; ring
    rw [h2b, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    exact ⟨rfl, rfl⟩
  have hne_hd : hd.1 ≠ hd.2.1 := hne hd List.mem_cons_self
  have hn0 : n ≠ 0 := by omega
  by_cases hbd : (i = hd.1 ∨ i = hd.2.1) ∧ (j = hd.1 ∨ j = hd.2.1)
  · have hex : ∃ u ∈ l, (i = u.1 ∨ i = u.2.1) ∧ (j = u.1 ∨ j = u.2.1) :=
      ⟨hd, List.mem_cons_self, hbd.1, hbd.2⟩
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = hd := by
      rcases List.mem_cons.mp hex.choose_spec.1 with h | htl_mem
      · exact h
      · exfalso
        have hdis := (List.pairwise_cons.mp hpw).1 hex.choose htl_mem
        rcases hbd.1 with h1 | h1 <;> rcases hex.choose_spec.2.1 with h2 | h2
        · exact hdis.1 (h1.symm.trans h2)
        · exact hdis.2.1 (h1.symm.trans h2)
        · exact hdis.2.2.1 (h1.symm.trans h2)
        · exact hdis.2.2.2 (h1.symm.trans h2)
    rw [hch, fundJExp_apply_of_ne hne_hd, fundJ_apply, hch_sh.1, hch_sh.2]
    rcases hbd with ⟨hi1 | hi2, hj1 | hj2⟩
    · have hp0 : p = 0 :=
        Fin.ext (by have := congrArg Fin.val hi1; dsimp only [i, hd] at this; omega)
      have hr0 : r.val = 0 := by have := congrArg Fin.val hi1; dsimp only [i, hd] at this; omega
      have hq0 : q = 0 :=
        Fin.ext (by have := congrArg Fin.val hj1; dsimp only [j, hd] at this; omega)
      have ht0 : t.val = 0 := by have := congrArg Fin.val hj1; dsimp only [j, hd] at this; omega
      have hrt : r = t := Fin.ext (by omega)
      subst hp0; subst hq0; subst hrt
      rw [hi1, hj1]
      simp [hne_hd]
    · have hp0 : p = 0 :=
        Fin.ext (by have := congrArg Fin.val hi1; dsimp only [i, hd] at this; omega)
      have hr0 : r.val = 0 := by have := congrArg Fin.val hi1; dsimp only [i, hd] at this; omega
      have hq1 : q = 1 :=
        Fin.ext (by have := congrArg Fin.val hj2; dsimp only [j, hd] at this; omega)
      have ht1 : t.val + 1 = n := by have := congrArg Fin.val hj2; dsimp only [j, hd] at this; omega
      subst hp0; subst hq1
      rw [hi1, hj2]
      cases s <;> simp [hr0, ht1, hn0, hne_hd, Ne.symm hne_hd] <;> ring
    · have hp1 : p = 1 :=
        Fin.ext (by have := congrArg Fin.val hi2; dsimp only [i, hd] at this; omega)
      have hr1 : r.val + 1 = n := by have := congrArg Fin.val hi2; dsimp only [i, hd] at this; omega
      have hq0 : q = 0 :=
        Fin.ext (by have := congrArg Fin.val hj1; dsimp only [j, hd] at this; omega)
      have ht0 : t.val = 0 := by have := congrArg Fin.val hj1; dsimp only [j, hd] at this; omega
      subst hp1; subst hq0
      rw [hi2, hj1]
      cases s <;> simp [hr1, ht0, hn0, hne_hd, Ne.symm hne_hd] <;> ring
    · have hp1 : p = 1 :=
        Fin.ext (by have := congrArg Fin.val hi2; dsimp only [i, hd] at this; omega)
      have hr1 : r.val + 1 = n := by have := congrArg Fin.val hi2; dsimp only [i, hd] at this; omega
      have hq1 : q = 1 :=
        Fin.ext (by have := congrArg Fin.val hj2; dsimp only [j, hd] at this; omega)
      have ht1 : t.val + 1 = n := by have := congrArg Fin.val hj2; dsimp only [j, hd] at this; omega
      have hrt : r = t := Fin.ext (by omega)
      subst hp1; subst hq1; subst hrt
      rw [hi2, hj2]
      simp [hne_hd, Ne.symm hne_hd]
  · by_cases hbulk : ∃ u ∈ tl, (i = u.1 ∨ i = u.2.1) ∧ (j = u.1 ∨ j = u.2.1)
    · have hex : ∃ u ∈ l, (i = u.1 ∨ i = u.2.1) ∧ (j = u.1 ∨ j = u.2.1) := by
        rcases hbulk with ⟨u, hu, h1, h2⟩
        exact ⟨u, List.mem_cons_of_mem hd hu, h1, h2⟩
      simp only [hex, ↓reduceDIte]
      have hmem_tl : hex.choose ∈ tl := by
        rcases List.mem_cons.mp hex.choose_spec.1 with h | h
        · exfalso
          have hsp' := hex.choose_spec.2
          rw [h] at hsp'
          exact hbd hsp'
        · exact h
      rcases List.mem_map.mp hmem_tl with ⟨v, _, hv⟩
      have hne_v : hex.choose.1 ≠ hex.choose.2.1 := hne hex.choose hex.choose_spec.1
      rw [fundJExp_apply_of_ne hne_v, fundJ_apply, ← hv, hch_bulk.1, hch_bulk.2]
      have hsp := hex.choose_spec.2
      rw [← hv] at hsp
      rcases hsp with ⟨hi1 | hi2, hj1 | hj2⟩
      · have hp0 : p = 0 := Fin.ext (by have := congrArg Fin.val hi1; dsimp only [i] at this; omega)
        have hq0 : q = 0 := Fin.ext (by have := congrArg Fin.val hj1; dsimp only [j] at this; omega)
        have hrt : r = t := Fin.ext (by
          have h1 := congrArg Fin.val hi1; have h2 := congrArg Fin.val hj1
          dsimp only [i, j] at h1 h2; omega)
        subst hp0; subst hq0; subst hrt
        have hneq : (⟨2 * (v.val + 1), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * v.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hi1, hj1]; simp [hneq]
      · have hp0 : p = 0 := Fin.ext (by have := congrArg Fin.val hi1; dsimp only [i] at this; omega)
        have hq1 : q = 1 := Fin.ext (by have := congrArg Fin.val hj2; dsimp only [j] at this; omega)
        have htr : t.val + 1 = r.val := by
          have h1 := congrArg Fin.val hi1; have h2 := congrArg Fin.val hj2
          dsimp only [i, j] at h1 h2; omega
        subst hp0; subst hq1
        have hr0 : r.val ≠ 0 := by omega
        have hneq : (⟨2 * (v.val + 1), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * v.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hi1, hj2]; simp [htr, hr0, hneq, Ne.symm hneq]; ring
      · have hp1 : p = 1 := Fin.ext (by have := congrArg Fin.val hi2; dsimp only [i] at this; omega)
        have hq0 : q = 0 := Fin.ext (by have := congrArg Fin.val hj1; dsimp only [j] at this; omega)
        have hrt : r.val + 1 = t.val := by
          have h1 := congrArg Fin.val hi2; have h2 := congrArg Fin.val hj1
          dsimp only [i, j] at h1 h2; omega
        subst hp1; subst hq0
        have ht0 : t.val ≠ 0 := by omega
        have hneq : (⟨2 * (v.val + 1), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * v.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hi2, hj1]; simp [hrt, ht0, hneq, Ne.symm hneq]; ring
      · have hp1 : p = 1 := Fin.ext (by have := congrArg Fin.val hi2; dsimp only [i] at this; omega)
        have hq1 : q = 1 := Fin.ext (by have := congrArg Fin.val hj2; dsimp only [j] at this; omega)
        have hrt : r = t := Fin.ext (by
          have h1 := congrArg Fin.val hi2; have h2 := congrArg Fin.val hj2
          dsimp only [i, j] at h1 h2; omega)
        subst hp1; subst hq1; subst hrt
        have hneq : (⟨2 * (v.val + 1), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * v.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hi2, hj2]; simp [hneq, Ne.symm hneq]
    · have hno : ¬∃ u ∈ l, (i = u.1 ∨ i = u.2.1) ∧ (j = u.1 ∨ j = u.2.1) := by
        rintro ⟨u, hu, h1, h2⟩
        rcases List.mem_cons.mp hu with rfl | htl_mem
        · exact hbd ⟨h1, h2⟩
        · exact hbulk ⟨u, htl_mem, h1, h2⟩
      simp only [hno, ↓reduceDIte]
      have hij : i ≠ j := by
        intro heq
        by_cases h0 : i = hd.1 ∨ i = hd.2.1
        · exact hbd ⟨h0, heq ▸ h0⟩
        · have hv_lt : (i.val - 1) / 2 < n - 1 := by
            have hi0 : i.val ≠ 0 := fun h ↦ h0 (Or.inl (Fin.ext h))
            have hil : i.val ≠ 2 * n - 1 := fun h ↦ h0 (Or.inr (Fin.ext h))
            omega
          let v : Fin (n - 1) := ⟨(i.val - 1) / 2, hv_lt⟩
          have hv_mem :
              (⟨2 * (v.val + 1), by omega⟩, ⟨2 * v.val + 1, by omega⟩, 2 * (b : ℂ)) ∈ tl :=
            List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
          have hi_in : i = ⟨2 * (v.val + 1), by omega⟩ ∨ i = ⟨2 * v.val + 1, by omega⟩ := by
            have hi0 : i.val ≠ 0 := fun h ↦ h0 (Or.inl (Fin.ext h))
            have hil : i.val ≠ 2 * n - 1 := fun h ↦ h0 (Or.inr (Fin.ext h))
            by_cases hm : i.val % 2 = 0
            · left; exact Fin.ext (by dsimp only [v]; omega)
            · right; exact Fin.ext (by dsimp only [v]; omega)
          exact hbulk ⟨_, hv_mem, hi_in, heq ▸ hi_in⟩
      simp only [hij, ↓reduceIte]
      have hrtpq : ¬(r = t ∧ p = q) := fun ⟨h1, h2⟩ ↦ hij (by subst h1; subst h2; rfl)
      have hc1 : ¬(p = 1 ∧ q = 0 ∧ r.val + 1 = t.val) := by
        rintro ⟨rfl, rfl, hrt⟩
        let v : Fin (n - 1) := ⟨r.val, by omega⟩
        exact hbulk ⟨_, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩,
          Or.inr (Fin.ext (by dsimp only [i, v]; omega)),
          Or.inl (Fin.ext (by dsimp only [j, v]; omega))⟩
      have hc2 : ¬(p = 0 ∧ q = 1 ∧ t.val + 1 = r.val) := by
        rintro ⟨rfl, rfl, htr⟩
        let v : Fin (n - 1) := ⟨t.val, by omega⟩
        exact hbulk ⟨_, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩,
          Or.inl (Fin.ext (by dsimp only [i, v]; omega)),
          Or.inr (Fin.ext (by dsimp only [j, v]; omega))⟩
      have hc3 : ¬(p = 0 ∧ q = 1 ∧ r.val = 0 ∧ t.val + 1 = n) := by
        rintro ⟨rfl, rfl, hr0, ht1⟩
        exact hbd ⟨Or.inl (Fin.ext (by dsimp only [i, hd]; omega)),
          Or.inr (Fin.ext (by dsimp only [j, hd]; omega))⟩
      have hc4 : ¬(p = 1 ∧ q = 0 ∧ r.val + 1 = n ∧ t.val = 0) := by
        rintro ⟨rfl, rfl, hr1, ht0⟩
        exact hbd ⟨Or.inr (Fin.ext (by dsimp only [i, hd]; omega)),
          Or.inl (Fin.ext (by dsimp only [j, hd]; omega))⟩
      simp [hrtpq, hc1, hc2, hc3, hc4]

private lemma rot2_mul_rot2 (θ : ℝ) :
    kaufmanRot2 θ * kaufmanRot2 θ = kaufmanRot2 (2 * θ) := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hcosh2 : (Real.cosh (2 * θ) : ℂ) = (Real.cosh θ : ℂ) ^ 2 + (Real.sinh θ : ℂ) ^ 2 := by
    have h := Real.cosh_add θ θ
    rw [show θ + θ = 2 * θ by ring] at h
    rw [h, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hsinh2 : (Real.sinh (2 * θ) : ℂ) = 2 * (Real.sinh θ : ℂ) * (Real.cosh θ : ℂ) := by
    rw [Real.sinh_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hI2 : I * I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;>
    simp only [kaufmanRot2_def, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcosh2, hsinh2]
  · linear_combination -((Real.sinh θ : ℂ) ^ 2) * hI2
  · ring
  · ring
  · linear_combination -((Real.sinh θ : ℂ) ^ 2) * hI2

private lemma rot2_mul_E10_mul_rot2 (aDual b : ℝ) :
    kaufmanRot2 aDual * !![0, 0; I * (Real.sinh (2 * b) : ℂ), 0] * kaufmanRot2 aDual =
      kastBlockB aDual b := by
  ext p q
  have hsinh2 : (Real.sinh (2 * aDual) : ℂ) =
      2 * (Real.sinh aDual : ℂ) * (Real.cosh aDual : ℂ) := by
    rw [Real.sinh_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hI2 : I * I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, kaufmanRot2_def,
      kastBlockB, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hsinh2]
  · linear_combination
      ((Real.sinh aDual : ℂ) * (Real.cosh aDual : ℂ) * (Real.sinh (2 * b) : ℂ)) * hI2
  · linear_combination ((Real.sinh aDual : ℂ) ^ 2 * (Real.sinh (2 * b) : ℂ) * I) * hI2
  · ring
  · linear_combination
      ((Real.sinh aDual : ℂ) * (Real.cosh aDual : ℂ) * (Real.sinh (2 * b) : ℂ)) * hI2

private lemma rot2_mul_E01_mul_rot2 (aDual b : ℝ) :
    kaufmanRot2 aDual * !![0, -I * (Real.sinh (2 * b) : ℂ); 0, 0] * kaufmanRot2 aDual =
      (kastBlockB aDual b)ᴴ := by
  ext p q
  have hsinh2 : (Real.sinh (2 * aDual) : ℂ) =
      2 * (Real.sinh aDual : ℂ) * (Real.cosh aDual : ℂ) := by
    rw [Real.sinh_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hI2 : I * I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, kaufmanRot2_def,
      kastBlockB, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hsinh2, map_neg, map_mul, map_pow, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
  · linear_combination
      ((Real.sinh aDual : ℂ) * (Real.cosh aDual : ℂ) * (Real.sinh (2 * b) : ℂ)) * hI2
  · ring
  · linear_combination -((Real.sinh aDual : ℂ) ^ 2 * (Real.sinh (2 * b) : ℂ) * I) * hI2
  · linear_combination
      ((Real.sinh aDual : ℂ) * (Real.cosh aDual : ℂ) * (Real.sinh (2 * b) : ℂ)) * hI2

/-- **Uniform $2 \times 2$ block-circulant decomposition of $\mathcal{V}^\pm$** for all $n \ge 1$
(eqs. 5310–5327). -/
theorem kastCalV_block {n : ℕ} (hn : 1 ≤ n) (s : Bool) (aDual b : ℝ) (r t : Fin n) (p q : Fin 2) :
    kastCalV n s aDual b ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
      (if r = t then kastBlockA aDual b p q else 0) +
      (if r.val + 1 = t.val then kastBlockB aDual b p q else 0) +
      (if t.val + 1 = r.val then (kastBlockB aDual b)ᴴ p q else 0) +
      (if r.val = 0 ∧ t.val + 1 = n then
        (if s then (-1 : ℂ) else 1) * (kastBlockB aDual b)ᴴ p q else 0) +
      (if r.val + 1 = n ∧ t.val = 0 then
        (if s then (-1 : ℂ) else 1) * kastBlockB aDual b p q else 0) := by
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨u, v⟩ ↦ ⟨2 * u.val + v.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨u, v⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  unfold kastCalV
  rw [Matrix.mul_assoc, Matrix.mul_apply,
    ← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have h1 : ∀ u : Fin n,
      (∑ v : Fin 2, kastCalVaHalf n aDual ⟨2 * r.val + p.val, by omega⟩ (eIdx (u, v)) *
        (kastCalVb n s b * kastCalVaHalf n aDual) (eIdx (u, v)) ⟨2 * t.val + q.val, by omega⟩) =
      if u = r then ∑ v : Fin 2, kaufmanRot2 aDual p v *
        (kastCalVb n s b * kastCalVaHalf n aDual) ⟨2 * r.val + v.val, by omega⟩
          ⟨2 * t.val + q.val, by omega⟩ else 0 := by
    intro u
    by_cases hur : u = r
    · subst hur; simp [eIdx, kastCalVaHalf_block]
    · simp only [hur, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [eIdx, kastCalVaHalf_block, Ne.symm hur]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∀ v : Fin 2,
      (kastCalVb n s b * kastCalVaHalf n aDual) ⟨2 * r.val + v.val, by omega⟩
        ⟨2 * t.val + q.val, by omega⟩ =
      ∑ w : Fin 2, kastCalVb n s b ⟨2 * r.val + v.val, by omega⟩ ⟨2 * t.val + w.val, by omega⟩ *
        kaufmanRot2 aDual w q := by
    intro v
    rw [Matrix.mul_apply, ← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hinner : ∀ u : Fin n,
        (∑ w : Fin 2, kastCalVb n s b ⟨2 * r.val + v.val, by omega⟩ (eIdx (u, w)) *
          kastCalVaHalf n aDual (eIdx (u, w)) ⟨2 * t.val + q.val, by omega⟩) =
        if u = t then ∑ w : Fin 2,
          kastCalVb n s b ⟨2 * r.val + v.val, by omega⟩ ⟨2 * t.val + w.val, by omega⟩ *
            kaufmanRot2 aDual w q else 0 := by
      intro u
      by_cases hut : u = t
      · subst hut; simp [eIdx, kastCalVaHalf_block]
      · simp only [hut, ↓reduceIte]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        simp [eIdx, kastCalVaHalf_block, hut]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [h2]
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun v w ↦ kastCalVb n s b ⟨2 * r.val + v.val, by omega⟩ ⟨2 * t.val + w.val, by omega⟩
  have hlhs : (∑ v : Fin 2, kaufmanRot2 aDual p v *
      ∑ w : Fin 2, kastCalVb n s b ⟨2 * r.val + v.val, by omega⟩ ⟨2 * t.val + w.val, by omega⟩ *
        kaufmanRot2 aDual w q) = (kaufmanRot2 aDual * M * kaufmanRot2 aDual) p q := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.mul_apply]; rfl
  rw [hlhs]
  have hM_decomp : M =
      (if r = t then (Real.cosh (2 * b) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) +
      (if r.val + 1 = t.val then !![0, 0; I * (Real.sinh (2 * b) : ℂ), 0] else 0) +
      (if t.val + 1 = r.val then !![0, -I * (Real.sinh (2 * b) : ℂ); 0, 0] else 0) +
      (if r.val = 0 ∧ t.val + 1 = n then
        (if s then (-1 : ℂ) else 1) • !![0, -I * (Real.sinh (2 * b) : ℂ); 0, 0] else 0) +
      (if r.val + 1 = n ∧ t.val = 0 then
        (if s then (-1 : ℂ) else 1) • !![0, 0; I * (Real.sinh (2 * b) : ℂ), 0] else 0) := by
    ext v w
    simp only [M, Matrix.of_apply, kastCalVb_block hn s b r t v w, Matrix.add_apply]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
    · by_cases h : r = t
      · simp only [h, true_and, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hvw : v = w <;> simp [hvw]
      · simp [h]
    · by_cases h : r.val + 1 = t.val
      · simp only [h, and_true, ↓reduceIte]
        fin_cases v <;> fin_cases w <;> simp
      · simp [h]
    · by_cases h : t.val + 1 = r.val
      · simp only [h, and_true, ↓reduceIte]
        fin_cases v <;> fin_cases w <;> simp
      · simp [h]
    · by_cases h : r.val = 0 ∧ t.val + 1 = n
      · simp only [h, and_true, ↓reduceIte]
        fin_cases v <;> fin_cases w <;> cases s <;> simp
      · simp [h]
    · by_cases h : r.val + 1 = n ∧ t.val = 0
      · simp only [h, and_true, ↓reduceIte]
        fin_cases v <;> fin_cases w <;> cases s <;> simp
      · simp [h]
  rw [hM_decomp]
  have hA_eq : kaufmanRot2 aDual * ((Real.cosh (2 * b) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      kaufmanRot2 aDual = kastBlockA aDual b := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, rot2_mul_rot2]
    ext v w; simp [kastBlockA, kaufmanRot2_def]
  have hconj_ite : ∀ (P : Prop) [Decidable P] (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      kaufmanRot2 aDual * X * kaufmanRot2 aDual = Y →
      (kaufmanRot2 aDual * (if P then X else 0) * kaufmanRot2 aDual) p q =
        if P then Y p q else 0 := by
    intro P _ X Y hXY
    split_ifs
    · rw [hXY]
    · simp
  have hE10_smul : kaufmanRot2 aDual *
      ((if s then (-1 : ℂ) else 1) • !![0, 0; I * (Real.sinh (2 * b) : ℂ), 0]) *
      kaufmanRot2 aDual = (if s then (-1 : ℂ) else 1) • kastBlockB aDual b := by
    rw [Matrix.mul_smul, Matrix.smul_mul, rot2_mul_E10_mul_rot2]
  have hE01_smul : kaufmanRot2 aDual *
      ((if s then (-1 : ℂ) else 1) • !![0, -I * (Real.sinh (2 * b) : ℂ); 0, 0]) *
      kaufmanRot2 aDual = (if s then (-1 : ℂ) else 1) • (kastBlockB aDual b)ᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, rot2_mul_E01_mul_rot2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  rw [hconj_ite _ _ _ hA_eq,
      hconj_ite _ _ _ (rot2_mul_E10_mul_rot2 aDual b),
      hconj_ite _ _ _ (rot2_mul_E01_mul_rot2 aDual b),
      hconj_ite _ _ _ hE01_smul,
      hconj_ite _ _ _ hE10_smul]
  simp only [Matrix.smul_apply, smul_eq_mul]

private lemma isKaufmanSpinLift_list_prod {n : ℕ}
    (l : List (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ × (QubitSpace n →ₗ[ℂ] QubitSpace n) ×
      (QubitSpace n →ₗ[ℂ] QubitSpace n)))
    (hl : ∀ t ∈ l, IsKaufmanSpinLift n t.1 t.2.1 t.2.2) :
    IsKaufmanSpinLift n (l.map fun t ↦ t.1).prod (l.map fun t ↦ t.2.1).prod
      (l.reverse.map fun t ↦ t.2.2).prod := by
  induction l with
  | nil =>
    refine ⟨by simp, by simp, fun k ↦ ?_⟩
    rw [kaufmanLinearGamma_eq_sum]
    simp [Matrix.one_apply]
  | cons hd tl ih =>
    have hhd := hl hd List.mem_cons_self
    have htl := ih fun t ht ↦ hl t (List.mem_cons_of_mem hd ht)
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    exact hhd.mul htl

private lemma kastExpJ_list_comm_rev {n : ℕ}
    (l : List (Fin (2 * n) × Fin (2 * n) × ℂ))
    (hpw : l.Pairwise fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) :
    (l.reverse.map fun t ↦ kastExpJ n t.1 t.2.1 t.2.2).prod =
      (l.map fun t ↦ kastExpJ n t.1 t.2.1 t.2.2).prod := by
  have hcomm : ∀ {a b c d : Fin (2 * n)} (θ₁ θ₂ : ℂ),
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Commute (kastExpJ n a b θ₁) (kastExpJ n c d θ₂) := by
    intro a b c d θ₁ θ₂ h1 h2 h3 h4
    have hgg : Commute (kaufmanGamma n a * kaufmanGamma n b)
        (kaufmanGamma n c * kaufmanGamma n d) := by
      rw [Commute, SemiconjBy]
      calc (kaufmanGamma n a * kaufmanGamma n b) * (kaufmanGamma n c * kaufmanGamma n d) =
            kaufmanGamma n a * (kaufmanGamma n b * kaufmanGamma n c) * kaufmanGamma n d := by
              simp [mul_assoc]
        _ = -((kaufmanGamma n a * kaufmanGamma n c) *
              (kaufmanGamma n b * kaufmanGamma n d)) := by
              rw [kaufmanGamma_mul_of_ne h3]; simp [mul_assoc]
        _ = kaufmanGamma n c * (kaufmanGamma n a *
              (kaufmanGamma n b * kaufmanGamma n d)) := by
              rw [kaufmanGamma_mul_of_ne h1]; simp [mul_assoc]
        _ = -(kaufmanGamma n c * ((kaufmanGamma n a * kaufmanGamma n d) *
              kaufmanGamma n b)) := by
              rw [kaufmanGamma_mul_of_ne h4]; simp [mul_assoc]
        _ = (kaufmanGamma n c * kaufmanGamma n d) * (kaufmanGamma n a * kaufmanGamma n b) := by
              rw [kaufmanGamma_mul_of_ne h2]; simp [mul_assoc]
    by_cases hab : a = b
    · subst hab; simp [kastExpJ_def]
    · by_cases hcd : c = d
      · subst hcd; simp [kastExpJ_def]
      · rw [kastExpJ_of_ne hab, kastExpJ_of_ne hcd, kaufmanPlaneRot_def, kaufmanPlaneRot_def]
        exact ((Commute.one_left _).smul_left _ |>.add_left
          ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
          (((Commute.one_left _).smul_left _ |>.add_left (hgg.smul_left _)).smul_right _)
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih hpw.2]
    refine Commute.list_prod_left _ _ fun A hA ↦ ?_
    rcases List.mem_map.mp hA with ⟨u, hu, rfl⟩
    have hdis := hpw.1 u hu
    exact (hcomm _ _ hdis.1 hdis.2.1 hdis.2.2.1 hdis.2.2.2).symm

/-- **Spinor-lift bridge for $V_{\mathrm{unproj}}^\pm$**: for all $n \ge 1$,
`kastVUnproj n s aDual b` is an exact `IsKaufmanSpinLift` of `kastCalV n s aDual b`. -/
theorem isKaufmanSpinLift_kastVUnproj {n : ℕ} (hn : 1 ≤ n) (s : Bool) (aDual b : ℝ) :
    IsKaufmanSpinLift n (kastCalV n s aDual b) (kastVUnproj n s aDual b)
      (kastVUnproj n s (-aDual) (-b)) := by
  have hVa : ∀ c : ℝ,
      IsKaufmanSpinLift n (kastCalVaHalf n c) (kastVaHalf n c) (kastVaHalf n (-c)) := by
    intro c
    let l := (List.finRange n).map fun r : Fin n ↦
      (fundJExp n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (c : ℂ),
       kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (c : ℂ),
       kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (-c : ℂ))
    have hlift := isKaufmanSpinLift_list_prod l fun t ht ↦ by
      rcases List.mem_map.mp ht with ⟨r, _, rfl⟩
      simpa using isKaufmanSpinLift_kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ c
    have h1 : (l.map fun t ↦ t.1).prod = kastCalVaHalf n c := by
      unfold kastCalVaHalf; rw [List.ofFn_eq_map, List.map_map]; rfl
    have h2 : (l.map fun t ↦ t.2.1).prod = kastVaHalf n c := by
      rw [kastVaHalf_def, List.ofFn_eq_map, List.map_map]; rfl
    have h3 : (l.reverse.map fun t ↦ t.2.2).prod = kastVaHalf n (-c) := by
      let l' : List (Fin (2 * n) × Fin (2 * n) × ℂ) := (List.finRange n).map fun r : Fin n ↦
        (⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val, by omega⟩, ((-c : ℝ) : ℂ))
      have hpw : l'.Pairwise fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 := by
        rw [List.pairwise_map]
        refine (List.nodup_finRange n).imp_of_mem fun {u v} _ _ huv ↦ ?_
        have hval : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      have hrev := kastExpJ_list_comm_rev l' hpw
      have hL : (l.reverse.map fun t ↦ t.2.2).prod =
          (l'.reverse.map fun t ↦ kastExpJ n t.1 t.2.1 t.2.2).prod := by
        simp only [l, l', List.map_reverse, List.map_map]
        refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun r _ ↦ ?_))
        dsimp only [Function.comp_def]; simp
      have hR : (l'.map fun t ↦ kastExpJ n t.1 t.2.1 t.2.2).prod = kastVaHalf n (-c) := by
        rw [kastVaHalf_def, List.ofFn_eq_map, List.map_map]; rfl
      rw [hL, hrev, hR]
    rw [h1, h2, h3] at hlift
    exact hlift
  have hVb :
      IsKaufmanSpinLift n (kastCalVb n s b) (kastVbUnproj n s b) (kastVbUnproj n s (-b)) := by
    let hd : Fin (2 * n) × Fin (2 * n) × ℂ :=
      (⟨0, by omega⟩, ⟨2 * n - 1, by omega⟩, (if s then (-2 : ℂ) else 2) * (b : ℂ))
    let tl : List (Fin (2 * n) × Fin (2 * n) × ℂ) :=
      (List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
        (⟨2 * (r.val + 1), by omega⟩, ⟨2 * r.val + 1, by omega⟩, 2 * (b : ℂ))
    let lneg : List (Fin (2 * n) × Fin (2 * n) × ℂ) :=
      (⟨0, by omega⟩, ⟨2 * n - 1, by omega⟩, (if s then (-2 : ℂ) else 2) * ((-b : ℝ) : ℂ)) ::
        (List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
          (⟨2 * (r.val + 1), by omega⟩, ⟨2 * r.val + 1, by omega⟩, 2 * ((-b : ℝ) : ℂ))
    let L := (hd :: tl).map fun t ↦
      (fundJExp n t.1 t.2.1 t.2.2, kastExpJ n t.1 t.2.1 t.2.2, kastExpJ n t.1 t.2.1 (-t.2.2))
    have hlift := isKaufmanSpinLift_list_prod L fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨t, _, rfl⟩
      exact isKaufmanSpinLift_kastExpJ n t.1 t.2.1 t.2.2
    have hpw : lneg.Pairwise fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 := by
      rw [List.pairwise_cons]
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hu with ⟨v, _, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [List.pairwise_map]
        refine (List.nodup_finRange (n - 1)).imp_of_mem fun {u v} _ _ huv ↦ ?_
        have hval : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    have hrev := kastExpJ_list_comm_rev lneg hpw
    have h1 : (L.map fun u ↦ u.1).prod = kastCalVb n s b := by
      unfold kastCalVb
      simp only [hn, ↓reduceDIte, L, hd, tl, List.map_cons, List.prod_cons, List.ofFn_eq_map,
        List.map_map]; rfl
    have h2 : (L.map fun u ↦ u.2.1).prod = kastVbUnproj n s b := by
      rw [kastVbUnproj_def]
      simp only [hn, ↓reduceDIte, L, hd, tl, List.map_cons, List.prod_cons, List.ofFn_eq_map,
        List.map_map]; rfl
    have h3 : (L.reverse.map fun u ↦ u.2.2).prod = kastVbUnproj n s (-b) := by
      have hL : (L.reverse.map fun u ↦ u.2.2).prod =
          (lneg.reverse.map fun t ↦ kastExpJ n t.1 t.2.1 t.2.2).prod := by
        simp only [L, hd, tl, lneg, List.map_reverse, List.map_cons, List.map_map]
        refine congrArg List.prod (congrArg List.reverse ?_)
        refine congrArg₂ List.cons ?_ ?_
        · congr 1; push_cast; ring
        · refine List.map_congr_left fun r _ ↦ ?_
          dsimp only [Function.comp_def]; congr 1; push_cast; ring
      have hR : (lneg.map fun t ↦ kastExpJ n t.1 t.2.1 t.2.2).prod = kastVbUnproj n s (-b) := by
        rw [kastVbUnproj_def]
        simp only [hn, ↓reduceDIte, lneg, List.map_cons, List.prod_cons, List.ofFn_eq_map,
          List.map_map]; rfl
      rw [hL, hrev, hR]
    rw [h1, h2, h3] at hlift
    exact hlift
  rw [kastCalV_def, kastVUnproj_def, kastVUnproj_def]
  simpa [mul_assoc] using ((hVa aDual).mul hVb).mul (hVa aDual)

end Papers.arxiv_2504_09661
