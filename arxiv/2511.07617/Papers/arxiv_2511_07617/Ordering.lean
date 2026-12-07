module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs
public import Papers.arxiv_2511_07617.ReducedInvariants

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Papers.arxiv_2511_07617.TensorActions
import Papers.arxiv_2511_07617.TensorInvariants

/-!
# Entanglement Ordering and Coffman–Kundu–Wootters Comparison

Formalizes Result (ii) of the paper: the three pairwise inequalities forming the entanglement
ordering $0 \le \tau \le \|\psi\|\,\omega \le \|\psi\|^2\,c_{a|bc} \le \|\psi\|^4$ (and
$0 \le \tau \le \omega \le c_{a|bc} \le 1$ for normalized state vectors), together with their
equality conditions, the algebraic Coffman--Kundu--Wootters comparison
$\tau(\psi) \le c_{a|bc}(\psi)^2$, and the counterexample showing
$\|\psi\|\,\omega(\psi) \not\le c_{a|bc}(\psi)^2$.

## Main declarations

- First bound ($\tau \le \|\psi\|\,\omega$): `quarticForm_eq_neg_inner_spinFlip₃`,
  `norm_spinFlip₃`, `threeTangle_sq_le_norm_sq_mul_wMeasure_sq`, `threeTangle_le_norm_mul_wMeasure`,
  `threeTangle_eq_norm_mul_wMeasure_iff`
- Second bound ($\|\psi\|\,\omega \le \|\psi\|^2\,c_{a|bc}$): `diffOp`, `diffOp_def`,
  `diffOp_apply`, `norm_sq_mul_concurrence_sq_sub_wMeasure_sq`,
  `wMeasure_sq_le_norm_sq_mul_concurrence_sq`, `norm_mul_wMeasure_le_norm_sq_mul_concurrence`,
  `norm_mul_wMeasure_eq_norm_sq_mul_concurrence_iff`,
  `norm_mul_wMeasure_eq_norm_sq_mul_concurrence_of_reduced₁_eq_half_one`
- Third bound ($c_{a|bc} \le \|\psi\|^2$): `norm_pow_four_sub_concurrence_sq_eq`,
  `concurrence_le_norm_sq`, `concurrence_eq_norm_sq_iff`
- Ordering chains: `entanglement_ordering_unnormalized`, `entanglement_ordering_normalized`
- CKW comparison & counterexample: `threeTangle_le_concurrence_sq`,
  `exists_isNormalizedState_concurrence_sq_lt_norm_mul_wMeasure`,
  `not_norm_mul_wMeasure_le_concurrence_sq`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`), standard Lean
axioms:
- Section 3 (`\label{sec:Results}`, lines 562--575, 648--659): `\eqref{eq:entorder.n}`,
  `\eqref{eq:entorder.nn}`, comparison $\tau \le c_{a|bc}^2$, and counterexample
  $n\omega \not\le c_{a|bc}^2$.
- Appendix A.2 (`\label{sec:Proofs.ii}`, lines 1067--1151): `\eqref{eq:claim.ii1}`,
  `\eqref{eq:claim.ii2}`, `\eqref{eq:claim.ii3}`, and equality characterizations.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. First Bound: $\tau(\psi) \le \|\psi\|\,\omega(\psi)$ -/

private def finThreeFinTwoEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun p := idx₃ p.1 p.2.1 p.2.2
  invFun σ := (σ 0, σ 1, σ 2)
  left_inv _ := rfl
  right_inv σ := funext fun a ↦ by fin_cases a <;> rfl

private lemma finThreeFinTwoEquiv_apply (p : Fin 2 × Fin 2 × Fin 2) :
    finThreeFinTwoEquiv p = idx₃ p.1 p.2.1 p.2.2 := rfl

private lemma fin3_cases_ord (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma sum_three_epsilon_ord
    (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
      epsilon l l' * (epsilon m m' * (epsilon n n' * g l l' m m' n n'))) =
    (g 0 1 0 1 0 1 - g 0 1 0 1 1 0 - (g 0 1 1 0 0 1 - g 0 1 1 0 1 0)) -
      (g 1 0 0 1 0 1 - g 1 0 0 1 1 0 - (g 1 0 1 0 0 1 - g 1 0 1 0 1 0)) := by
  simp [Fin.sum_univ_two]; ring

private lemma quadTensor_zero_compact_ord (ψ : ThreeQubitVec) (i i' : Fin 2) :
    (quadTensor 0 ψ).ofLp (i, i') =
      ψ.ofLp (idx₃ i 0 0) * ψ.ofLp (idx₃ i' 1 1) -
        ψ.ofLp (idx₃ i 0 1) * ψ.ofLp (idx₃ i' 1 0) -
        ψ.ofLp (idx₃ i 1 0) * ψ.ofLp (idx₃ i' 0 1) +
        ψ.ofLp (idx₃ i 1 1) * ψ.ofLp (idx₃ i' 0 0) := by
  rw [quadTensor_zero_apply]
  simp_rw [mul_assoc, sum_two_epsilon]
  ring

private lemma cubicTensor_compact_ord (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      -((quadTensor 0 ψ).ofLp (i, 0) * ψ.ofLp (idx₃ 1 j k) -
        (quadTensor 0 ψ).ofLp (i, 1) * ψ.ofLp (idx₃ 0 j k)) := by
  rw [cubicTensor_apply, quadTensor_zero_compact_ord, quadTensor_zero_compact_ord]
  simp only [Finset.sum_neg_distrib]
  congr 1
  simp only [mul_assoc, sum_three_epsilon_ord]
  ring

private lemma spinFlip₃_idx (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (spinFlip₃ ψ).ofLp (idx₃ i j k) =
      (if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) *
        (if k = 0 then 1 else -1) * star (ψ.ofLp (idx₃ (1 - i) (1 - j) (1 - k))) := by
  rw [spinFlip₃_apply, sum_fin3_fin2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, Fin.prod_univ_three]

/-- Inner-product representation $q(\psi) = -\langle \tilde{\psi} | T(\psi) \rangle$. -/
theorem quarticForm_eq_neg_inner_spinFlip₃ (ψ : ThreeQubitVec) :
    quarticForm ψ = -⟪spinFlip₃ ψ, cubicTensor ψ⟫_ℂ := by
  rw [quarticForm_eq_neg_two_cayleyHyperdet, cayleyHyperdet_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp finThreeFinTwoEquiv]
  simp only [Fintype.sum_prod_type, finThreeFinTwoEquiv_apply, Pi.star_apply, Fin.sum_univ_two,
    spinFlip₃_idx, cubicTensor_compact_ord, quadTensor_zero_compact_ord]
  norm_num [star_neg, star_mul, star_star]
  ring

/-- The three-qubit spin-flip map preserves the Euclidean norm: $\|\tilde{\psi}\| = \|\psi\|$. -/
theorem norm_spinFlip₃ (ψ : ThreeQubitVec) : ‖spinFlip₃ ψ‖ = ‖ψ‖ := by
  have hsq : ‖spinFlip₃ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp finThreeFinTwoEquiv, ← Equiv.sum_comp finThreeFinTwoEquiv]
    simp only [Fintype.sum_prod_type, finThreeFinTwoEquiv_apply, Fin.sum_univ_two, spinFlip₃_idx]
    norm_num
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Squared first ordering inequality: $\tau(\psi)^2 \le \|\psi\|^2\,\omega(\psi)^2$. -/
theorem threeTangle_sq_le_norm_sq_mul_wMeasure_sq (ψ : ThreeQubitVec) :
    threeTangle ψ ^ 2 ≤ ‖ψ‖ ^ 2 * wMeasure ψ ^ 2 := by
  have hcs : ‖⟪spinFlip₃ ψ, cubicTensor ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖cubicTensor ψ‖ := by
    simpa [norm_spinFlip₃] using norm_inner_le_norm (spinFlip₃ ψ) (cubicTensor ψ)
  have hsq : ‖⟪spinFlip₃ ψ, cubicTensor ψ⟫_ℂ‖ ^ 2 ≤ (‖ψ‖ * ‖cubicTensor ψ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [threeTangle_def, quarticForm_eq_neg_inner_spinFlip₃, norm_neg, wMeasure_def]
  nlinarith

/-- First ordering inequality: $\tau(\psi) \le \|\psi\|\,\omega(\psi)$. -/
theorem threeTangle_le_norm_mul_wMeasure (ψ : ThreeQubitVec) :
    threeTangle ψ ≤ ‖ψ‖ * wMeasure ψ := by
  have hcs : ‖⟪spinFlip₃ ψ, cubicTensor ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖cubicTensor ψ‖ := by
    simpa [norm_spinFlip₃] using norm_inner_le_norm (spinFlip₃ ψ) (cubicTensor ψ)
  rw [threeTangle_def, quarticForm_eq_neg_inner_spinFlip₃, norm_neg, wMeasure_def]
  linarith

/-- Equality characterization for $\tau(\psi) \le \|\psi\|\,\omega(\psi)$: equality holds if and
only if $|T(\psi)\rangle$ is a scalar multiple of $|\tilde{\psi}\rangle$. -/
theorem threeTangle_eq_norm_mul_wMeasure_iff (ψ : ThreeQubitVec) :
    threeTangle ψ = ‖ψ‖ * wMeasure ψ ↔ ∃ z : ℂ, cubicTensor ψ = z • spinFlip₃ ψ := by
  rw [threeTangle_def, quarticForm_eq_neg_inner_spinFlip₃, norm_neg, wMeasure_def]
  by_cases hs : spinFlip₃ ψ = 0
  · have hψ : ψ = 0 := norm_eq_zero.mp (by rw [← norm_spinFlip₃, hs, norm_zero])
    subst hψ
    have hT : cubicTensor 0 = 0 := PiLp.ext fun σ ↦ by
      rw [idx₃_eta σ, cubicTensor_apply]; simp
    simp [hs, hT]
  · by_cases hT : cubicTensor ψ = 0
    · simp only [hT, inner_zero_right, norm_zero, mul_zero]
      constructor
      · intro _; exact ⟨0, by simp⟩
      · intro _; trivial
    · have hmul : 2 * ‖⟪spinFlip₃ ψ, cubicTensor ψ⟫_ℂ‖ = ‖ψ‖ * (2 * ‖cubicTensor ψ‖) ↔
          ‖⟪spinFlip₃ ψ, cubicTensor ψ⟫_ℂ‖ = ‖spinFlip₃ ψ‖ * ‖cubicTensor ψ‖ := by
        rw [norm_spinFlip₃]
        constructor <;> intro h <;> linarith
      rw [hmul, norm_inner_eq_norm_iff hs hT]
      constructor
      · rintro ⟨z, _, hz⟩; exact ⟨z, hz⟩
      · rintro ⟨z, hz⟩
        refine ⟨z, fun hz0 ↦ hT ?_, hz⟩
        rw [hz, hz0, zero_smul]

/-! ### 2. Second Bound: $\|\psi\|\,\omega(\psi) \le \|\psi\|^2\,c_{a|bc}(\psi)$ -/

/-- The difference operator $\rho_b \otimes \mathbb{I}_c - \mathbb{I}_b \otimes \rho_c$ on the
complementary two-qubit index space $\{j \neq a\} \to \mathrm{Fin}\,2$, where
`(b, c) = otherPair a`. -/
def diffOp (a : Fin 3) (ψ : ThreeQubitVec) :
    Matrix ({j : Fin 3 // j ≠ a} → Fin 2) ({j : Fin 3 // j ≠ a} → Fin 2) ℂ :=
  let e : ({j : Fin 3 // j ≠ a} → Fin 2) → Fin 2 × Fin 2 := fun τ ↦
    (τ ⟨(otherPair a).1, by fin_cases a <;> simp⟩,
     τ ⟨(otherPair a).2, by fin_cases a <;> simp⟩)
  ((reduced₁ (otherPair a).1 ψ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ reduced₁ (otherPair a).2 ψ)).submatrix e e

/-- Unfolding identity for `diffOp`. -/
theorem diffOp_def (a : Fin 3) (ψ : ThreeQubitVec) :
    diffOp a ψ =
      let e : ({j : Fin 3 // j ≠ a} → Fin 2) → Fin 2 × Fin 2 := fun τ ↦
        (τ ⟨(otherPair a).1, by fin_cases a <;> simp⟩,
         τ ⟨(otherPair a).2, by fin_cases a <;> simp⟩)
      ((reduced₁ (otherPair a).1 ψ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ reduced₁ (otherPair a).2 ψ)).submatrix e e := by
  rfl

/-- Entrywise expansion of `diffOp a ψ`. -/
@[simp, grind =]
theorem diffOp_apply (a : Fin 3) (ψ : ThreeQubitVec) (p q : {j : Fin 3 // j ≠ a} → Fin 2) :
    diffOp a ψ p q =
      reduced₁ (otherPair a).1 ψ (p ⟨(otherPair a).1, by fin_cases a <;> simp⟩)
          (q ⟨(otherPair a).1, by fin_cases a <;> simp⟩) *
        (if p ⟨(otherPair a).2, by fin_cases a <;> simp⟩ =
            q ⟨(otherPair a).2, by fin_cases a <;> simp⟩ then 1 else 0) -
      (if p ⟨(otherPair a).1, by fin_cases a <;> simp⟩ =
          q ⟨(otherPair a).1, by fin_cases a <;> simp⟩ then 1 else 0) *
        reduced₁ (otherPair a).2 ψ (p ⟨(otherPair a).2, by fin_cases a <;> simp⟩)
          (q ⟨(otherPair a).2, by fin_cases a <;> simp⟩) := by
  rw [diffOp_def]
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma prod_subtype_ne {α : Type*} [CommMonoid α] (a : Fin 3)
    (f : {j : Fin 3 // j ≠ a} → α) :
    (∏ j : {j : Fin 3 // j ≠ a}, f j) =
      f ⟨(otherPair a).1, by fin_cases a <;> simp⟩ *
        f ⟨(otherPair a).2, by fin_cases a <;> simp⟩ := by
  rcases fin3_cases_ord a with rfl | rfl | rfl
  · rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} by decide, Finset.prod_pair (by decide)]
    simp
  · rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 1}) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} by decide, Finset.prod_pair (by decide)]
    simp
  · rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 2}) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} by decide, Finset.prod_pair (by decide)]
    simp

private lemma sum_subtype_ne {α : Type*} [AddCommMonoid α] (a : Fin 3)
    (f : {j : Fin 3 // j ≠ a} → α) :
    (∑ j : {j : Fin 3 // j ≠ a}, f j) =
      f ⟨(otherPair a).1, by fin_cases a <;> simp⟩ +
        f ⟨(otherPair a).2, by fin_cases a <;> simp⟩ := by
  rcases fin3_cases_ord a with rfl | rfl | rfl
  · rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} by decide, Finset.sum_pair (by decide)]
    simp
  · rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 1}) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} by decide, Finset.sum_pair (by decide)]
    simp
  · rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 2}) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} by decide, Finset.sum_pair (by decide)]
    simp

private lemma diffOp_isHermitian (a : Fin 3) (ψ : ThreeQubitVec) : (diffOp a ψ).IsHermitian := by
  rw [diffOp_def]
  exact (((reduced₁_isHermitian _ ψ).kronecker Matrix.isHermitian_one).sub
    (Matrix.isHermitian_one.kronecker (reduced₁_isHermitian _ ψ))).submatrix _

private lemma diffOp_eq_piKronecker (a : Fin 3) (ψ : ThreeQubitVec) :
    diffOp a ψ =
      Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
        if j.1 = (otherPair a).1 then reduced₁ (otherPair a).1 ψ else 1) -
      Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
        if j.1 = (otherPair a).2 then reduced₁ (otherPair a).2 ψ else 1) := by
  ext p q
  rw [diffOp_apply, Matrix.sub_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply,
    prod_subtype_ne, prod_subtype_ne]
  rcases fin3_cases_ord a with rfl | rfl | rfl <;> simp [Matrix.one_apply]

private lemma diffOp_sq_eq (a : Fin 3) (ψ : ThreeQubitVec) :
    diffOp a ψ ^ 2 =
      Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
        if j.1 = (otherPair a).1 then reduced₁ (otherPair a).1 ψ ^ 2 else 1) -
      (2 : ℂ) • Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ) +
      Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
        if j.1 = (otherPair a).2 then reduced₁ (otherPair a).2 ψ ^ 2 else 1) := by
  rw [diffOp_eq_piKronecker]
  set K₁ := Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
    if j.1 = (otherPair a).1 then reduced₁ (otherPair a).1 ψ else 1)
  set K₂ := Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
    if j.1 = (otherPair a).2 then reduced₁ (otherPair a).2 ψ else 1)
  have h11 : K₁ * K₁ = Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
      if j.1 = (otherPair a).1 then reduced₁ (otherPair a).1 ψ ^ 2 else 1) := by
    rw [Matrix.piKronecker_mul]
    congr 1; funext j; split_ifs <;> simp [sq]
  have h22 : K₂ * K₂ = Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦
      if j.1 = (otherPair a).2 then reduced₁ (otherPair a).2 ψ ^ 2 else 1) := by
    rw [Matrix.piKronecker_mul]
    congr 1; funext j; split_ifs <;> simp [sq]
  have h12 : K₁ * K₂ = Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ) := by
    rw [Matrix.piKronecker_mul]
    congr 1; funext ⟨k, hk⟩
    rcases fin3_cases_ord a with rfl | rfl | rfl <;> fin_cases k <;>
      (first | exact absurd rfl hk | simp)
  have h21 : K₂ * K₁ = Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ) := by
    rw [Matrix.piKronecker_mul]
    congr 1; funext ⟨k, hk⟩
    rcases fin3_cases_ord a with rfl | rfl | rfl <;> fin_cases k <;>
      (first | exact absurd rfl hk | simp)
  calc (K₁ - K₂) ^ 2
      = (K₁ - K₂) * (K₁ - K₂) := sq _
    _ = K₁ * K₁ - (K₁ * K₂ + K₂ * K₁) + K₂ * K₂ := by noncomm_ring
    _ = _ := by rw [h11, h22, h12, h21, two_smul]

private def pairEquiv (a : Fin 3) : ({j : Fin 3 // j ≠ a} → Fin 2) ≃ Fin 2 × Fin 2 :=
  match a with
  | 0 => ⟨fun τ ↦ (τ ⟨1, by decide⟩, τ ⟨2, by decide⟩),
          fun p k ↦ if k.1 = 1 then p.1 else p.2,
          fun τ ↦ by ext ⟨k, hk⟩; fin_cases k <;> (first | exact absurd rfl hk | simp),
          fun _ ↦ rfl⟩
  | 1 => ⟨fun τ ↦ (τ ⟨0, by decide⟩, τ ⟨2, by decide⟩),
          fun p k ↦ if k.1 = 0 then p.1 else p.2,
          fun τ ↦ by ext ⟨k, hk⟩; fin_cases k <;> (first | exact absurd rfl hk | simp),
          fun _ ↦ rfl⟩
  | 2 => ⟨fun τ ↦ (τ ⟨0, by decide⟩, τ ⟨1, by decide⟩),
          fun p k ↦ if k.1 = 0 then p.1 else p.2,
          fun τ ↦ by ext ⟨k, hk⟩; fin_cases k <;> (first | exact absurd rfl hk | simp),
          fun _ ↦ rfl⟩

private lemma piSplitRight_zero_symm_ord (τ : {k : Fin 3 // k ≠ 0} → Fin 2) (i : Fin 2) :
    (Matrix.piSplitRight (0 : Fin 3) (fun _ ↦ Fin 2)).symm (τ, i) =
      idx₃ i (τ ⟨1, by decide⟩) (τ ⟨2, by decide⟩) := by
  ext x; fin_cases x <;> simp

private lemma piSplitRight_one_symm_ord (τ : {k : Fin 3 // k ≠ 1} → Fin 2) (j : Fin 2) :
    (Matrix.piSplitRight (1 : Fin 3) (fun _ ↦ Fin 2)).symm (τ, j) =
      idx₃ (τ ⟨0, by decide⟩) j (τ ⟨2, by decide⟩) := by
  ext x; fin_cases x <;> simp

private lemma piSplitRight_two_symm_ord (τ : {k : Fin 3 // k ≠ 2} → Fin 2) (k : Fin 2) :
    (Matrix.piSplitRight (2 : Fin 3) (fun _ ↦ Fin 2)).symm (τ, k) =
      idx₃ (τ ⟨0, by decide⟩) (τ ⟨1, by decide⟩) k := by
  ext x; fin_cases x <;> simp

private lemma trace_reduced₂_mul_piKronecker_single (a b : Fin 3) (hb : b ≠ a)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    (reduced₂ a ψ * Matrix.piKronecker
      (fun j : {j : Fin 3 // j ≠ a} ↦ if j.1 = b then M else 1)).trace =
      (reduced₁ b ψ * M).trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, reduced₂_apply, Matrix.piKronecker_apply]
  rcases fin3_cases_ord a with rfl | rfl | rfl
  · rw [← Equiv.sum_comp (pairEquiv 0).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (pairEquiv 0).symm, Fintype.sum_prod_type, prod_subtype_ne 0,
      piSplitRight_zero_symm_ord]
    rcases fin3_cases_ord b with rfl | rfl | rfl
    · exact absurd rfl hb
    · simp only [Fin.sum_univ_two, reduced₁_one_apply, pairEquiv, Equiv.coe_fn_symm_mk,
        otherPair_zero]
      simp [Matrix.one_apply]; ring
    · simp only [Fin.sum_univ_two, reduced₁_two_apply, pairEquiv, Equiv.coe_fn_symm_mk,
        otherPair_zero]
      simp [Matrix.one_apply]; ring
  · rw [← Equiv.sum_comp (pairEquiv 1).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (pairEquiv 1).symm, Fintype.sum_prod_type, prod_subtype_ne 1,
      piSplitRight_one_symm_ord]
    rcases fin3_cases_ord b with rfl | rfl | rfl
    · simp only [Fin.sum_univ_two, reduced₁_zero_apply, pairEquiv, Equiv.coe_fn_symm_mk,
        otherPair_one]
      simp [Matrix.one_apply]; ring
    · exact absurd rfl hb
    · simp only [Fin.sum_univ_two, reduced₁_two_apply, pairEquiv, Equiv.coe_fn_symm_mk,
        otherPair_one]
      simp [Matrix.one_apply]; ring
  · rw [← Equiv.sum_comp (pairEquiv 2).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (pairEquiv 2).symm, Fintype.sum_prod_type, prod_subtype_ne 2,
      piSplitRight_two_symm_ord]
    rcases fin3_cases_ord b with rfl | rfl | rfl
    · simp only [Fin.sum_univ_two, reduced₁_zero_apply, pairEquiv, Equiv.coe_fn_symm_mk,
        otherPair_two]
      simp [Matrix.one_apply]; ring
    · simp only [Fin.sum_univ_two, reduced₁_one_apply, pairEquiv, Equiv.coe_fn_symm_mk,
        otherPair_two]
      simp [Matrix.one_apply]; ring
    · exact absurd rfl hb

private lemma isHermitian_trace_eq_re_ord {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : A.trace = (RCLike.re A.trace : ℂ) :=
  (RCLike.conj_eq_iff_re.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hA.eq])).symm

private lemma reduced₁_trace_cube_real_ord (a : Fin 3) (ψ : ThreeQubitVec) :
    2 * invI₀ ψ * invI a ψ - (2 / 3 : ℝ) * invI₀ ψ ^ 3 =
      (4 / 3 : ℝ) * RCLike.re (reduced₁ a ψ ^ 3).trace := by
  have hch := matrix_fin_two_trace_cube_identity (reduced₁ a ψ)
  have htr2 : (reduced₁ a ψ ^ 2).trace = (invI a ψ : ℂ) := by
    rw [invI_def]; exact isHermitian_trace_eq_re_ord ((reduced₁_isHermitian a ψ).pow 2)
  have htr3 : (reduced₁ a ψ ^ 3).trace = (RCLike.re (reduced₁ a ψ ^ 3).trace : ℂ) :=
    isHermitian_trace_eq_re_ord ((reduced₁_isHermitian a ψ).pow 3)
  rw [trace_reduced₁ a ψ, htr2, htr3] at hch
  exact Complex.ofReal_injective (by push_cast; exact hch)

/-- Exact residual formula for the second ordering inequality:
$\|\psi\|^2 c_{a|bc}(\psi)^2 - \omega(\psi)^2 =
4\,\mathrm{Re}\,\mathrm{tr}\bigl(\rho_{bc}(\rho_b \otimes \mathbb{I}_c -
\mathbb{I}_b \otimes \rho_c)^2\bigr)$. -/
theorem norm_sq_mul_concurrence_sq_sub_wMeasure_sq (a : Fin 3) (ψ : ThreeQubitVec) :
    ‖ψ‖ ^ 2 * concurrence a ψ ^ 2 - wMeasure ψ ^ 2 =
      4 * RCLike.re (reduced₂ a ψ * (diffOp a ψ ^ 2)).trace := by
  have hb : (otherPair a).1 ≠ a := by fin_cases a <;> simp
  have hc : (otherPair a).2 ≠ a := by fin_cases a <;> simp
  have htr_diff :
      (reduced₂ a ψ * (diffOp a ψ ^ 2)).trace =
        (reduced₁ (otherPair a).1 ψ ^ 3).trace -
          2 * (reduced₂ a ψ *
            Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ)).trace +
          (reduced₁ (otherPair a).2 ψ ^ 3).trace := by
    rw [diffOp_sq_eq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_reduced₂_mul_piKronecker_single a (otherPair a).1 hb,
      trace_reduced₂_mul_piKronecker_single a (otherPair a).2 hc,
      ← pow_succ' (reduced₁ (otherPair a).1 ψ) 2, ← pow_succ' (reduced₁ (otherPair a).2 ψ) 2]
  have hre_diff :
      RCLike.re (reduced₂ a ψ * (diffOp a ψ ^ 2)).trace =
        RCLike.re (reduced₁ (otherPair a).1 ψ ^ 3).trace -
          2 * RCLike.re (reduced₂ a ψ *
            Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ)).trace +
          RCLike.re (reduced₁ (otherPair a).2 ψ ^ 3).trace := by
    rw [htr_diff]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have hi4 :
      invI₄ a ψ =
        3 * RCLike.re (reduced₂ a ψ *
            Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ)).trace -
          RCLike.re (reduced₁ (otherPair a).1 ψ ^ 3).trace -
          RCLike.re (reduced₁ (otherPair a).2 ψ ^ 3).trace := by
    rw [invI₄_def, sum_subtype_ne]
    ring
  have hch1 := reduced₁_trace_cube_real_ord (otherPair a).1 ψ
  have hch2 := reduced₁_trace_cube_real_ord (otherPair a).2 ψ
  have hinv_split : invI 0 ψ + invI 1 ψ + invI 2 ψ - invI a ψ =
      invI (otherPair a).1 ψ + invI (otherPair a).2 ψ := by
    rcases fin3_cases_ord a with rfl | rfl | rfl <;> simp <;> ring
  have hprod : invI₀ ψ * (invI 0 ψ + invI 1 ψ + invI 2 ψ) - invI₀ ψ * invI a ψ =
      invI₀ ψ * invI (otherPair a).1 ψ + invI₀ ψ * invI (otherPair a).2 ψ := by
    linear_combination invI₀ ψ * hinv_split
  rw [norm_sq_eq_invI₀, concurrence_sq_eq_invs a ψ, wMeasure_sq_eq_invs a ψ, hre_diff]
  linarith [hi4, hch1, hch2, hprod]

/-- Squared second ordering inequality: $\omega(\psi)^2 \le \|\psi\|^2\,c_{a|bc}(\psi)^2$. -/
theorem wMeasure_sq_le_norm_sq_mul_concurrence_sq (a : Fin 3) (ψ : ThreeQubitVec) :
    wMeasure ψ ^ 2 ≤ ‖ψ‖ ^ 2 * concurrence a ψ ^ 2 := by
  have hpsd : (diffOp a ψ ^ 2).PosSemidef := by
    rw [sq]
    nth_rw 1 [← (diffOp_isHermitian a ψ).eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (diffOp a ψ)
  have hnonneg : 0 ≤ RCLike.re (reduced₂ a ψ * (diffOp a ψ ^ 2)).trace :=
    (reduced₂_posSemidef a ψ).re_trace_mul_nonneg hpsd
  linarith [norm_sq_mul_concurrence_sq_sub_wMeasure_sq a ψ]

/-- Second ordering inequality: $\|\psi\|\,\omega(\psi) \le \|\psi\|^2\,c_{a|bc}(\psi)$. -/
theorem norm_mul_wMeasure_le_norm_sq_mul_concurrence (a : Fin 3) (ψ : ThreeQubitVec) :
    ‖ψ‖ * wMeasure ψ ≤ ‖ψ‖ ^ 2 * concurrence a ψ := by
  have hsq : (‖ψ‖ * wMeasure ψ) ^ 2 ≤ (‖ψ‖ ^ 2 * concurrence a ψ) ^ 2 := by
    calc (‖ψ‖ * wMeasure ψ) ^ 2
        = ‖ψ‖ ^ 2 * wMeasure ψ ^ 2 := by ring
      _ ≤ ‖ψ‖ ^ 2 * (‖ψ‖ ^ 2 * concurrence a ψ ^ 2) :=
          mul_le_mul_of_nonneg_left (wMeasure_sq_le_norm_sq_mul_concurrence_sq a ψ) (sq_nonneg _)
      _ = (‖ψ‖ ^ 2 * concurrence a ψ) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (sq_nonneg _) (concurrence_nonneg a ψ))

/-- Equality characterization for $\|\psi\|\,\omega(\psi) \le \|\psi\|^2\,c_{a|bc}(\psi)$. -/
theorem norm_mul_wMeasure_eq_norm_sq_mul_concurrence_iff (a : Fin 3) (ψ : ThreeQubitVec) :
    ‖ψ‖ * wMeasure ψ = ‖ψ‖ ^ 2 * concurrence a ψ ↔
      ψ = 0 ∨ RCLike.re (reduced₂ a ψ * (diffOp a ψ ^ 2)).trace = 0 := by
  constructor
  · intro heq
    by_cases hψ : ψ = 0
    · exact Or.inl hψ
    · right
      have hnorm : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
      have h1 : wMeasure ψ = ‖ψ‖ * concurrence a ψ := by
        apply mul_left_cancel₀ hnorm
        linarith
      have hsq : ‖ψ‖ ^ 2 * concurrence a ψ ^ 2 - wMeasure ψ ^ 2 = 0 := by
        rw [h1]; ring
      rw [norm_sq_mul_concurrence_sq_sub_wMeasure_sq] at hsq
      linarith
  · rintro (rfl | htr)
    · simp
    · have hsub := norm_sq_mul_concurrence_sq_sub_wMeasure_sq a ψ
      rw [htr, mul_zero, sub_eq_zero] at hsub
      have hsq : (‖ψ‖ * wMeasure ψ) ^ 2 = (‖ψ‖ ^ 2 * concurrence a ψ) ^ 2 := by
        calc (‖ψ‖ * wMeasure ψ) ^ 2
            = ‖ψ‖ ^ 2 * wMeasure ψ ^ 2 := by ring
          _ = ‖ψ‖ ^ 2 * (‖ψ‖ ^ 2 * concurrence a ψ ^ 2) := by rw [← hsub]
          _ = (‖ψ‖ ^ 2 * concurrence a ψ) ^ 2 := by ring
      exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (wMeasure_nonneg _))
        (mul_nonneg (sq_nonneg _) (concurrence_nonneg a ψ))).mp hsq

/-- Sufficient condition for equality in $\|\psi\|\,\omega(\psi) \le \|\psi\|^2\,c_{a|bc}(\psi)$:
both complementary single-qubit reduced states are maximally mixed,
$\rho_b = \rho_c = \frac{\|\psi\|^2}{2}\mathbb{I}$. -/
theorem norm_mul_wMeasure_eq_norm_sq_mul_concurrence_of_reduced₁_eq_half_one {a : Fin 3}
    {ψ : ThreeQubitVec}
    (hb : reduced₁ (otherPair a).1 ψ = ((‖ψ‖ ^ 2 / 2 : ℝ) : ℂ) • 1)
    (hc : reduced₁ (otherPair a).2 ψ = ((‖ψ‖ ^ 2 / 2 : ℝ) : ℂ) • 1) :
    ‖ψ‖ * wMeasure ψ = ‖ψ‖ ^ 2 * concurrence a ψ := by
  refine (norm_mul_wMeasure_eq_norm_sq_mul_concurrence_iff a ψ).mpr (Or.inr ?_)
  have hdiff : diffOp a ψ = 0 := by
    ext p q
    simp [diffOp_apply, hb, hc, Matrix.one_apply]
  simp [hdiff]

/-! ### 3. Third Bound: $c_{a|bc}(\psi) \le \|\psi\|^2$ -/

/-- Exact spectral excess for the third ordering inequality:
$\|\psi\|^4 - c_{a|bc}(\psi)^2 = (\lambda_0(\rho_a) - \lambda_1(\rho_a))^2$. -/
theorem norm_pow_four_sub_concurrence_sq_eq (a : Fin 3) (ψ : ThreeQubitVec) :
    ‖ψ‖ ^ 4 - concurrence a ψ ^ 2 =
      (let e := (reduced₁_isHermitian a ψ).eigenvalues; (e 0 - e 1) ^ 2) := by
  let hA := reduced₁_isHermitian a ψ
  let e := hA.eigenvalues
  have hsum : e 0 + e 1 = ‖ψ‖ ^ 2 := by
    have htr : (reduced₁ a ψ).trace = (e 0 : ℂ) + (e 1 : ℂ) := by
      simpa [Fin.sum_univ_two] using hA.trace_eq_sum_eigenvalues
    rw [trace_reduced₁, ← norm_sq_eq_invI₀] at htr
    exact Complex.ofReal_injective (by simpa using htr.symm)
  have hprod : RCLike.re (reduced₁ a ψ).det = e 0 * e 1 := by
    have hdet : (reduced₁ a ψ).det = (e 0 : ℂ) * (e 1 : ℂ) := by
      simpa [Fin.prod_univ_two] using hA.det_eq_prod_eigenvalues
    rw [hdet, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  rw [concurrence_sq_eq_four_det, hprod, show ‖ψ‖ ^ 4 = (‖ψ‖ ^ 2) ^ 2 by ring, ← hsum]
  ring

/-- Third ordering inequality: $c_{a|bc}(\psi) \le \|\psi\|^2$. -/
theorem concurrence_le_norm_sq (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ ≤ ‖ψ‖ ^ 2 := by
  have hdiff := norm_pow_four_sub_concurrence_sq_eq a ψ
  have hsq : concurrence a ψ ^ 2 ≤ (‖ψ‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((reduced₁_isHermitian a ψ).eigenvalues 0 -
      (reduced₁_isHermitian a ψ).eigenvalues 1)]
  exact le_of_sq_le_sq hsq (sq_nonneg _)

/-- Equality characterization for $c_{a|bc}(\psi) \le \|\psi\|^2$: equality holds if and only if
$\rho_a = \frac{\|\psi\|^2}{2}\mathbb{I}$. -/
theorem concurrence_eq_norm_sq_iff (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ = ‖ψ‖ ^ 2 ↔
      reduced₁ a ψ = ((‖ψ‖ ^ 2 / 2 : ℝ) : ℂ) • 1 := by
  constructor
  · intro heq
    let hA := reduced₁_isHermitian a ψ
    let e := hA.eigenvalues
    have hsub : (e 0 - e 1) ^ 2 = 0 := by
      rw [← norm_pow_four_sub_concurrence_sq_eq a ψ, heq]; ring
    have he01 : e 0 = e 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
    have hsum : e 0 + e 1 = ‖ψ‖ ^ 2 := by
      have htr : (reduced₁ a ψ).trace = (e 0 : ℂ) + (e 1 : ℂ) := by
        simpa [Fin.sum_univ_two] using hA.trace_eq_sum_eigenvalues
      rw [trace_reduced₁, ← norm_sq_eq_invI₀] at htr
      exact Complex.ofReal_injective (by simpa using htr.symm)
    have he0 : e 0 = ‖ψ‖ ^ 2 / 2 := by linarith
    have he1 : e 1 = ‖ψ‖ ^ 2 / 2 := by linarith
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ e) =
        ((‖ψ‖ ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [he0, he1]
    have hspec := hA.spectral_theorem
    rw [hdiag, map_smul, map_one] at hspec
    exact hspec
  · intro hred
    have hnn : 0 ≤ concurrence a ψ := concurrence_nonneg a ψ
    rw [← Real.sqrt_sq hnn, concurrence_sq_eq_four_det, hred, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    have hsq : 4 * (‖ψ‖ ^ 2 / 2) ^ 2 = (‖ψ‖ ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (sq_nonneg _)]

/-! ### 4. Combined Result (ii) Entanglement Ordering Chains -/

/-- Unnormalized Result (ii) entanglement ordering `\eqref{eq:entorder.nn}`:
$0 \le \tau(\psi) \le \|\psi\|\,\omega(\psi) \le \|\psi\|^2\,c_{a|bc}(\psi) \le \|\psi\|^4$. -/
theorem entanglement_ordering_unnormalized (a : Fin 3) (ψ : ThreeQubitVec) :
    0 ≤ threeTangle ψ ∧ threeTangle ψ ≤ ‖ψ‖ * wMeasure ψ ∧
      ‖ψ‖ * wMeasure ψ ≤ ‖ψ‖ ^ 2 * concurrence a ψ ∧
      ‖ψ‖ ^ 2 * concurrence a ψ ≤ ‖ψ‖ ^ 4 := by
  refine ⟨threeTangle_nonneg ψ, threeTangle_le_norm_mul_wMeasure ψ,
    norm_mul_wMeasure_le_norm_sq_mul_concurrence a ψ, ?_⟩
  calc ‖ψ‖ ^ 2 * concurrence a ψ
      ≤ ‖ψ‖ ^ 2 * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (concurrence_le_norm_sq a ψ) (sq_nonneg _)
    _ = ‖ψ‖ ^ 4 := by ring

/-- Normalized Result (ii) entanglement ordering `\eqref{eq:entorder.n}`:
$0 \le \tau(\psi) \le \omega(\psi) \le c_{a|bc}(\psi) \le 1$. -/
theorem entanglement_ordering_normalized (a : Fin 3) {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    0 ≤ threeTangle ψ ∧ threeTangle ψ ≤ wMeasure ψ ∧
      wMeasure ψ ≤ concurrence a ψ ∧ concurrence a ψ ≤ 1 := by
  have hnorm : ‖ψ‖ = 1 := (QuantumInformation.isNormalizedState_iff ψ).mp hψ
  simpa [hnorm] using entanglement_ordering_unnormalized a ψ

/-! ### 5. Comparison with CKW (`\tau \le c_{a|bc}^2`) and Counterexample (`n\omega \not\le c^2`)
-/

private lemma threeTangle_le_concurrence_sq_zero (ψ : ThreeQubitVec) :
    threeTangle ψ ≤ concurrence 0 ψ ^ 2 := by
  let a0 := ψ.ofLp (idx₃ 0 0 0)
  let a1 := ψ.ofLp (idx₃ 0 0 1)
  let a2 := ψ.ofLp (idx₃ 0 1 0)
  let a3 := ψ.ofLp (idx₃ 0 1 1)
  let b0 := ψ.ofLp (idx₃ 1 0 0)
  let b1 := ψ.ofLp (idx₃ 1 0 1)
  let b2 := ψ.ofLp (idx₃ 1 1 0)
  let b3 := ψ.ofLp (idx₃ 1 1 1)
  let w01 := a0 * b1 - a1 * b0
  let w02 := a0 * b2 - a2 * b0
  let w03 := a0 * b3 - a3 * b0
  let w12 := a1 * b2 - a2 * b1
  let w13 := a1 * b3 - a3 * b1
  let w23 := a2 * b3 - a3 * b2
  have hdet_alg : cayleyHyperdet ψ =
      w03 ^ 2 + w12 ^ 2 - 2 * w01 * w23 - 2 * w02 * w13 := by
    rw [cayleyHyperdet_def]
    dsimp only [w01, w02, w03, w12, w13, w23, a0, a1, a2, a3, b0, b1, b2, b3]
    ring
  have hlagrange : (reduced₁ 0 ψ).det =
      w01 * star w01 + w02 * star w02 + w03 * star w03 +
        w12 * star w12 + w13 * star w13 + w23 * star w23 := by
    rw [Matrix.det_fin_two]
    simp only [reduced₁_zero_apply, Fin.sum_univ_two]
    dsimp only [w01, w02, w03, w12, w13, w23, a0, a1, a2, a3, b0, b1, b2, b3]
    simp only [star_sub, star_mul]
    ring
  have hre_z (z : ℂ) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re]
  have hre_det : RCLike.re (reduced₁ 0 ψ).det =
      ‖w01‖ ^ 2 + ‖w02‖ ^ 2 + ‖w03‖ ^ 2 + ‖w12‖ ^ 2 + ‖w13‖ ^ 2 + ‖w23‖ ^ 2 := by
    rw [hlagrange]
    simp only [map_add, hre_z]
  have hnorm_hyp : ‖cayleyHyperdet ψ‖ ≤ RCLike.re (reduced₁ 0 ψ).det := by
    rw [hdet_alg, hre_det]
    have h1 := norm_add_le (w03 ^ 2 + w12 ^ 2 + -(2 * w01 * w23)) (-(2 * w02 * w13))
    have h2 := norm_add_le (w03 ^ 2 + w12 ^ 2) (-(2 * w01 * w23))
    have h3 := norm_add_le (w03 ^ 2) (w12 ^ 2)
    simp only [norm_neg, norm_mul, norm_pow, Complex.norm_ofNat] at h1 h2 h3
    have h4 : 2 * ‖w01‖ * ‖w23‖ ≤ ‖w01‖ ^ 2 + ‖w23‖ ^ 2 := by
      simpa [mul_assoc] using two_mul_le_add_sq ‖w01‖ ‖w23‖
    have h5 : 2 * ‖w02‖ * ‖w13‖ ≤ ‖w02‖ ^ 2 + ‖w13‖ ^ 2 := by
      simpa [mul_assoc] using two_mul_le_add_sq ‖w02‖ ‖w13‖
    rw [sub_eq_add_neg, sub_eq_add_neg]
    linarith
  rw [threeTangle_eq_four_norm_hyperdet, concurrence_sq_eq_four_det]
  linarith

/-- Comparison with the Coffman--Kundu--Wootters equality: $\tau(\psi) \le c_{a|bc}(\psi)^2$ for
every three-qubit vector $\psi$ and every bipartition $a \in \{0, 1, 2\}$. -/
theorem threeTangle_le_concurrence_sq (a : Fin 3) (ψ : ThreeQubitVec) :
    threeTangle ψ ≤ concurrence a ψ ^ 2 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 a
  have h0 := threeTangle_le_concurrence_sq_zero (permAction π ψ)
  rw [threeTangle_permAction, concurrence_permAction_apply] at h0
  simpa [π] using h0

private def counterexVec : ThreeQubitVec :=
  (1 / 3 : ℂ) • ket₃ 0 0 0 + (2 / 3 : ℂ) • ket₃ 1 0 1 + (2 / 3 : ℂ) • ket₃ 1 1 0

private lemma counterexVec_idx (i j k : Fin 2) :
    counterexVec.ofLp (idx₃ i j k) =
      if i = 0 ∧ j = 0 ∧ k = 0 then (1 / 3 : ℂ)
      else if i = 1 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then (2 / 3 : ℂ)
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [counterexVec, ket₃_apply, funext_iff, Fin.forall_fin_succ]

private lemma counterexVec_isNormalized :
    QuantumInformation.IsNormalizedState counterexVec := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖counterexVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finThreeFinTwoEquiv]
    simp only [Fintype.sum_prod_type, finThreeFinTwoEquiv_apply, Fin.sum_univ_two,
      counterexVec_idx]
    norm_num
  nlinarith [norm_nonneg counterexVec]

private lemma counterexVec_wMeasure : wMeasure counterexVec = 16 / 27 := by
  have hsq : ‖cubicTensor counterexVec‖ ^ 2 = (8 / 27 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finThreeFinTwoEquiv]
    simp only [Fintype.sum_prod_type, finThreeFinTwoEquiv_apply, Fin.sum_univ_two,
      cubicTensor_compact_ord, quadTensor_zero_compact_ord, counterexVec_idx]
    norm_num
  have hnorm : ‖cubicTensor counterexVec‖ = 8 / 27 := by
    nlinarith [norm_nonneg (cubicTensor counterexVec)]
  rw [wMeasure_def, hnorm]
  norm_num

private lemma counterexVec_concurrence_zero_sq : concurrence 0 counterexVec ^ 2 = 32 / 81 := by
  rw [concurrence_sq_eq_four_det, Matrix.det_fin_two]
  simp only [reduced₁_zero_apply, Fin.sum_univ_two, counterexVec_idx]
  norm_num

/-- For every bipartition $a \in \{0, 1, 2\}$, there exists a normalized state vector $\psi$ with
$c_{a|bc}(\psi)^2 < \|\psi\|\,\omega(\psi)$. -/
theorem exists_isNormalizedState_concurrence_sq_lt_norm_mul_wMeasure (a : Fin 3) :
    ∃ ψ : ThreeQubitVec, QuantumInformation.IsNormalizedState ψ ∧
      concurrence a ψ ^ 2 < ‖ψ‖ * wMeasure ψ := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 a
  refine ⟨permAction π counterexVec, ?_, ?_⟩
  · rw [QuantumInformation.isNormalizedState_iff, norm_permAction]
    exact (QuantumInformation.isNormalizedState_iff counterexVec).mp counterexVec_isNormalized
  · rw [norm_permAction, wMeasure_permAction, concurrence_permAction_apply,
      show π⁻¹ a = 0 by simp [π],
      (QuantumInformation.isNormalizedState_iff counterexVec).mp counterexVec_isNormalized,
      counterexVec_concurrence_zero_sq, counterexVec_wMeasure]
    norm_num

/-- Counterexample showing $\|\psi\|\,\omega(\psi) \not\le c_{a|bc}(\psi)^2$ even for normalized
state vectors (`3qbW.tex:655`). -/
theorem not_norm_mul_wMeasure_le_concurrence_sq :
    ∃ (a : Fin 3) (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ ∧
      concurrence a ψ ^ 2 < ‖ψ‖ * wMeasure ψ :=
  ⟨0, exists_isNormalizedState_concurrence_sq_lt_norm_mul_wMeasure 0⟩

end Papers.arxiv_2511_07617

end

end
