module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.LaxPair

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Characterization of Traveling Rational Half-Wave Maps Solutions

Formalization under standard Lean axioms of Section 5.1–5.2 and Appendix D of Gaspard Ohlmann,
"Scattering of Rational Solutions to the Half-Wave Maps Equation" (`arXiv:2502.08604`):
1. Traveling-pole `(PT)`, completely traveling `(CT)`, and local `(H1)`, `(H2)` conditions.
2. Positive-definite Cauchy Gram matrix `cauchyGram`, nilpotent cancellation
   (`nilpotent_eq_zero_of_hermitian_gram`), and real diagonalization of `laxL hsol t`
   (`exists_real_diag_laxL`).
3. Cyclic equivalence of `(PT)`, `(CT)`, `L(t) = v I_N`, and `L(t₀) = v I_N`, together with the
   local characterization `lemma_H1_H2_imp_PT`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open Filter Topology Finset
open scoped Matrix ComplexConjugate

section TravelingDefs

variable {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}

/-! ### 1. Traveling-Wave Conditions `(PT)`, `(CT)`, `(H1)`, and `(H2)` -/

/-- A rational HWM solution has traveling poles `(PT)` at velocity `v` if
`X(t) = X(0) + t v I_N` for all `t : ℝ`. -/
def IsPolesTraveling (_hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) : Prop :=
  ∀ t : ℝ, laxX x t = laxX x 0 + ((t * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem isPolesTraveling_def (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) :
    IsPolesTraveling hsol v ↔
      ∀ t : ℝ, laxX x t = laxX x 0 + ((t * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  exact Iff.rfl

theorem isPolesTraveling_iff_poles_eq (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) :
    IsPolesTraveling hsol v ↔ ∀ t : ℝ, ∀ j : Fin N, x t j = x 0 j + ((v * t : ℝ) : ℂ) := by
  rw [isPolesTraveling_def]
  constructor
  · intro h t j
    have hjj := congr_fun (congr_fun (h t) j) j
    simpa [laxX_def, mul_comm v t] using hjj
  · intro h t; ext j k
    by_cases hjk : j = k
    · subst hjk; simp [laxX_def, h t j, mul_comm t v]
    · simp [laxX_def, Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]

/-- A rational HWM solution is completely traveling `(CT)` at velocity `v` if the poles travel at
velocity `v` and the Lax matrices `L(t)`, `B(t)`, `S(t)` are time-independent. -/
def IsCompletelyTraveling (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) : Prop :=
  IsPolesTraveling hsol v ∧ (∀ t : ℝ, laxL hsol t = laxL hsol 0) ∧
    (∀ t : ℝ, laxB hsol t = laxB hsol 0) ∧ (∀ t : ℝ, laxS hsol t = laxS hsol 0)

theorem isCompletelyTraveling_def (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) :
    IsCompletelyTraveling hsol v ↔
      IsPolesTraveling hsol v ∧ (∀ t : ℝ, laxL hsol t = laxL hsol 0) ∧
        (∀ t : ℝ, laxB hsol t = laxB hsol 0) ∧ (∀ t : ℝ, laxS hsol t = laxS hsol 0) := by
  exact Iff.rfl

private lemma forall_eq_zero_iff_hasEntryDerivAt_zero {m n : Type*}
    (F : ℝ → Matrix m n ℂ) :
    (∀ t : ℝ, F t = F 0) ↔ ∀ t : ℝ, Matrix.HasEntryDerivAt F 0 t := by
  constructor
  · intro h t
    have hfun : F = fun _ ↦ F 0 := funext h
    rw [hfun]; exact Matrix.HasEntryDerivAt.const (F 0) t
  · intro h t; ext i j
    exact is_const_of_deriv_eq_zero (fun τ ↦ ((h τ).apply i j).differentiableAt)
      (fun τ ↦ ((h τ).apply i j).deriv) t 0

theorem isCompletelyTraveling_iff_deriv_zero (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) :
    IsCompletelyTraveling hsol v ↔
      IsPolesTraveling hsol v ∧
        (∀ t : ℝ, Matrix.HasEntryDerivAt (laxL hsol) 0 t) ∧
        (∀ t : ℝ, Matrix.HasEntryDerivAt (laxB hsol) 0 t) ∧
        (∀ t : ℝ, Matrix.HasEntryDerivAt (laxS hsol) 0 t) := by
  rw [isCompletelyTraveling_def, forall_eq_zero_iff_hasEntryDerivAt_zero (laxL hsol),
    forall_eq_zero_iff_hasEntryDerivAt_zero (laxB hsol),
    forall_eq_zero_iff_hasEntryDerivAt_zero (laxS hsol)]

/-- Local similarity condition `(H1)` at time `t`: for every `α : ℝ`, `X(t) + α [B(t), X(t)]` is
similar to `X(t)`. -/
def PropH1 (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Prop :=
  ∀ α : ℝ, ∃ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P ∧
    laxX x t + (α : ℂ) • (laxB hsol t * laxX x t - laxX x t * laxB hsol t) =
      P * laxX x t * P⁻¹

theorem propH1_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    PropH1 hsol t ↔ ∀ α : ℝ, ∃ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P ∧
      laxX x t + (α : ℂ) • (laxB hsol t * laxX x t - laxX x t * laxB hsol t) =
        P * laxX x t * P⁻¹ := by
  exact Iff.rfl

/-- Local equal-velocity condition `(H2)` at time `t`: all poles share a single real velocity
`v : ℝ`. -/
def PropH2 (_hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Prop :=
  ∃ v : ℝ, ∀ j : Fin N, poleVelocity m₀ (s t) (x t) j = (v : ℂ)

theorem propH2_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    PropH2 hsol t ↔ ∃ v : ℝ, ∀ j : Fin N, poleVelocity m₀ (s t) (x t) j = (v : ℂ) := by
  exact Iff.rfl

end TravelingDefs

/-! ### 2. Cauchy Gram Matrix `G`, Nilpotent Cancellation, & Real Diagonalization of `L(t)` -/

section CauchyGramAndSpectrum

variable {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}

/-- Positive-definite Cauchy Gram matrix
`G_{jk}(t) = (i / (x_k(t) - \bar{x}_j(t))) \langle e_j(t), e_k(t) \rangle`. -/
def cauchyGram (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (Complex.I / (x t k - conj (x t j))) *
    dotProduct (star (halfSpinE hsol t j)) (halfSpinE hsol t k)

theorem cauchyGram_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    cauchyGram hsol t = Matrix.of fun j k ↦ (Complex.I / (x t k - conj (x t j))) *
      dotProduct (star (halfSpinE hsol t j)) (halfSpinE hsol t k) := by
  rfl

@[simp] theorem cauchyGram_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    cauchyGram hsol t j k = (Complex.I / (x t k - conj (x t j))) *
      dotProduct (star (halfSpinE hsol t j)) (halfSpinE hsol t k) := by
  rfl

private lemma cauchy_hermitian_pos_aux : ∀ {n : ℕ} {p : Fin n → ℂ}, (∀ j, 0 < (p j).im) →
    Function.Injective p → ∀ d : Fin n → ℂ,
    0 ≤ (∑ j, ∑ k, conj (d j) * (Complex.I / (p k - conj (p j))) * d k).re ∧
    ((∑ j, ∑ k, conj (d j) * (Complex.I / (p k - conj (p j))) * d k).re = 0 → d = 0)
  | 0, _, _, _, d => ⟨by simp, fun _ ↦ Subsingleton.elim d 0⟩
  | n + 1, p, him, hinj, d => by
    have hne_conj : ∀ j k, p j ≠ conj (p k) := fun j k h ↦ by
      have := congr_arg Complex.im h; simp at this; linarith [him j, him k]
    let y : ℝ := (p 0).im; have hy : 0 < y := him 0
    let b k := (p k - p 0) / (p k - conj (p 0))
    let S := ∑ k, d k * (Complex.I / (p k - conj (p 0)))
    let K := ∑ j, ∑ k, conj (d j) * (Complex.I / (p k - conj (p j))) * d k
    let Q := ∑ j : Fin n, ∑ k : Fin n, conj (b j.succ * d j.succ) *
      (Complex.I / (p k.succ - conj (p j.succ))) * (b k.succ * d k.succ)
    have hsplit : K = ((2 * y * ‖S‖ ^ 2 : ℝ) : ℂ) + Q := by
      rw [Complex.ofReal_mul, show ((2 * y : ℝ) : ℂ) = -Complex.I * (p 0 - conj (p 0)) by
          apply Complex.ext <;> simp [y]; ring, Complex.ofReal_pow, ← Complex.conj_mul',
        show Q = ∑ j, ∑ k, conj (b j * d j) * (Complex.I / (p k - conj (p j))) * (b k * d k) by
          simp only [Q, Fin.sum_univ_succ, b, sub_self, zero_div, zero_mul, map_zero, zero_add,
            mul_zero, sum_const_zero]]
      simp only [S, map_sum, mul_sum, sum_mul]; rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ by
        rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        have := sub_ne_zero.mpr (hne_conj k j); have := sub_ne_zero.mpr (hne_conj 0 j)
        have := sub_ne_zero.mpr (hne_conj k 0); have := sub_ne_zero.mpr (hne_conj 0 j).symm
        simp only [b, map_mul, map_div₀, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; field_simp; ring_nf; simp only [Complex.I_sq]; ring
    obtain ⟨hQnn, hQ0⟩ := cauchy_hermitian_pos_aux (fun j ↦ him j.succ)
      (fun _ _ h ↦ Fin.succ_injective _ (hinj h)) (fun j ↦ b j.succ * d j.succ)
    have hre : K.re = 2 * y * ‖S‖ ^ 2 + Q.re := by rw [hsplit, Complex.add_re, Complex.ofReal_re]
    refine ⟨by change 0 ≤ K.re; rw [hre]; nlinarith [sq_nonneg ‖S‖], fun h0 ↦ ?_⟩
    change K.re = 0 at h0; rw [hre] at h0
    have hS0 : S = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖S‖]))
    have hdsucc : ∀ k : Fin n, d k.succ = 0 := fun k ↦ (mul_eq_zero.mp
      (congr_fun (hQ0 (by nlinarith [sq_nonneg ‖S‖])) k)).resolve_left <| div_ne_zero
      (sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero k (hinj h)) (sub_ne_zero.mpr (hne_conj k.succ 0))
    refine funext (Fin.cases ?_ hdsucc)
    simp only [S, Fin.sum_univ_succ, hdsucc, zero_mul, sum_const_zero, add_zero] at hS0
    exact (mul_eq_zero.mp hS0).resolve_right
      (div_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (hne_conj 0 0)))

private lemma cauchyKernel_conj (p : Fin N → ℂ) (j k : Fin N) :
    conj (Complex.I / (p j - conj (p k))) = Complex.I / (p k - conj (p j)) := by
  simp only [map_div₀, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [show conj (p j) - p k = -(p k - conj (p j)) by ring, div_neg, neg_div, neg_neg]

theorem cauchyGram_isHermitian (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (cauchyGram hsol t).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, cauchyGram_apply, Complex.star_def, map_mul,
    cauchyKernel_conj]
  congr 1
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem cauchyGram_pos (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    ∀ c : Fin N → ℂ, c ≠ 0 → 0 < (dotProduct (star c) (cauchyGram hsol t *ᵥ c)).re := by
  intro c hc_ne
  obtain ⟨-, him, hinj, -, -⟩ := hsol.constraints t trivial
  let u := halfSpinE hsol t
  let κ j k := Complex.I / (x t k - conj (x t j))
  have hsum : dotProduct (star c) (cauchyGram hsol t *ᵥ c) =
      ∑ r : Fin 2, ∑ j, ∑ k, conj (c j * u j r) * κ j k * (c k * u k r) := by
    simp only [dotProduct, Matrix.mulVec, cauchyGram_apply, Pi.star_apply, Complex.star_def,
      mul_sum, Fin.sum_univ_two, map_mul]
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by dsimp only [u, κ]; ring
  obtain ⟨h0nn, h0z⟩ := cauchy_hermitian_pos_aux him hinj (fun k ↦ c k * u k 0)
  obtain ⟨h1nn, h1z⟩ := cauchy_hermitian_pos_aux him hinj (fun k ↦ c k * u k 1)
  have hnn : 0 ≤ (dotProduct (star c) (cauchyGram hsol t *ᵥ c)).re := by
    rw [hsum, Fin.sum_univ_two, Complex.add_re]; linarith
  refine lt_of_le_of_ne hnn fun h0 ↦ hc_ne (funext fun k ↦ ?_)
  have hre0 : (∑ j, ∑ k, conj (c j * u j 0) * κ j k * (c k * u k 0)).re +
      (∑ j, ∑ k, conj (c j * u j 1) * κ j k * (c k * u k 1)).re = 0 := by
    rw [hsum, Fin.sum_univ_two, Complex.add_re] at h0; exact h0.symm
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin 2, u k r₀ ≠ 0 := by
    by_contra h; push Not at h; exact halfSpinE_ne_zero hsol t k (funext h)
  refine (mul_eq_zero.mp ?_).resolve_right hr₀
  fin_cases r₀
  · exact congr_fun (h0z (by linarith)) k
  · exact congr_fun (h1z (by linarith)) k

theorem cauchyGram_mul_laxL_isHermitian (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (cauchyGram hsol t * laxL hsol t).IsHermitian := by
  obtain ⟨-, him, hinj, hss, hsb⟩ := hsol.constraints t trivial
  have hne_conj : ∀ j k, x t j ≠ conj (x t k) := fun j k h ↦ by
    have := congr_arg Complex.im h; simp at this; linarith [him j, him k]
  let u := halfSpinE hsol t; let w := halfSpinXi hsol t
  let A j := pauliC (s t j); let B j := matrixFieldAt m₀ A (x t) j
  let v j := poleVelocity m₀ (s t) (x t) j; let L := laxL hsol t
  let G := cauchyGram hsol t; let κ j k := Complex.I / (x t k - conj (x t j))
  have hA_eq : ∀ j, A j = Matrix.vecMulVec (u j) (w j) :=
    fun j ↦ (halfSpinE_mul_halfSpinXi hsol t j).symm
  have hAmulVec : ∀ (m : Fin N) (z : Fin 2 → ℂ), A m *ᵥ z = (dotProduct (w m) z) • u m :=
    fun m z ↦ funext fun r ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA_eq m, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]; ring
  have hBu : ∀ k, B k *ᵥ u k = -(v k • u k) := fun k ↦ by
    have hBA : B k * A k = -(v k • A k) := by
      rw [poleVelocity_smul_pauliC_eq_mul (hss k) (hsol.spin_ne_zero t trivial k) (hsb k)]
      exact eq_neg_of_add_eq_zero_right <| by
        change pauliC (s t k) * matrixFieldAt m₀ (fun j ↦ pauliC (s t j)) (x t) k +
          matrixFieldAt m₀ (fun j ↦ pauliC (s t j)) (x t) k * pauliC (s t k) = 0
        rw [← pauliC_spinFieldAt, show pauliC (s t k) * pauliC (spinFieldAt m₀ (s t) (x t) k) +
            pauliC (spinFieldAt m₀ (s t) (x t) k) * pauliC (s t k) =
            (2 * dotProduct (s t k) (spinFieldAt m₀ (s t) (x t) k)) • 1 by
          rw [pauliC_mul_pauliC, pauliC_mul_pauliC, dotProduct_comm _ (s t k),
            ← cross_anticomm (s t k), map_neg, smul_neg]
          ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
          ring, hsb k, mul_zero, zero_smul]
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, w k c₀ ≠ 0 := by
      by_contra h; push Not at h; exact halfSpinXi_ne_zero hsol t k (funext h)
    ext r; have hrc := congr_fun (congr_fun hBA r) c₀
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_two,
      smul_eq_mul, hA_eq k, Matrix.vecMulVec_apply] at hrc
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]; exact mul_right_cancel₀ hc₀ (by linear_combination hrc)
  have hGL_entry : ∀ j k : Fin N, (G * L) j k = κ j k * dotProduct (star (u j))
      ((-TauCeti.pauli m₀ - ∑ m : Fin N, ((x t k - conj (x t m))⁻¹) • (A m)ᴴ -
        ∑ m : Fin N, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k) := fun j k ↦ by
    rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ k),
      show G j k * L k k = κ j k * dotProduct (star (u j)) (-(B k *ᵥ u k)) by
        simp only [G, L, cauchyGram_apply, laxL_apply, ↓reduceIte, hBu k, neg_neg, dotProduct_smul,
          smul_eq_mul]; ring,
      show ∑ m ∈ univ.erase k, G j m * L m k = κ j k * dotProduct (star (u j))
          (((∑ m ∈ univ.erase k, ((x t k - x t m)⁻¹) • A m) -
            ∑ m : Fin N, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k) by
        rw [Matrix.sub_mulVec, show (∑ m : Fin N, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k =
            (∑ m ∈ univ.erase k, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k by
          rw [← add_sum_erase _ _ (mem_univ k), Matrix.add_mulVec, Matrix.smul_mulVec, hAmulVec,
            halfSpinXi_dot_self hsol t k, zero_smul, smul_zero, zero_add],
          ← Matrix.sub_mulVec, ← sum_sub_distrib, Matrix.sum_mulVec, dotProduct_sum, mul_sum]
        refine sum_congr rfl fun m hm ↦ ?_; have hmk := ne_of_mem_erase hm
        have := sub_ne_zero.mpr (hne_conj m j); have := sub_ne_zero.mpr (hne_conj k j)
        have := sub_ne_zero.mpr (hne_conj m j).symm
        have : x t k - x t m ≠ 0 := sub_ne_zero.mpr fun h ↦ hmk (hinj h).symm
        have : x t m - x t k ≠ 0 := sub_ne_zero.mpr fun h ↦ hmk (hinj h)
        simp only [G, L, cauchyGram_apply, κ, laxL_apply, hmk, ↓reduceIte, Matrix.sub_mulVec,
          Matrix.smul_mulVec, hAmulVec m (u k), dotProduct_sub, dotProduct_smul, smul_eq_mul]
        field_simp; ring,
      ← mul_add, ← dotProduct_add, ← Matrix.neg_mulVec, ← Matrix.add_mulVec]
    congr 2; congr 1; simp only [B, matrixFieldAt_def]; abel
  ext j k; rw [Matrix.conjTranspose_apply, Complex.star_def, hGL_entry k j, hGL_entry j k,
    map_mul, cauchyKernel_conj (x t) j k, show ∀ (M : Matrix (Fin 2) (Fin 2) ℂ)
      (a b : Fin 2 → ℂ), conj (dotProduct (star a) (M *ᵥ b)) =
        dotProduct (star b) (Mᴴ *ᵥ a) from fun M a b ↦ by
      simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring]
  congr 2; congr 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli m₀).eq,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, map_inv₀, map_sub,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; abel

private lemma dotProduct_star_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (w v : n → ℂ) : dotProduct (star (A *ᵥ w)) v = dotProduct (star w) (Aᴴ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
    sum_mul, mul_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nilpotent cancellation with respect to a strictly positive-definite Hermitian Gram matrix `G`:
if `G` is Hermitian positive definite, `G * M` is Hermitian, and `M ^ k = 0` (`1 ≤ k`), then
`M = 0`. -/
theorem nilpotent_eq_zero_of_hermitian_gram {n : Type*} [Fintype n] [DecidableEq n]
    {G M : Matrix n n ℂ} (hG : G.IsHermitian)
    (hG_pos : ∀ c : n → ℂ, c ≠ 0 → 0 < (dotProduct (star c) (G *ᵥ c)).re)
    (hGM : (G * M).IsHermitian) {k : ℕ} (hk : 1 ≤ k) (hM : M ^ k = 0) : M = 0 := by
  have hswap1 : G * M = Mᴴ * G := by
    calc G * M = (G * M)ᴴ := hGM.eq.symm
      _ = Mᴴ * Gᴴ := Matrix.conjTranspose_mul G M
      _ = Mᴴ * G := by rw [hG.eq]
  have hswap : ∀ r : ℕ, G * M ^ r = (Mᴴ) ^ r * G := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hswap1,
        ← Matrix.mul_assoc]
  have hhalf : ∀ r : ℕ, M ^ (2 * r) = 0 → M ^ r = 0 := fun r hr ↦ by
    have hvec : ∀ w : n → ℂ, M ^ r *ᵥ w = 0 := fun w ↦ by
      by_contra hne
      have hpos := hG_pos (M ^ r *ᵥ w) hne
      have h0 : dotProduct (star (M ^ r *ᵥ w)) (G *ᵥ (M ^ r *ᵥ w)) = 0 := by
        rw [dotProduct_star_mulVec, Matrix.conjTranspose_pow, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← hswap r, Matrix.mul_assoc, ← pow_add,
          ← two_mul, hr, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero]
      rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    ext i j; simpa [Matrix.mulVec_single_one] using congr_fun (hvec (Pi.single j 1)) i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simpa using hM
    · rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr1 : 1 ≤ r := by omega
        have hrl : r < r + r := by omega
        exact ih r hrl hr1 (hhalf r (by simpa [two_mul] using hM))
      · have hr1 : 1 ≤ r + 1 := by omega
        have hrl : r + 1 < 2 * r + 1 := by omega
        have h2r : M ^ (2 * (r + 1)) = 0 := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, pow_succ, hM, Matrix.zero_mul]
        exact ih (r + 1) hrl hr1 (hhalf (r + 1) h2r)

/-- Real diagonalization of any matrix `M` satisfying `(G * M).IsHermitian` for a positive-definite
Hermitian Gram matrix `G`. -/
theorem exists_real_diag_of_hermitian_gram {n : Type*} [Fintype n] [DecidableEq n]
    {G M : Matrix n n ℂ} (hG : G.IsHermitian)
    (hG_pos : ∀ c : n → ℂ, c ≠ 0 → 0 < (dotProduct (star c) (G *ᵥ c)).re)
    (hGM : (G * M).IsHermitian) :
    ∃ (lam : n → ℝ) (P : Matrix n n ℂ),
      IsUnit P ∧ M = P * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * P⁻¹ := by
  let U : Matrix n n ℂ := hG.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  let d : n → ℝ := hG.eigenvalues
  have hd_pos : ∀ j : n, 0 < d j := fun j ↦ by
    have hv := hG_pos (⇑(hG.eigenvectorBasis j))
      ((WithLp.ofLp_eq_zero 2).ne.2 (hG.eigenvectorBasis.orthonormal.ne_zero j))
    simpa [d, hG.eigenvalues_eq j] using hv
  have hG_spec : G = U * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Uᴴ := by
    have hs := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let D_pos : Matrix n n ℂ := Matrix.diagonal (fun j ↦ (Real.sqrt (d j) : ℂ))
  let D_inv : Matrix n n ℂ := Matrix.diagonal (fun j ↦ ((Real.sqrt (d j))⁻¹ : ℂ))
  let S_pos : Matrix n n ℂ := U * D_pos * Uᴴ
  let S_inv : Matrix n n ℂ := U * D_inv * Uᴴ
  have hD_mul : D_pos * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos i)).ne')]
    · simp [hij]
  have hD_inv_mul : D_inv * D_pos = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos i)).ne')]
    · simp [hij]
  have hD_sq : D_pos * D_pos = Matrix.diagonal (fun j ↦ (d j : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_pos i).le]
    · simp [hij]
  have hS_mul : S_pos * S_inv = 1 := by
    calc S_pos * S_inv
        = U * (D_pos * (Uᴴ * U) * D_inv) * Uᴴ := by simp only [S_pos, S_inv, Matrix.mul_assoc]
      _ = 1 := by rw [hUhU, Matrix.mul_one, hD_mul, Matrix.mul_one, hUU]
  have hS_inv_mul : S_inv * S_pos = 1 := by
    calc S_inv * S_pos
        = U * (D_inv * (Uᴴ * U) * D_pos) * Uᴴ := by simp only [S_pos, S_inv, Matrix.mul_assoc]
      _ = 1 := by rw [hUhU, Matrix.mul_one, hD_inv_mul, Matrix.mul_one, hUU]
  have hS_sq : S_pos * S_pos = G := by
    calc S_pos * S_pos
        = U * (D_pos * (Uᴴ * U) * D_pos) * Uᴴ := by simp only [S_pos, Matrix.mul_assoc]
      _ = G := by rw [hUhU, Matrix.mul_one, hD_sq, hG_spec]
  have hS_inv_herm : S_inv.IsHermitian := by
    change S_invᴴ = S_inv
    simp only [S_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, D_inv,
      Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      Matrix.mul_assoc]
  let H : Matrix n n ℂ := S_inv * (G * M) * S_inv
  have hH_herm : H.IsHermitian := by
    calc Hᴴ = S_invᴴ * (G * M)ᴴ * S_invᴴ := by
          simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = H := by rw [hS_inv_herm.eq, hGM.eq]
  have hH_eq : H = S_pos * M * S_inv := by
    dsimp only [H]
    calc S_inv * (G * M) * S_inv
        = S_inv * ((S_pos * S_pos) * M) * S_inv := by rw [← hS_sq]
      _ = (S_inv * S_pos) * S_pos * M * S_inv := by simp only [Matrix.mul_assoc]
      _ = S_pos * M * S_inv := by rw [hS_inv_mul, Matrix.one_mul]
  let W : Matrix n n ℂ := hH_herm.eigenvectorUnitary
  have hWW : W * Wᴴ = 1 := Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hWhW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  let lamH : n → ℝ := hH_herm.eigenvalues
  have hH_spec : H = W * Matrix.diagonal (fun j ↦ (lamH j : ℂ)) * Wᴴ := by
    have hs := hH_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let P : Matrix n n ℂ := S_inv * W
  let Q : Matrix n n ℂ := Wᴴ * S_pos
  have hPQ : P * Q = 1 := by
    calc P * Q = S_inv * (W * Wᴴ) * S_pos := by simp only [P, Q, Matrix.mul_assoc]
      _ = 1 := by rw [hWW, Matrix.mul_one, hS_inv_mul]
  have hQP : Q * P = 1 := by
    calc Q * P = Wᴴ * (S_pos * S_inv) * W := by simp only [P, Q, Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul, Matrix.mul_one, hWhW]
  have hP_unit : IsUnit P := isUnit_iff_exists.mpr ⟨Q, hPQ, hQP⟩
  have hP_inv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  refine ⟨lamH, P, hP_unit, ?_⟩
  rw [hP_inv]
  calc M = (S_inv * S_pos) * M * (S_inv * S_pos) := by
        rw [hS_inv_mul, Matrix.one_mul, Matrix.mul_one]
    _ = S_inv * H * S_pos := by rw [hH_eq]; simp only [Matrix.mul_assoc]
    _ = P * Matrix.diagonal (fun j ↦ (lamH j : ℂ)) * Q := by
      rw [hH_spec]; simp only [P, Q, Matrix.mul_assoc]

/-- Real diagonalization of `laxL hsol t` for every global rational HWM solution and time `t`. -/
theorem exists_real_diag_laxL (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    ∃ (lam : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ),
      IsUnit P ∧ laxL hsol t = P * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * P⁻¹ :=
  exists_real_diag_of_hermitian_gram (cauchyGram_isHermitian hsol t)
    (cauchyGram_pos hsol t) (cauchyGram_mul_laxL_isHermitian hsol t)

end CauchyGramAndSpectrum

/-! ### 3. Section 5.1–5.2 & Appendix D Diagonal Characterizations -/

section DiagonalCharacterizations

variable {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}

private lemma isHermitian_laxL_sub_real_smul (hsol : IsRationalHWMSolution N m₀ s x)
    (t : ℝ) (v : ℝ) : (cauchyGram hsol t * (laxL hsol t - (v : ℂ) • 1)).IsHermitian := by
  change (cauchyGram hsol t * (laxL hsol t - (v : ℂ) • 1))ᴴ = _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (cauchyGram_mul_laxL_isHermitian hsol t).eq, (cauchyGram_isHermitian hsol t).eq]

/-- If `charpoly (L(0)) = (X - v)^N` with `v : ℝ`, then `L(0) = v I_N`. -/
theorem laxL_eq_smul_one_of_charpoly (hsol : IsRationalHWMSolution N m₀ s x) {v : ℝ}
    (hchi : (laxL hsol 0).charpoly = (Polynomial.X - Polynomial.C (v : ℂ)) ^ N) :
    laxL hsol 0 = (v : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hch := Matrix.aeval_self_charpoly (laxL hsol 0)
    rw [hchi, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hch
    exact sub_eq_zero.mp (nilpotent_eq_zero_of_hermitian_gram (cauchyGram_isHermitian hsol 0)
      (cauchyGram_pos hsol 0) (isHermitian_laxL_sub_real_smul hsol 0 v) hN hch)

/-- Forward characterization: if `L(t₀) = v I_N` at some `t₀`, then `L(t) = v I_N`,
`B(t) = 0`, `S(t) = 0`, `\dot{X}(t) = v I_N`, spins are constant, and `hsol` is `(CT)`. -/
theorem lemma_LCT_forward (hsol : IsRationalHWMSolution N m₀ s x) {t₀ : ℝ} {v : ℝ}
    (hL₀ : laxL hsol t₀ = (v : ℂ) • 1) :
    (∀ t : ℝ, laxL hsol t = (v : ℂ) • 1 ∧ laxB hsol t = 0 ∧ laxS hsol t = 0 ∧
      Matrix.HasEntryDerivAt (laxX x) ((v : ℂ) • 1) t ∧ ∀ j : Fin N, s t j = s 0 j) ∧
      IsCompletelyTraveling hsol v := by
  have hu₀ := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_laxU hsol t₀)
  have hL_zero : laxL hsol 0 = (v : ℂ) • 1 := by
    have hconj := laxL_eq_conj hsol t₀
    rw [hL₀] at hconj
    calc laxL hsol 0
        = (laxU hsol t₀)⁻¹ * (laxU hsol t₀ * laxL hsol 0 * (laxU hsol t₀)⁻¹) *
            laxU hsol t₀ := by
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀, Matrix.one_mul]
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀, Matrix.mul_one]
      _ = (laxU hsol t₀)⁻¹ * ((v : ℂ) • 1) * laxU hsol t₀ := by rw [← hconj]
      _ = (v : ℂ) • 1 := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu₀]
  have hL_all : ∀ t : ℝ, laxL hsol t = (v : ℂ) • 1 := fun t ↦ by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_laxU hsol t)
    rw [laxL_eq_conj hsol t, hL_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hu]
  have hdot_zero : ∀ (t : ℝ) {j k : Fin N}, j ≠ k →
      dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) = 0 := fun t {j k} hjk ↦ by
    have hjk_eq := congr_fun (congr_fun (hL_all t) j) k
    simp only [laxL_apply, hjk, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hjk,
      smul_eq_mul, mul_zero, div_eq_zero_iff, neg_eq_zero] at hjk_eq
    exact hjk_eq.resolve_right (sub_ne_zero.mpr fun h ↦ hjk ((hsol.constraints t trivial).2.2.1 h))
  have hB_all : ∀ t : ℝ, laxB hsol t = 0 := fun t ↦ by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [laxB_apply]
    · simp [laxB_apply, hjk, hdot_zero t hjk]
  have hS_all : ∀ t : ℝ, laxS hsol t = 0 := fun t ↦ by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [laxS_apply]
    · simp [laxS_apply, hjk, hdot_zero t hjk]
  have hX_deriv : ∀ t : ℝ, Matrix.HasEntryDerivAt (laxX x) ((v : ℂ) • 1) t := fun t ↦ by
    refine (hasEntryDerivAt_laxX hsol t).congr_deriv ?_
    rw [hL_all t, hB_all t, Matrix.zero_mul, Matrix.mul_zero, sub_self, add_zero]
  have hpole_vel : ∀ t : ℝ, ∀ j : Fin N, poleVelocity m₀ (s t) (x t) j = (v : ℂ) := fun t j ↦ by
    have hjj := congr_fun (congr_fun (hL_all t) j) j
    simpa [laxL_apply] using hjj
  have hs_const : ∀ t : ℝ, ∀ j : Fin N, s t j = s 0 j := fun t j ↦ by
    have hds_zero : ∀ τ : ℝ, spinODERhs (s τ) (x τ) j = 0 := fun τ ↦ by
      apply pauliC_injective
      rw [pauliC_spinODERhs, map_zero]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun k hk ↦ ?_)
      have hkj : k ≠ j := ne_of_mem_erase hk
      have hmul_zero : ∀ a b : Fin N, a ≠ b → pauliC (s τ a) * pauliC (s τ b) = 0 := by
        intro a b hab
        rw [← halfSpinE_mul_halfSpinXi hsol τ a, ← halfSpinE_mul_halfSpinXi hsol τ b]
        ext p q
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_two]
        have hdot : dotProduct (halfSpinXi hsol τ a) (halfSpinE hsol τ b) = 0 := hdot_zero τ hab
        calc (halfSpinE hsol τ a p * halfSpinXi hsol τ a 0) *
              (halfSpinE hsol τ b 0 * halfSpinXi hsol τ b q) +
              (halfSpinE hsol τ a p * halfSpinXi hsol τ a 1) *
              (halfSpinE hsol τ b 1 * halfSpinXi hsol τ b q)
            = halfSpinE hsol τ a p * (dotProduct (halfSpinXi hsol τ a) (halfSpinE hsol τ b)) *
                halfSpinXi hsol τ b q := by
                simp only [dotProduct, Fin.sum_univ_two]; ring
          _ = 0 := by rw [hdot, mul_zero, zero_mul]
      rw [hmul_zero j k hkj.symm, hmul_zero k j hkj, sub_self, smul_zero]
    exact is_const_of_deriv_eq_zero
      (fun τ ↦ (hsol.hasDerivAt_spin τ j).differentiableAt)
      (fun τ ↦ by rw [(hsol.hasDerivAt_spin τ j).deriv, hds_zero τ]) t 0
  have hPT : IsPolesTraveling hsol v := (isPolesTraveling_iff_poles_eq hsol v).mpr fun t j ↦ by
    have hdiff : ∀ τ : ℝ, HasDerivAt (fun u ↦ x u j - ((v * u : ℝ) : ℂ)) 0 τ := fun τ ↦ by
      have h1 := hsol.hasDerivAt_pole τ j
      rw [hpole_vel τ j] at h1
      have h2 : HasDerivAt (fun u : ℝ ↦ ((v * u : ℝ) : ℂ)) (v : ℂ) τ := by
        simpa [Function.comp_def] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
            (((hasDerivAt_id τ).const_mul v).congr_deriv (mul_one v))
      exact (h1.fun_sub h2).congr_deriv (sub_self _)
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hdiff τ).differentiableAt)
      (fun τ ↦ (hdiff τ).deriv) t 0
    simp only [mul_zero, Complex.ofReal_zero, sub_zero] at hconst
    exact eq_add_of_sub_eq hconst
  refine ⟨fun t ↦ ⟨hL_all t, hB_all t, hS_all t, hX_deriv t, hs_const t⟩, hPT, ?_, ?_, ?_⟩
  · intro t; rw [hL_all t, hL_all 0]
  · intro t; rw [hB_all t, hB_all 0]
  · intro t; rw [hS_all t, hS_all 0]

private lemma charpoly_add_smul_eval {N : ℕ} (B A : Matrix (Fin N) (Fin N) ℂ) {c : ℂ}
    (hc : c ≠ 0) (μ : ℂ) :
    (B + c • A).charpoly.eval (c * μ) = c ^ N * (c⁻¹ • B + A).charpoly.eval μ := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin N) (c * μ) - (B + c • A) =
      c • (Matrix.scalar (Fin N) μ - (c⁻¹ • B + A)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_sub, mul_add, mul_inv_cancel_left₀ hc]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

private lemma charpoly_laxL_eq_of_isPolesTraveling (hsol : IsRationalHWMSolution N m₀ s x)
    {v : ℝ} (hPT : IsPolesTraveling hsol v) :
    (laxL hsol 0).charpoly = (Polynomial.X - Polynomial.C (v : ℂ)) ^ N := by
  apply Polynomial.funext; intro μ
  have heq : ∀ t : ℝ, t ≠ 0 →
      ((t : ℂ)⁻¹ • laxX x 0 + laxL hsol 0).charpoly.eval μ =
        ((t : ℂ)⁻¹ • laxX x 0 + (v : ℂ) • 1).charpoly.eval μ := fun t ht ↦ by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hX := congr_arg (fun P : Polynomial ℂ ↦ P.eval ((t : ℂ) * μ)) (charpoly_laxX_eq hsol t)
    rw [hPT t, show ((t * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        (t : ℂ) • ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) by
      rw [smul_smul]; push_cast; rfl,
      charpoly_add_smul_eval (laxX x 0) ((v : ℂ) • 1) htc μ,
      charpoly_add_smul_eval (laxX x 0) (laxL hsol 0) htc μ] at hX
    exact (mul_left_cancel₀ (pow_ne_zero N htc) hX).symm
  have ht_inv : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • laxX x 0) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr
        (fun t ↦ by simp)
    simpa using h0.smul (tendsto_const_nhds (x := laxX x 0))
  have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.charpoly.eval μ) := by
    simp_rw [Matrix.eval_charpoly]
    exact Continuous.matrix_det (continuous_const.sub continuous_id)
  have hL1 : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ • laxX x 0 + laxL hsol 0).charpoly.eval μ)
      atTop (𝓝 ((laxL hsol 0).charpoly.eval μ)) := by
    simpa only [Function.comp_def, zero_add] using
      hcont.continuousAt.tendsto.comp (ht_inv.add tendsto_const_nhds)
  have hL2 : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ • laxX x 0 + (v : ℂ) • 1).charpoly.eval μ)
      atTop (𝓝 (((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).charpoly.eval μ)) := by
    simpa only [Function.comp_def, zero_add] using
      hcont.continuousAt.tendsto.comp (ht_inv.add tendsto_const_nhds)
  have hlim := tendsto_nhds_unique (hL1.congr'
    (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ heq t ht.ne')) hL2
  rw [hlim, show (v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun _ ↦ (v : ℂ)) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]

/-- If `hsol` is completely traveling `(CT)` at velocity `v`, then for every `t : ℝ`,
`charpoly (L(t)) = (X - v)^N`. -/
theorem lemma_LCT_converse (hsol : IsRationalHWMSolution N m₀ s x) {v : ℝ}
    (hCT : IsCompletelyTraveling hsol v) (t : ℝ) :
    (laxL hsol t).charpoly = (Polynomial.X - Polynomial.C (v : ℂ)) ^ N := by
  rw [charpoly_laxL_eq hsol t]
  exact charpoly_laxL_eq_of_isPolesTraveling hsol hCT.1

/-- Traveling poles `(PT)` at velocity `v` imply completely traveling `(CT)` and
`L(t) = v I_N`, `B(t) = 0`, `S(t) = 0` for all `t : ℝ`. -/
theorem proposition_PTCT (hsol : IsRationalHWMSolution N m₀ s x) {v : ℝ}
    (hPT : IsPolesTraveling hsol v) :
    IsCompletelyTraveling hsol v ∧
      (∀ t : ℝ, laxL hsol t = (v : ℂ) • 1 ∧ laxB hsol t = 0 ∧ laxS hsol t = 0) := by
  have hL0 := laxL_eq_smul_one_of_charpoly hsol (charpoly_laxL_eq_of_isPolesTraveling hsol hPT)
  obtain ⟨hall, hCT⟩ := lemma_LCT_forward hsol hL0
  exact ⟨hCT, fun t ↦ ⟨(hall t).1, (hall t).2.1, (hall t).2.2.1⟩⟩

/-- Completely traveling `(CT)` at velocity `v` implies `L(t) = v I_N` for all `t : ℝ`. -/
theorem theorem_PTL (hsol : IsRationalHWMSolution N m₀ s x) {v : ℝ}
    (hCT : IsCompletelyTraveling hsol v) (t : ℝ) : laxL hsol t = (v : ℂ) • 1 :=
  ((proposition_PTCT hsol hCT.1).2 t).1

/-- Full cyclic equivalence between `(PT)`, `(CT)`, `∀ t, L(t) = v I_N`, and
`∃ t₀, L(t₀) = v I_N`. -/
theorem proposition_diag (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ) :
    (IsPolesTraveling hsol v → IsCompletelyTraveling hsol v) ∧
    (IsCompletelyTraveling hsol v → ∀ t : ℝ, laxL hsol t = (v : ℂ) • 1) ∧
    ((∀ t : ℝ, laxL hsol t = (v : ℂ) • 1) → ∃ t₀ : ℝ, laxL hsol t₀ = (v : ℂ) • 1) ∧
    ((∃ t₀ : ℝ, laxL hsol t₀ = (v : ℂ) • 1) → IsPolesTraveling hsol v) :=
  ⟨fun hPT ↦ (proposition_PTCT hsol hPT).1,
   fun hCT t ↦ theorem_PTL hsol hCT t,
   fun hL ↦ ⟨0, hL 0⟩,
   fun ⟨_, hL₀⟩ ↦ (lemma_LCT_forward hsol hL₀).2.1⟩

/-- Local `(H1)` and `(H2)` at a single time `t₀ : ℝ` imply global travelingness of the poles
`(PT)`. -/
theorem lemma_H1_H2_imp_PT (hsol : IsRationalHWMSolution N m₀ s x) {t₀ : ℝ}
    (hH1 : PropH1 hsol t₀) (hH2 : PropH2 hsol t₀) : ∃ v : ℝ, IsPolesTraveling hsol v := by
  obtain ⟨v, hv⟩ := hH2
  refine ⟨v, (isPolesTraveling_iff_poles_eq hsol v).mpr ?_⟩
  have hL_split : laxL hsol t₀ =
      (v : ℂ) • 1 - (laxB hsol t₀ * laxX x t₀ - laxX x t₀ * laxB hsol t₀) := by
    ext j k; by_cases hjk : j = k
    · subst hjk
      simp [laxL_apply, hv j, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        laxX_def]
    · have hne : x t₀ j - x t₀ k ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hjk ((hsol.constraints t₀ trivial).2.2.1 h)
      simp only [laxL_apply, hjk, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hjk, smul_eq_mul, mul_zero, zero_sub, Matrix.mul_diagonal,
        Matrix.diagonal_mul, laxX_def, laxB_apply]
      field_simp [hne]; ring
  have hconj_shift : ∀ t : ℝ, ∃ W : Matrix (Fin N) (Fin N) ℂ, IsUnit W ∧
      laxX x t - (((t - t₀) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        W * (laxX x t₀ + ((-(t - t₀) : ℝ) : ℂ) •
          (laxB hsol t₀ * laxX x t₀ - laxX x t₀ * laxB hsol t₀)) * W⁻¹ := fun t ↦ by
    obtain ⟨u, hu⟩ := isUnit_laxU hsol t
    obtain ⟨u₀, hu₀⟩ := isUnit_laxU hsol t₀
    have hu₀d := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_laxU hsol t₀)
    have hX₀ : (laxU hsol t₀)⁻¹ * laxX x t₀ * laxU hsol t₀ =
        laxX x 0 + (t₀ : ℂ) • laxL hsol 0 := by
      rw [laxX_eq_conj hsol t₀]
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀d, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀d, Matrix.mul_one]
    have hL₀' : (laxU hsol t₀)⁻¹ * laxL hsol t₀ * laxU hsol t₀ = laxL hsol 0 := by
      rw [laxL_eq_conj hsol t₀]
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀d, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀d, Matrix.mul_one]
    let W := laxU hsol t * (laxU hsol t₀)⁻¹
    have hW_unit : IsUnit W := by
      dsimp only [W]; rw [← hu, ← hu₀]; exact isUnit_iff_exists.mpr ⟨↑(u₀ * u⁻¹),
        by simp [Matrix.mul_assoc], by simp [Matrix.mul_assoc]⟩
    have hW_inv : W⁻¹ = laxU hsol t₀ * (laxU hsol t)⁻¹ := by
      dsimp only [W]; rw [← hu, ← hu₀]
      exact Matrix.inv_eq_right_inv (by simp [Matrix.mul_assoc])
    have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
    have hcomm : W * ((((t - t₀) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * W⁻¹ =
        (((t - t₀) * v : ℝ) : ℂ) • 1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hWd]
    have hmid : (laxU hsol t₀)⁻¹ * (laxX x t₀ + ((t - t₀ : ℝ) : ℂ) • laxL hsol t₀) *
        laxU hsol t₀ = laxX x 0 + (t : ℂ) • laxL hsol 0 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hX₀, hL₀',
        add_assoc, ← add_smul]
      congr 2; push_cast; ring
    have hXt : laxX x t = W * (laxX x t₀ + ((t - t₀ : ℝ) : ℂ) • laxL hsol t₀) * W⁻¹ := by
      rw [laxX_eq_conj hsol t, ← hmid, hW_inv]
      simp only [W, Matrix.mul_assoc]
    refine ⟨W, hW_unit, ?_⟩
    have hC_eq : laxX x t₀ + ((t - t₀ : ℝ) : ℂ) • laxL hsol t₀ =
        (((t - t₀) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (laxX x t₀ + ((-(t - t₀) : ℝ) : ℂ) •
          (laxB hsol t₀ * laxX x t₀ - laxX x t₀ * laxB hsol t₀)) := by
      rw [hL_split, smul_sub, smul_smul, ← Complex.ofReal_mul, sub_eq_add_neg, ← neg_smul,
        ← Complex.ofReal_neg]
      abel
    rw [hXt, hC_eq, Matrix.mul_add, Matrix.add_mul, hcomm, add_sub_cancel_left]
  have hchar : ∀ t : ℝ,
      (laxX x t - (((t - t₀) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).charpoly =
        (laxX x t₀).charpoly := fun t ↦ by
    obtain ⟨W, ⟨uW, huW⟩, hXW⟩ := hconj_shift t
    obtain ⟨P, ⟨uP, huP⟩, hXP⟩ := hH1 (-(t - t₀))
    rw [hXW, hXP, ← huW, ← huP, Matrix.charpoly_units_conj, Matrix.charpoly_units_conj]
  have hshift_eq : ∀ t : ℝ, ∀ j : Fin N,
      x t j - (((t - t₀) * v : ℝ) : ℂ) = x t₀ j := fun t j ↦ by
    let f : ℝ → ℂ := fun τ ↦ x τ j - (((τ - t₀) * v : ℝ) : ℂ)
    have hf_cont : Continuous f := by
      have hx_cont : Continuous (fun τ ↦ x τ j) :=
        continuous_iff_continuousAt.mpr fun τ ↦ (hsol.hasDerivAt_pole τ j).continuousAt
      exact hx_cont.sub (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).mul
        continuous_const))
    have hf_mem : ∀ τ : ℝ, f τ ∈ (Finset.univ.image (x t₀) : Set ℂ) := fun τ ↦ by
      have hroot : (laxX x τ - (((τ - t₀) * v : ℝ) : ℂ) • 1).charpoly.IsRoot (f τ) := by
        rw [show laxX x τ - (((τ - t₀) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
            Matrix.diagonal (fun k ↦ x τ k - (((τ - t₀) * v : ℝ) : ℂ)) by
          ext a b; by_cases hab : a = b <;> simp [laxX_def, hab], Matrix.charpoly_diagonal,
          Polynomial.IsRoot.def, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f])
      rw [hchar τ, show laxX x t₀ = Matrix.diagonal (x t₀) from laxX_def x t₀,
        Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hroot
      obtain ⟨k, _, hk⟩ := hroot
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
    let U : Set ℝ := {τ : ℝ | f τ = x t₀ j}
    have hU_closed : IsClosed U := isClosed_eq hf_cont continuous_const
    have hU_open : IsOpen U := by
      let S' : Finset ℂ := (Finset.univ.erase j).image (x t₀)
      have hx_notin : x t₀ j ∉ (S' : Set ℂ) := by
        simp only [S', Finset.mem_coe, Finset.mem_image, Finset.mem_erase, not_exists, not_and]
        intro k hk hkj
        exact hk.1 ((hsol.constraints t₀ trivial).2.2.1 hkj)
      have hpre_eq : f ⁻¹' (S' : Set ℂ)ᶜ = U := by
        ext τ; simp only [Set.mem_preimage, Set.mem_compl_iff, U, Set.mem_ofPred_eq]
        constructor
        · intro hnot
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hf_mem τ))
          by_cases hkj : k = j
          · rw [← hk, hkj]
          · exfalso; apply hnot
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, hk⟩)
        · intro hτ; rwa [hτ]
      rw [← hpre_eq]
      exact (S'.finite_toSet.isClosed.isOpen_compl).preimage hf_cont
    have hU_univ : U = Set.univ :=
      (isClopen_iff.mp ⟨hU_closed, hU_open⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨t₀, by simp [U, f]⟩)
    have ht_in : t ∈ U := hU_univ.symm ▸ Set.mem_univ t
    exact ht_in
  intro t j
  have h1 := hshift_eq t j
  have h0 := hshift_eq 0 j
  have haux : (((t - t₀) * v : ℝ) : ℂ) - (((0 - t₀) * v : ℝ) : ℂ) = ((v * t : ℝ) : ℂ) := by
    push_cast; ring
  have heq : x t j = x 0 j + ((v * t : ℝ) : ℂ) := by
    linear_combination h1 - h0 + haux
  exact heq

end DiagonalCharacterizations

end Papers.arxiv_2502_08604
