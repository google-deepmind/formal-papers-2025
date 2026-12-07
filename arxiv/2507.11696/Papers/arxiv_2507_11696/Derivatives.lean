module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696 (v2), https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11696.Symmetries
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Eigenvalue Derivatives of the Quantized Harper Operator with Respect to Drift

This module formalizes the derivatives of the shifted momentum operators, the quantized Harper
operator `ĥ(a, b, ε)`, and its ascending Hermitian eigenvalues `λ_n(b)` with respect to the
drift parameter `b`, proving the finite-dimensional Hellmann-Feynman theorem for simple
eigenvalues and establishing that every non-degenerate eigenvalue of `ĥ(a, b, ε)` has vanishing
first derivative at all half-period lattice points `b = k π / N` (`k ∈ ℤ`), from Appendix A.3
of Quillen, Skerrett, Sowinski, and Miakhel (arXiv:2507.11696v2). All proofs use only standard
Lean axioms.

## Main declarations

- `hasDerivAt_cosShiftedMomentumOp_apply`, `deriv_cosShiftedMomentumOp_apply`,
  `hasDerivAt_harperOp_apply`, `deriv_harperOp_apply`, `hasDerivAt_harperOp_zero_apply`:
  entrywise derivatives of `cos(p̂ - b)` and `ĥ(a, b, ε)` with respect to `b`.
- `exists_unit_eigenvector_eigenvaluesInc`, `eq_smul_of_simple_eigenvaluesInc`,
  `continuousAt_eigenvaluesInc`, `hasDerivAt_eigenvaluesInc_of_simple`,
  `deriv_eigenvaluesInc_of_simple`, `hasDerivAt_eigenvaluesInc_harperOp_of_simple`:
  existence and one-dimensional uniqueness of unit eigenvectors for simple ascending
  eigenvalues, continuity of ascending eigenvalues, and the finite-dimensional
  Hellmann-Feynman theorem.
- `exists_unitary_eigenvalue_of_commute_simple`,
  `exists_parityOp_eigenvalue_of_commute_simple`, `inner_sinMomentumOp_eq_zero_of_simple`,
  `hasDerivAt_eigenvaluesInc_harperOp_zero`,
  `hasDerivAt_eigenvaluesInc_harperOp_two_pi_mul_div`: parity eigenstate structure and
  vanishing eigenvalue derivatives at `b = 0` and `b = 2π k / N`.
- `clockOp_mul_sinShiftedMomentumOp_mul_conjTranspose`,
  `clockOp_mul_parityOp_mul_sinShiftedMomentumOp_pi_div`,
  `inner_sinShiftedMomentumOp_pi_div_eq_zero_of_simple`,
  `hasDerivAt_eigenvaluesInc_harperOp_pi_div`,
  `hasDerivAt_eigenvaluesInc_harperOp_odd_pi_mul_div`,
  `hasDerivAt_eigenvaluesInc_harperOp_pi_mul_div`,
  `deriv_eigenvaluesInc_harperOp_pi_mul_div`,
  `hasDerivAt_eigenvaluesInc_harperOp_two_one_one`: half-step unitary anticonjugation,
  vanishing eigenvalue derivatives at `b = π / N`, odd multiples `(2k + 1) π / N`, and all
  `k π / N`, and an unconditional `N = 2, a = 1, ε = 1` witness.

## Source correspondence

- Appendix A.3 (`ap:derivs`): `eqn:db0`, `eqn:HF`, `eqn:vertb`, parity vanishing at `b = 0` and
  multiples of `2π / N`, the repaired clock conjugation of `sin(p̂ - b)` (`eqn:Zsin`) and
  half-step vanishing at `b = π / N` (`eqn:bbb1`, `eqn:bbb2`), and extension to all integer
  multiples `k π / N`.

## Source notes

See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) regarding the shift sign in
`eqn:Zsin` (`Ẑ sin(p̂ - b) Ẑ† = sin(p̂ - (b + 2π / N))` rather than `sin(p̂ + 2π / N - b)`) and
the corresponding sign in `eqn:bbb1`–`eqn:bbb2` (`sin(p̂ - π / N)` rather than `sin(p̂ + π / N)`
at `b = π / N`).
-/

public section

open Filter Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2507_11696

/-! ### Private Linear-Algebra and Spectral Helpers -/

private lemma toEuclideanLin_apply_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    A.toEuclideanLin x i = (A *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma toEuclideanLin_one {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma toEuclideanLin_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : (-A).toEuclideanLin x = -A.toEuclideanLin x := by
  rw [map_neg, LinearMap.neg_apply]

private lemma toEuclideanLin_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  rw [map_sub, LinearMap.sub_apply]

private lemma toEuclideanLin_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  rw [map_smul, LinearMap.smul_apply]

private lemma inner_toEuclideanLin_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ =
      ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (x i) * A i j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_apply_entry, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_eq_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = ⟪Aᴴ.toEuclideanLin x, y⟫_ℂ := by
  rw [inner_toEuclideanLin_eq_sum, ← inner_conj_symm (Aᴴ.toEuclideanLin x) y,
    inner_toEuclideanLin_eq_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]
  ring

private lemma inner_toEuclideanLin_self_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = ⟪A.toEuclideanLin x, y⟫_ℂ := by
  rw [inner_toEuclideanLin_eq_conjTranspose, hA.eq]

private lemma norm_inner_toEuclideanLin_le_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {x y : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖⟪x, A.toEuclideanLin y⟫_ℂ‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ := by
  rw [inner_toEuclideanLin_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_mul, norm_mul, RingHomIsometric.norm_map]
  have h1 := mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x i).trans hx)
    (norm_nonneg (A i j))
  have h2 := mul_le_mul h1 ((PiLp.norm_apply_le y j).trans hy) (norm_nonneg _) (by positivity)
  linarith

private lemma norm_toEuclideanLin_of_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (x : EuclideanSpace ℂ (Fin N)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_toEuclideanLin_eq_conjTranspose, ← toEuclideanLin_mul, hU, toEuclideanLin_one]
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using congrArg Complex.re hinner
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

private noncomputable def idxEquivInc (N : ℕ) : Fin (Fintype.card (Fin N)) ≃ Fin N :=
  Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))

private noncomputable def eigenvectorBasisInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card (Fin N))) ℂ (EuclideanSpace ℂ (Fin N)) :=
  hA.eigenvectorBasis.reindex (idxEquivInc N).symm

private lemma eigenvectorBasisInc_apply {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (m : Fin (Fintype.card (Fin N))) :
    eigenvectorBasisInc hA m = hA.eigenvectorBasis (idxEquivInc N m) := by
  change (hA.eigenvectorBasis.reindex (idxEquivInc N).symm) m = _
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]

private lemma toEuclideanLin_eigenvectorBasisInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (m : Fin (Fintype.card (Fin N))) :
    A.toEuclideanLin (eigenvectorBasisInc hA m) =
      (hA.eigenvaluesInc m : ℂ) • eigenvectorBasisInc hA m := by
  rw [eigenvectorBasisInc_apply, hA.toEuclideanLin_eigenvectorBasis, hA.eigenvaluesInc_def]
  have heig : hA.eigenvalues (idxEquivInc N m) = hA.eigenvalues₀ m.rev :=
    hA.eigenvalues_apply_equivOfCardEq m.rev
  rw [heig]
  rfl

private lemma norm_eigenvectorBasisInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (m : Fin (Fintype.card (Fin N))) :
    ‖eigenvectorBasisInc hA m‖ = 1 :=
  (eigenvectorBasisInc hA).orthonormal.1 m

private lemma tendsto_sum {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### Section 1: Operator Derivatives with Respect to Drift Parameter `b` -/

/-- Entrywise derivative of the shifted momentum cosine operator with respect to `b`:
`(d/db) cos(p̂ - b)_{i,j}|_{b = b₀} = sin(p̂ - b₀)_{i,j}`. -/
theorem hasDerivAt_cosShiftedMomentumOp_apply (N : ℕ) (b₀ : ℝ) (i j : Fin N) :
    HasDerivAt (fun b ↦ cosShiftedMomentumOp N b i j)
      (sinShiftedMomentumOp N b₀ i j) b₀ := by
  have hfun : (fun b ↦ cosShiftedMomentumOp N b i j) =
      fun b : ℝ ↦ Real.cos b • cosMomentumOp N i j + Real.sin b • sinMomentumOp N i j := by
    ext b; simp [cosShiftedMomentumOp_def, Complex.real_smul]
  have hval : sinShiftedMomentumOp N b₀ i j =
      (-Real.sin b₀) • cosMomentumOp N i j + Real.cos b₀ • sinMomentumOp N i j := by
    simp only [sinShiftedMomentumOp_def, Matrix.sub_apply, Matrix.smul_apply, neg_smul,
      Complex.real_smul, smul_eq_mul]; ring
  rw [hfun, hval]
  exact ((Real.hasDerivAt_cos b₀).smul_const (cosMomentumOp N i j)).add
    ((Real.hasDerivAt_sin b₀).smul_const (sinMomentumOp N i j))

/-- Entrywise `deriv` formula for `cos(p̂ - b)` with respect to `b`. -/
@[simp]
theorem deriv_cosShiftedMomentumOp_apply (N : ℕ) (b₀ : ℝ) (i j : Fin N) :
    deriv (fun b ↦ cosShiftedMomentumOp N b i j) b₀ = sinShiftedMomentumOp N b₀ i j :=
  (hasDerivAt_cosShiftedMomentumOp_apply N b₀ i j).deriv

/-- Entrywise derivative of the quantized Harper operator `ĥ(a, b, ε)` with respect to `b`:
`(∂/∂b) ĥ(a, b, ε)_{i,j}|_{b = b₀} = (a • sin(p̂ - b₀))_{i,j}`. -/
theorem hasDerivAt_harperOp_apply (N : ℕ) (a b₀ ε : ℝ) (i j : Fin N) :
    HasDerivAt (fun b ↦ harperOp N a b ε i j)
      (((a : ℂ) • sinShiftedMomentumOp N b₀) i j) b₀ := by
  have hfun : (fun b ↦ harperOp N a b ε i j) =
      fun b : ℝ ↦ a • cosShiftedMomentumOp N b i j + (ε : ℂ) * cosAngleOp N i j := by
    ext b; simp [harperOp_def, Complex.real_smul]
  have hval : ((a : ℂ) • sinShiftedMomentumOp N b₀) i j =
      a • sinShiftedMomentumOp N b₀ i j := by simp [Complex.real_smul]
  rw [hfun, hval]
  exact ((hasDerivAt_cosShiftedMomentumOp_apply N b₀ i j).const_smul a).add_const _

/-- Entrywise `deriv` formula for `ĥ(a, b, ε)` with respect to `b`. -/
@[simp]
theorem deriv_harperOp_apply (N : ℕ) (a b₀ ε : ℝ) (i j : Fin N) :
    deriv (fun b ↦ harperOp N a b ε i j) b₀ =
      ((a : ℂ) • sinShiftedMomentumOp N b₀) i j :=
  (hasDerivAt_harperOp_apply N a b₀ ε i j).deriv

/-- Entrywise derivative of `ĥ(a, b, ε)` with respect to `b` evaluated at `b = 0`:
`(∂/∂b) ĥ(a, b, ε)_{i,j}|_{b = 0} = (a • sin p̂)_{i,j}`. -/
theorem hasDerivAt_harperOp_zero_apply (N : ℕ) (a ε : ℝ) (i j : Fin N) :
    HasDerivAt (fun b ↦ harperOp N a b ε i j)
      (((a : ℂ) • sinMomentumOp N) i j) 0 := by
  simpa only [sinShiftedMomentumOp_zero] using hasDerivAt_harperOp_apply N a 0 ε i j

/-! ### Section 2: Simple Eigenvectors and the Finite-Dimensional Hellmann-Feynman Theorem -/

/-- Every ascending eigenvalue `hA.eigenvaluesInc n` of a Hermitian `N × N` complex matrix `A`
admits a unit-norm eigenvector in `EuclideanSpace ℂ (Fin N)`. -/
theorem exists_unit_eigenvector_eigenvaluesInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (n : Fin (Fintype.card (Fin N))) :
    ∃ v₀ : EuclideanSpace ℂ (Fin N),
      ‖v₀‖ = 1 ∧ A.toEuclideanLin v₀ = (hA.eigenvaluesInc n : ℂ) • v₀ :=
  ⟨eigenvectorBasisInc hA n, norm_eigenvectorBasisInc hA n,
    toEuclideanLin_eigenvectorBasisInc hA n⟩

private lemma inner_eigenvectorBasisInc_eq_zero_of_ne {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {n m : Fin (Fintype.card (Fin N))}
    (hne : hA.eigenvaluesInc m ≠ hA.eigenvaluesInc n) {w : EuclideanSpace ℂ (Fin N)}
    (hw : A.toEuclideanLin w = (hA.eigenvaluesInc n : ℂ) • w) :
    ⟪eigenvectorBasisInc hA m, w⟫_ℂ = 0 := by
  have h1 : ⟪eigenvectorBasisInc hA m, A.toEuclideanLin w⟫_ℂ =
      (hA.eigenvaluesInc n : ℂ) * ⟪eigenvectorBasisInc hA m, w⟫_ℂ := by
    rw [hw, inner_smul_right]
  have h2 : ⟪eigenvectorBasisInc hA m, A.toEuclideanLin w⟫_ℂ =
      (hA.eigenvaluesInc m : ℂ) * ⟪eigenvectorBasisInc hA m, w⟫_ℂ := by
    rw [inner_toEuclideanLin_self_of_isHermitian hA, toEuclideanLin_eigenvectorBasisInc,
      inner_smul_left, Complex.conj_ofReal]
  have hdiff : (((hA.eigenvaluesInc m - hA.eigenvaluesInc n : ℝ) : ℂ)) *
      ⟪eigenvectorBasisInc hA m, w⟫_ℂ = 0 := by push_cast; linear_combination h2.symm.trans h1
  have hneC : (((hA.eigenvaluesInc m - hA.eigenvaluesInc n : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  exact (mul_eq_zero.mp hdiff).resolve_left hneC

private lemma eq_inner_eigenvectorBasisInc_smul_of_simple {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      hA.eigenvaluesInc m ≠ hA.eigenvaluesInc n) {w : EuclideanSpace ℂ (Fin N)}
    (hw : A.toEuclideanLin w = (hA.eigenvaluesInc n : ℂ) • w) :
    w = ⟪eigenvectorBasisInc hA n, w⟫_ℂ • eigenvectorBasisInc hA n := by
  conv_lhs => rw [← (eigenvectorBasisInc hA).sum_repr' w]
  rw [Finset.sum_eq_single n]
  · intro m _ hmn; rw [inner_eigenvectorBasisInc_eq_zero_of_ne hA (hsimple m hmn) hw, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ n) h

/-- One-dimensionality of a simple eigenspace of a Hermitian matrix: if `hA.eigenvaluesInc n`
is distinct from all other ascending eigenvalues and `v₀` is a unit eigenvector for
`hA.eigenvaluesInc n`, then every `w` satisfying `A w = λ_n w` equals `⟪v₀, w⟫_ℂ • v₀`. -/
theorem eq_smul_of_simple_eigenvaluesInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      hA.eigenvaluesInc m ≠ hA.eigenvaluesInc n)
    {v₀ w : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : A.toEuclideanLin v₀ = (hA.eigenvaluesInc n : ℂ) • v₀)
    (hw_eig : A.toEuclideanLin w = (hA.eigenvaluesInc n : ℂ) • w) :
    w = ⟪v₀, w⟫_ℂ • v₀ := by
  set e := eigenvectorBasisInc hA n
  have hv₀_eq := eq_inner_eigenvectorBasisInc_smul_of_simple hA n hsimple hv₀_eig
  have hw_eq := eq_inner_eigenvectorBasisInc_smul_of_simple hA n hsimple hw_eig
  set c₀ : ℂ := ⟪e, v₀⟫_ℂ
  have hc₀_norm : ‖c₀‖ = 1 := by
    have hnorm := congrArg norm hv₀_eq
    rwa [hv₀_norm, norm_smul, norm_eigenvectorBasisInc, mul_one, eq_comm] at hnorm
  have hc₀_conj : starRingEnd ℂ c₀ * c₀ = 1 := by
    rw [Complex.conj_mul', hc₀_norm, Complex.ofReal_one, one_pow]
  have he_norm_sq : ⟪e, e⟫_ℂ = 1 := by
    simpa only [↓reduceIte] using
      orthonormal_iff_ite.mp (eigenvectorBasisInc hA).orthonormal n n
  rw [hv₀_eq, hw_eq, inner_smul_left, inner_smul_right, he_norm_sq, mul_one, smul_smul]
  congr 1
  calc ⟪e, w⟫_ℂ = 1 * ⟪e, w⟫_ℂ := (one_mul _).symm
    _ = (starRingEnd ℂ c₀ * c₀) * ⟪e, w⟫_ℂ := by rw [hc₀_conj]
    _ = starRingEnd ℂ c₀ * ⟪e, w⟫_ℂ * c₀ := by ring

/-- Pointwise entrywise continuity of a Hermitian matrix family implies continuity of each
ascending eigenvalue `b ↦ (hA b).eigenvaluesInc n`. -/
theorem continuousAt_eigenvaluesInc {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {b₀ : ℝ}
    (hA : ∀ b, (A b).IsHermitian)
    (hcont : ∀ i j : Fin N, ContinuousAt (fun b ↦ A b i j) b₀)
    (n : Fin (Fintype.card (Fin N))) :
    ContinuousAt (fun b ↦ (hA b).eigenvaluesInc n) b₀ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let E : ℝ → ℝ := fun b ↦ ∑ i : Fin N, ∑ j : Fin N, ‖A b i j - A b₀ i j‖
  have hE : Tendsto E (𝓝 b₀) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin N, ∑ _j : Fin N, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_sum fun i _ ↦ tendsto_sum fun j _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (hcont i j)
  have hbound : ∀ b, ‖(hA b).eigenvaluesInc n - (hA b₀).eigenvaluesInc n‖ ≤
      (Fintype.card (Fin N) : ℝ) * E b := fun b ↦ by
    rw [Real.norm_eq_abs, Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    refine (hA b).abs_eigenvalues₀_sub_le_of_entry_le (hA b₀) (fun i₀ j₀ ↦ ?_) n.rev
    refine (Finset.single_le_sum (fun j _ ↦ norm_nonneg (A b i₀ j - A b₀ i₀ j))
      (Finset.mem_univ j₀)).trans ?_
    exact Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (A b i j - A b₀ i j))
      (Finset.mem_univ i₀)
  have hzero : Tendsto (fun b ↦ (Fintype.card (Fin N) : ℝ) * E b) (𝓝 b₀) (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul (Fintype.card (Fin N) : ℝ)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

/-- Finite-dimensional Hellmann-Feynman theorem: for a Hermitian matrix family `A : ℝ → M_N(ℂ)`
entrywise differentiable at `b₀` with derivative `A'`, if the `n`-th ascending eigenvalue of
`A b₀` is simple with unit eigenvector `v₀`, then `b ↦ (hA b).eigenvaluesInc n` is
differentiable at `b₀` with derivative `Re ⟪v₀, A' v₀⟫_ℂ`. -/
theorem hasDerivAt_eigenvaluesInc_of_simple {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {A' : Matrix (Fin N) (Fin N) ℂ} {b₀ : ℝ}
    (hA : ∀ b, (A b).IsHermitian)
    (hderiv : ∀ i j : Fin N, HasDerivAt (fun b ↦ A b i j) (A' i j) b₀)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (hA b₀).eigenvaluesInc m ≠ (hA b₀).eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (A b₀).toEuclideanLin v₀ = ((hA b₀).eigenvaluesInc n : ℂ) • v₀) :
    HasDerivAt (fun b ↦ (hA b).eigenvaluesInc n)
      (RCLike.re ⟪v₀, A'.toEuclideanLin v₀⟫_ℂ) b₀ := by
  let lam : ℝ → ℝ := fun b ↦ (hA b).eigenvaluesInc n
  have hlam_cont : Tendsto lam (𝓝 b₀) (𝓝 (lam b₀)) :=
    continuousAt_eigenvaluesInc hA (fun i j ↦ (hderiv i j).continuousAt) n
  let u : ℝ → EuclideanSpace ℂ (Fin N) := fun b ↦ eigenvectorBasisInc (hA b) n
  let e := eigenvectorBasisInc (hA b₀)
  have hu_norm : ∀ b, ‖u b‖ = 1 := fun b ↦ norm_eigenvectorBasisInc (hA b) n
  have hu_eig : ∀ b, (A b).toEuclideanLin (u b) = (lam b : ℂ) • u b :=
    fun b ↦ toEuclideanLin_eigenvectorBasisInc (hA b) n
  have horth_tendsto : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      Tendsto (fun b ↦ ⟪e m, u b⟫_ℂ) (𝓝 b₀) (𝓝 0) := by
    intro m hmn
    let μ₀ : ℝ := (hA b₀).eigenvaluesInc m
    have hrel : ∀ b, ((μ₀ - lam b : ℝ) : ℂ) * ⟪e m, u b⟫_ℂ =
        ⟪e m, (A b₀ - A b).toEuclideanLin (u b)⟫_ℂ := fun b ↦ by
      have h1 : ⟪e m, (A b₀).toEuclideanLin (u b)⟫_ℂ = (μ₀ : ℂ) * ⟪e m, u b⟫_ℂ := by
        rw [inner_toEuclideanLin_self_of_isHermitian (hA b₀),
          toEuclideanLin_eigenvectorBasisInc, inner_smul_left, Complex.conj_ofReal]
      have h2 : ⟪e m, (A b).toEuclideanLin (u b)⟫_ℂ = (lam b : ℂ) * ⟪e m, u b⟫_ℂ := by
        rw [hu_eig, inner_smul_right]
      rw [toEuclideanLin_sub, inner_sub_right, h1, h2]
      push_cast; ring
    have hrhs : Tendsto (fun b ↦ ⟪e m, (A b₀ - A b).toEuclideanLin (u b)⟫_ℂ) (𝓝 b₀) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsum0 : Tendsto
          (fun b ↦ ∑ i : Fin N, ∑ j : Fin N, ‖(A b₀ - A b) i j‖) (𝓝 b₀) (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _i : Fin N, ∑ _j : Fin N, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_sum fun i _ ↦ tendsto_sum fun j _ ↦ ?_
        have hc := tendsto_iff_norm_sub_tendsto_zero.mp (hderiv i j).continuousAt
        exact hc.congr fun b ↦ by rw [Matrix.sub_apply, norm_sub_rev]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun b ↦ ?_) hsum0
      rw [sub_zero]
      exact norm_inner_toEuclideanLin_le_sum (A b₀ - A b)
        (norm_eigenvectorBasisInc (hA b₀) m).le (hu_norm b).le
    have hgap_ne : (((μ₀ - lam b₀ : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (hsimple m hmn)
    have hgap_tendsto : Tendsto (fun b ↦ (((μ₀ - lam b : ℝ) : ℂ))) (𝓝 b₀)
        (𝓝 (((μ₀ - lam b₀ : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hlam_cont)
    have hprod := (hgap_tendsto.inv₀ hgap_ne).mul (hrhs.congr fun b ↦ (hrel b).symm)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hgap_tendsto.eventually_ne hgap_ne] with b hb
    exact inv_mul_cancel_left₀ hb _
  have hv₀_proj : ∀ x : EuclideanSpace ℂ (Fin N),
      ⟪v₀, x⟫_ℂ • v₀ = ⟪e n, x⟫_ℂ • e n := fun x ↦ by
    have he_eq := eq_smul_of_simple_eigenvaluesInc (hA b₀) n hsimple hv₀_norm hv₀_eig
      (toEuclideanLin_eigenvectorBasisInc (hA b₀) n)
    set α : ℂ := ⟪v₀, e n⟫_ℂ
    have hα_norm : ‖α‖ = 1 := by
      have hnorm := congrArg norm he_eq
      rwa [norm_eigenvectorBasisInc, norm_smul, hv₀_norm, mul_one, eq_comm] at hnorm
    have hα_conj : starRingEnd ℂ α * α = 1 := by
      rw [Complex.conj_mul', hα_norm, Complex.ofReal_one, one_pow]
    rw [he_eq, inner_smul_left, smul_smul]
    congr 1
    calc ⟪v₀, x⟫_ℂ = 1 * ⟪v₀, x⟫_ℂ := (one_mul _).symm
      _ = (starRingEnd ℂ α * α) * ⟪v₀, x⟫_ℂ := by rw [hα_conj]
      _ = starRingEnd ℂ α * ⟪v₀, x⟫_ℂ * α := by ring
  let c : ℝ → ℂ := fun b ↦ ⟪v₀, u b⟫_ℂ
  let w : ℝ → EuclideanSpace ℂ (Fin N) := fun b ↦ u b - c b • v₀
  have hw_sum : ∀ b, w b = ∑ m ∈ Finset.univ.erase n, ⟪e m, u b⟫_ℂ • e m := fun b ↦ by
    have hrepr : u b = ⟪e n, u b⟫_ℂ • e n + ∑ m ∈ Finset.univ.erase n, ⟪e m, u b⟫_ℂ • e m :=
      (e.sum_repr' (u b)).symm.trans (Finset.add_sum_erase _ _ (Finset.mem_univ n)).symm
    calc w b = u b - ⟪e n, u b⟫_ℂ • e n := by dsimp only [w, c]; rw [hv₀_proj (u b)]
      _ = (⟪e n, u b⟫_ℂ • e n + ∑ m ∈ Finset.univ.erase n, ⟪e m, u b⟫_ℂ • e m) -
            ⟪e n, u b⟫_ℂ • e n := by conv_lhs => enter [1]; rw [hrepr]
      _ = ∑ m ∈ Finset.univ.erase n, ⟪e m, u b⟫_ℂ • e m := add_sub_cancel_left _ _
  have hw_tendsto : Tendsto w (𝓝 b₀) (𝓝 0) := by
    rw [funext hw_sum]
    have h0 : (0 : EuclideanSpace ℂ (Fin N)) =
        ∑ _m ∈ Finset.univ.erase n, (0 : EuclideanSpace ℂ (Fin N)) := by simp
    rw [h0]
    refine tendsto_sum fun m hm ↦ ?_
    simpa only [zero_smul] using (horth_tendsto m (Finset.mem_erase.mp hm).1).smul_const (e m)
  have hw_norm_tendsto : Tendsto (fun b ↦ ‖w b‖) (𝓝 b₀) (𝓝 0) := by
    simpa only [norm_zero] using hw_tendsto.norm
  have hc_norm : Tendsto (fun b ↦ ‖c b‖) (𝓝 b₀) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ b, ‖‖c b‖ - 1‖ ≤ ‖w b‖ := fun b ↦ by
      have hcb : ‖c b‖ = ‖u b - w b‖ := by
        rw [sub_sub_cancel, norm_smul, hv₀_norm, mul_one]
      rw [Real.norm_eq_abs, hcb, ← hu_norm b]
      refine (abs_norm_sub_norm_le (u b - w b) (u b)).trans ?_
      rw [sub_sub_cancel_left, norm_neg]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hw_norm_tendsto
  have hc_ev_ne : ∀ᶠ b in 𝓝 b₀, c b ≠ 0 := by
    filter_upwards [hc_norm.eventually_ne one_ne_zero] with b hb
    exact norm_ne_zero_iff.mp hb
  have hu_norm_tendsto : Tendsto (fun b ↦ (c b)⁻¹ • u b) (𝓝 b₀) (𝓝 v₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hprod : Tendsto (fun b ↦ ‖c b‖⁻¹ * ‖w b‖) (𝓝 b₀) (𝓝 0) := by
      simpa only [inv_one, one_mul] using (hc_norm.inv₀ one_ne_zero).mul hw_norm_tendsto
    refine hprod.congr' ?_
    filter_upwards [hc_ev_ne] with b hcb
    have hub : u b = c b • v₀ + w b := by dsimp only [w]; abel
    have hdecomp : (c b)⁻¹ • u b - v₀ = (c b)⁻¹ • w b := by
      rw [hub, smul_add, smul_smul, inv_mul_cancel₀ hcb, one_smul, add_sub_cancel_left]
    rw [hdecomp, norm_smul, norm_inv]
  have hdiff_id : ∀ b, (((lam b - lam b₀ : ℝ) : ℂ)) * c b =
      ⟪v₀, (A b - A b₀).toEuclideanLin (u b)⟫_ℂ := fun b ↦ by
    have h1 : ⟪v₀, (A b).toEuclideanLin (u b)⟫_ℂ = (lam b : ℂ) * c b := by
      rw [hu_eig, inner_smul_right]
    have h2 : ⟪v₀, (A b₀).toEuclideanLin (u b)⟫_ℂ = (lam b₀ : ℂ) * c b := by
      rw [inner_toEuclideanLin_self_of_isHermitian (hA b₀), hv₀_eig, inner_smul_left,
        Complex.conj_ofReal]
    rw [toEuclideanLin_sub, inner_sub_right, h1, h2]
    push_cast; ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hslopeC : Tendsto
      (fun b ↦ ∑ i : Fin N, ∑ j : Fin N,
        starRingEnd ℂ (v₀ i) * slope (fun t ↦ A t i j) b₀ b * (((c b)⁻¹ • u b) j))
      (𝓝[≠] b₀) (𝓝 ⟪v₀, A'.toEuclideanLin v₀⟫_ℂ) := by
    rw [inner_toEuclideanLin_eq_sum]
    refine tendsto_sum fun i _ ↦ tendsto_sum fun j _ ↦ ?_
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hderiv i j)
    have h2 : Tendsto (fun b ↦ ((c b)⁻¹ • u b) j) (𝓝[≠] b₀) (𝓝 (v₀ j)) :=
      ((PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hu_norm_tendsto).mono_left
        nhdsWithin_le_nhds
    exact (tendsto_const_nhds.mul h1).mul h2
  have hslopeC_eq : Tendsto (fun b ↦ ((slope lam b₀ b : ℝ) : ℂ)) (𝓝[≠] b₀)
      (𝓝 ⟪v₀, A'.toEuclideanLin v₀⟫_ℂ) := by
    refine hslopeC.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hc_ev_ne] with b hb hcb
    have hneC : ((b - b₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
    rw [slope_def_field]
    have hmul : (((lam b - lam b₀) / (b - b₀) : ℝ) : ℂ) =
        ((b - b₀ : ℝ) : ℂ)⁻¹ * (c b)⁻¹ * ⟪v₀, (A b - A b₀).toEuclideanLin (u b)⟫_ℂ := by
      rw [← hdiff_id b]; push_cast; field_simp [hneC, hcb]
    rw [hmul, inner_toEuclideanLin_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [slope_def_module, Matrix.sub_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  exact (Complex.continuous_re.continuousAt.tendsto.comp hslopeC_eq).congr
    fun b ↦ Complex.ofReal_re (slope lam b₀ b)

/-- `deriv` form of the finite-dimensional Hellmann-Feynman theorem for a simple ascending
eigenvalue. -/
theorem deriv_eigenvaluesInc_of_simple {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {A' : Matrix (Fin N) (Fin N) ℂ} {b₀ : ℝ}
    (hA : ∀ b, (A b).IsHermitian)
    (hderiv : ∀ i j : Fin N, HasDerivAt (fun b ↦ A b i j) (A' i j) b₀)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (hA b₀).eigenvaluesInc m ≠ (hA b₀).eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (A b₀).toEuclideanLin v₀ = ((hA b₀).eigenvaluesInc n : ℂ) • v₀) :
    deriv (fun b ↦ (hA b).eigenvaluesInc n) b₀ =
      RCLike.re ⟪v₀, A'.toEuclideanLin v₀⟫_ℂ :=
  (hasDerivAt_eigenvaluesInc_of_simple hA hderiv n hsimple hv₀_norm hv₀_eig).deriv

/-- Hellmann-Feynman formula specialized to the quantized Harper operator `ĥ(a, b, ε)` at a
simple ascending eigenvalue `λ_n(b₀)` with unit eigenstate `v₀`:
`(d/db) λ_n(b)|_{b = b₀} = a * Re ⟪v₀, sin(p̂ - b₀) v₀⟫_ℂ`. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_of_simple
    (N : ℕ) (a b₀ ε : ℝ) (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a b₀ ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a b₀ ε).eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (harperOp N a b₀ ε).toEuclideanLin v₀ =
      ((isHermitian_harperOp N a b₀ ε).eigenvaluesInc n : ℂ) • v₀) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n)
      (a * RCLike.re ⟪v₀, (sinShiftedMomentumOp N b₀).toEuclideanLin v₀⟫_ℂ) b₀ := by
  have hHF := hasDerivAt_eigenvaluesInc_of_simple
    (fun b ↦ isHermitian_harperOp N a b ε)
    (fun i j ↦ hasDerivAt_harperOp_apply N a b₀ ε i j)
    n hsimple hv₀_norm hv₀_eig
  have hre : RCLike.re ⟪v₀, ((a : ℂ) • sinShiftedMomentumOp N b₀).toEuclideanLin v₀⟫_ℂ =
      a * RCLike.re ⟪v₀, (sinShiftedMomentumOp N b₀).toEuclideanLin v₀⟫_ℂ := by
    rw [toEuclideanLin_smul, inner_smul_right, RCLike.re_eq_complex_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rwa [hre] at hHF

/-! ### Section 3: Unitary & Parity Symmetries and Vanishing Eigenvalue Derivatives -/

/-- If a unitary matrix `U` commutes with a Hermitian matrix `A`, then any unit eigenvector
`v₀` of a simple ascending eigenvalue of `A` is also an eigenvector of `U` with a unit-modulus
complex eigenvalue `μ`. -/
theorem exists_unitary_eigenvalue_of_commute_simple {N : ℕ}
    {A U : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      hA.eigenvaluesInc m ≠ hA.eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : A.toEuclideanLin v₀ = (hA.eigenvaluesInc n : ℂ) • v₀)
    (hcomm : Commute U A) (hU : Uᴴ * U = 1) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ U.toEuclideanLin v₀ = μ • v₀ := by
  have hw_eig : A.toEuclideanLin (U.toEuclideanLin v₀) =
      (hA.eigenvaluesInc n : ℂ) • U.toEuclideanLin v₀ := by
    rw [← toEuclideanLin_mul, hcomm.symm.eq, toEuclideanLin_mul, hv₀_eig, map_smul]
  have hw_eq := eq_smul_of_simple_eigenvaluesInc hA n hsimple hv₀_norm hv₀_eig hw_eig
  refine ⟨⟪v₀, U.toEuclideanLin v₀⟫_ℂ, ?_, hw_eq⟩
  have hnorm := congrArg norm hw_eq
  rwa [norm_toEuclideanLin_of_unitary hU, hv₀_norm, norm_smul, hv₀_norm, mul_one,
    eq_comm] at hnorm

/-- If the parity operator `P̂` commutes with a Hermitian matrix `A`, then any unit eigenvector
`v₀` of a simple ascending eigenvalue of `A` is a parity eigenstate with eigenvalue `+1` or
`-1`. -/
theorem exists_parityOp_eigenvalue_of_commute_simple {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      hA.eigenvaluesInc m ≠ hA.eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : A.toEuclideanLin v₀ = (hA.eigenvaluesInc n : ℂ) • v₀)
    (hcomm : Commute (parityOp N) A) :
    ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧ (parityOp N).toEuclideanLin v₀ = μ • v₀ := by
  have hPunit : (parityOp N)ᴴ * parityOp N = 1 := by
    rw [parityOp_conjTranspose, parityOp_mul_self]
  obtain ⟨μ, _, hμ⟩ :=
    exists_unitary_eigenvalue_of_commute_simple hA n hsimple hv₀_norm hv₀_eig hcomm hPunit
  refine ⟨μ, ?_, hμ⟩
  have hsq_vec : (μ ^ 2) • v₀ = v₀ := by
    symm
    calc v₀ = (parityOp N * parityOp N).toEuclideanLin v₀ := by
            rw [parityOp_mul_self, toEuclideanLin_one]
      _ = (parityOp N).toEuclideanLin ((parityOp N).toEuclideanLin v₀) :=
            toEuclideanLin_mul _ _ _
      _ = (μ ^ 2) • v₀ := by rw [hμ, map_smul, hμ, smul_smul, sq]
  have hnorm_zero : ‖(μ ^ 2 - 1) • v₀‖ = 0 := by
    rw [sub_smul, hsq_vec, one_smul, sub_self, norm_zero]
  rw [norm_smul, hv₀_norm, mul_one, norm_eq_zero] at hnorm_zero
  exact sq_eq_one_iff.mp (sub_eq_zero.mp hnorm_zero)

private lemma inner_eq_zero_of_unitary_anticonj {N : ℕ}
    {U S : Matrix (Fin N) (Fin N) ℂ} {v₀ : EuclideanSpace ℂ (Fin N)} {μ : ℂ}
    (hanticonj : Uᴴ * S * U = -S) (hμ_norm : ‖μ‖ = 1) (hv₀ : U.toEuclideanLin v₀ = μ • v₀) :
    ⟪v₀, S.toEuclideanLin v₀⟫_ℂ = 0 := by
  have hμ_conj : starRingEnd ℂ μ * μ = 1 := by
    rw [Complex.conj_mul', hμ_norm, Complex.ofReal_one, one_pow]
  have hneg : -⟪v₀, S.toEuclideanLin v₀⟫_ℂ = ⟪v₀, S.toEuclideanLin v₀⟫_ℂ := by
    calc -⟪v₀, S.toEuclideanLin v₀⟫_ℂ
        = ⟪v₀, (Uᴴ * S * U).toEuclideanLin v₀⟫_ℂ := by
            rw [hanticonj, toEuclideanLin_neg, inner_neg_right]
      _ = ⟪U.toEuclideanLin v₀, S.toEuclideanLin (U.toEuclideanLin v₀)⟫_ℂ := by
            rw [Matrix.mul_assoc, toEuclideanLin_mul, inner_toEuclideanLin_eq_conjTranspose,
              Matrix.conjTranspose_conjTranspose, toEuclideanLin_mul]
      _ = ⟪v₀, S.toEuclideanLin v₀⟫_ℂ := by
            rw [hv₀, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hμ_conj, one_mul]
  have htwo : (2 : ℂ) * ⟪v₀, S.toEuclideanLin v₀⟫_ℂ = 0 := by linear_combination -hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- At `b = 0`, any unit eigenstate `v₀` of a simple ascending eigenvalue of `ĥ(a, 0, ε)` has
vanishing `sin p̂` expectation value: `⟪v₀, (sin p̂) v₀⟫_ℂ = 0`. -/
theorem inner_sinMomentumOp_eq_zero_of_simple (N : ℕ) (a ε : ℝ)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a 0 ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a 0 ε).eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (harperOp N a 0 ε).toEuclideanLin v₀ =
      ((isHermitian_harperOp N a 0 ε).eigenvaluesInc n : ℂ) • v₀) :
    ⟪v₀, (sinMomentumOp N).toEuclideanLin v₀⟫_ℂ = 0 := by
  obtain ⟨μ, hμ_pm, hμ⟩ := exists_parityOp_eigenvalue_of_commute_simple
    (isHermitian_harperOp N a 0 ε) n hsimple hv₀_norm hv₀_eig
    (commute_parityOp_harperOp_zero N a ε)
  have hμ_norm : ‖μ‖ = 1 := by rcases hμ_pm with rfl | rfl <;> simp
  have hanticonj : (parityOp N)ᴴ * sinMomentumOp N * parityOp N = -sinMomentumOp N := by
    rw [parityOp_conjTranspose, parityOp_mul_sinMomentumOp_mul_parityOp]
  exact inner_eq_zero_of_unitary_anticonj hanticonj hμ_norm hμ

/-- At `b = 0`, every simple ascending eigenvalue of `ĥ(a, b, ε)` has zero derivative with
respect to `b`. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_zero (N : ℕ) (a ε : ℝ)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a 0 ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a 0 ε).eigenvaluesInc n) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n) 0 0 := by
  obtain ⟨v₀, hv₀_norm, hv₀_eig⟩ :=
    exists_unit_eigenvector_eigenvaluesInc (isHermitian_harperOp N a 0 ε) n
  have hHF := hasDerivAt_eigenvaluesInc_harperOp_of_simple N a 0 ε n hsimple hv₀_norm hv₀_eig
  have hzero := inner_sinMomentumOp_eq_zero_of_simple N a ε n hsimple hv₀_norm hv₀_eig
  simpa only [sinShiftedMomentumOp_zero, hzero, map_zero, mul_zero] using hHF

/-- Clock conjugation of `sin(p̂ - b)`:
`Ẑ * sin(p̂ - b) * Ẑ† = sin(p̂ - (b + 2π / N))`. -/
theorem clockOp_mul_sinShiftedMomentumOp_mul_conjTranspose (N : ℕ) (b : ℝ) :
    clockOp N * sinShiftedMomentumOp N b * (clockOp N)ᴴ =
      sinShiftedMomentumOp N (b + 2 * Real.pi / N) := by
  have h := clockOp_zpow_neg_mul_sinShiftedMomentumOp_mul_clockOp_zpow
    N (b + 2 * Real.pi / N) (-1)
  have harg : (b + 2 * Real.pi / N) + 2 * Real.pi * ((-1 : ℤ) : ℝ) / N = b := by
    push_cast; ring
  rwa [neg_neg, zpow_one, zpow_neg_one, clockOp_inv_eq_conjTranspose, harg] at h

/-- Half-step unitary anticonjugation of `sin(p̂ - π / N)` by `P̂ Ẑ†`:
`Ẑ * P̂ * sin(p̂ - π / N) * (P̂ * Ẑ†) = -sin(p̂ - π / N)`. -/
theorem clockOp_mul_parityOp_mul_sinShiftedMomentumOp_pi_div (N : ℕ) :
    clockOp N * parityOp N * sinShiftedMomentumOp N (Real.pi / N) *
        (parityOp N * (clockOp N)ᴴ) =
      -sinShiftedMomentumOp N (Real.pi / N) := by
  calc clockOp N * parityOp N * sinShiftedMomentumOp N (Real.pi / N) *
          (parityOp N * (clockOp N)ᴴ)
      = clockOp N * (parityOp N * sinShiftedMomentumOp N (Real.pi / N) * parityOp N) *
          (clockOp N)ᴴ := by simp only [Matrix.mul_assoc]
    _ = -(clockOp N * sinShiftedMomentumOp N (-(Real.pi / N)) * (clockOp N)ᴴ) := by
          rw [parityOp_mul_sinShiftedMomentumOp_mul_parityOp, Matrix.mul_neg, Matrix.neg_mul]
    _ = -sinShiftedMomentumOp N (-(Real.pi / N) + 2 * Real.pi / N) := by
          rw [clockOp_mul_sinShiftedMomentumOp_mul_conjTranspose]
    _ = -sinShiftedMomentumOp N (Real.pi / N) := by congr 2; ring

/-- At `b = π / N`, any unit eigenstate `v₀` of a simple ascending eigenvalue of
`ĥ(a, π / N, ε)` has vanishing `sin(p̂ - π / N)` expectation value:
`⟪v₀, sin(p̂ - π / N) v₀⟫_ℂ = 0`. -/
theorem inner_sinShiftedMomentumOp_pi_div_eq_zero_of_simple (N : ℕ) (a ε : ℝ)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc n)
    {v₀ : EuclideanSpace ℂ (Fin N)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (harperOp N a (Real.pi / N) ε).toEuclideanLin v₀ =
      ((isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc n : ℂ) • v₀) :
    ⟪v₀, (sinShiftedMomentumOp N (Real.pi / N)).toEuclideanLin v₀⟫_ℂ = 0 := by
  let U : Matrix (Fin N) (Fin N) ℂ := parityOp N * (clockOp N)ᴴ
  have hU_adj : Uᴴ = clockOp N * parityOp N := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, parityOp_conjTranspose]
  have hU_unitary : Uᴴ * U = 1 := by
    rw [hU_adj]; dsimp only [U]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (parityOp N) (parityOp N), parityOp_mul_self,
      Matrix.one_mul, clockOp_mul_conjTranspose_self]
  obtain ⟨μ, hμ_norm, hμ⟩ := exists_unitary_eigenvalue_of_commute_simple
    (isHermitian_harperOp N a (Real.pi / N) ε) n hsimple hv₀_norm hv₀_eig
    (commute_parityOp_mul_conjTranspose_clockOp_harperOp_pi_div N a ε) hU_unitary
  have hanticonj : Uᴴ * sinShiftedMomentumOp N (Real.pi / N) * U =
      -sinShiftedMomentumOp N (Real.pi / N) := by
    rw [hU_adj]; exact clockOp_mul_parityOp_mul_sinShiftedMomentumOp_pi_div N
  exact inner_eq_zero_of_unitary_anticonj hanticonj hμ_norm hμ

/-- At `b = π / N`, every simple ascending eigenvalue of `ĥ(a, b, ε)` has zero derivative with
respect to `b`. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_pi_div (N : ℕ) (a ε : ℝ)
    (n : Fin (Fintype.card (Fin N)))
    (hsimple : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc n) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n) 0 (Real.pi / N) := by
  obtain ⟨v₀, hv₀_norm, hv₀_eig⟩ :=
    exists_unit_eigenvector_eigenvaluesInc (isHermitian_harperOp N a (Real.pi / N) ε) n
  have hHF := hasDerivAt_eigenvaluesInc_harperOp_of_simple
    N a (Real.pi / N) ε n hsimple hv₀_norm hv₀_eig
  have hzero := inner_sinShiftedMomentumOp_pi_div_eq_zero_of_simple
    N a ε n hsimple hv₀_norm hv₀_eig
  simpa only [hzero, map_zero, mul_zero] using hHF

private lemma eigenvaluesInc_harperOp_congr_b (N : ℕ) (a ε : ℝ) {b₁ b₂ : ℝ} (hb : b₁ = b₂)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a b₁ ε).eigenvaluesInc j =
      (isHermitian_harperOp N a b₂ ε).eigenvaluesInc j := by
  subst hb; rfl

private lemma eigenvaluesInc_harperOp_odd_pi_div (N : ℕ) (a ε : ℝ) (q : ℤ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a ((2 * q + 1) * Real.pi / N) ε).eigenvaluesInc j =
      (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc j := by
  have harg : (2 * (q : ℝ) + 1) * Real.pi / N =
      Real.pi / N + 2 * Real.pi * (q : ℝ) / N := by ring
  exact (eigenvaluesInc_harperOp_congr_b N a ε harg j).trans
    (eigenvaluesInc_harperOp_add_two_pi_mul_div N a (Real.pi / N) ε q j)

private lemma hasDerivAt_eigenvaluesInc_harperOp_add_two_pi_mul_div
    (N : ℕ) (a r₀ ε : ℝ) (q : ℤ) (n : Fin (Fintype.card (Fin N))) {d : ℝ}
    (hd : HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n) d r₀) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n) d
      (r₀ + 2 * Real.pi * q / N) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  refine hd.congr fun t ↦ ?_
  have h1 : (isHermitian_harperOp N a (r₀ + 2 * Real.pi * q / N + t) ε).eigenvaluesInc n =
      (isHermitian_harperOp N a (r₀ + t) ε).eigenvaluesInc n :=
    (eigenvaluesInc_harperOp_congr_b N a ε (show r₀ + 2 * Real.pi * q / N + t =
      (r₀ + t) + 2 * Real.pi * q / N by ring) n).trans
      (eigenvaluesInc_harperOp_add_two_pi_mul_div N a (r₀ + t) ε q n)
  rw [h1, eigenvaluesInc_harperOp_add_two_pi_mul_div N a r₀ ε q n]

/-- At every integer multiple `b = 2π q / N` (`q ∈ ℤ`), each simple ascending eigenvalue of
`ĥ(a, b, ε)` has zero derivative with respect to `b`. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_two_pi_mul_div
    (N : ℕ) (a ε : ℝ) (q : ℤ) (n : Fin (Fintype.card (Fin N)))
    (hdistinct : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a (2 * Real.pi * q / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a (2 * Real.pi * q / N) ε).eigenvaluesInc n) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n)
      0 (2 * Real.pi * q / N) := by
  have hdistinct₀ : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a 0 ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a 0 ε).eigenvaluesInc n := fun m hmn ↦ by
    rw [← eigenvaluesInc_harperOp_two_pi_mul_div N a ε q m,
      ← eigenvaluesInc_harperOp_two_pi_mul_div N a ε q n]
    exact hdistinct m hmn
  simpa only [zero_add] using
    hasDerivAt_eigenvaluesInc_harperOp_add_two_pi_mul_div N a 0 ε q n
      (hasDerivAt_eigenvaluesInc_harperOp_zero N a ε n hdistinct₀)

/-- At every odd multiple `b = (2q + 1) π / N` (`q ∈ ℤ`), each simple ascending eigenvalue of
`ĥ(a, b, ε)` has zero derivative with respect to `b`. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_odd_pi_mul_div
    (N : ℕ) (a ε : ℝ) (q : ℤ) (n : Fin (Fintype.card (Fin N)))
    (hdistinct : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a ((2 * q + 1) * Real.pi / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a ((2 * q + 1) * Real.pi / N) ε).eigenvaluesInc n) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n)
      0 ((2 * q + 1) * Real.pi / N) := by
  have hdistinct₁ : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a (Real.pi / N) ε).eigenvaluesInc n := fun m hmn ↦ by
    rw [← eigenvaluesInc_harperOp_odd_pi_div N a ε q m,
      ← eigenvaluesInc_harperOp_odd_pi_div N a ε q n]
    exact hdistinct m hmn
  have hstep := hasDerivAt_eigenvaluesInc_harperOp_add_two_pi_mul_div N a (Real.pi / N) ε q n
    (hasDerivAt_eigenvaluesInc_harperOp_pi_div N a ε n hdistinct₁)
  rwa [show Real.pi / N + 2 * Real.pi * (q : ℝ) / N = (2 * (q : ℝ) + 1) * Real.pi / N by ring]
    at hstep

/-- For every integer `k ∈ ℤ`, each simple ascending eigenvalue `λ_n(b)` of the quantized
Harper operator `ĥ(a, b, ε)` has vanishing derivative with respect to `b` at `b = k π / N`. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_pi_mul_div
    (N : ℕ) (a ε : ℝ) (k : ℤ) (n : Fin (Fintype.card (Fin N)))
    (hdistinct : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a (k * Real.pi / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a (k * Real.pi / N) ε).eigenvaluesInc n) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n)
      0 (k * Real.pi / N) := by
  rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have harg : ((q + q : ℤ) : ℝ) * Real.pi / N = 2 * Real.pi * (q : ℝ) / N := by
      push_cast; ring
    have h := hasDerivAt_eigenvaluesInc_harperOp_two_pi_mul_div N a ε q n fun m hmn ↦ by
      rw [← eigenvaluesInc_harperOp_congr_b N a ε harg m,
        ← eigenvaluesInc_harperOp_congr_b N a ε harg n]
      exact hdistinct m hmn
    rwa [← harg] at h
  · have harg : ((2 * q + 1 : ℤ) : ℝ) * Real.pi / N =
        (2 * (q : ℝ) + 1) * Real.pi / N := by push_cast; ring
    have h := hasDerivAt_eigenvaluesInc_harperOp_odd_pi_mul_div N a ε q n fun m hmn ↦ by
      rw [← eigenvaluesInc_harperOp_congr_b N a ε harg m,
        ← eigenvaluesInc_harperOp_congr_b N a ε harg n]
      exact hdistinct m hmn
    rwa [← harg] at h

/-- `deriv` form of the vanishing eigenvalue derivative at every half-period lattice point
`b = k π / N` (`k ∈ ℤ`). -/
theorem deriv_eigenvaluesInc_harperOp_pi_mul_div
    (N : ℕ) (a ε : ℝ) (k : ℤ) (n : Fin (Fintype.card (Fin N)))
    (hdistinct : ∀ m : Fin (Fintype.card (Fin N)), m ≠ n →
      (isHermitian_harperOp N a (k * Real.pi / N) ε).eigenvaluesInc m ≠
        (isHermitian_harperOp N a (k * Real.pi / N) ε).eigenvaluesInc n) :
    deriv (fun b ↦ (isHermitian_harperOp N a b ε).eigenvaluesInc n) (k * Real.pi / N) = 0 :=
  (hasDerivAt_eigenvaluesInc_harperOp_pi_mul_div N a ε k n hdistinct).deriv

private lemma apply_eq_of_eigenvaluesInc_eq_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) {m n : Fin (Fintype.card (Fin 2))} (hmn : m ≠ n)
    (heq : hA.eigenvaluesInc m = hA.eigenvaluesInc n) (i l : Fin 2) :
    A i l = if i = l then (hA.eigenvaluesInc n : ℂ) else 0 := by
  have hj_eq : ∀ j : Fin (Fintype.card (Fin 2)), hA.eigenvaluesInc j = hA.eigenvaluesInc n :=
    fun j ↦ by
      have hj := j.isLt; have hm := m.isLt; have hn := n.isLt
      have hne := Fin.val_ne_of_ne hmn
      simp only [Fintype.card_fin] at hj hm hn
      have hjm : j = m ∨ j = n := by rw [Fin.ext_iff, Fin.ext_iff]; omega
      rcases hjm with rfl | rfl; exacts [heq, rfl]
  let e := eigenvectorBasisInc hA
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single l (1 : ℂ))
  have hx : A.toEuclideanLin x = (hA.eigenvaluesInc n : ℂ) • x := by
    conv_lhs => rw [← e.sum_repr' x]
    rw [map_sum]
    have hsum : ∑ j, A.toEuclideanLin (⟪e j, x⟫_ℂ • e j) =
        ∑ j, (hA.eigenvaluesInc n : ℂ) • (⟪e j, x⟫_ℂ • e j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, toEuclideanLin_eigenvectorBasisInc, hj_eq j, smul_comm]
    rw [hsum, ← Finset.smul_sum, e.sum_repr' x]
  have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hx
  rw [toEuclideanLin_apply_entry, Matrix.mulVec_single_one, Matrix.col_apply, PiLp.smul_apply,
    WithLp.ofLp_toLp, Pi.single_apply, smul_eq_mul] at hi
  simpa only [mul_ite, mul_one, mul_zero] using hi

/-- Unconditional coupled (`a = 1, ε = 1, N = 2`) witness: every ascending eigenvalue of
`ĥ(2, 1, b, 1)` is simple at all `b = k π / 2` (`k ∈ ℤ`) and has zero derivative there. -/
theorem hasDerivAt_eigenvaluesInc_harperOp_two_one_one
    (k : ℤ) (n : Fin (Fintype.card (Fin 2))) :
    HasDerivAt (fun b ↦ (isHermitian_harperOp 2 1 b 1).eigenvaluesInc n)
      0 (k * Real.pi / (2 : ℕ)) := by
  refine hasDerivAt_eigenvaluesInc_harperOp_pi_mul_div 2 1 1 k n fun m hmn heq ↦ ?_
  rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have harg : ((q + q : ℤ) : ℝ) * Real.pi / (2 : ℕ) = 2 * Real.pi * (q : ℝ) / (2 : ℕ) := by
      push_cast; ring
    have heq₀ : (isHermitian_harperOp 2 1 0 1).eigenvaluesInc m =
        (isHermitian_harperOp 2 1 0 1).eigenvaluesInc n := by
      rw [← eigenvaluesInc_harperOp_two_pi_mul_div 2 1 1 q m,
        ← eigenvaluesInc_harperOp_two_pi_mul_div 2 1 1 q n,
        ← eigenvaluesInc_harperOp_congr_b 2 1 1 harg m,
        ← eigenvaluesInc_harperOp_congr_b 2 1 1 harg n]
      exact heq
    have h10 : harperOp 2 1 0 1 1 0 = 0 := by
      simpa using apply_eq_of_eigenvaluesInc_eq_fin_two
        (isHermitian_harperOp 2 1 0 1) hmn heq₀ 1 0
    rw [harperOp_def, cosShiftedMomentumOp_zero, cosMomentumOp_def,
      cosAngleOp_eq_diagonal] at h10
    simp [Matrix.conjTranspose_apply] at h10
  · have harg : ((2 * q + 1 : ℤ) : ℝ) * Real.pi / (2 : ℕ) =
        (2 * (q : ℝ) + 1) * Real.pi / (2 : ℕ) := by push_cast; ring
    have heq₁ : (isHermitian_harperOp 2 1 (Real.pi / (2 : ℕ)) 1).eigenvaluesInc m =
        (isHermitian_harperOp 2 1 (Real.pi / (2 : ℕ)) 1).eigenvaluesInc n := by
      rw [← eigenvaluesInc_harperOp_odd_pi_div 2 1 1 q m,
        ← eigenvaluesInc_harperOp_odd_pi_div 2 1 1 q n,
        ← eigenvaluesInc_harperOp_congr_b 2 1 1 harg m,
        ← eigenvaluesInc_harperOp_congr_b 2 1 1 harg n]
      exact heq
    have h00 := apply_eq_of_eigenvaluesInc_eq_fin_two
      (isHermitian_harperOp 2 1 (Real.pi / (2 : ℕ)) 1) hmn heq₁ 0 0
    have h11 := apply_eq_of_eigenvaluesInc_eq_fin_two
      (isHermitian_harperOp 2 1 (Real.pi / (2 : ℕ)) 1) hmn heq₁ 1 1
    have hdiag : harperOp 2 1 (Real.pi / (2 : ℕ)) 1 0 0 =
        harperOp 2 1 (Real.pi / (2 : ℕ)) 1 1 1 := by
      simpa using h00.trans h11.symm
    rw [harperOp_def, cosShiftedMomentumOp_def, cosMomentumOp_def, sinMomentumOp_def,
      cosAngleOp_eq_diagonal] at hdiag
    simp only [Nat.cast_ofNat, Fin.val_zero, Fin.val_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, shiftOp_apply_mod,
      ↓reduceIte, smul_eq_mul] at hdiag
    norm_num [Real.cos_pi] at hdiag

end Papers.arxiv_2507_11696
