module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.LorentzianDirac4D
public import Papers.arxiv_2502_18105.AlmostCommutativeProduct

import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Induced Pseudo-Riemannian Trace Metrics and 4D Lorentz Signature Emergence

Formalization of Section 5.3 (`L2410–2610`) of Gaston Nieuviarts, *Emergence of Lorentz symmetry
from an almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`), under standard Lean
axioms:

1. Induced operators `γ_K^μ := K γ̃^μ` (`gammaK`), preservation of unitarity (`gammaK_unitary`)
   and general-coordinate `K`-self-adjointness (`gammaK_kSelfAdjoint`,
   `gammaK_unitary_and_kSelfAdjoint`).
2. Normalized matrix trace metrics `traceMetric`,
   signature relation `\label{PropChgMets}`, equivalence
   of twisted and `K`-Clifford relations (`\label{EqMetgtw}` ↔ `\label{EqMetgkcli}`), and
   KO-dimension 6 parity arithmetic (`koDim6_signature_parity`).
3. Trace orthogonality of the `2^(2m)` ordered Clifford matrix products
   (`trace_matrixBasisProd_mul_eq_zero`, footnote `L2537`), the main 4D Lorentz signature emergence
   theorem (`almostCommutative_lorentz_signature_4d`, Proposition `L2516–2603`), and its concrete
   4D chiral Dirac instantiation (`almostCommutative_lorentz_4d_dirac_witness`).

## Main declarations

* `Papers.arxiv_2502_18105.gammaK`,
  `Papers.arxiv_2502_18105.gammaK_unitary`,
  `Papers.arxiv_2502_18105.gammaK_kSelfAdjoint`,
  `Papers.arxiv_2502_18105.gammaK_unitary_and_kSelfAdjoint`,
  `Papers.arxiv_2502_18105.traceMetric`,
  `Papers.arxiv_2502_18105.propChgMets`,
  `Papers.arxiv_2502_18105.twistedClifford_iff_kClifford`,
  `Papers.arxiv_2502_18105.koDim6_signature_parity`
* `Papers.arxiv_2502_18105.trace_matrixBasisProd_eq_zero_of_ne_empty`,
  `Papers.arxiv_2502_18105.trace_matrixBasisProd_mul_eq_zero`,
  `Papers.arxiv_2502_18105.almostCommutative_lorentz_signature_4d`,
  `Papers.arxiv_2502_18105.almostCommutative_lorentz_4d_dirac_witness`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §5.3 (`L2410–2610`, Proposition `L2516–2603`).
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. Induced `γ_K` Operators, Trace Metrics, and KO-Dimension 6 Arithmetic (§5.3) -/

section InducedMetricsAndParity

/-- Induced pseudo-Riemannian Dirac matrices `γ_K^μ := K * γ̃^μ` (`L2422`). -/
@[expose] def gammaK {ι N : Type*} [Fintype N]
    (K : Matrix N N ℂ) (γTilde : ι → Matrix N N ℂ) (a : ι) : Matrix N N ℂ :=
  K * γTilde a

/-- Definitional unfolding of `gammaK`. -/
theorem gammaK_def {ι N : Type*} [Fintype N]
    (K : Matrix N N ℂ) (γTilde : ι → Matrix N N ℂ) (a : ι) :
    gammaK K γTilde a = K * γTilde a := rfl

/-- Evaluation of `gammaK`. -/
@[simp] theorem gammaK_apply {ι N : Type*} [Fintype N]
    (K : Matrix N N ℂ) (γTilde : ι → Matrix N N ℂ) (a : ι) :
    gammaK K γTilde a = K * γTilde a := rfl

/-- First part of Proposition `L2424`: if `γ̃^a` is unitary (as in a `g_R`-orthonormal
basis), then `γ_K^a = K γ̃^a` is unitary. -/
theorem gammaK_unitary {ι N : Type*} [Fintype N] [DecidableEq N]
    {K : Matrix N N ℂ} (hKsq : K * K = 1) (hKadj : Matrix.conjTranspose K = K)
    (γTilde : ι → Matrix N N ℂ) (a : ι)
    (hunit : γTilde a ∈ Matrix.unitaryGroup N ℂ) :
    gammaK K γTilde a ∈ Matrix.unitaryGroup N ℂ := by
  have hKunit : K ∈ Matrix.unitaryGroup N ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose, hKadj, hKsq])
  rw [gammaK_def]
  exact Submonoid.mul_mem (Matrix.unitaryGroup N ℂ) hKunit hunit

/-- Second part of Proposition `L2424`: in a general coordinate
basis where `γ̃^μ` is self-adjoint (not necessarily unitary), `γ_K^μ = K γ̃^μ` is
`K`-self-adjoint, `(γ_K^μ)^{†_K} = γ_K^μ`. -/
theorem gammaK_kSelfAdjoint {ι N : Type*} [Fintype N] [DecidableEq N]
    {K : Matrix N N ℂ} (hKsq : K * K = 1) (hKadj : Matrix.conjTranspose K = K)
    (γTilde : ι → Matrix N N ℂ) (μ : ι)
    (hsa : Matrix.conjTranspose (γTilde μ) = γTilde μ) :
    K * Matrix.conjTranspose (gammaK K γTilde μ) * K = gammaK K γTilde μ ∧
      twistAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) K)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (gammaK K γTilde μ)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (gammaK K γTilde μ) := by
  have hK_adj_eq : K * Matrix.conjTranspose (gammaK K γTilde μ) * K = gammaK K γTilde μ := by
    rw [gammaK_def, Matrix.conjTranspose_mul, hsa, hKadj]
    calc K * (γTilde μ * K) * K = K * γTilde μ * (K * K) := by simp only [Matrix.mul_assoc]
      _ = K * γTilde μ := by rw [hKsq, Matrix.mul_one]
  have hKfund : IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) K) := by
    rw [isFundamentalTwist_iff, Unitary.mem_iff, IsSelfAdjoint,
      ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose, hKadj,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    exact ⟨⟨congrArg _ hKsq, congrArg _ hKsq⟩, rfl⟩
  have htw_adj : twistAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) K)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (gammaK K γTilde μ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (gammaK K γTilde μ) := by
    rw [hKfund.twistAdjoint_eq, ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      Matrix.star_eq_conjTranspose, ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hK_adj_eq]
  exact ⟨hK_adj_eq, htw_adj⟩

/-- Proposition `L2424`: `γ_K^a = K γ̃^a` is unitary whenever `γ̃^a`
is unitary (e.g. in a `g_R`-orthonormal basis), and `γ_K^μ = K γ̃^μ` is `K`-self-adjoint
`(γ_K^μ)^{†_K} = γ_K^μ` whenever `γ̃^μ` is self-adjoint (e.g. in a general coordinate basis,
without requiring `γ̃^μ` to be unitary). -/
theorem gammaK_unitary_and_kSelfAdjoint {ι N : Type*} [Fintype N] [DecidableEq N]
    {K : Matrix N N ℂ} (hKsq : K * K = 1) (hKadj : Matrix.conjTranspose K = K)
    (γTilde : ι → Matrix N N ℂ) :
    (∀ a : ι, γTilde a ∈ Matrix.unitaryGroup N ℂ →
      gammaK K γTilde a ∈ Matrix.unitaryGroup N ℂ) ∧
    (∀ μ : ι, Matrix.conjTranspose (γTilde μ) = γTilde μ →
      K * Matrix.conjTranspose (gammaK K γTilde μ) * K = gammaK K γTilde μ ∧
        twistAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) K)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (gammaK K γTilde μ)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (gammaK K γTilde μ)) :=
  ⟨fun a ↦ gammaK_unitary hKsq hKadj γTilde a,
   fun μ ↦ gammaK_kSelfAdjoint hKsq hKadj γTilde μ⟩

example :
    let K : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let γTilde : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (2 : ℂ) • 1
    γTilde 0 ∉ Matrix.unitaryGroup (Fin 2) ℂ ∧
      K * Matrix.conjTranspose (gammaK K γTilde 0) * K = gammaK K γTilde 0 := by
  intro K γTilde
  have hKsq : K * K = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hKadj : Matrix.conjTranspose K = K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hsa : Matrix.conjTranspose (γTilde 0) = γTilde 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γTilde]
  have hnot : γTilde 0 ∉ Matrix.unitaryGroup (Fin 2) ℂ := fun h ↦ by
    have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
      (Matrix.mem_unitaryGroup_iff.mp h)
    simp [γTilde] at hmul
    norm_num at hmul
  exact ⟨hnot, (gammaK_kSelfAdjoint hKsq hKadj γTilde 0 hsa).1⟩

/-- Normalized matrix trace metric `(2^m)⁻¹ tr(γ^a γ^b)`. -/
@[expose] def traceMetric {ι N : Type*} [Fintype N]
    (m : ℕ) (γ : ι → Matrix N N ℂ) (a b : ι) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * Matrix.trace (γ a * γ b)

/-- Definitional unfolding of `traceMetric`. -/
theorem traceMetric_def {ι N : Type*} [Fintype N]
    (m : ℕ) (γ : ι → Matrix N N ℂ) (a b : ι) :
    traceMetric m γ a b = ((2 : ℂ) ^ m)⁻¹ * Matrix.trace (γ a * γ b) := rfl

/-- Evaluation of `traceMetric`. -/
@[simp] theorem traceMetric_apply {ι N : Type*} [Fintype N]
    (m : ℕ) (γ : ι → Matrix N N ℂ) (a b : ι) :
    traceMetric m γ a b = ((2 : ℂ) ^ m)⁻¹ * Matrix.trace (γ a * γ b) := rfl

/-- Proposition `\label{PropChgMets}` (`L2453–2472`):
in an orthonormal basis where `ρ(γ̃^a) = s(a) γ̃^a` (`s(a)² = 1`) and `g_R^{ab} = δ_{ab}`,
`γ_K^a = K γ̃^a` satisfies `ρ(γ_K^a) = s(a) γ_K^a`, `g_K^{ab} = 0` for `a ≠ b`,
`g_K^{aa} = s(a)`, and `g_K^{ab} = g_K^{aa} g_R^{ab}`. -/
theorem propChgMets {ι N : Type*} [Fintype N] [DecidableEq N]
    (m : ℕ) {K : Matrix N N ℂ} (hKsq : K * K = 1) (γTilde : ι → Matrix N N ℂ)
    (s : ι → ℝ) (hs : ∀ a, s a ^ 2 = 1)
    (hρ : ∀ a, K * γTilde a * K = (s a : ℂ) • γTilde a)
    (hdiag : ∀ a b, a ≠ b → traceMetric m γTilde a b = 0)
    (hunit_diag : ∀ a, traceMetric m γTilde a a = 1) :
    let γK := gammaK K γTilde
    (∀ a, K * γK a * K = (s a : ℂ) • γK a) ∧
      (∀ a b, traceMetric m γTilde a b = (s a : ℂ) * traceMetric m γK a b) ∧
      (∀ a b, a ≠ b → traceMetric m γK a b = 0) ∧
      (∀ a, traceMetric m γK a a = (s a : ℂ)) ∧
      (∀ a b, traceMetric m γK a b = traceMetric m γK a a * traceMetric m γTilde a b) := by
  intro γK
  have hρK : ∀ a, K * γK a * K = (s a : ℂ) • γK a := fun a ↦ by
    dsimp only [γK]; rw [gammaK_def]
    calc K * (K * γTilde a) * K
        = (K * K) * γTilde a * K := by simp only [Matrix.mul_assoc]
      _ = γTilde a * K := by rw [hKsq, Matrix.one_mul]
      _ = (K * K) * γTilde a * K := by rw [hKsq, Matrix.one_mul]
      _ = K * (K * γTilde a * K) := by simp only [Matrix.mul_assoc]
      _ = (s a : ℂ) • (K * γTilde a) := by rw [hρ a, Algebra.mul_smul_comm]
  have htr : ∀ a b, traceMetric m γTilde a b = (s a : ℂ) * traceMetric m γK a b := fun a b ↦ by
    have hprod : γTilde a * γTilde b = (s a : ℂ) • (γK a * γK b) := by
      calc γTilde a * γTilde b = ((K * K) * γTilde a) * ((K * K) * γTilde b) := by
            simp only [hKsq, Matrix.one_mul]
        _ = (K * (K * γTilde a) * K) * (K * γTilde b) := by simp only [Matrix.mul_assoc]
        _ = ((s a : ℂ) • γK a) * γK b := by
            change (K * γK a * K) * γK b = _
            rw [hρK a]
        _ = (s a : ℂ) • (γK a * γK b) := Algebra.smul_mul_assoc _ _ _
    simp only [traceMetric_apply, hprod, Matrix.trace_smul, smul_eq_mul]
    ring
  have hs_sq : ∀ a, (s a : ℂ) * (s a : ℂ) = 1 := fun a ↦ by
    rw [← Complex.ofReal_mul, ← sq, hs a, Complex.ofReal_one]
  have hs_ne : ∀ a, (s a : ℂ) ≠ 0 := fun a hz ↦ by
    have h1 := hs_sq a; rw [hz, zero_mul] at h1; exact zero_ne_one h1
  have hgK_off : ∀ a b, a ≠ b → traceMetric m γK a b = 0 := fun a b hab ↦ by
    have h0 := htr a b
    rw [hdiag a b hab] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (hs_ne a)
  have hgK_diag : ∀ a, traceMetric m γK a a = (s a : ℂ) := fun a ↦ by
    have h1 := htr a a
    rw [hunit_diag a] at h1
    calc traceMetric m γK a a = (s a : ℂ) * ((s a : ℂ) * traceMetric m γK a a) := by
          rw [← mul_assoc, hs_sq a, one_mul]
      _ = (s a : ℂ) := by rw [← h1, mul_one]
  refine ⟨hρK, htr, hgK_off, hgK_diag, fun a b ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; rw [hgK_diag a, hunit_diag a, mul_one]
  · rw [hgK_off a b hab, hdiag a b hab, mul_zero]

/-- Equivalence of the twisted Clifford relation `\label{EqMetgtw}` (`L2495`) and the
`K`-Clifford relation `\label{EqMetgkcli}` (`L2500`). -/
theorem twistedClifford_iff_kClifford {ι N : Type*} [Fintype N] [DecidableEq N]
    {K : Matrix N N ℂ} (hKsq : K * K = 1) (γK : ι → Matrix N N ℂ)
    (s : ι → ℝ) (hs : ∀ a, s a ^ 2 = 1) (hρK : ∀ a, K * γK a * K = (s a : ℂ) • γK a)
    (gR gK : ι → ι → ℝ) (hrel : ∀ a b, gR a b = s a * gK a b) (a b : ι) :
    let γTilde := fun i ↦ K * γK i
    (γTilde a * γTilde b + K * (γTilde b * γTilde a) * K =
        ((2 * gR a b : ℝ) : ℂ) • (1 : Matrix N N ℂ)) ↔
      (γK a * γK b + γK b * γK a = ((2 * gK a b : ℝ) : ℂ) • (1 : Matrix N N ℂ)) := by
  intro γTilde
  have h1 : γTilde a * γTilde b = (s a : ℂ) • (γK a * γK b) := by
    dsimp only [γTilde]
    calc (K * γK a) * (K * γK b) = (K * γK a * K) * γK b := by simp only [Matrix.mul_assoc]
      _ = (s a : ℂ) • (γK a * γK b) := by rw [hρK a, Algebra.smul_mul_assoc]
  have h2 : K * (γTilde b * γTilde a) * K = (s a : ℂ) • (γK b * γK a) := by
    dsimp only [γTilde]
    calc K * ((K * γK b) * (K * γK a)) * K
        = ((K * K) * γK b) * (K * γK a * K) := by simp only [Matrix.mul_assoc]
      _ = (s a : ℂ) • (γK b * γK a) := by rw [hKsq, Matrix.one_mul, hρK a, Algebra.mul_smul_comm]
  have hs_ne : (s a : ℂ) ≠ 0 := fun hz ↦ by
    have hsq : (s a : ℂ) * (s a : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, hs a, Complex.ofReal_one]
    rw [hz, zero_mul] at hsq
    exact zero_ne_one hsq
  have hrhs : ((2 * gR a b : ℝ) : ℂ) • (1 : Matrix N N ℂ) =
      (s a : ℂ) • (((2 * gK a b : ℝ) : ℂ) • (1 : Matrix N N ℂ)) := by
    rw [smul_smul, hrel a b, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
  rw [h1, h2, ← smul_add, hrhs]
  exact ⟨fun h ↦ smul_right_injective _ hs_ne h, fun h ↦ congrArg ((s a : ℂ) • ·) h⟩

/-- Compatibility between Hermiticity of `γ̃^a = K γ_K^a` and signed Hermiticity
`(γ_K^a)† = g_K^a γ_K^a` (`L2424`, `L2589`). -/
theorem kGamma_conjTranspose_of_tilde_hermitian {N : Type*} [Fintype N] [DecidableEq N]
    {K A : Matrix N N ℂ} (hKsq : K * K = 1) (hKadj : Matrix.conjTranspose K = K)
    (htilde : Matrix.conjTranspose (K * A) = K * A)
    {s : ℝ} (hρ : K * A * K = (s : ℂ) • A) :
    Matrix.conjTranspose A = (s : ℂ) • A := by
  rw [Matrix.conjTranspose_mul, hKadj] at htilde
  calc Matrix.conjTranspose A = Matrix.conjTranspose A * (K * K) := by rw [hKsq, Matrix.mul_one]
    _ = (Matrix.conjTranspose A * K) * K := by simp only [Matrix.mul_assoc]
    _ = K * A * K := by rw [htilde]
    _ = (s : ℂ) • A := hρ

/-- KO-dimension 6 arithmetic (`L2512`): `2 * (n - m) = 8 * N + 6` yields `n = 4 * N + m + 3`, so
even `m` forces odd `n` (`ε' = -1`) and odd `m` forces even `n` (`ε' = 1`). -/
theorem koDim6_signature_parity {m n : ℕ} {N : ℤ}
    (h : 2 * ((n : ℤ) - m) = 8 * N + 6) :
    (n : ℤ) = 4 * N + m + 3 ∧ (Even m → Odd n) ∧ (Odd m → Even n) := by
  have hn : (n : ℤ) = 4 * N + m + 3 := by omega
  refine ⟨hn, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hmod : ((n % 2 : ℕ) : ℤ) = 1 := by omega
    exact Nat.odd_iff.mpr (by exact_mod_cast hmod)
  · have hmod : ((n % 2 : ℕ) : ℤ) = 0 := by omega
    exact Nat.even_iff.mpr (by exact_mod_cast hmod)

end InducedMetricsAndParity

/-! ### 2. Basis Trace Orthogonality and 4D Lorentz Signature Emergence (§5.3) -/

section Emergence4D

/-- Footnote `L2537` (vanishing trace of nontrivial Clifford basis products): in even dimension
`2m`, every non-empty ordered product `matrixBasisProd γ u` (`u ≠ ∅`) has zero matrix trace. -/
theorem trace_matrixBasisProd_eq_zero_of_ne_empty {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin (2 * m) → ℝ) (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    {u : Finset (Fin (2 * m))} (hu : u ≠ ∅) :
    Matrix.trace (matrixBasisProd γ u) = 0 := by
  have hex : ∃ a : Fin (2 * m),
      matrixBasisProd γ u * γ a = -(γ a * matrixBasisProd γ u) := by
    by_cases hev : Even u.card
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hu
      have hpos : 1 ≤ u.card := Finset.card_pos.mpr ⟨a, ha⟩
      have hodd : Odd (u.card - 1) := by obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
      have hcomm := matrixBasisProd_mul_generator sig γ hanti u a
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), hodd.neg_one_pow, neg_one_smul] at hcomm
      exact ⟨a, hcomm⟩
    · have hodd : Odd u.card := Nat.not_even_iff_odd.mp hev
      have hne_univ : u ≠ Finset.univ := fun h ↦ by
        subst h; rw [Finset.card_fin] at hodd
        exact Nat.not_odd_iff_even.mpr (⟨m, by omega⟩ : Even (2 * m)) hodd
      have hex_not : ∃ a : Fin (2 * m), a ∉ u := by
        by_contra hnone
        push Not at hnone
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hnone)
      obtain ⟨a, ha⟩ := hex_not
      have hcomm := matrixBasisProd_mul_generator sig γ hanti u a
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), hodd.neg_one_pow, neg_one_smul] at hcomm
      exact ⟨a, hcomm⟩
  obtain ⟨a, ha_anti⟩ := hex
  have haa : γ a * γ a = (sig a : ℂ) • 1 := by
    have h := hanti a a
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← two_smul ℂ, ← smul_smul] at h
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
  have hmul_anti : γ a * (matrixBasisProd γ u * γ a) =
      -((sig a : ℂ) • matrixBasisProd γ u) := by
    rw [ha_anti, Matrix.mul_neg, ← Matrix.mul_assoc, haa, Algebra.smul_mul_assoc, Matrix.one_mul]
  have htr1 : Matrix.trace (γ a * (matrixBasisProd γ u * γ a)) =
      (sig a : ℂ) * Matrix.trace (matrixBasisProd γ u) := by
    rw [Matrix.trace_mul_comm (γ a), Matrix.mul_assoc, haa, Algebra.mul_smul_comm,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have htr2 : Matrix.trace (γ a * (matrixBasisProd γ u * γ a)) =
      -(sig a : ℂ) * Matrix.trace (matrixBasisProd γ u) := by
    rw [hmul_anti, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_mul]
  have hsig_ne : (sig a : ℂ) ≠ 0 := fun hz ↦ by
    have h1 := hsig.mul_self a
    have h2 : (sig a : ℂ) * (sig a : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, h1, Complex.ofReal_one]
    rw [hz, zero_mul] at h2
    exact zero_ne_one h2
  have h2 : (2 * (sig a : ℂ)) * Matrix.trace (matrixBasisProd γ u) = 0 := by
    calc (2 * (sig a : ℂ)) * Matrix.trace (matrixBasisProd γ u)
        = (sig a : ℂ) * Matrix.trace (matrixBasisProd γ u) -
            -(sig a : ℂ) * Matrix.trace (matrixBasisProd γ u) := by ring
      _ = 0 := by rw [← htr1, ← htr2, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hsig_ne)

/-- Footnote `L2537` (trace orthogonality): distinct ordered Clifford matrix products
`matrixBasisProd γ s` and `matrixBasisProd γ t` (`s ≠ t`) are trace-orthogonal. -/
theorem trace_matrixBasisProd_mul_eq_zero {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin (2 * m) → ℝ) (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    {s t : Finset (Fin (2 * m))} (hst : s ≠ t) :
    Matrix.trace (matrixBasisProd γ s * matrixBasisProd γ t) = 0 := by
  let e := Pi.basisFun ℝ (Fin (2 * m))
  let g := PseudoEuclidean.signedBilinForm sig
  have hg : g.IsSymm := PseudoEuclidean.isSymm_signedBilinForm sig
  let Q := (bilinQuadForm g).baseChange ℂ
  let b := complexVectorBasis e
  have hbasis_eval : ∀ a b : Fin (2 * m), g (e a) (e b) = if a = b then sig a else 0 :=
    fun a b ↦ by
      dsimp only [g, e]
      rw [PseudoEuclidean.signedBilinForm_apply]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        refine (Finset.sum_eq_single a (fun i _ hia ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ a) h)).trans (by simp)
        simp [hia]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hia : i = a
        · simp [hia, Ne.symm hab]
        · simp [hia]
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦ by
    dsimp [Function.onFun]
    rw [associated_baseChange_complexVectorBasis hg e hbasis_eval,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  have hQ : ∀ i : Fin (2 * m), Q (b i) = 1 ∨ Q (b i) = -1 := fun i ↦ by
    have hq : Q (b i) = (sig i : ℂ) := by
      dsimp only [Q, b]
      rw [complexVectorBasis_apply, QuadraticForm.baseChange_tmul, one_mul,
        bilinQuadForm_apply, hbasis_eval i i]
      simp
    rw [hq]
    rcases PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig i with h1 | h1
    · left; rw [h1, Complex.ofReal_one]
    · right; rw [h1, Complex.ofReal_neg, Complex.ofReal_one]
  have hprod := CliffordAlgebra.basis_mul_basis_eq_or hb hQ s t
  let hom := cliffordHomOfAnticomm sig γ hanti
  have him : ∀ u : Finset (Fin (2 * m)),
      hom (CliffordAlgebra.basis Q b u) = matrixBasisProd γ u := fun u ↦ by
    rw [← orderedBasisProd_eq_basis hg e hbasis_eval u]
    exact cliffordHomOfAnticomm_orderedBasisProd sig γ hanti u
  have hne : symmDiff s t ≠ ∅ := fun h ↦ hst (symmDiff_eq_bot.mp h)
  rcases hprod with h | h
  · have hm := congrArg hom h
    rw [map_mul, him s, him t, him (symmDiff s t)] at hm
    rw [hm]
    exact trace_matrixBasisProd_eq_zero_of_ne_empty sig hsig γ hanti hne
  · have hm := congrArg hom h
    rw [map_mul, map_neg, him s, him t, him (symmDiff s t)] at hm
    rw [hm, Matrix.trace_neg, trace_matrixBasisProd_eq_zero_of_ne_empty sig hsig γ hanti hne,
      neg_zero]

private lemma gamma_anticomm_basis_card_4 {N : Type*} [Fintype N] [DecidableEq N]
    (Γ : Matrix N N ℂ) (γ : Fin 4 → Matrix N N ℂ)
    (hΓγ : ∀ a : Fin 4, Γ * γ a = -(γ a * Γ)) (s : Finset (Fin 4)) :
    Γ * matrixBasisProd γ s = ((-1 : ℂ) ^ s.card) • (matrixBasisProd γ s * Γ) := by
  have hlist : ∀ l : List (Fin 4),
      Γ * (l.map γ).prod = ((-1 : ℂ) ^ l.length) • ((l.map γ).prod * Γ) := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      calc Γ * (γ a * (l.map γ).prod) = (Γ * γ a) * (l.map γ).prod := by
            simp only [Matrix.mul_assoc]
        _ = -(γ a * (Γ * (l.map γ).prod)) := by
            rw [hΓγ a, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(γ a * (((-1 : ℂ) ^ l.length) • ((l.map γ).prod * Γ))) := by rw [ih]
        _ = ((-1 : ℂ) * (-1 : ℂ) ^ l.length) • ((γ a * (l.map γ).prod) * Γ) := by
            rw [Algebra.mul_smul_comm, ← neg_one_smul ℂ, smul_smul, Matrix.mul_assoc]
  rw [matrixBasisProd_def, hlist (s.sort (· ≤ ·)), s.length_sort (· ≤ ·)]

private lemma sort_card_three_eq {a₁ a₂ a₃ : Fin 4} :
    ∀ l : List (Fin 4), l = [a₁, a₂, a₃] → l.SortedLT →
      a₁ < a₂ ∧ a₂ < a₃ := by
  rintro l rfl hs
  have hpw := hs.pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpw
  exact ⟨hpw.1.1, hpw.2.1⟩

/-- Main 4D Lorentz Signature Emergence Theorem (Proposition `L2516–2603`):
in dimension 4, the algebraic constraints `K² = 1`, `K Γ = -Γ K` (`ε' = -1`),
`K J = ε J K`, `J γ_K^a = -γ_K^a J`, and `ρ(γ_K^a) = g_K^a γ_K^a` on a Clifford representation
`{γ_K^a, γ_K^b} = 2 δ_{ab} g_K^a` uniquely force (without needing to assume `K† = K` or
`ε = ±1` separately):
- `g_R^{ab} = δ_{ab}` (Euclidean signature `(+, +, +, +)`),
- `g_K^{ab} = δ_{ab} g_K^a` with `|posSet| = 1` (Lorentzian signature `(+, -, -, -)` up to index
  order, and `K = ±γ_K^{a₁}`) when `ε = -1`,
- `|posSet| = 3` (Lorentzian signature `(+, +, +, -)` up to index order, and
  `K = ±i γ_K^{a₁} γ_K^{a₂} γ_K^{a₃}`) when `ε = 1`. -/
theorem almostCommutative_lorentz_signature_4d {N : Type*} [Fintype N] [DecidableEq N]
    (hcard : Fintype.card N = 2 ^ 2) (K Γ : Matrix N N ℂ)
    (J : EuclideanSpace ℂ N ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ N)
    (γK : Fin 4 → Matrix N N ℂ) (gK : Fin 4 → ℝ) (ε : ℤ)
    (hgK : PseudoEuclidean.IsCausalSignVec gK)
    (hanti : ∀ a b : Fin 4, γK a * γK b + γK b * γK a =
      (if a = b then (2 * gK a : ℂ) else 0) • 1)
    (hKsq : K * K = 1)
    (hΓsq : Γ * Γ = 1) (hKΓ : K * Γ = -(Γ * K))
    (hΓγ : ∀ a : Fin 4, Γ * γK a = -(γK a * Γ))
    (hKJ : ∀ ψ : EuclideanSpace ℂ N,
      Matrix.toEuclideanCLM (𝕜 := ℂ) K (J ψ) =
        (ε : ℂ) • J (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ))
    (hJγ : ∀ (a : Fin 4) (ψ : EuclideanSpace ℂ N),
      J (Matrix.toEuclideanCLM (𝕜 := ℂ) (γK a) ψ) =
        -Matrix.toEuclideanCLM (𝕜 := ℂ) (γK a) (J ψ))
    (hKγ : ∀ a : Fin 4, K * γK a * K = (gK a : ℂ) • γK a) :
    let γTilde : Fin 4 → Matrix N N ℂ := fun a ↦ K * γK a
    let posSet : Finset (Fin 4) := Finset.univ.filter fun a : Fin 4 ↦ gK a = 1
    (∀ a b : Fin 4, traceMetric 2 γTilde a b = if a = b then 1 else 0) ∧
      (∀ a b : Fin 4, traceMetric 2 γK a b = if a = b then (gK a : ℂ) else 0) ∧
      (posSet.card = 1 ∨ posSet.card = 3) ∧
      (ε = -1 ↔ posSet.card = 1) ∧ (ε = 1 ↔ posSet.card = 3) ∧
      (ε = -1 → ∃ a₁ : Fin 4, posSet = {a₁} ∧ (K = γK a₁ ∨ K = -γK a₁)) ∧
      (ε = 1 → ∃ a₁ a₂ a₃ : Fin 4, a₁ < a₂ ∧ a₂ < a₃ ∧ posSet = {a₁, a₂, a₃} ∧
        (K = Complex.I • (γK a₁ * γK a₂ * γK a₃) ∨
          K = -(Complex.I • (γK a₁ * γK a₂ * γK a₃)))) := by
  intro γTilde posSet
  have hNonempty : Nonempty N := Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
  obtain ⟨i₀⟩ := hNonempty
  have hcard_C : (Fintype.card N : ℂ) = (2 : ℂ) ^ 2 := by rw [hcard]; norm_num
  have htr_γK : ∀ a b : Fin 4, traceMetric 2 γK a b = if a = b then (gK a : ℂ) else 0 :=
    fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        have haa : γK a * γK a = (gK a : ℂ) • 1 := by
          have h := hanti a a
          rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← two_smul ℂ, ← smul_smul] at h
          exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
        rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), traceMetric_apply, haa, Matrix.trace_smul,
          Matrix.trace_one, hcard_C, smul_eq_mul, mul_comm, mul_assoc,
          mul_inv_cancel₀ (by norm_num : (2 : ℂ) ^ 2 ≠ 0), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hab), traceMetric_apply]
        have h0 : γK a * γK b + γK b * γK a = 0 := by
          simpa [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)] using hanti a b
        have htr := congrArg Matrix.trace h0
        rw [Matrix.trace_add, Matrix.trace_mul_comm (γK b) (γK a), ← two_mul,
          Matrix.trace_zero] at htr
        have htr0 : Matrix.trace (γK a * γK b) = 0 :=
          (mul_eq_zero.mp htr).resolve_left two_ne_zero
        rw [htr0, mul_zero]
  have htr_γTilde : ∀ a b : Fin 4, traceMetric 2 γTilde a b = if a = b then 1 else 0 :=
    fun a b ↦ by
      have hprod : γTilde a * γTilde b = (gK a : ℂ) • (γK a * γK b) := by
        dsimp only [γTilde]
        calc (K * γK a) * (K * γK b) = (K * γK a * K) * γK b := by simp only [Matrix.mul_assoc]
          _ = (gK a : ℂ) • (γK a * γK b) := by rw [hKγ a, Algebra.smul_mul_assoc]
      rw [traceMetric_apply, hprod, Matrix.trace_smul, smul_eq_mul,
        show ((2 : ℂ) ^ 2)⁻¹ * ((gK a : ℂ) * Matrix.trace (γK a * γK b)) =
          (gK a : ℂ) * traceMetric 2 γK a b by rw [traceMetric_apply]; ring,
        htr_γK a b]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, ← Complex.ofReal_mul, hgK.mul_self a, Complex.ofReal_one]
      · simp [hab]
  let bas := matrixBasisProd_basis_of_anticomm (m := 2) hcard gK hgK γK hanti
  let c : Finset (Fin 4) → ℂ := bas.repr K
  have hK_sum : K = ∑ s : Finset (Fin 4), c s • matrixBasisProd γK s := by
    have h := (bas.sum_repr K).symm
    refine h.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [matrixBasisProd_basis_of_anticomm_apply]
  have hc_even : ∀ s : Finset (Fin 4), Even s.card → c s = 0 := fun s hs_even ↦ by
    have hsum0 : ∑ t : Finset (Fin 4), ((1 + (-1 : ℂ) ^ t.card) * c t) • bas t = 0 := by
      have h0 : (K * Γ + Γ * K) * Γ = 0 := by rw [hKΓ, neg_add_cancel, Matrix.zero_mul]
      have h1 : (K * Γ + Γ * K) * Γ =
          ∑ t : Finset (Fin 4), ((1 + (-1 : ℂ) ^ t.card) * c t) • bas t := by
        conv_lhs => rw [hK_sum]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add, Algebra.smul_mul_assoc,
          gamma_anticomm_basis_card_4 Γ γK hΓγ t, ← Algebra.mul_smul_comm]
        have hsum : matrixBasisProd γK t * Γ +
            ((-1 : ℂ) ^ t.card) • (matrixBasisProd γK t * Γ) =
            (1 + (-1 : ℂ) ^ t.card) • (matrixBasisProd γK t * Γ) := by
          rw [add_smul, one_smul]
        calc (matrixBasisProd γK t * Γ +
                ((-1 : ℂ) ^ t.card) • (matrixBasisProd γK t * Γ)) * (c t • Γ)
            = ((1 + (-1 : ℂ) ^ t.card) • (matrixBasisProd γK t * Γ)) * (c t • Γ) := by
                rw [hsum]
          _ = ((1 + (-1 : ℂ) ^ t.card) * c t) • ((matrixBasisProd γK t * Γ) * Γ) := by
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          _ = ((1 + (-1 : ℂ) ^ t.card) * c t) • bas t := by
                rw [Matrix.mul_assoc, hΓsq, Matrix.mul_one,
                  matrixBasisProd_basis_of_anticomm_apply]
      rwa [h1] at h0
    have hcoeff : ((1 + (-1 : ℂ) ^ s.card) * c s) = 0 := by
      have hr := congrArg (fun M ↦ bas.repr M s) hsum0
      rw [congrFun (bas.repr_sum_self fun t ↦ (1 + (-1 : ℂ) ^ t.card) * c t) s,
        map_zero, Finsupp.coe_zero, Pi.zero_apply] at hr
      exact hr
    have h2 : (1 + (-1 : ℂ) ^ s.card) = 2 := by rw [hs_even.neg_one_pow]; norm_num
    rw [h2] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left two_ne_zero
  have hc_posSet : ∀ s : Finset (Fin 4), c s ≠ 0 → s = posSet := fun s hcs ↦ by
    have hs_odd : Odd s.card := by
      by_contra hnot
      exact hcs (hc_even s (Nat.not_odd_iff_even.mp hnot))
    ext a
    have hconjK : γK a * K * γK a = K := by
      calc γK a * K * γK a = γK a * (K * γK a * (K * K)) := by
            rw [hKsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = γK a * ((K * γK a * K) * K) := by simp only [Matrix.mul_assoc]
        _ = (gK a : ℂ) • ((γK a * γK a) * K) := by
            rw [hKγ a, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.mul_assoc]
        _ = K := by
            have haa : γK a * γK a = (gK a : ℂ) • 1 := by
              have h := hanti a a
              rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← two_smul ℂ, ← smul_smul] at h
              exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
            rw [haa, Algebra.smul_mul_assoc, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
              hgK.mul_self a, Complex.ofReal_one, one_smul]
    have hexpand : ∑ t : Finset (Fin 4),
        (c t * (if Odd t.card then (if a ∈ t then (gK a : ℂ) else -(gK a : ℂ)) else 0)) • bas t =
        ∑ t : Finset (Fin 4), c t • bas t := by
      have haa : γK a * γK a = (gK a : ℂ) • 1 := by
        have h := hanti a a
        rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← two_smul ℂ, ← smul_smul] at h
        exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
      have hterm : ∀ t : Finset (Fin 4),
          c t • (γK a * matrixBasisProd γK t * γK a) =
            (c t * (if Odd t.card then
              (if a ∈ t then (gK a : ℂ) else -(gK a : ℂ)) else 0)) • bas t := fun t ↦ by
        by_cases hodd : Odd t.card
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), matrixBasisProd_basis_of_anticomm_apply]
          have hcomm := matrixBasisProd_mul_generator gK γK hanti t a
          by_cases ha : a ∈ t
          · have hev1 : Even (t.card - 1) := by
              obtain ⟨r, hr⟩ := hodd
              have h1 : 1 ≤ t.card := Finset.card_pos.mpr ⟨a, ha⟩
              exact ⟨r, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), hev1.neg_one_pow, one_smul] at hcomm
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), Matrix.mul_assoc, hcomm,
              ← Matrix.mul_assoc, haa, Algebra.smul_mul_assoc, Matrix.one_mul, smul_smul, mul_comm]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), hodd.neg_one_pow,
              neg_one_smul] at hcomm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), Matrix.mul_assoc, hcomm, Matrix.mul_neg,
              ← Matrix.mul_assoc, haa, Algebra.smul_mul_assoc, Matrix.one_mul, ← neg_smul,
              smul_smul, mul_comm]
        · have hev : Even t.card := Nat.not_odd_iff_even.mp hodd
          rw [hc_even t hev, zero_smul, zero_mul, zero_smul]
      calc ∑ t : Finset (Fin 4), (c t * (if Odd t.card then
              (if a ∈ t then (gK a : ℂ) else -(gK a : ℂ)) else 0)) • bas t
          = ∑ t : Finset (Fin 4), c t • (γK a * matrixBasisProd γK t * γK a) :=
            Finset.sum_congr rfl fun t _ ↦ (hterm t).symm
        _ = γK a * (∑ t : Finset (Fin 4), c t • matrixBasisProd γK t) * γK a := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = K := by rw [← hK_sum, hconjK]
        _ = ∑ t : Finset (Fin 4), c t • bas t := by
            rw [hK_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [matrixBasisProd_basis_of_anticomm_apply]
    have hcoeff := congrArg (fun M ↦ bas.repr M s) hexpand
    rw [congrFun (bas.repr_sum_self fun t ↦ c t *
      (if Odd t.card then (if a ∈ t then (gK a : ℂ) else -(gK a : ℂ)) else 0)) s,
      congrFun (bas.repr_sum_self c) s] at hcoeff
    simp only [hs_odd, ↓reduceIte] at hcoeff
    have hfactor : (if a ∈ s then (gK a : ℂ) else -(gK a : ℂ)) = 1 := by
      have heq : c s * ((if a ∈ s then (gK a : ℂ) else -(gK a : ℂ)) - 1) = 0 := by
        linear_combination hcoeff
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hcs)
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro has
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd has h)] at hfactor
      exact Complex.ofReal_inj.mp hfactor
    · intro hga
      by_contra hnas
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnas), hga, Complex.ofReal_one] at hfactor
      norm_num at hfactor
  have hK_eq_alpha : K = c posSet • matrixBasisProd γK posSet := by
    rw [hK_sum]
    refine Finset.sum_eq_single posSet (fun s _ hs_ne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have h0 : c s = 0 := by by_contra hcs; exact hs_ne (hc_posSet s hcs)
    rw [h0, zero_smul]
  have hK_ne : K ≠ 0 := fun h0 ↦ by
    have h1 := hKsq; rw [h0, Matrix.zero_mul] at h1
    have hdiag := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) h1
    simp at hdiag
  have hc_pos_ne : c posSet ≠ 0 := fun h0 ↦ hK_ne (by rw [hK_eq_alpha, h0, zero_smul])
  have hpos_odd : Odd posSet.card := by
    by_contra hnot
    exact hc_pos_ne (hc_even posSet (Nat.not_odd_iff_even.mp hnot))
  have hpos_le : posSet.card ≤ 4 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])
  have hcard_cases : posSet.card = 1 ∨ posSet.card = 3 := by
    rcases hpos_odd with ⟨r, hr⟩; omega
  let e₀ : EuclideanSpace ℂ N := EuclideanSpace.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun ψ : EuclideanSpace ℂ N ↦ ψ i₀) h0
    simp [e₀] at h
  let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) K
  have hK_CLM_self : ∀ ψ : EuclideanSpace ℂ N, K_CLM (K_CLM ψ) = ψ := fun ψ ↦ by
    dsimp only [K_CLM]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hKsq, map_one, one_apply_eq_self]
  have hJK_ne : J (K_CLM e₀) ≠ 0 := fun h0 ↦ by
    have h1 : K_CLM e₀ = 0 := J.injective (by rw [h0, map_zero])
    have h2 : e₀ = 0 := by rw [← hK_CLM_self e₀, h1, map_zero]
    exact he₀_ne h2
  have hcase1 : posSet.card = 1 →
      ε = -1 ∧ ∃ a₁ : Fin 4, posSet = {a₁} ∧ (K = γK a₁ ∨ K = -γK a₁) := fun h1 ↦ by
    obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp h1
    have hsort : posSet.sort (· ≤ ·) = [a₁] := by
      rw [ha₁]; simp
    have hB : matrixBasisProd γK posSet = γK a₁ := by
      rw [matrixBasisProd_def, hsort, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Matrix.mul_one]
    have ha₁_pos : gK a₁ = 1 := by
      have hm : a₁ ∈ posSet := by rw [ha₁]; exact Finset.mem_singleton_self a₁
      exact (Finset.mem_filter.mp hm).2
    have haa : γK a₁ * γK a₁ = 1 := by
      have h := hanti a₁ a₁
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ha₁_pos, ← two_smul ℂ,
        ← smul_smul] at h
      simpa using smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
    have hα_sq : c posSet * c posSet = 1 := by
      have hsq := hKsq
      rw [hK_eq_alpha, hB, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, haa] at hsq
      have hm := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) hsq
      simpa using hm
    have hα_cases : c posSet = 1 ∨ c posSet = -1 := sq_eq_one_iff.mp (by simpa [sq] using hα_sq)
    have hK_eq_pm : K = γK a₁ ∨ K = -γK a₁ := by
      rcases hα_cases with h | h
      · left; rw [hK_eq_alpha, hB, h, one_smul]
      · right; rw [hK_eq_alpha, hB, h, neg_one_smul]
    have hKJ_neg : K_CLM (J e₀) = -J (K_CLM e₀) := by
      rcases hK_eq_pm with h | h <;> dsimp only [K_CLM] <;> rw [h]
      · rw [hJγ a₁ e₀, neg_neg]
      · simp only [map_neg, neg_apply, hJγ a₁ e₀, neg_neg]
    have hε_eq : (ε : ℂ) = -1 := by
      have h := hKJ e₀
      rw [hKJ_neg, ← neg_one_smul ℂ] at h
      exact smul_left_injective ℂ hJK_ne h.symm
    exact ⟨by exact_mod_cast hε_eq, a₁, ha₁, hK_eq_pm⟩
  have hcase3 : posSet.card = 3 →
      ε = 1 ∧ ∃ a₁ a₂ a₃ : Fin 4, a₁ < a₂ ∧ a₂ < a₃ ∧ posSet = {a₁, a₂, a₃} ∧
        (K = Complex.I • (γK a₁ * γK a₂ * γK a₃) ∨
          K = -(Complex.I • (γK a₁ * γK a₂ * γK a₃))) := fun h3 ↦ by
    let l := posSet.sort (· ≤ ·)
    have hlen : l.length = 3 := (posSet.length_sort (· ≤ ·)).trans h3
    obtain ⟨a₁, l₁, hl₁, hlen₁⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨a₂, l₂, hl₂, hlen₂⟩ := List.length_eq_succ_iff.mp hlen₁
    obtain ⟨a₃, l₃, hl₃, hlen₃⟩ := List.length_eq_succ_iff.mp hlen₂
    have hnil : l₃ = [] := List.length_eq_zero_iff.mp hlen₃
    have hl_eq : l = [a₁, a₂, a₃] := by rw [← hl₁, ← hl₂, ← hl₃, hnil]
    have hsorted : l.SortedLT := posSet.sortedLT_sort
    obtain ⟨h12, h23⟩ := sort_card_three_eq l hl_eq hsorted
    have h13 : a₁ < a₃ := lt_trans h12 h23
    have hset : posSet = {a₁, a₂, a₃} := by
      have ht := Finset.sort_toFinset posSet (· ≤ ·)
      change l.toFinset = posSet at ht
      rw [← ht, hl_eq]
      simp
    have hm1 : a₁ ∈ posSet := by rw [hset]; simp
    have hm2 : a₂ ∈ posSet := by rw [hset]; simp
    have hm3 : a₃ ∈ posSet := by rw [hset]; simp
    have hg1 : gK a₁ = 1 := (Finset.mem_filter.mp hm1).2
    have hg2 : gK a₂ = 1 := (Finset.mem_filter.mp hm2).2
    have hg3 : gK a₃ = 1 := (Finset.mem_filter.mp hm3).2
    have hsq1 : γK a₁ * γK a₁ = 1 := by
      have h := hanti a₁ a₁
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), hg1, ← two_smul ℂ, ← smul_smul] at h
      simpa using smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
    have hsq2 : γK a₂ * γK a₂ = 1 := by
      have h := hanti a₂ a₂
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), hg2, ← two_smul ℂ, ← smul_smul] at h
      simpa using smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
    have hsq3 : γK a₃ * γK a₃ = 1 := by
      have h := hanti a₃ a₃
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), hg3, ← two_smul ℂ, ← smul_smul] at h
      simpa using smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
    have hanti12 : γK a₁ * γK a₂ = -(γK a₂ * γK a₁) := by
      have h := hanti a₁ a₂
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h12.ne), zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have hanti13 : γK a₁ * γK a₃ = -(γK a₃ * γK a₁) := by
      have h := hanti a₁ a₃
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h13.ne), zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have hanti23 : γK a₂ * γK a₃ = -(γK a₃ * γK a₂) := by
      have h := hanti a₂ a₃
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h23.ne), zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have hB : matrixBasisProd γK posSet = γK a₁ * γK a₂ * γK a₃ := by
      rw [matrixBasisProd_def]
      change (l.map γK).prod = _
      rw [hl_eq]
      simp [Matrix.mul_assoc]
    have hBsq : (γK a₁ * γK a₂ * γK a₃) * (γK a₁ * γK a₂ * γK a₃) = -1 := by
      have hanti21 : γK a₂ * γK a₁ = -(γK a₁ * γK a₂) := by rw [hanti12, neg_neg]
      have hanti31 : γK a₃ * γK a₁ = -(γK a₁ * γK a₃) := by rw [hanti13, neg_neg]
      have hanti32 : γK a₃ * γK a₂ = -(γK a₂ * γK a₃) := by rw [hanti23, neg_neg]
      calc (γK a₁ * γK a₂ * γK a₃) * (γK a₁ * γK a₂ * γK a₃)
          = γK a₁ * γK a₂ * (γK a₃ * γK a₁) * (γK a₂ * γK a₃) := by
              simp only [Matrix.mul_assoc]
        _ = -(γK a₁ * γK a₂ * (γK a₁ * γK a₃) * (γK a₂ * γK a₃)) := by
              rw [hanti31, Matrix.mul_neg, Matrix.neg_mul]
        _ = -(γK a₁ * (γK a₂ * γK a₁) * (γK a₃ * γK a₂ * γK a₃)) := by
              simp only [Matrix.mul_assoc]
        _ = γK a₁ * (γK a₁ * γK a₂) * (γK a₃ * γK a₂ * γK a₃) := by
              rw [hanti21, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        _ = γK a₁ * γK a₁ * γK a₂ * (γK a₃ * γK a₂) * γK a₃ := by
              simp only [Matrix.mul_assoc]
        _ = -(((γK a₁ * γK a₁) * (γK a₂ * γK a₂)) * (γK a₃ * γK a₃)) := by
              rw [hanti32, Matrix.mul_neg, Matrix.neg_mul]
              simp only [Matrix.mul_assoc]
        _ = -1 := by rw [hsq1, hsq2, hsq3, Matrix.one_mul, Matrix.one_mul]
    have hα_sq : c posSet * c posSet = -1 := by
      have hsq := hKsq
      rw [hK_eq_alpha, hB, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hBsq] at hsq
      have hm := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) hsq
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_neg, mul_one] at hm
      exact neg_eq_iff_eq_neg.mp hm
    have hα_cases : c posSet = Complex.I ∨ c posSet = -Complex.I := by
      have hfac : (c posSet - Complex.I) * (c posSet + Complex.I) = 0 := by
        linear_combination hα_sq - Complex.I_sq
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact add_eq_zero_iff_eq_neg.mp h
    have hK_eq_pm : K = Complex.I • (γK a₁ * γK a₂ * γK a₃) ∨
        K = -(Complex.I • (γK a₁ * γK a₂ * γK a₃)) := by
      rcases hα_cases with h | h
      · left; rw [hK_eq_alpha, hB, h]
      · right; rw [hK_eq_alpha, hB, h, neg_smul]
    have hJ_B : J (Matrix.toEuclideanCLM (𝕜 := ℂ) (γK a₁ * γK a₂ * γK a₃) e₀) =
        -(Matrix.toEuclideanCLM (𝕜 := ℂ) (γK a₁ * γK a₂ * γK a₃) (J e₀)) := by
      simp only [map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hJγ, map_neg, neg_neg]
    have hKJ_pos : K_CLM (J e₀) = J (K_CLM e₀) := by
      rcases hK_eq_pm with h | h <;> dsimp only [K_CLM] <;> rw [h]
      · simp only [map_smul, smul_apply, map_smulₛₗ, Complex.conj_I, hJ_B, smul_neg,
          neg_smul, neg_neg]
      · simp only [map_neg, neg_apply, map_smul, smul_apply, map_smulₛₗ, Complex.conj_I,
          hJ_B, smul_neg, neg_smul, neg_neg]
    have hε_eq : (ε : ℂ) = 1 := by
      have h := hKJ e₀
      change K_CLM (J e₀) = (ε : ℂ) • J (K_CLM e₀) at h
      rw [hKJ_pos] at h
      conv_lhs at h => rw [← one_smul ℂ (J (K_CLM e₀))]
      exact smul_left_injective ℂ hJK_ne h.symm
    exact ⟨by exact_mod_cast hε_eq, a₁, a₂, a₃, h12, h23, hset, hK_eq_pm⟩
  have heps_iff1 : ε = -1 ↔ posSet.card = 1 := by
    constructor
    · intro he; rcases hcard_cases with h1 | h3
      · exact h1
      · exfalso; have h := (hcase3 h3).1; rw [he] at h; norm_num at h
    · intro h1; exact (hcase1 h1).1
  have heps_iff3 : ε = 1 ↔ posSet.card = 3 := by
    constructor
    · intro he; rcases hcard_cases with h1 | h3
      · exfalso; have h := (hcase1 h1).1; rw [he] at h; norm_num at h
      · exact h3
    · intro h3; exact (hcase3 h3).1
  refine ⟨htr_γTilde, htr_γK, hcard_cases, heps_iff1, heps_iff3,
    fun he ↦ (hcase1 (heps_iff1.mp he)).2, fun he ↦ (hcase3 (heps_iff3.mp he)).2⟩

/-- Concrete 4D Lorentzian Dirac instantiation of `almostCommutative_lorentz_signature_4d`
establishing joint consistency and non-vacuity on `(diracK4, diracGamma5, diracJ4, diracGamma4D,
eta4)` with `ε = -1` and `posSet = {0}`. -/
theorem almostCommutative_lorentz_4d_dirac_witness :
    let γTilde : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun a ↦ diracK4 * diracGamma4D a
    let posSet : Finset (Fin 4) := Finset.univ.filter fun a : Fin 4 ↦ eta4 a = 1
    (∀ a b : Fin 4, traceMetric 2 γTilde a b = if a = b then 1 else 0) ∧
      (∀ a b : Fin 4, traceMetric 2 diracGamma4D a b = if a = b then (eta4 a : ℂ) else 0) ∧
      posSet = {0} ∧ posSet.card = 1 ∧ (diracK4 = diracGamma4D 0) := by
  have hmain := almostCommutative_lorentz_signature_4d (N := Fin 2 ⊕ Fin 2) (by decide)
    diracK4 diracGamma5 diracJ4 diracGamma4D eta4 (-1)
    isCausalSignVec_eta4 diracGamma4D_anticomm diracK4_props.1
    diracGamma5_props.1 diracK4_props.2.2.2.2.2 diracGamma5_props.2.2.2
    (fun ψ ↦ by rw [diracJ4_props.2.2.2 ψ]; simp)
    diracJ4_props.2.1 diracK4_props.2.2.2.2.1
  have hpos : (Finset.univ.filter fun a : Fin 4 ↦ eta4 a = 1) = {0} := by
    ext a; fin_cases a <;> simp <;> norm_num
  exact ⟨hmain.1, hmain.2.1, hpos, hmain.2.2.2.1.mp rfl, diracK4_def⟩

end Emergence4D

end Papers.arxiv_2502_18105
