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

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2504_09661.LatticeIsing
public import Papers.arxiv_2504_09661.OnsagerIdentities

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Kaufman's Spinor Analysis of the 2D Ising Transfer Matrix: Operators and Spin Representations

Formalization of Subsections 6.1–6.2 (`chapter:6.5`, lines 3760–4196) of "Ising 100: review of
solutions" (`arXiv:2504.09661v1`), developing Bruria Kaufman's 1949 spinor formulation of the
two-dimensional toroidal Ising transfer matrix on the canonical multi-qubit Hilbert space
`QuantumInformation.QubitSpace n` (continued in `KaufmanSpinorSpectrum.lean` for Subsections
6.3–6.5):

1. **Row-to-row transfer operators and toroidal partition trace**: `kaufmanVa`, `kaufmanVb`, and
   `kaufmanTransfer`, with the exact trace bridge `trace_kaufmanTransfer_pow_eq_torusPartition`
   identifying $\mathrm{Tr}(T^m)$ with `torusPartition m n a b` for all $m \ge 1$, and the Pauli
   operator exponential representations of $V^a$ and $V^b$ via `kaufmanExpPauli` and
   `NormedSpace.exp`.
2. **Jordan–Wigner Clifford generators and spin representations**: the $2n$ anticommuting operators
   `kaufmanGamma`, Clifford algebra relations $\{ \Gamma_k, \Gamma_l \} = 2 \delta_{kl}$,
   self-adjointness, Jordan–Wigner Pauli bilinears, preservation under similarity conjugation and
   orthogonal linear combinations $O O^{\mathsf{T}} = I_{2n}$, irreducibility of the Clifford
   commutant, projective multiplicativity and scalar uniqueness of spinor lifts `IsKaufmanSpinLift`,
   and plane rotation spin representatives `kaufmanPlaneRot` (including the $2\pi$ double-cover
   sign flip).

## Main declarations
- `kaufmanExpPauli`, `kaufmanExpPauli_eq_exp`, `kaufmanVa`, `kaufmanVb`, `kaufmanTransfer`,
  `trace_kaufmanTransfer_pow_eq_torusPartition`, `kaufmanGenA`, `kaufmanGenB`,
  `kaufmanVa_eq_prod_exp`, `kaufmanVa_eq_exp`, `kaufmanVb_eq_exp_mul_prod`,
  `kaufmanVb_eq_prod_exp`, `kaufmanVb_eq_exp`.
- `kaufmanJWPrefix`, `kaufmanGamma`, `kaufmanGamma_anticomm`, `kaufmanGamma_mul_self`,
  `inner_kaufmanGamma_left`, `kaufmanGamma_even_mul_odd`, `kaufmanGamma_succ_even_mul_odd`,
  `kaufmanLinearGamma`, `kaufmanLinearGamma_anticomm_iff`,
  `eq_smul_one_of_commute_kaufmanGamma`, `IsKaufmanSpinLift`, `kaufmanPlaneRot`,
  `kaufmanPlaneRot_eq_exp`, `kaufmanPlaneRot_conj_first`, `kaufmanPlaneRot_conj_second`,
  `kaufmanPlaneRot_conj_other`, `kaufmanPlaneRot_add_two_pi`.

## Source correspondence
- Section 6 (`chapter:6.5`, lines 3760–4196) of `arXiv:2504.09661v1`.

## Formalization notes
- At eqs. 4074 and 4083–4084, under the forward conjugation convention
  $\Gamma_k^* = S(O)\Gamma_k S(O)^{-1}$ of line 4070, nested conjugation yields $(O' O)_{ki}$
  rather than $(O O')_{ki}$, while Kaufman's inverse conjugation
  $S(O)^{-1}\Gamma_k S(O) = \sum_j O_{kj}\Gamma_j$ (used in eqs. 4369–4380) yields
  $S(O)S(O') = c \, S(O O')$ up to a nonzero scalar / double-cover sign $\pm 1$.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Real ProbabilityTheory QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Multi-Qubit Pauli Algebra & Involution Exponentials -/

private lemma end_mul_apply {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma end_one_apply {n : ℕ} (ψ : QubitSpace n) :
    (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) ψ = ψ := rfl

private lemma clm_mul_apply {n : ℕ} (A B : QubitSpace n →L[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma bitSpin_eq_isingSpin_not (b : Bool) : bitSpin b = isingSpin (!b) := by
  cases b <;> rfl

private lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by
  cases b <;> norm_num

private lemma bitSpin_sq (b : Bool) : bitSpin b * bitSpin b = 1 := by
  cases b <;> norm_num

private lemma bitFlip_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  ext k
  by_cases hki : k = i
  · subst hki; rw [bitFlip_same, bitFlip_ne _ hij, bitFlip_ne _ hij, bitFlip_same]
  · by_cases hkj : k = j
    · subst hkj; rw [bitFlip_ne _ hki, bitFlip_same, bitFlip_same, bitFlip_ne _ hki]
    · rw [bitFlip_ne _ hki, bitFlip_ne _ hkj, bitFlip_ne _ hkj, bitFlip_ne _ hki]

/-- On `QubitSpace n`, every Pauli-$X$ operator squares to the identity. -/
theorem kaufman_pauliXOp_mul_self {n : ℕ} (i : Fin n) :
    pauliXOp i * pauliXOp i = (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  ext ψ x; simp

/-- On `QubitSpace n`, every Pauli-$Y$ operator squares to the identity. -/
theorem kaufman_pauliYOp_mul_self {n : ℕ} (i : Fin n) :
    pauliYOp i * pauliYOp i = (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  ext ψ x
  simp only [end_mul_apply, pauliYOp_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not,
    Complex.ofReal_neg, end_one_apply]
  calc
    -I * (bitSpin (x i) : ℂ) * (-I * -(bitSpin (x i) : ℂ) * ψ.ofLp x) =
        -(I * I) * ((bitSpin (x i) * bitSpin (x i) : ℝ) : ℂ) * ψ.ofLp x := by push_cast; ring
    _ = ψ.ofLp x := by rw [Complex.I_mul_I, bitSpin_sq]; simp

/-- On `QubitSpace n`, every Pauli-$Z$ operator squares to the identity. -/
theorem kaufman_pauliZOp_mul_self {n : ℕ} (i : Fin n) :
    pauliZOp i * pauliZOp i = (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  ext ψ x
  simp only [end_mul_apply, pauliZOp_apply, end_one_apply]
  calc
    (bitSpin (x i) : ℂ) * ((bitSpin (x i) : ℂ) * ψ.ofLp x) =
        ((bitSpin (x i) * bitSpin (x i) : ℝ) : ℂ) * ψ.ofLp x := by push_cast; ring
    _ = ψ.ofLp x := by rw [bitSpin_sq]; simp

/-- Same-site Pauli product $X_i Y_i = i Z_i$ on `QubitSpace n`. -/
theorem kaufman_pauliXOp_mul_pauliYOp {n : ℕ} (i : Fin n) :
    pauliXOp i * pauliYOp i = I • pauliZOp i := by
  ext ψ x
  simp only [end_mul_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_same, bitFlip_bitFlip,
    bitSpin_not, Complex.ofReal_neg, LinearMap.smul_apply, PiLp.smul_apply, pauliZOp_apply,
    smul_eq_mul]
  ring

/-- Same-site Pauli product $Z_i Y_i = -i X_i$ on `QubitSpace n`. -/
theorem kaufman_pauliZOp_mul_pauliYOp {n : ℕ} (i : Fin n) :
    pauliZOp i * pauliYOp i = -(I • pauliXOp i) := by
  ext ψ x
  simp only [end_mul_apply, pauliZOp_apply, pauliYOp_apply, LinearMap.neg_apply,
    PiLp.neg_apply, LinearMap.smul_apply, PiLp.smul_apply, pauliXOp_apply, smul_eq_mul]
  calc
    (bitSpin (x i) : ℂ) * (-I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x)) =
        -I * ((bitSpin (x i) * bitSpin (x i) : ℝ) : ℂ) * ψ.ofLp (bitFlip i x) := by push_cast; ring
    _ = -(I * ψ.ofLp (bitFlip i x)) := by rw [bitSpin_sq]; simp

/-- Pauli-$X$ operators on any sites commute. -/
theorem kaufman_pauliXOp_comm {n : ℕ} (i j : Fin n) : Commute (pauliXOp i) (pauliXOp j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · ext ψ x; simp [bitFlip_comm hij]

/-- Pauli-$Z$ operators on any sites commute. -/
theorem kaufman_pauliZOp_comm {n : ℕ} (i j : Fin n) : Commute (pauliZOp i) (pauliZOp j) := by
  ext ψ x; simp only [end_mul_apply, pauliZOp_apply]; ring

/-- Pauli-$X_i$ and Pauli-$Z_j$ commute on distinct sites $i \ne j$. -/
theorem kaufman_pauliXOp_comm_pauliZOp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Commute (pauliXOp i) (pauliZOp j) := by
  ext ψ x; simp [bitFlip_ne _ hij.symm]

/-- Action of `pauliZOp i` on a computational basis ket: $Z_i |x\rangle = s_i^{(x)} |x\rangle$. -/
theorem kaufman_pauliZOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    pauliZOp i (ket x) = (bitSpin (x i) : ℂ) • ket x := by
  ext y
  simp only [pauliZOp_apply, ket_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with hyx
  · subst hyx; simp
  · simp

/-- Action of `pauliXOp i` on a computational basis ket: $X_i |x\rangle = |\tau_i(x)\rangle$. -/
theorem kaufman_pauliXOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    pauliXOp i (ket x) = ket (bitFlip i x) := by
  ext y
  simp only [pauliXOp_apply, ket_apply]
  have hiff : bitFlip i y = x ↔ y = bitFlip i x :=
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  simp [hiff]

/-- Algebraic hyperbolic exponential $\cosh\theta \cdot 1 + \sinh\theta \cdot P$ of a linear
operator $P$ on `QubitSpace n` (matching $\exp(\theta P)$ whenever $P^2 = 1$). -/
noncomputable def kaufmanExpPauli {n : ℕ} (θ : ℂ)
    (P : QubitSpace n →ₗ[ℂ] QubitSpace n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Complex.cosh θ • 1 + Complex.sinh θ • P

/-- Definitional expansion of `kaufmanExpPauli`. -/
theorem kaufmanExpPauli_def {n : ℕ} (θ : ℂ) (P : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    kaufmanExpPauli θ P = Complex.cosh θ • 1 + Complex.sinh θ • P := by
  rfl

/-- Addition law for `kaufmanExpPauli` on an involution $P^2 = 1$. -/
theorem kaufmanExpPauli_mul_of_sq_eq_one {n : ℕ} (θ₁ θ₂ : ℂ)
    {P : QubitSpace n →ₗ[ℂ] QubitSpace n} (hP : P * P = 1) :
    kaufmanExpPauli θ₁ P * kaufmanExpPauli θ₂ P = kaufmanExpPauli (θ₁ + θ₂) P := by
  rw [kaufmanExpPauli_def, kaufmanExpPauli_def, kaufmanExpPauli_def, Complex.cosh_add,
    Complex.sinh_add]
  have hexpand :
      (Complex.cosh θ₁ • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + Complex.sinh θ₁ • P) *
        (Complex.cosh θ₂ • 1 + Complex.sinh θ₂ • P) =
      (Complex.cosh θ₁ * Complex.cosh θ₂) • 1 + (Complex.cosh θ₁ * Complex.sinh θ₂) • P +
        ((Complex.sinh θ₁ * Complex.cosh θ₂) • P +
          (Complex.sinh θ₁ * Complex.sinh θ₂) • (P * P)) := by
    ext ψ x
    simp only [end_mul_apply, LinearMap.add_apply, LinearMap.smul_apply, end_one_apply, map_add,
      map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hexpand, hP]
  ext ψ x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, end_one_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma exp_add_of_commute_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {x y : 𝔸} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

private lemma exp_smul_idempotent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (θ : ℂ) {e : 𝔸} (he : e * e = e) :
    NormedSpace.exp (θ • e) = (1 - e) + Complex.exp θ • e := by
  have hpow : ∀ k : ℕ, (θ • e) ^ (k + 1) = (θ ^ (k + 1)) • e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, he, ← pow_succ]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hsum_θ : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • θ ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) θ
  have hsum_e : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (θ • e) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (θ • e)
  rw [← hsum_e.sum_add_tsum_nat_add 1, ← hsum_θ.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    add_smul]
  have htail : (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • (θ • e) ^ (k + 1)) =
      (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • θ ^ (k + 1)) • e := by
    have hcongr : (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ • (θ • e) ^ (k + 1)) =
        fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ • θ ^ (k + 1)) • e := by
      ext k; rw [hpow, smul_assoc]
    rw [hcongr, ((summable_nat_add_iff 1).mpr hsum_θ).tsum_smul_const e]
  rw [htail]
  abel

private lemma exp_smul_of_sq_eq_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (θ : ℂ) {P : 𝔸} (hP : P * P = 1) :
    NormedSpace.exp (θ • P) = Complex.cosh θ • 1 + Complex.sinh θ • P := by
  let ep : 𝔸 := (2⁻¹ : ℂ) • (1 + P)
  let em : 𝔸 := (2⁻¹ : ℂ) • (1 - P)
  have h1p_sq : (1 + P) * (1 + P) = (2 : ℂ) • (1 + P) := by
    rw [add_mul, one_mul, mul_add, mul_one, hP, two_smul]; abel
  have h1m_sq : (1 - P) * (1 - P) = (2 : ℂ) • (1 - P) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP, two_smul]; abel
  have h1p1m : (1 + P) * (1 - P) = 0 := by rw [add_mul, one_mul, mul_sub, mul_one, hP]; abel
  have h1m1p : (1 - P) * (1 + P) = 0 := by rw [sub_mul, one_mul, mul_add, mul_one, hP]; abel
  have hep : ep * ep = ep := by simp only [ep, smul_mul_smul_comm, h1p_sq, smul_smul]; norm_num
  have hem : em * em = em := by simp only [em, smul_mul_smul_comm, h1m_sq, smul_smul]; norm_num
  have hcomm : Commute (θ • ep) ((-θ) • em) := by
    rw [Commute, SemiconjBy]; simp only [ep, em, smul_mul_smul_comm, h1p1m, h1m1p, smul_zero]
  have hdecomp : θ • P = θ • ep + (-θ) • em := by
    simp only [ep, em, smul_add, smul_sub, smul_smul]; match_scalars <;> ring
  have hsum1 : 1 - ep = em := by
    conv_lhs => rw [(one_smul ℂ (1 : 𝔸)).symm]
    simp only [ep, em, smul_add, smul_sub]; match_scalars <;> ring
  have hsum2 : 1 - em = ep := by
    conv_lhs => rw [(one_smul ℂ (1 : 𝔸)).symm]
    simp only [ep, em, smul_add, smul_sub]; match_scalars <;> ring
  rw [hdecomp, exp_add_of_commute_complex hcomm, exp_smul_idempotent θ hep,
    exp_smul_idempotent (-θ) hem, hsum1, hsum2]
  have ht1 : em * ep = 0 := by simp only [ep, em, smul_mul_smul_comm, h1m1p, smul_zero]
  have ht4 : (Complex.exp θ • ep) * (Complex.exp (-θ) • em) = 0 := by
    simp only [ep, em, smul_mul_smul_comm, h1p1m, smul_zero]
  rw [add_mul, mul_add, mul_add, ht1, mul_smul_comm, hem, smul_mul_assoc, hep, ht4, zero_add,
    add_zero]
  simp only [ep, em, Complex.cosh, Complex.sinh, smul_add, smul_sub, smul_smul]
  match_scalars <;> ring

private lemma exp_smul_of_sq_eq_neg_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (θ : ℂ) {Q : 𝔸} (hQ : Q * Q = -1) :
    NormedSpace.exp (θ • Q) = Complex.cos θ • 1 + Complex.sin θ • Q := by
  have hIQ : (I • Q) * (I • Q) = 1 := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, hQ, neg_smul, one_smul, neg_neg]
  have hθ : θ • Q = (-I * θ) • (I • Q) := by
    rw [smul_smul]
    congr 1
    calc
      θ = -(-1 : ℂ) * θ := by ring
      _ = -(I * I) * θ := by rw [Complex.I_mul_I]
      _ = (-I * θ) * I := by ring
  rw [hθ, exp_smul_of_sq_eq_one (-I * θ) hIQ]
  have hcos : Complex.cosh (-I * θ) = Complex.cos θ := by
    rw [show -I * θ = -(θ * I) by ring, Complex.cosh_neg, Complex.cosh_mul_I]
  have hsin : Complex.sinh (-I * θ) * I = Complex.sin θ := by
    rw [show -I * θ = -(θ * I) by ring, Complex.sinh_neg, Complex.sinh_mul_I]
    calc
      -(Complex.sin θ * I) * I = -(Complex.sin θ * (I * I)) := by ring
      _ = Complex.sin θ := by rw [Complex.I_mul_I]; ring
  rw [hcos, smul_smul, hsin]

/-- When $P^2 = 1$ on `QubitSpace n`, `kaufmanExpPauli θ P` coincides with the Banach-algebra
operator exponential `NormedSpace.exp` of `θ • P.toContinuousLinearMap`. -/
theorem kaufmanExpPauli_eq_exp {n : ℕ} (θ : ℂ) {P : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hP : P * P = 1) :
    (kaufmanExpPauli θ P).toContinuousLinearMap =
      NormedSpace.exp (θ • P.toContinuousLinearMap) := by
  have hPclm : P.toContinuousLinearMap * P.toContinuousLinearMap = 1 := by
    ext ψ x
    exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun hP ψ)
  rw [exp_smul_of_sq_eq_one θ hPclm, kaufmanExpPauli_def]
  ext ψ x
  simp

/-! ### 2. Transfer Operators $V^a, V^b, T$ & Bridge to `torusPartition` -/

/-- Intra-row transfer operator $V^a$ on `QubitSpace n`, acting diagonally on $|x\rangle$ with
eigenvalue $\prod_{\nu=0}^{n-1} \exp(a s_\nu^{(x)} s_{\nu+1}^{(x)})$. -/
@[expose] noncomputable def kaufmanVa (n : ℕ) (a : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp fun x ↦ ∏ ν : Fin n, Real.exp (a * (bitSpin (x ν) * bitSpin (x (finNext ν))))

/-- Coordinate evaluation of `kaufmanVa`. -/
@[simp]
theorem kaufmanVa_apply (n : ℕ) (a : ℝ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (kaufmanVa n a ψ).ofLp x =
      ((∏ ν : Fin n, Real.exp (a * (bitSpin (x ν) * bitSpin (x (finNext ν)))) : ℝ) : ℂ) *
        ψ.ofLp x := by
  rw [kaufmanVa, diagBasisOp_apply]

/-- Inter-row transfer operator $V^b$ on `QubitSpace n` with computational-basis matrix elements
$\langle x | V^b | y \rangle = \prod_{\nu=0}^{n-1} \exp(b s_\nu^{(x)} s_\nu^{(y)})$. -/
noncomputable def kaufmanVb (n : ℕ) (b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ∑ y : Fin n → Bool,
      ((∏ ν : Fin n, Real.exp (b * (bitSpin (x ν) * bitSpin (y ν))) : ℝ) : ℂ) * ψ.ofLp y
  map_add' ψ φ := by
    ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x; simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate evaluation of `kaufmanVb`. -/
@[simp]
theorem kaufmanVb_apply (n : ℕ) (b : ℝ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (kaufmanVb n b ψ).ofLp x =
      ∑ y : Fin n → Bool,
        ((∏ ν : Fin n, Real.exp (b * (bitSpin (x ν) * bitSpin (y ν))) : ℝ) : ℂ) * ψ.ofLp y := by
  rfl

/-- Computational-basis matrix element of `kaufmanVa`. -/
theorem inner_ket_kaufmanVa_ket (n : ℕ) (a : ℝ) (x y : Fin n → Bool) :
    ⟪ket x, kaufmanVa n a (ket y)⟫_ℂ =
      if x = y then
        ((∏ ν : Fin n, Real.exp (a * (bitSpin (x ν) * bitSpin (x (finNext ν)))) : ℝ) : ℂ)
      else 0 := by
  rw [inner_ket_left, kaufmanVa_apply, ket_apply]
  split_ifs <;> simp

/-- Computational-basis matrix element of `kaufmanVb`. -/
theorem inner_ket_kaufmanVb_ket (n : ℕ) (b : ℝ) (x y : Fin n → Bool) :
    ⟪ket x, kaufmanVb n b (ket y)⟫_ℂ =
      ((∏ ν : Fin n, Real.exp (b * (bitSpin (x ν) * bitSpin (y ν))) : ℝ) : ℂ) := by
  rw [inner_ket_left, kaufmanVb_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hzy; simp [hzy]
  · intro habs; exact absurd (Finset.mem_univ y) habs

/-- Kaufman's full row-to-row transfer operator $T = V^a V^b$ on `QubitSpace n`. -/
@[expose] noncomputable def kaufmanTransfer (n : ℕ) (a b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanVa n a ∘ₗ kaufmanVb n b

/-- Definitional expansion of `kaufmanTransfer`. -/
theorem kaufmanTransfer_def (n : ℕ) (a b : ℝ) :
    kaufmanTransfer n a b = kaufmanVa n a ∘ₗ kaufmanVb n b := by
  rfl

/-- Trace expansion in the computational `ket` basis of `QubitSpace n`. -/
theorem trace_qubitSpace_eq_sum_ket {n : ℕ} (L : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    LinearMap.trace ℂ (QubitSpace n) L = ∑ x : Fin n → Bool, (L (ket x)).ofLp x := by
  let b := (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b L, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbx : b x = ket x := by simp [b, ket_def]
  have hrepr : ∀ ψ : QubitSpace n, b.repr ψ x = ψ.ofLp x := fun ψ ↦ by simp [b]
  rw [hbx, hrepr]

private noncomputable def rowPairWeight {n : ℕ} (a b : ℝ) (u v : Fin n → Bool) : ℂ :=
  ∏ ν : Fin n,
    (Real.exp (a * (bitSpin (u ν) * bitSpin (u (finNext ν))) +
      b * (bitSpin (u ν) * bitSpin (v ν))) : ℂ)

private lemma kaufmanTransfer_apply_eq_sum {n : ℕ} (a b : ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (kaufmanTransfer n a b ψ).ofLp x =
      ∑ z : Fin n → Bool, rowPairWeight a b x z * ψ.ofLp z := by
  rw [kaufmanTransfer_def, LinearMap.comp_apply, kaufmanVa_apply, kaufmanVb_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  simp only [rowPairWeight, Complex.ofReal_prod, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib,
    ← Real.exp_add]

private lemma kaufmanTransfer_succ_pow_ket {n : ℕ} (a b : ℝ) :
    ∀ (k : ℕ) (x y : Fin n → Bool),
      (((kaufmanTransfer n a b) ^ (k + 1)) (ket y)).ofLp x =
        ∑ τ : Fin k → (Fin n → Bool),
          let path : Fin (k + 2) → (Fin n → Bool) := Fin.snoc (Fin.cons x τ) y
          ∏ j : Fin (k + 1), rowPairWeight a b (path j.castSucc) (path j.succ) := by
  intro k
  induction k with
  | zero =>
    intro x y
    rw [pow_one, kaufmanTransfer_apply_eq_sum, Finset.sum_eq_single y]
    · simp only [ket_apply, ↓reduceIte, mul_one, Fintype.sum_unique]
      rw [Fin.prod_univ_one]
      have h1 : ((0 : Fin 1).succ : Fin 2) = Fin.last 1 := rfl
      rw [Fin.snoc_castSucc, h1, Fin.snoc_last, Fin.cons_zero]
    · intro z _ hzy; simp [ket_apply, hzy]
    · intro habs; exact absurd (Finset.mem_univ y) habs
  | succ k ih =>
    intro x y
    rw [pow_succ', end_mul_apply, kaufmanTransfer_apply_eq_sum]
    simp_rw [ih _ y, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ Fin n → Bool) _ _ fun p ↦ ?_
    dsimp only [Fin.consEquiv_apply]
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
    congr 1
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hl1 : (Fin.last k).succ.succ = Fin.last (k + 2) := rfl
      have hl2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [hl1, hl2, Fin.snoc_last, Fin.snoc_last]
    · have hi1 : i.castSucc.succ.succ = (i.succ.succ : Fin (k + 2)).castSucc := rfl
      have hi2 : i.castSucc.succ = (i.succ : Fin (k + 1)).castSucc := rfl
      rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ,
        Fin.cons_succ]

/-- **Exact transfer-matrix bridge**: for every $m \ge 1$ and $n \in \mathbb{N}$,
the trace of $(V^a V^b)^m$ on `QubitSpace n` equals the 2D toroidal Ising partition function
`torusPartition m n a b`. -/
theorem trace_kaufmanTransfer_pow_eq_torusPartition {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (a b : ℝ) :
    LinearMap.trace ℂ (QubitSpace n) ((kaufmanTransfer n a b) ^ m) =
      (torusPartition m n a b : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [trace_qubitSpace_eq_sum_ket]
  simp_rw [kaufmanTransfer_succ_pow_ket a b k]
  rw [← Fintype.sum_prod_type']
  let eNot : Bool ≃ Bool :=
    { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  let eConfig : ((Fin n → Bool) × (Fin k → (Fin n → Bool))) ≃ (Fin (k + 1) × Fin n → Bool) :=
    (Fin.consEquiv fun _ : Fin (k + 1) ↦ Fin n → Bool).trans
      ((Equiv.curry (Fin (k + 1)) (Fin n) Bool).symm.trans
        (Equiv.arrowCongr (Equiv.refl _) eNot))
  rw [torusPartition_def, Complex.ofReal_sum]
  refine Fintype.sum_equiv eConfig _ _ fun ⟨x, τ⟩ ↦ ?_
  dsimp only
  have hpath_cast : ∀ j : Fin (k + 1),
      Fin.snoc (α := fun _ ↦ Fin n → Bool)
        (Fin.cons (α := fun _ ↦ Fin n → Bool) x τ) x j.castSucc =
        Fin.cons (α := fun _ ↦ Fin n → Bool) x τ j := by
    intro j; rw [Fin.snoc_castSucc]
  have hpath_succ : ∀ j : Fin (k + 1),
      Fin.snoc (α := fun _ ↦ Fin n → Bool)
        (Fin.cons (α := fun _ ↦ Fin n → Bool) x τ) x j.succ =
        Fin.cons (α := fun _ ↦ Fin n → Bool) x τ (finNext j) := by
    intro j
    by_cases hj : j.val + 1 < k + 1
    · have hsucc : j.succ = (finNext j).castSucc :=
        Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt hj])
      rw [hsucc, Fin.snoc_castSucc]
    · have hjeq : j.val + 1 = k + 1 := by omega
      have hsucc : j.succ = Fin.last (k + 1) := Fin.ext (by simp [hjeq])
      have hfn : finNext j = 0 := Fin.ext (by simp [finNext_val, hjeq])
      rw [hsucc, hfn, Fin.snoc_last]; rfl
  simp_rw [hpath_cast, hpath_succ]
  simp only [rowPairWeight, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 1; congr 1
  simp only [eConfig, eNot, Equiv.trans_apply, Fin.consEquiv_apply, Equiv.curry_symm_apply,
    Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_fn_mk,
    Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [bitSpin_eq_isingSpin_not]; rfl

/-- Intra-row generator $A = \sum_{\nu=0}^{n-1} Z_\nu Z_{\nu+1}$ on `QubitSpace n`. -/
def kaufmanGenA (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ ν : Fin n, pauliZOp ν * pauliZOp (finNext ν)

/-- Inter-row generator $B = \sum_{\nu=0}^{n-1} X_\nu$ on `QubitSpace n`. -/
def kaufmanGenB (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ ν : Fin n, pauliXOp ν

private lemma list_prod_diagBasisOp {n : ℕ} {ι : Type*} (l : List ι)
    (f : ι → (Fin n → Bool) → ℝ) :
    (l.map fun i ↦ diagBasisOp (f i)).prod =
      diagBasisOp fun x ↦ (l.map fun i ↦ f i x).prod := by
  induction l with
  | nil => ext ψ x; simp
  | cons i tl ih =>
    rw [List.map_cons, List.prod_cons, ih]
    ext ψ x
    simp [mul_assoc]

/-- Pauli-exponential product representation of $V^a$:
$V^a = \prod_{\nu=0}^{n-1} \exp(a Z_\nu Z_{\nu+1})$. -/
theorem kaufmanVa_eq_prod_exp (n : ℕ) (a : ℝ) :
    kaufmanVa n a =
      (List.ofFn fun ν : Fin n ↦
        kaufmanExpPauli (a : ℂ) (pauliZOp ν * pauliZOp (finNext ν))).prod := by
  have hsite : ∀ ν : Fin n,
      kaufmanExpPauli (a : ℂ) (pauliZOp ν * pauliZOp (finNext ν)) =
        diagBasisOp fun x ↦ Real.exp (a * (bitSpin (x ν) * bitSpin (x (finNext ν)))) := by
    intro ν
    ext ψ x
    simp only [kaufmanExpPauli_def, LinearMap.add_apply, LinearMap.smul_apply,
      end_one_apply, end_mul_apply, pauliZOp_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, diagBasisOp_apply]
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    have hreal : Real.exp (a * (bitSpin (x ν) * bitSpin (x (finNext ν)))) =
        Real.cosh a + Real.sinh a * (bitSpin (x ν) * bitSpin (x (finNext ν))) := by
      have hcr : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
      rw [bitSpin_eq_isingSpin_not, bitSpin_eq_isingSpin_not, exp_mul_isingSpin_mul,
        Real.tanh_eq_sinh_div_cosh]
      field_simp [hcr]
    rw [hreal]
    push_cast
    ring
  simp_rw [hsite]
  rw [List.ofFn_eq_map, list_prod_diagBasisOp]
  ext ψ x
  simp only [kaufmanVa_apply, diagBasisOp_apply, ← Fin.prod_ofFn, List.ofFn_eq_map]

private lemma exp_sum_fin_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {n : ℕ} (f : Fin n → 𝔸)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    NormedSpace.exp (∑ i : Fin n, f i) =
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp (f i)).prod := by
  have hlist : ∀ (l : List (Fin n)), l.Nodup →
      NormedSpace.exp (l.map f).sum = (l.map fun i ↦ NormedSpace.exp (f i)).prod := by
    intro l hl
    induction l with
    | nil => simp [NormedSpace.exp_zero]
    | cons i tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih hl.2]
      refine exp_add_of_commute_complex ?_
      refine Commute.list_sum_right _ _ fun j hj ↦ ?_
      rcases List.mem_map.mp hj with ⟨k, hk, rfl⟩
      exact hcomm fun h ↦ hl.1 (h ▸ hk)
  have hsum : (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := by
    rw [← Fin.sum_ofFn, List.ofFn_eq_map]
  rw [hsum, hlist (List.finRange n) (List.nodup_finRange n), ← List.ofFn_eq_map]

/-- Operator exponential representation of $V^a$:
$V^a = \exp\bigl(a \sum_{\nu=0}^{n-1} Z_\nu Z_{\nu+1}\bigr)$. -/
theorem kaufmanVa_eq_exp (n : ℕ) (a : ℝ) :
    (kaufmanVa n a).toContinuousLinearMap =
      NormedSpace.exp ((a : ℂ) • (kaufmanGenA n).toContinuousLinearMap) := by
  let g : Fin n → (QubitSpace n →L[ℂ] QubitSpace n) :=
    fun ν ↦ (a : ℂ) • (pauliZOp ν * pauliZOp (finNext ν)).toContinuousLinearMap
  have hsum : (a : ℂ) • (kaufmanGenA n).toContinuousLinearMap = ∑ ν : Fin n, g ν := by
    simp only [kaufmanGenA, g, map_sum, Finset.smul_sum]
  have hcomm : Pairwise fun i j ↦ Commute (g i) (g j) := by
    intro i j _
    let P := pauliZOp i * pauliZOp (finNext i)
    let Q := pauliZOp j * pauliZOp (finNext j)
    have hc : Commute P Q :=
      ((kaufman_pauliZOp_comm i j).mul_right (kaufman_pauliZOp_comm i (finNext j))).mul_left
        ((kaufman_pauliZOp_comm (finNext i) j).mul_right
          (kaufman_pauliZOp_comm (finNext i) (finNext j)))
    ext ψ x
    have hcx : (P (Q ψ)).ofLp x = (Q (P ψ)).ofLp x :=
      congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun hc ψ)
    simp only [g, clm_mul_apply, FunLike.coe_smul, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', PiLp.smul_apply, smul_eq_mul, map_smul]
    rw [hcx]
  rw [hsum, exp_sum_fin_of_commute g hcomm, kaufmanVa_eq_prod_exp]
  have hmul : ∀ l : List (QubitSpace n →ₗ[ℂ] QubitSpace n),
      l.prod.toContinuousLinearMap = (l.map LinearMap.toContinuousLinearMap).prod := by
    intro l
    induction l with
    | nil => ext ψ; rfl
    | cons hd tl ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; ext ψ; rfl
  rw [hmul, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun ν ↦ ?_))
  have hsq : (pauliZOp ν * pauliZOp (finNext ν)) * (pauliZOp ν * pauliZOp (finNext ν)) = 1 := by
    calc
      (pauliZOp ν * pauliZOp (finNext ν)) * (pauliZOp ν * pauliZOp (finNext ν)) =
          pauliZOp ν * (pauliZOp (finNext ν) * pauliZOp ν) * pauliZOp (finNext ν) := by
        simp [mul_assoc]
      _ = (pauliZOp ν * pauliZOp ν) * (pauliZOp (finNext ν) * pauliZOp (finNext ν)) := by
        rw [(kaufman_pauliZOp_comm (finNext ν) ν).eq]; simp [mul_assoc]
      _ = 1 := by rw [kaufman_pauliZOp_mul_self, kaufman_pauliZOp_mul_self, one_mul]
  exact kaufmanExpPauli_eq_exp (a : ℂ) hsq

private def patchTail {n k : ℕ} (hk : k ≤ n) (s : Fin k → Bool) (x : Fin n → Bool) :
    Fin n → Bool :=
  fun i ↦ if hi : n - k ≤ i.val then s ⟨i.val - (n - k), by omega⟩ else x i

private lemma tail_prod_exp_pauliXOp_apply {n : ℕ} (b : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ψ : QubitSpace n) (x : Fin n → Bool),
      (((List.ofFn fun j : Fin k ↦
          let ν : Fin n := ⟨n - k + j.val, by omega⟩
          (Real.exp b : ℂ) • ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
            (Real.exp (-2 * b) : ℂ) • pauliXOp ν)).prod) ψ).ofLp x =
        ∑ s : Fin k → Bool,
          ((∏ j : Fin k,
            Real.exp (b * (bitSpin (x ⟨n - k + j.val, by omega⟩) * bitSpin (s j))) : ℝ) : ℂ) *
            ψ.ofLp (patchTail hk s x) := by
  intro k
  induction k with
  | zero =>
    intro hk ψ x
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero, List.prod_nil, end_one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, Complex.ofReal_one, one_mul]
    exact (congrArg (fun z ↦ ψ.ofLp z) (by ext i; simp [patchTail])).symm
  | succ k ih =>
    intro hk ψ x
    have hk' : k ≤ n := by omega
    let ν : Fin n := ⟨n - (k + 1), by omega⟩
    rw [List.ofFn_succ, List.prod_cons, end_mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      end_one_apply, LinearMap.smul_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
      pauliXOp_apply, smul_eq_mul, smul_eq_mul]
    have hν0 : (⟨n - (k + 1) + (0 : Fin (k + 1)).val, by omega⟩ : Fin n) = ν :=
      Fin.ext (by dsimp [ν])
    rw [hν0]
    have htl_eq :
        (List.ofFn fun j : Fin k ↦
          let ν' : Fin n := ⟨n - (k + 1) + j.succ.val, by omega⟩
          (Real.exp b : ℂ) • ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
            (Real.exp (-2 * b) : ℂ) • pauliXOp ν')) =
        (List.ofFn fun j : Fin k ↦
          let ν' : Fin n := ⟨n - k + j.val, by omega⟩
          (Real.exp b : ℂ) • ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
            (Real.exp (-2 * b) : ℂ) • pauliXOp ν')) := by
      refine congrArg List.ofFn (funext fun j ↦ ?_)
      have hidx : (⟨n - (k + 1) + j.succ.val, by omega⟩ : Fin n) = ⟨n - k + j.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      dsimp only
      rw [hidx]
    rw [htl_eq, ih hk', ih hk']
    have hsum_cons :
        (∑ s : Fin (k + 1) → Bool,
          ((∏ j : Fin (k + 1),
            Real.exp (b * (bitSpin (x ⟨n - (k + 1) + j.val, by omega⟩) * bitSpin (s j))) : ℝ) : ℂ) *
            ψ.ofLp (patchTail hk s x)) =
        ∑ p : Bool × (Fin k → Bool),
          ((∏ j : Fin (k + 1),
            Real.exp (b * (bitSpin (x ⟨n - (k + 1) + j.val, by omega⟩) *
              bitSpin (Fin.cons (α := fun _ ↦ Bool) p.1 p.2 j))) : ℝ) : ℂ) *
            ψ.ofLp (patchTail hk (Fin.cons (α := fun _ ↦ Bool) p.1 p.2) x) :=
      (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ Bool) _ _ fun _ ↦ rfl).symm
    rw [hsum_cons, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hprod_cons : ∀ (b₀ : Bool) (s : Fin k → Bool),
        (∏ j : Fin (k + 1),
            Real.exp (b * (bitSpin (x ⟨n - (k + 1) + j.val, by omega⟩) *
              bitSpin (Fin.cons (α := fun _ ↦ Bool) b₀ s j)))) =
          Real.exp (b * (bitSpin (x ν) * bitSpin b₀)) *
            ∏ j : Fin k,
              Real.exp (b * (bitSpin (x ⟨n - k + j.val, by omega⟩) * bitSpin (s j))) := by
      intro b₀ s
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hidx : (⟨n - (k + 1) + j.succ.val, by omega⟩ : Fin n) = ⟨n - k + j.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, Fin.cons_succ]
    have hpatch_cons : ∀ (b₀ : Bool) (s : Fin k → Bool),
        patchTail hk (Fin.cons (α := fun _ ↦ Bool) b₀ s) x =
          patchTail hk' s (Function.update x ν b₀) := by
      intro b₀ s
      ext i
      by_cases hi1 : n - k ≤ i.val
      · have hi2 : n - (k + 1) ≤ i.val := by omega
        have hpos : i.val - (n - (k + 1)) = (i.val - (n - k)) + 1 := by omega
        have hfin : (⟨i.val - (n - (k + 1)), by omega⟩ : Fin (k + 1)) =
            (⟨i.val - (n - k), by omega⟩ : Fin k).succ := Fin.ext (by simp [hpos])
        simp only [patchTail, hi1, hi2, ↓reduceDIte]
        rw [hfin, Fin.cons_succ]
      · by_cases hi2 : n - (k + 1) ≤ i.val
        · have hieq : i = ν := Fin.ext (by dsimp [ν]; omega)
          subst hieq
          have h0 : (⟨ν.val - (n - (k + 1)), by omega⟩ : Fin (k + 1)) = 0 :=
            Fin.ext (by dsimp [ν]; omega)
          simp [patchTail, hi1, hi2, h0]
        · have hine : i ≠ ν := fun h ↦ by subst h; dsimp [ν] at hi2; omega
          simp [patchTail, hi1, hi2, hine]
    have hprod_flip : ∀ s : Fin k → Bool,
        (∏ j : Fin k,
            Real.exp (b * (bitSpin (bitFlip ν x ⟨n - k + j.val, by omega⟩) * bitSpin (s j)))) =
          ∏ j : Fin k,
            Real.exp (b * (bitSpin (x ⟨n - k + j.val, by omega⟩) * bitSpin (s j))) := by
      intro s
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : (⟨n - k + j.val, by omega⟩ : Fin n) ≠ ν := by
        intro h; have := congrArg Fin.val h; dsimp [ν] at this; omega
      rw [bitFlip_ne _ hne]
    simp_rw [hprod_cons, hpatch_cons, hprod_flip]
    have hexp_neg : (Real.exp b : ℂ) * (Real.exp (-2 * b) : ℂ) = (Real.exp (-b) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [hexp_neg]
    cases hxv : x ν
    · rw [add_comm]
      have h0 : Function.update x ν false = x := by
        ext j; by_cases hj : j = ν <;> simp [hj, hxv]
      have h1 : Function.update x ν true = bitFlip ν x := by
        ext j; by_cases hj : j = ν <;> simp [bitFlip_eval, hj, hxv]
      have hb0 : b * (bitSpin false * bitSpin false) = b := by simp [bitSpin_false]
      have hb1 : b * (bitSpin false * bitSpin true) = -b := by simp [bitSpin_false, bitSpin_true]
      simp_rw [h0, h1, hb0, hb1, Complex.ofReal_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun s _ ↦ by ring
    · have h1 : Function.update x ν true = x := by
        ext j; by_cases hj : j = ν <;> simp [hj, hxv]
      have h0 : Function.update x ν false = bitFlip ν x := by
        ext j; by_cases hj : j = ν <;> simp [bitFlip_eval, hj, hxv]
      have hb1 : b * (bitSpin true * bitSpin true) = b := by simp [bitSpin_true]
      have hb0 : b * (bitSpin true * bitSpin false) = -b := by simp [bitSpin_false, bitSpin_true]
      simp_rw [h1, h0, hb1, hb0, Complex.ofReal_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma list_prod_smul {n : ℕ} (c : ℂ) (l : List (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    (l.map fun A ↦ c • A).prod = c ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ']
    ext ψ x
    simp [mul_assoc, mul_left_comm]

/-- Product expansion of $V^b$ over all couplings $b \in \mathbb{R}$:
$V^b = e^{nb} \prod_{\nu=0}^{n-1} (1 + e^{-2b} X_\nu)$. -/
theorem kaufmanVb_eq_exp_mul_prod (n : ℕ) (b : ℝ) :
    kaufmanVb n b =
      (Real.exp (n * b) : ℂ) •
        (List.ofFn fun ν : Fin n ↦
          (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (Real.exp (-2 * b) : ℂ) • pauliXOp ν).prod := by
  let f : Fin n → (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
    fun ν ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (Real.exp (-2 * b) : ℂ) • pauliXOp ν
  have hsmul := list_prod_smul (Real.exp b : ℂ) (List.ofFn f)
  rw [List.length_ofFn, List.map_ofFn, ← Complex.ofReal_pow, ← Real.exp_nat_mul] at hsmul
  rw [← hsmul]
  have hlist :
      (List.ofFn ((fun A ↦ (Real.exp b : ℂ) • A) ∘ f)) =
        List.ofFn fun j : Fin n ↦
          let ν : Fin n := ⟨n - n + j.val, by omega⟩
          (Real.exp b : ℂ) • ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
            (Real.exp (-2 * b) : ℂ) • pauliXOp ν) := by
    refine congrArg List.ofFn (funext fun j ↦ ?_)
    have hj : (⟨n - n + j.val, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    dsimp only [Function.comp_apply, f]
    rw [hj]
  rw [hlist]
  ext ψ x
  rw [tail_prod_exp_pauliXOp_apply b n le_rfl ψ x, kaufmanVb_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (⟨n - n + j.val, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    rw [hj]
  · exact congrArg (fun z ↦ ψ.ofLp z) (by ext i; simp [patchTail])

/-- Dual-coupling Pauli-exponential factorization of $V^b$ for $b > 0$:
$V^b = (2\sinh 2b)^{n/2} \prod_{\nu=0}^{n-1} \exp(\bar{b} X_\nu)$ with $\bar{b} =
\mathrm{dualCoupling}(b)$. -/
theorem kaufmanVb_eq_prod_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    kaufmanVb n b =
      (((2 * Real.sinh (2 * b)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (List.ofFn fun ν : Fin n ↦
          kaufmanExpPauli (dualCoupling b : ℂ) (pauliXOp ν)).prod := by
  let bDual := dualCoupling b
  have hfactor : ∀ ν : Fin n,
      kaufmanExpPauli (dualCoupling b : ℂ) (pauliXOp ν) =
        (Real.cosh bDual : ℂ) • ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
          (Real.exp (-2 * b) : ℂ) • pauliXOp ν) := by
    intro ν
    dsimp only [bDual]
    rw [kaufmanExpPauli_def, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← tanh_dualCoupling hb, Real.tanh_eq_sinh_div_cosh]
    have hc : (Real.cosh (dualCoupling b) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    ext ψ x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, end_one_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_div]
    field_simp [hc]
  simp_rw [hfactor]
  have hmap :
      List.map (fun ν : Fin n ↦
        (Real.cosh bDual : ℂ) • ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
          (Real.exp (-2 * b) : ℂ) • pauliXOp ν)) (List.finRange n) =
      ((List.finRange n).map fun ν : Fin n ↦
        (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) +
          (Real.exp (-2 * b) : ℂ) • pauliXOp ν).map fun A ↦ (Real.cosh bDual : ℂ) • A := by
    rw [List.map_map]; rfl
  rw [List.ofFn_eq_map, hmap, list_prod_smul, List.length_map, List.length_finRange,
    ← List.ofFn_eq_map, smul_smul]
  rw [kaufmanVb_eq_exp_mul_prod]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  have hbase : 2 * Real.sinh (2 * b) * Real.cosh bDual ^ 2 = Real.exp (2 * b) := by
    have hmul := sinh_two_mul_dualCoupling hb
    have hsb2 : Real.sinh (2 * bDual) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos two_pos (dualCoupling_pos hb))).ne'
    have h2sb : Real.sinh (2 * b) = (Real.sinh (2 * bDual))⁻¹ := by
      field_simp [hsb2]; linarith
    have htanh := tanh_dualCoupling hb
    rw [Real.tanh_eq_sinh_div_cosh] at htanh
    have hexp2b : Real.exp (2 * b) = Real.cosh bDual / Real.sinh bDual := by
      have : Real.exp (2 * b) = (Real.exp (-2 * b))⁻¹ := by
        rw [show -2 * b = -(2 * b) by ring, Real.exp_neg, inv_inv]
      rw [this, ← htanh, inv_div]
    rw [h2sb, Real.sinh_two_mul, hexp2b]
    have hsb1 : Real.sinh bDual ≠ 0 := (Real.sinh_pos_iff.mpr (dualCoupling_pos hb)).ne'
    have hcb1 : Real.cosh bDual ≠ 0 := (Real.cosh_pos bDual).ne'
    field_simp [hsb1, hcb1]
  have h2s_eq : 2 * Real.sinh (2 * b) = Real.exp (2 * b) / Real.cosh bDual ^ 2 := by
    have hcb : Real.cosh bDual ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos bDual).ne'
    rw [← hbase]; field_simp [hcb]
  rw [h2s_eq, Real.div_rpow (Real.exp_pos _).le (sq_nonneg _), ← Real.exp_mul,
    show 2 * b * ((n : ℝ) / 2) = (n : ℝ) * b by ring]
  have hcb_rpow : (Real.cosh bDual ^ 2) ^ ((n : ℝ) / 2) = Real.cosh bDual ^ n := by
    rw [← Real.rpow_natCast (Real.cosh bDual) 2, ← Real.rpow_mul (Real.cosh_pos bDual).le,
      show (2 : ℕ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hcb_rpow, div_mul_cancel₀ _ (pow_ne_zero n (Real.cosh_pos bDual).ne')]

/-- Operator exponential representation of $V^b$ for $b > 0$:
$V^b = (2\sinh 2b)^{n/2} \exp\bigl(\bar{b} \sum_{\nu=0}^{n-1} X_\nu\bigr)$. -/
theorem kaufmanVb_eq_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (kaufmanVb n b).toContinuousLinearMap =
      (((2 * Real.sinh (2 * b)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        NormedSpace.exp ((dualCoupling b : ℂ) • (kaufmanGenB n).toContinuousLinearMap) := by
  let g : Fin n → (QubitSpace n →L[ℂ] QubitSpace n) :=
    fun ν ↦ (dualCoupling b : ℂ) • (pauliXOp ν).toContinuousLinearMap
  have hsum : (dualCoupling b : ℂ) • (kaufmanGenB n).toContinuousLinearMap = ∑ ν : Fin n, g ν := by
    simp only [kaufmanGenB, g, map_sum, Finset.smul_sum]
  have hcomm : Pairwise fun i j ↦ Commute (g i) (g j) := by
    intro i j _
    ext ψ x
    have hcx : (pauliXOp i (pauliXOp j ψ)).ofLp x = (pauliXOp j (pauliXOp i ψ)).ofLp x :=
      congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun (kaufman_pauliXOp_comm i j) ψ)
    simp only [g, clm_mul_apply, FunLike.coe_smul, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', PiLp.smul_apply, smul_eq_mul, map_smul]
    rw [hcx]
  rw [hsum, exp_sum_fin_of_commute g hcomm, kaufmanVb_eq_prod_exp n hb, map_smul]
  congr 1
  have hmul : ∀ l : List (QubitSpace n →ₗ[ℂ] QubitSpace n),
      l.prod.toContinuousLinearMap = (l.map LinearMap.toContinuousLinearMap).prod := by
    intro l
    induction l with
    | nil => ext ψ; rfl
    | cons hd tl ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; ext ψ; rfl
  rw [hmul, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun ν ↦ ?_))
  exact kaufmanExpPauli_eq_exp (dualCoupling b : ℂ) (kaufman_pauliXOp_mul_self ν)

/-! ### 3. Jordan–Wigner $\Gamma_k$ Generators, Clifford Relations & Plane Rotations -/

private lemma list_prod_pauliXOp_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (ψ : QubitSpace n) (x : Fin n → Bool) :
    ((l.map pauliXOp).prod ψ).ofLp x = ψ.ofLp (fun i ↦ if i ∈ l then !x i else x i) := by
  induction l generalizing x with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, end_mul_apply, pauliXOp_apply, ih hl.2]
    refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
    by_cases hia : i = a
    · subst hia; simp [hl.1]
    · simp [bitFlip_ne _ hia, hia]

/-- Jordan–Wigner Pauli-$X$ string $\prod_{j < r} X_j$ on `QubitSpace n`. -/
@[expose] def kaufmanJWPrefix (n r : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (((List.finRange n).filter fun j ↦ decide (j.val < r)).map pauliXOp).prod

@[simp]
private lemma kaufmanJWPrefix_apply (n r : ℕ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (kaufmanJWPrefix n r ψ).ofLp x = ψ.ofLp (fun i ↦ if i.val < r then !x i else x i) := by
  rw [kaufmanJWPrefix, list_prod_pauliXOp_apply _ ((List.nodup_finRange n).filter _)]
  refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
  simp

private lemma kaufmanJWPrefix_mul_self (n r : ℕ) :
    kaufmanJWPrefix n r * kaufmanJWPrefix n r = 1 := by
  ext ψ x
  simp only [end_mul_apply, kaufmanJWPrefix_apply, end_one_apply]
  refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
  by_cases hi : i.val < r <;> simp [hi]

/-- The $2n$ Jordan–Wigner Clifford generators $\Gamma_k$ on `QubitSpace n`:
$\Gamma_{2r} = (\prod_{j < r} X_j) Z_r$ and $\Gamma_{2r+1} = (\prod_{j < r} X_j) Y_r$. -/
noncomputable def kaufmanGamma (n : ℕ) (k : Fin (2 * n)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  let r : Fin n := ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then kaufmanJWPrefix n r.val * pauliZOp r
  else kaufmanJWPrefix n r.val * pauliYOp r

/-- Definitional expansion of `kaufmanGamma`. -/
theorem kaufmanGamma_def (n : ℕ) (k : Fin (2 * n)) :
    kaufmanGamma n k =
      let r : Fin n := ⟨k.val / 2, by omega⟩
      if k.val % 2 = 0 then kaufmanJWPrefix n r.val * pauliZOp r
      else kaufmanJWPrefix n r.val * pauliYOp r := by
  rfl

/-- Unified coordinate evaluation of `kaufmanGamma n k` on `QubitSpace n`. -/
@[simp]
theorem kaufmanGamma_apply (n : ℕ) (k : Fin (2 * n)) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (kaufmanGamma n k ψ).ofLp x =
      (if k.val % 2 = 0 then (1 : ℂ) else -I) * (bitSpin (x ⟨k.val / 2, by omega⟩) : ℂ) *
        ψ.ofLp (fun i ↦ if i.val < (k.val + 1) / 2 then !x i else x i) := by
  rw [kaufmanGamma_def]
  dsimp only
  by_cases hk : k.val % 2 = 0
  · have hm : (k.val + 1) / 2 = k.val / 2 := by omega
    have hnr : ¬ (⟨k.val / 2, by omega⟩ : Fin n).val < k.val / 2 := by simp
    simp only [hk, ↓reduceIte, end_mul_apply, kaufmanJWPrefix_apply, pauliZOp_apply, hm, hnr,
      one_mul]
  · have hm : (k.val + 1) / 2 = k.val / 2 + 1 := by omega
    have hnr : ¬ (⟨k.val / 2, by omega⟩ : Fin n).val < k.val / 2 := by simp
    simp only [hk, ↓reduceIte, end_mul_apply, kaufmanJWPrefix_apply, pauliYOp_apply, hm, hnr]
    congr 1
    refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
    by_cases hir : i = ⟨k.val / 2, by omega⟩
    · subst hir; simp
    · rw [bitFlip_ne _ hir]
      have hine : i.val ≠ k.val / 2 := fun h ↦ hir (Fin.ext h)
      by_cases hlt : i.val < k.val / 2
      · have hlt' : i.val < k.val / 2 + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ i.val < k.val / 2 + 1 := by omega
        simp [hlt, hlt']

/-- **Clifford anticommutation relations**:
$\Gamma_k \Gamma_l + \Gamma_l \Gamma_k = 2 \delta_{kl} \cdot 1$. -/
theorem kaufmanGamma_anticomm (n : ℕ) (k l : Fin (2 * n)) :
    kaufmanGamma n k * kaufmanGamma n l + kaufmanGamma n l * kaufmanGamma n k =
      if k = l then (2 : ℂ) • 1 else 0 := by
  ext ψ x
  have hflip_comm : ∀ m₁ m₂ : ℕ,
      (fun i : Fin n ↦
        if i.val < m₂ then !(if i.val < m₁ then !x i else x i)
        else (if i.val < m₁ then !x i else x i)) =
      (fun i : Fin n ↦
        if i.val < m₁ then !(if i.val < m₂ then !x i else x i)
        else (if i.val < m₂ then !x i else x i)) := by
    intro m₁ m₂; ext i
    by_cases h1 : i.val < m₁ <;> by_cases h2 : i.val < m₂ <;> simp [h1, h2]
  have hflip_self : ∀ m : ℕ,
      (fun i : Fin n ↦
        if i.val < m then !(if i.val < m then !x i else x i)
        else (if i.val < m then !x i else x i)) = x := by
    intro m; ext i; by_cases h1 : i.val < m <;> simp [h1]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, LinearMap.add_apply, end_mul_apply, kaufmanGamma_apply, hflip_self,
      LinearMap.smul_apply, end_one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hk : k.val % 2 = 0
    · have hm : ¬ k.val / 2 < (k.val + 1) / 2 := by omega
      simp only [hk, ↓reduceIte, hm, one_mul]
      have hsq := bitSpin_sq (x ⟨k.val / 2, by omega⟩)
      calc _ = 2 * ((bitSpin (x ⟨k.val / 2, by omega⟩) *
            bitSpin (x ⟨k.val / 2, by omega⟩) : ℝ) : ℂ) * ψ.ofLp x := by push_cast; ring
        _ = 2 * ψ.ofLp x := by rw [hsq]; simp
    · have hm : k.val / 2 < (k.val + 1) / 2 := by omega
      simp only [hk, ↓reduceIte, hm, bitSpin_not, Complex.ofReal_neg]
      have hsq := bitSpin_sq (x ⟨k.val / 2, by omega⟩)
      calc _ = -2 * (I * I) * ((bitSpin (x ⟨k.val / 2, by omega⟩) *
            bitSpin (x ⟨k.val / 2, by omega⟩) : ℝ) : ℂ) * ψ.ofLp x := by push_cast; ring
        _ = 2 * ψ.ofLp x := by rw [Complex.I_mul_I, hsq]; simp
  · simp only [hkl, ↓reduceIte, LinearMap.add_apply, end_mul_apply, kaufmanGamma_apply,
      LinearMap.zero_apply, PiLp.add_apply, PiLp.zero_apply]
    rw [hflip_comm ((k.val + 1) / 2) ((l.val + 1) / 2)]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
    · have h1 : ¬ l.val / 2 < (k.val + 1) / 2 := by omega
      have h2 : k.val / 2 < (l.val + 1) / 2 := by omega
      simp only [h1, h2, ↓reduceIte, bitSpin_not, Complex.ofReal_neg]; ring
    · have h1 : l.val / 2 < (k.val + 1) / 2 := by omega
      have h2 : ¬ k.val / 2 < (l.val + 1) / 2 := by omega
      simp only [h1, h2, ↓reduceIte, bitSpin_not, Complex.ofReal_neg]; ring

/-- Every Jordan–Wigner generator squares to the identity: $\Gamma_k^2 = 1$. -/
@[simp]
theorem kaufmanGamma_mul_self (n : ℕ) (k : Fin (2 * n)) :
    kaufmanGamma n k * kaufmanGamma n k = 1 := by
  have h := kaufmanGamma_anticomm n k k
  simp only [↓reduceIte, ← two_smul ℂ] at h
  ext ψ x
  have hx := congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun h ψ)
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, end_one_apply] at hx ⊢
  linear_combination (1 / 2 : ℂ) * hx

/-- Distinct Jordan–Wigner generators anticommute: $\Gamma_k \Gamma_l = -\Gamma_l \Gamma_k$. -/
theorem kaufmanGamma_mul_of_ne {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) :
    kaufmanGamma n k * kaufmanGamma n l = -(kaufmanGamma n l * kaufmanGamma n k) := by
  have h := kaufmanGamma_anticomm n k l
  simp only [hkl, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma inner_qubitSpace_eq_sum {n : ℕ} (ψ φ : QubitSpace n) :
    ⟪ψ, φ⟫_ℂ = ∑ x : Fin n → Bool, starRingEnd ℂ (ψ.ofLp x) * φ.ofLp x := by
  have hket : ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by
    ext x; rw [WithLp.ofLp_sum]; simp [ket_apply]
  conv_lhs => rw [hket]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [inner_smul_left, inner_ket_left]

/-- Every Jordan–Wigner generator $\Gamma_k$ is self-adjoint on `QubitSpace n`. -/
theorem inner_kaufmanGamma_left (n : ℕ) (k : Fin (2 * n)) (ψ φ : QubitSpace n) :
    ⟪kaufmanGamma n k ψ, φ⟫_ℂ = ⟪ψ, kaufmanGamma n k φ⟫_ℂ := by
  rw [inner_qubitSpace_eq_sum, inner_qubitSpace_eq_sum]
  let m := (k.val + 1) / 2
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ if i.val < m then !x i else x i
      invFun := fun x i ↦ if i.val < m then !x i else x i
      left_inv := fun x ↦ by ext i; by_cases hi : i.val < m <;> simp [hi]
      right_inv := fun x ↦ by ext i; by_cases hi : i.val < m <;> simp [hi] }
  refine Fintype.sum_equiv eFlip _ _ fun x ↦ ?_
  simp only [eFlip, Equiv.coe_fn_mk, kaufmanGamma_apply, map_mul, Complex.conj_ofReal]
  have hinv : (fun i : Fin n ↦
      if i.val < (k.val + 1) / 2 then !(if i.val < m then !x i else x i)
      else (if i.val < m then !x i else x i)) = x := by
    ext i; dsimp [m]; by_cases hi : i.val < (k.val + 1) / 2 <;> simp [hi]
  rw [hinv]
  by_cases hk : k.val % 2 = 0
  · have hm : ¬ k.val / 2 < m := by dsimp [m]; omega
    simp only [hk, ↓reduceIte, map_one, hm, one_mul]; ring
  · have hm : k.val / 2 < m := by dsimp [m]; omega
    simp only [hk, ↓reduceIte, map_neg, Complex.conj_I, neg_neg, hm, bitSpin_not,
      Complex.ofReal_neg]; ring

/-- Same-site Jordan–Wigner bilinear identity:
$i \Gamma_{2r} \Gamma_{2r+1} = X_r$. -/
theorem kaufmanGamma_even_mul_odd (n : ℕ) (r : Fin n) :
    I • (kaufmanGamma n ⟨2 * r.val, by omega⟩ * kaufmanGamma n ⟨2 * r.val + 1, by omega⟩) =
      pauliXOp r := by
  ext ψ x
  have he : (2 * r.val) % 2 = 0 := by omega
  have ho : ¬ (2 * r.val + 1) % 2 = 0 := by omega
  have hd1 : (2 * r.val) / 2 = r.val := by omega
  have hd2 : (2 * r.val + 1) / 2 = r.val := by omega
  have hm2 : (2 * r.val + 1 + 1) / 2 = r.val + 1 := by omega
  simp only [LinearMap.smul_apply, end_mul_apply, kaufmanGamma_apply, pauliXOp_apply,
    PiLp.smul_apply, smul_eq_mul, he, ho, ↓reduceIte, hd1, hd2, hm2]
  have hnr : ¬ r.val < r.val := Nat.lt_irrefl _
  simp only [Fin.eta, hnr, ↓reduceIte, one_mul]
  have hbf : (fun i : Fin n ↦
      if i.val < r.val + 1 then !(if i.val < r.val then !x i else x i)
      else (if i.val < r.val then !x i else x i)) = bitFlip r x := by
    ext i
    by_cases hir : i = r
    · subst hir; simp
    · rw [bitFlip_ne _ hir]
      have hine : i.val ≠ r.val := fun h ↦ hir (Fin.ext h)
      by_cases hlt : i.val < r.val
      · have hlt' : i.val < r.val + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ i.val < r.val + 1 := by omega
        simp [hlt, hlt']
  rw [hbf]
  calc _ = -(I * I) * ((bitSpin (x r) * bitSpin (x r) : ℝ) : ℂ) * ψ.ofLp (bitFlip r x) := by
        push_cast; ring
    _ = ψ.ofLp (bitFlip r x) := by rw [Complex.I_mul_I, bitSpin_sq]; simp

/-- Nearest-neighbor Jordan–Wigner bilinear identity:
$-i \Gamma_{2(r+1)} \Gamma_{2r+1} = Z_r Z_{r+1}$ for $r + 1 < n$. -/
theorem kaufmanGamma_succ_even_mul_odd {n : ℕ} (r : Fin n) (hr : r.val + 1 < n) :
    (-I) • (kaufmanGamma n ⟨2 * (r.val + 1), by omega⟩ *
      kaufmanGamma n ⟨2 * r.val + 1, by omega⟩) =
      pauliZOp r * pauliZOp ⟨r.val + 1, hr⟩ := by
  ext ψ x
  have he : (2 * (r.val + 1)) % 2 = 0 := by omega
  have ho : ¬ (2 * r.val + 1) % 2 = 0 := by omega
  have hd1 : (2 * (r.val + 1)) / 2 = r.val + 1 := by omega
  have hd2 : (2 * r.val + 1) / 2 = r.val := by omega
  have hm1 : (2 * (r.val + 1) + 1) / 2 = r.val + 1 := by omega
  have hm2 : (2 * r.val + 1 + 1) / 2 = r.val + 1 := by omega
  simp only [LinearMap.smul_apply, end_mul_apply, kaufmanGamma_apply, pauliZOp_apply,
    PiLp.smul_apply, smul_eq_mul, he, ho, ↓reduceIte, hd1, hd2, hm1, hm2]
  have hlt : r.val < r.val + 1 := Nat.lt_succ_self _
  simp only [Fin.eta, hlt, ↓reduceIte, bitSpin_not, Complex.ofReal_neg, one_mul]
  have hinv : (fun i : Fin n ↦
      if i.val < r.val + 1 then !(if i.val < r.val + 1 then !x i else x i)
      else (if i.val < r.val + 1 then !x i else x i)) = x := by
    ext i; by_cases hi : i.val < r.val + 1 <;> simp [hi]
  rw [hinv]
  calc _ = -(I * I) * (bitSpin (x r) : ℂ) * (bitSpin (x ⟨r.val + 1, hr⟩) : ℂ) * ψ.ofLp x := by
        ring
    _ = (bitSpin (x r) : ℂ) * ((bitSpin (x ⟨r.val + 1, hr⟩) : ℂ) * ψ.ofLp x) := by
        rw [Complex.I_mul_I]; ring

/-- Similarity transformations preserve the Clifford anticommutation relations. -/
theorem kaufmanGamma_conj_anticomm {n : ℕ} {S S_inv : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hS₁ : S_inv * S = 1) (hS₂ : S * S_inv = 1) (k l : Fin (2 * n)) :
    (S * kaufmanGamma n k * S_inv) * (S * kaufmanGamma n l * S_inv) +
      (S * kaufmanGamma n l * S_inv) * (S * kaufmanGamma n k * S_inv) =
      if k = l then (2 : ℂ) • 1 else 0 := by
  have hmul : ∀ a b : Fin (2 * n),
      (S * kaufmanGamma n a * S_inv) * (S * kaufmanGamma n b * S_inv) =
        S * (kaufmanGamma n a * kaufmanGamma n b) * S_inv := fun a b ↦ by
    calc _ = S * kaufmanGamma n a * (S_inv * S) * kaufmanGamma n b * S_inv := by simp [mul_assoc]
      _ = S * (kaufmanGamma n a * kaufmanGamma n b) * S_inv := by rw [hS₁]; simp [mul_assoc]
  rw [hmul, hmul, ← add_mul, ← mul_add, kaufmanGamma_anticomm]
  split_ifs
  · rw [mul_smul_comm, smul_mul_assoc, mul_one, hS₂]
  · simp

/-- Linear combination $\Gamma_k^* = \sum_{j=0}^{2n-1} O_{kj} \Gamma_j$ associated with a
$2n \times 2n$ matrix $O$. -/
@[expose] noncomputable def kaufmanLinearGamma (n : ℕ) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (k : Fin (2 * n)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ j : Fin (2 * n), O k j • kaufmanGamma n j

private lemma smul_one_eq_iff_qubitSpace {n : ℕ} (c d : ℂ) :
    c • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) = d • 1 ↔ c = d := by
  constructor
  · intro h
    let x₀ : Fin n → Bool := fun _ ↦ false
    have hx := congrArg (fun v ↦ v.ofLp x₀) (LinearMap.congr_fun h (ket x₀))
    simpa [end_one_apply, ket_apply] using hx
  · rintro rfl; rfl

/-- **Orthogonal preservation of Clifford relations**: linear combinations
$\Gamma_k^* = \sum_j O_{kj} \Gamma_j$ satisfy $\{ \Gamma_k^*, \Gamma_l^* \} = 2 \delta_{kl}$ if
and only if $O O^{\mathsf{T}} = I_{2n}$. -/
theorem kaufmanLinearGamma_anticomm_iff (n : ℕ) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    (∀ k l : Fin (2 * n),
      kaufmanLinearGamma n O k * kaufmanLinearGamma n O l +
        kaufmanLinearGamma n O l * kaufmanLinearGamma n O k =
        if k = l then (2 : ℂ) • 1 else 0) ↔
      O * O.transpose = 1 := by
  have hanticomm_expand : ∀ k l : Fin (2 * n),
      kaufmanLinearGamma n O k * kaufmanLinearGamma n O l +
        kaufmanLinearGamma n O l * kaufmanLinearGamma n O k =
        ((2 : ℂ) * ∑ j : Fin (2 * n), O k j * O l j) • 1 := by
    intro k l
    have hexp : ∀ a b : Fin (2 * n),
        kaufmanLinearGamma n O a * kaufmanLinearGamma n O b =
          ∑ j : Fin (2 * n), ∑ i : Fin (2 * n),
            (O a j • kaufmanGamma n j) * (O b i • kaufmanGamma n i) := fun a b ↦ by
      unfold kaufmanLinearGamma
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    rw [hexp k l, hexp l k, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ (O l i • kaufmanGamma n i) * (O k j • kaufmanGamma n j)),
      ← Finset.sum_add_distrib]
    have hinner : ∀ j : Fin (2 * n),
        (∑ i : Fin (2 * n), ((O k j • kaufmanGamma n j) * (O l i • kaufmanGamma n i) +
          (O l i • kaufmanGamma n i) * (O k j • kaufmanGamma n j))) =
          ((2 : ℂ) * (O k j * O l j)) • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
      intro j
      have hterm : ∀ i : Fin (2 * n),
          (O k j • kaufmanGamma n j) * (O l i • kaufmanGamma n i) +
            (O l i • kaufmanGamma n i) * (O k j • kaufmanGamma n j) =
          (O k j * O l i) • (kaufmanGamma n j * kaufmanGamma n i +
            kaufmanGamma n i * kaufmanGamma n j) := fun i ↦ by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (O l i) (O k j), ← smul_add]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [hterm i, kaufmanGamma_anticomm]]
      rw [Finset.sum_eq_single j]
      · simp [smul_smul, mul_comm]
      · intro i _ hij; simp [hij.symm]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_add_distrib, hinner j],
      ← Finset.sum_smul, ← Finset.mul_sum]
  constructor
  · intro h
    ext k l
    have hkl := h k l
    rw [hanticomm_expand] at hkl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases heq : k = l
    · subst heq; simp only [↓reduceIte] at hkl ⊢
      linear_combination (1 / 2 : ℂ) * (smul_one_eq_iff_qubitSpace _ _).mp hkl
    · simp only [heq, ↓reduceIte] at hkl ⊢
      have h0 : ((2 : ℂ) * ∑ j : Fin (2 * n), O k j * O l j) •
          (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) = (0 : ℂ) • 1 := by simpa using hkl
      linear_combination (1 / 2 : ℂ) * (smul_one_eq_iff_qubitSpace _ _).mp h0
  · intro hO k l
    rw [hanticomm_expand]
    have hentry := congrArg (fun M ↦ M k l) hO
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
    rw [hentry]; split_ifs <;> simp

/-- **Clifford Schur lemma**: any linear operator on `QubitSpace n` commuting with all $2n$
Jordan–Wigner generators $\Gamma_k$ is a scalar multiple of the identity. -/
theorem eq_smul_one_of_commute_kaufmanGamma {n : ℕ} {M : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hM : ∀ k : Fin (2 * n), Commute M (kaufmanGamma n k)) :
    ∃ c : ℂ, M = c • 1 := by
  have hcommX : ∀ r : Fin n, Commute M (pauliXOp r) := fun r ↦ by
    rw [← kaufmanGamma_even_mul_odd n r]
    exact ((hM ⟨2 * r.val, by omega⟩).mul_right (hM ⟨2 * r.val + 1, by omega⟩)).smul_right I
  have hcommPref : ∀ r : ℕ, Commute M (kaufmanJWPrefix n r) := fun r ↦ by
    unfold kaufmanJWPrefix
    refine Commute.list_prod_right _ _ fun A hA ↦ ?_
    rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
    exact hcommX j
  have hcommZ : ∀ r : Fin n, Commute M (pauliZOp r) := fun r ↦ by
    have hge : kaufmanGamma n ⟨2 * r.val, by omega⟩ = kaufmanJWPrefix n r.val * pauliZOp r := by
      rw [kaufmanGamma_def]
      have he : (2 * r.val) % 2 = 0 := by omega
      have hd : (2 * r.val) / 2 = r.val := by omega
      simp [he, hd]
    have hpz : pauliZOp r = kaufmanJWPrefix n r.val * kaufmanGamma n ⟨2 * r.val, by omega⟩ := by
      rw [hge, ← mul_assoc, kaufmanJWPrefix_mul_self, one_mul]
    rw [hpz]; exact (hcommPref r.val).mul_right (hM ⟨2 * r.val, by omega⟩)
  have hoff : ∀ x y : Fin n → Bool, x ≠ y → (M (ket y)).ofLp x = 0 := by
    intro x y hxy
    obtain ⟨r, hxr⟩ := Function.ne_iff.mp hxy
    have hz := congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun (hcommZ r) (ket y))
    simp only [end_mul_apply, kaufman_pauliZOp_ket, map_smul, PiLp.smul_apply, pauliZOp_apply,
      smul_eq_mul] at hz
    have hdiff : (bitSpin (x r) : ℂ) - (bitSpin (y r) : ℂ) ≠ 0 := by
      cases hx : x r <;> cases hy : y r
      · exact absurd (hx.trans hy.symm) hxr
      · norm_num
      · norm_num
      · exact absurd (hx.trans hy.symm) hxr
    have hsub : ((bitSpin (x r) : ℂ) - (bitSpin (y r) : ℂ)) * (M (ket y)).ofLp x = 0 := by
      linear_combination -hz
    exact (mul_eq_zero.mp hsub).resolve_left hdiff
  have hdiag_ket : ∀ y : Fin n → Bool, M (ket y) = ((M (ket y)).ofLp y) • ket y := by
    intro y; ext x; simp only [PiLp.smul_apply, ket_apply, smul_eq_mul]
    split_ifs with hxy
    · subst hxy; simp
    · simpa using hoff x y hxy
  have hflip_eq : ∀ (r : Fin n) (x : Fin n → Bool),
      (M (ket (bitFlip r x))).ofLp (bitFlip r x) = (M (ket x)).ofLp x := fun r x ↦ by
    have hx := congrArg (fun v ↦ v.ofLp (bitFlip r x)) (LinearMap.congr_fun (hcommX r) (ket x))
    simpa only [end_mul_apply, kaufman_pauliXOp_ket, pauliXOp_apply, bitFlip_bitFlip] using hx
  let x₀ : Fin n → Bool := fun _ ↦ false
  have hconst : ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool),
      (∀ i : Fin n, k ≤ i.val → x i = false) → (M (ket x)).ofLp x = (M (ket x₀)).ofLp x₀ := by
    intro k; induction k with
    | zero =>
      intro _ x hx
      rw [show x = x₀ by ext i; exact hx i (Nat.zero_le _)]
    | succ k ih =>
      intro hk x hx
      let r : Fin n := ⟨k, hk⟩
      cases hxr : x r
      · refine ih (by omega) x fun i hi ↦ ?_
        by_cases hik : i.val = k
        · have hir : i = r := Fin.ext hik
          rwa [hir]
        · exact hx i (by omega)
      · rw [← hflip_eq r x]
        refine ih (by omega) (bitFlip r x) fun i hi ↦ ?_
        by_cases hik : i.val = k
        · subst hik; simp [r, hxr]
        · rw [bitFlip_ne _ (fun h ↦ hik (congrArg Fin.val h))]; exact hx i (by omega)
  refine ⟨(M (ket x₀)).ofLp x₀, ?_⟩
  ext ψ x
  have hψ : ψ = ∑ y : Fin n → Bool, ψ.ofLp y • ket y := by
    ext z; rw [WithLp.ofLp_sum]; simp [ket_apply]
  conv_lhs => rw [hψ]
  rw [map_sum, Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, hdiag_ket],
    WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
  · simp only [PiLp.smul_apply, ket_apply, ↓reduceIte, smul_eq_mul, mul_one, LinearMap.smul_apply,
      end_one_apply]
    rw [hconst n le_rfl x (fun i hi ↦ absurd i.isLt (not_lt.mpr hi)), mul_comm]
  · intro y _ hyx; simp [ket_apply, hyx.symm]
  · intro habs; exact absurd (Finset.mem_univ x) habs

/-- Spinor lift predicate: an invertible operator pair `(S, S_inv)` on `QubitSpace n` represents
the $2n \times 2n$ matrix $O$ via $S^{-1} \Gamma_k S = \sum_j O_{kj} \Gamma_j$. -/
@[expose] def IsKaufmanSpinLift (n : ℕ) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (S S_inv : QubitSpace n →ₗ[ℂ] QubitSpace n) : Prop :=
  S * S_inv = 1 ∧ S_inv * S = 1 ∧
    ∀ k : Fin (2 * n), S_inv * kaufmanGamma n k * S = kaufmanLinearGamma n O k

/-- Multiplicativity of spinor lifts: if `(S₁, S₁_inv)` lifts $O_1$ and
`(S₂, S₂_inv)` lifts $O_2$, then `(S₁ * S₂, S₂_inv * S₁_inv)` lifts $O_1 O_2$. -/
theorem IsKaufmanSpinLift.mul {n : ℕ}
    {O₁ O₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    {S₁ S₁_inv S₂ S₂_inv : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (h₁ : IsKaufmanSpinLift n O₁ S₁ S₁_inv) (h₂ : IsKaufmanSpinLift n O₂ S₂ S₂_inv) :
    IsKaufmanSpinLift n (O₁ * O₂) (S₁ * S₂) (S₂_inv * S₁_inv) := by
  rcases h₁ with ⟨h1R, h1L, h1G⟩
  rcases h₂ with ⟨h2R, h2L, h2G⟩
  refine ⟨?_, ?_, ?_⟩
  · calc (S₁ * S₂) * (S₂_inv * S₁_inv) = S₁ * (S₂ * S₂_inv) * S₁_inv := by simp [mul_assoc]
      _ = 1 := by rw [h2R, mul_one, h1R]
  · calc (S₂_inv * S₁_inv) * (S₁ * S₂) = S₂_inv * (S₁_inv * S₁) * S₂ := by simp [mul_assoc]
      _ = 1 := by rw [h1L, mul_one, h2L]
  · intro k
    have hstep : (S₂_inv * S₁_inv) * kaufmanGamma n k * (S₁ * S₂) =
        S₂_inv * (S₁_inv * kaufmanGamma n k * S₁) * S₂ := by simp [mul_assoc]
    rw [hstep, h1G k]
    unfold kaufmanLinearGamma
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ j : Fin (2 * n),
        S₂_inv * (O₁ k j • kaufmanGamma n j) * S₂ =
          ∑ i : Fin (2 * n), (O₁ k j * O₂ j i) • kaufmanGamma n i := fun j ↦ by
      rw [mul_smul_comm, smul_mul_assoc, h2G j]
      unfold kaufmanLinearGamma
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]

/-- Any two spinor lifts of the same matrix $O$ differ by a nonzero complex scalar (explaining the
double-cover sign freedom). -/
theorem IsKaufmanSpinLift.eq_smul {n : ℕ} {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    {S S_inv S' S'_inv : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hS : IsKaufmanSpinLift n O S S_inv) (hS' : IsKaufmanSpinLift n O S' S'_inv) :
    ∃ c : ℂ, c ≠ 0 ∧ S' = c • S := by
  rcases hS with ⟨hR, _, hG⟩
  rcases hS' with ⟨hR', hL', hG'⟩
  have hcomm : ∀ k : Fin (2 * n), Commute (S * S'_inv) (kaufmanGamma n k) := fun k ↦ by
    rw [Commute, SemiconjBy]
    calc (S * S'_inv) * kaufmanGamma n k =
            S * S'_inv * kaufmanGamma n k * (S' * S'_inv) := by rw [hR', mul_one]
      _ = S * (S'_inv * kaufmanGamma n k * S') * S'_inv := by simp [mul_assoc]
      _ = S * (S_inv * kaufmanGamma n k * S) * S'_inv := by rw [hG', hG]
      _ = (S * S_inv) * kaufmanGamma n k * (S * S'_inv) := by simp [mul_assoc]
      _ = kaufmanGamma n k * (S * S'_inv) := by rw [hR, one_mul]
  obtain ⟨d, hd⟩ := eq_smul_one_of_commute_kaufmanGamma hcomm
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have h1 : (0 : QubitSpace n →ₗ[ℂ] QubitSpace n) = 1 := by
      calc (0 : QubitSpace n →ₗ[ℂ] QubitSpace n) =
              ((0 : ℂ) • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n)) * (S' * S_inv) := by simp
        _ = (S * S'_inv) * (S' * S_inv) := by rw [← hd]
        _ = S * (S'_inv * S') * S_inv := by simp [mul_assoc]
        _ = 1 := by rw [hL', mul_one, hR]
    have hx := congrArg (fun v ↦ v.ofLp (fun _ ↦ false))
      (LinearMap.congr_fun h1 (ket fun _ ↦ false))
    simp [ket_apply] at hx
  refine ⟨d⁻¹, inv_ne_zero hd_ne, ?_⟩
  have hSS' : S = d • S' := by
    calc S = S * (S'_inv * S') := by rw [hL', mul_one]
      _ = (S * S'_inv) * S' := by simp [mul_assoc]
      _ = (d • 1) * S' := by rw [hd]
      _ = d • S' := by rw [smul_mul_assoc, one_mul]
  rw [hSS', smul_smul, inv_mul_cancel₀ hd_ne, one_smul]

/-- For $k \ne l$, the Clifford bivector $\Gamma_k \Gamma_l$ squares to $-1$. -/
theorem kaufmanGamma_mul_sq_of_ne {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) :
    (kaufmanGamma n k * kaufmanGamma n l) * (kaufmanGamma n k * kaufmanGamma n l) = -1 := by
  calc
    (kaufmanGamma n k * kaufmanGamma n l) * (kaufmanGamma n k * kaufmanGamma n l) =
        kaufmanGamma n k * (kaufmanGamma n l * kaufmanGamma n k) * kaufmanGamma n l := by
      simp [mul_assoc]
    _ = -((kaufmanGamma n k * kaufmanGamma n k) * (kaufmanGamma n l * kaufmanGamma n l)) := by
      rw [kaufmanGamma_mul_of_ne hkl.symm]; simp [mul_assoc]
    _ = -1 := by simp

/-- Spin representative $S(K) = \cos(\theta/2) \cdot 1 + \sin(\theta/2) \cdot \Gamma_k \Gamma_l$
of a plane rotation in the $(k, l)$-plane. -/
noncomputable def kaufmanPlaneRot (n : ℕ) (k l : Fin (2 * n)) (θ : ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Complex.cos (θ / 2) • 1 + Complex.sin (θ / 2) • (kaufmanGamma n k * kaufmanGamma n l)

/-- Definitional expansion of `kaufmanPlaneRot`. -/
theorem kaufmanPlaneRot_def (n : ℕ) (k l : Fin (2 * n)) (θ : ℂ) :
    kaufmanPlaneRot n k l θ =
      Complex.cos (θ / 2) • 1 + Complex.sin (θ / 2) • (kaufmanGamma n k * kaufmanGamma n l) := by
  rfl

/-- For $k \ne l$, `kaufmanPlaneRot n k l θ` equals the Banach-algebra operator exponential
$\exp((\theta / 2) \Gamma_k \Gamma_l)$. -/
theorem kaufmanPlaneRot_eq_exp {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) (θ : ℂ) :
    (kaufmanPlaneRot n k l θ).toContinuousLinearMap =
      NormedSpace.exp
        ((θ / 2) • (kaufmanGamma n k * kaufmanGamma n l).toContinuousLinearMap) := by
  have hsq : (kaufmanGamma n k * kaufmanGamma n l).toContinuousLinearMap *
      (kaufmanGamma n k * kaufmanGamma n l).toContinuousLinearMap = -1 := by
    ext ψ x
    exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun (kaufmanGamma_mul_sq_of_ne hkl) ψ)
  rw [exp_smul_of_sq_eq_neg_one (θ / 2) hsq, kaufmanPlaneRot_def]
  ext ψ x
  simp

/-- Addition law for plane rotation spin representatives in the $(k, l)$-plane ($k \ne l$). -/
theorem kaufmanPlaneRot_mul_add {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) (θ₁ θ₂ : ℂ) :
    kaufmanPlaneRot n k l θ₁ * kaufmanPlaneRot n k l θ₂ = kaufmanPlaneRot n k l (θ₁ + θ₂) := by
  let Q := kaufmanGamma n k * kaufmanGamma n l
  have hQ : Q * Q = -1 := kaufmanGamma_mul_sq_of_ne hkl
  rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def, kaufmanPlaneRot_def,
    show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Complex.cos_add, Complex.sin_add]
  change (Complex.cos (θ₁ / 2) • 1 + Complex.sin (θ₁ / 2) • Q) *
      (Complex.cos (θ₂ / 2) • 1 + Complex.sin (θ₂ / 2) • Q) =
    (Complex.cos (θ₁ / 2) * Complex.cos (θ₂ / 2) -
      Complex.sin (θ₁ / 2) * Complex.sin (θ₂ / 2)) • 1 +
    (Complex.sin (θ₁ / 2) * Complex.cos (θ₂ / 2) +
      Complex.cos (θ₁ / 2) * Complex.sin (θ₂ / 2)) • Q
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, one_mul, smul_mul_smul_comm, one_mul,
    smul_mul_smul_comm, mul_one, smul_mul_smul_comm, hQ, smul_neg, sub_smul, add_smul]
  abel

/-- Inversion identity $S(\theta) S(-\theta) = 1$ for plane rotation spin lifts. -/
theorem kaufmanPlaneRot_mul_neg {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) (θ : ℂ) :
    kaufmanPlaneRot n k l θ * kaufmanPlaneRot n k l (-θ) = 1 := by
  rw [kaufmanPlaneRot_mul_add hkl, add_neg_cancel, kaufmanPlaneRot_def]
  simp

/-- Conjugation of $\Gamma_k$ by `kaufmanPlaneRot`:
$S(K) \Gamma_k S(K)^{-1} = \cos\theta \, \Gamma_k - \sin\theta \, \Gamma_l$. -/
theorem kaufmanPlaneRot_conj_first {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) (θ : ℂ) :
    kaufmanPlaneRot n k l θ * kaufmanGamma n k * kaufmanPlaneRot n k l (-θ) =
      Complex.cos θ • kaufmanGamma n k - Complex.sin θ • kaufmanGamma n l := by
  have hpass : kaufmanPlaneRot n k l θ * kaufmanGamma n k =
      kaufmanGamma n k * kaufmanPlaneRot n k l (-θ) := by
    rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def, show -θ / 2 = -(θ / 2) by ring,
      Complex.cos_neg, Complex.sin_neg, neg_smul, add_mul, mul_add, mul_neg, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm]
    congr 1
    have hgk : (kaufmanGamma n k * kaufmanGamma n l) * kaufmanGamma n k =
        -(kaufmanGamma n k * (kaufmanGamma n k * kaufmanGamma n l)) := by
      rw [mul_assoc, kaufmanGamma_mul_of_ne hkl.symm, mul_neg]
    rw [hgk, smul_neg]
  rw [hpass, mul_assoc, kaufmanPlaneRot_mul_add hkl, kaufmanPlaneRot_def,
    show (-θ + -θ) / 2 = -θ by ring, Complex.cos_neg, Complex.sin_neg, mul_add, mul_smul_comm,
    mul_one, mul_smul_comm, ← mul_assoc, kaufmanGamma_mul_self, one_mul, neg_smul, sub_eq_add_neg]

/-- Conjugation of $\Gamma_l$ by `kaufmanPlaneRot`:
$S(K) \Gamma_l S(K)^{-1} = \sin\theta \, \Gamma_k + \cos\theta \, \Gamma_l$. -/
theorem kaufmanPlaneRot_conj_second {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) (θ : ℂ) :
    kaufmanPlaneRot n k l θ * kaufmanGamma n l * kaufmanPlaneRot n k l (-θ) =
      Complex.sin θ • kaufmanGamma n k + Complex.cos θ • kaufmanGamma n l := by
  have hpass : kaufmanPlaneRot n k l θ * kaufmanGamma n l =
      kaufmanGamma n l * kaufmanPlaneRot n k l (-θ) := by
    rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def, show -θ / 2 = -(θ / 2) by ring,
      Complex.cos_neg, Complex.sin_neg, neg_smul, add_mul, mul_add, mul_neg, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm]
    congr 1
    have hgl : (kaufmanGamma n k * kaufmanGamma n l) * kaufmanGamma n l =
        -(kaufmanGamma n l * (kaufmanGamma n k * kaufmanGamma n l)) := by
      rw [mul_assoc, kaufmanGamma_mul_self, mul_one, ← mul_assoc,
        kaufmanGamma_mul_of_ne hkl.symm, neg_mul, mul_assoc, kaufmanGamma_mul_self, mul_one,
        neg_neg]
    rw [hgl, smul_neg]
  rw [hpass, mul_assoc, kaufmanPlaneRot_mul_add hkl, kaufmanPlaneRot_def,
    show (-θ + -θ) / 2 = -θ by ring, Complex.cos_neg, Complex.sin_neg, mul_add, mul_smul_comm,
    mul_one, mul_smul_comm, ← mul_assoc, kaufmanGamma_mul_of_ne hkl.symm, neg_mul, mul_assoc,
    kaufmanGamma_mul_self, mul_one, smul_neg, neg_smul, neg_neg, add_comm]

/-- Conjugation of $\Gamma_i$ ($i \ne k, l$) by `kaufmanPlaneRot` fixes $\Gamma_i$. -/
theorem kaufmanPlaneRot_conj_other {n : ℕ} {k l i : Fin (2 * n)}
    (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (θ : ℂ) :
    kaufmanPlaneRot n k l θ * kaufmanGamma n i * kaufmanPlaneRot n k l (-θ) =
      kaufmanGamma n i := by
  have hcomm : Commute (kaufmanPlaneRot n k l θ) (kaufmanGamma n i) := by
    rw [kaufmanPlaneRot_def]
    refine (Commute.one_left _).smul_left _ |>.add_left (Commute.smul_left ?_ _)
    rw [Commute, SemiconjBy, mul_assoc, kaufmanGamma_mul_of_ne hil.symm, mul_neg, ← mul_assoc,
      kaufmanGamma_mul_of_ne hik.symm, neg_mul, neg_neg, mul_assoc]
  rw [hcomm.eq, mul_assoc, kaufmanPlaneRot_mul_neg hkl, mul_one]

/-- Double-cover $2\pi$ sign flip of plane rotation spin representatives:
$S(\theta + 2\pi) = -S(\theta)$. -/
theorem kaufmanPlaneRot_add_two_pi (n : ℕ) (k l : Fin (2 * n)) (θ : ℂ) :
    kaufmanPlaneRot n k l (θ + 2 * Real.pi) = -kaufmanPlaneRot n k l θ := by
  rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def,
    show (θ + 2 * (Real.pi : ℂ)) / 2 = θ / 2 + Real.pi by ring,
    Complex.cos_add_pi, Complex.sin_add_pi, neg_smul, neg_smul, neg_add]

end Papers.arxiv_2504_09661

