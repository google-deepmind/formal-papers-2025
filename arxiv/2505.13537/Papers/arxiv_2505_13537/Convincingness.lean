module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BinomialMedian
public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2505_13537.NonLocalGames

import Mathlib.Analysis.Convex.Deriv
import PaperLib.Probability.Concentration.ChernoffKL
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Noise-Tolerance, Binomial Convincingness, Exponential Tail Decay, and 4-Axis Configurations

Formalization of Sections II.B, III.A, III.B, III.B.4, and IV.A of `arXiv:2505.13537v1` under
standard Lean axioms.

## Main declarations

1. **Noise-Tolerance**: `scoreOperator`, POVM `NoiseTolerant`, Hermitian-operator
   `NoiseTolerantOp` (`noiseTolerant_iff_noiseTolerantOp`), CPTP channel compatibility
   (`IsVisibilityChannelExtension`, `CompatibleNoiseChannels`), explicit compatibility of
   `depolarizing2Qubit` and `depolarizing4Qubit`, and `CompareNoiseTolerance`.
2. **Rounding & Binomial Convincingness**: `roundHalfUp (x : ℝ) : ℕ := ⌊x + 1 / 2⌋₊` and
   `convincingness (n : ℕ) (ωc ωv : unitInterval) : ℝ` with tail-sum representation, bounds,
   monotonicity, strict inequalities, and `gameConvincingness`.
3. **Pinsker, Binary-KL Chernoff & Hoeffding Bounds**: `two_mul_sq_le_binaryKLDiv`,
   `binomial_real_Ici_le_exp_neg_mul_binaryKLDiv`, `binomial_real_Ici_le_hoeffding`,
   `binomial_real_Iic_le_hoeffding`, `convincingness_le_hoeffding`,
   `convincingness_le_exp_neg_mul_sq`, exponential decay `tendsto_convincingness_zero_of_lt`
   (`ωc < ωv`), unit limit `tendsto_convincingness_one_of_gt` (`ωv < ωc`), and Lord's strict bound
   `one_half_lt_convincingness_at_eq` (`n * ωc = m`).
4. **4-Axis Non-Local Game Configuration**: `GameConfiguration` separating game axes (I: weights
   `π`, III: winning coefficients `V`) from strategy axes (II: state `ρ`, IV: measurements `M, N`),
   with `GameConfiguration.correlation`, `GameConfiguration.score`,
   `GameConfiguration.score_eq_re_trace`, `GameConfiguration.convincingness`, and single-axis
   variations `GameConfiguration.withState`, `GameConfiguration.withGame`,
   `GameConfiguration.withWin`, and `GameConfiguration.withChannel`.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. II.B, III.A–B, IV.A):
  - Upper-tailed `p`-value (Definition II.16, lines 291–293).
  - Noise-tolerance (Definition III.34) and two-game comparison protocol
    (Definition III.35, lines 526–555).
  - Convincingness (Eq. (17), Definition III.36, Algorithm 1, lines 572–622), and simplified
    convincingness bound (Theorem III.4, Eqs. (20)–(22), lines 631–654).
  - 4-axis framework (Sec. III.B.4, Figure 2, Figure 3, lines 656–775).

## Formalization notes

- In Theorem III.4 (`main.tex:631–654`, `arXiv:2505.13537v1`), `ω_{c_G} ≠ ω_{v_G}` must be
  strengthened to the directional hypothesis `ω_{c_G} < ω_{v_G}` (when `ω_{v_G} < ω_{c_G}`,
  `tendsto_convincingness_one_of_gt` shows convergence to `1`), and Eq. (21) (`main.tex:646`) holds
  up to `O(1 / n)` rounding rather than as an exact finite-`n` identity (see
  `README.md#formalization-notes` and `Errata.lean`).
-/

public section

namespace Papers.arxiv_2505_13537

open Filter MeasureTheory ProbabilityTheory Set
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder ProbabilityTheory Topology
  unitInterval
open QuantumInformation

/-! ### Noise-Tolerance and Two-Game Comparison Protocol -/

section NoiseTolerance

/-- The Hermitian score operator `∑ x y, π(x, y) • ∑ a b, [V(a, b | x, y)] (M_{a|x} ⊗ N_{b|y})`
associated with a 2-player non-local game `G` and local POVMs `(M, N)`. -/
noncomputable def scoreOperator {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {dA dB : ℕ} (G : NonLocalGame X Y A B)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B) :
    CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  ∑ x : X, ∑ y : Y, (G.pi x y : ℂ) •
    ∑ a : A, ∑ b : B, if G.win x y a b then kron (M x a) (N y b) else 0

/-- Definitional unfolding of `scoreOperator`. -/
theorem scoreOperator_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {dA dB : ℕ} (G : NonLocalGame X Y A B)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B) :
    scoreOperator G M N =
      ∑ x : X, ∑ y : Y, (G.pi x y : ℂ) •
        ∑ a : A, ∑ b : B, if G.win x y a b then kron (M x a) (N y b) else 0 := by rfl

/-- `scoreOperator G M N` is self-adjoint (Hermitian). -/
theorem isSelfAdjoint_scoreOperator {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {dA dB : ℕ} (G : NonLocalGame X Y A B)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B) :
    IsSelfAdjoint (scoreOperator G M N) := by
  rw [scoreOperator_def, isSelfAdjoint_iff, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hw : G.win x y a b
  · simp [hw, star_kron, (IsSelfAdjoint.of_nonneg ((M x).nonneg a)).star_eq,
      (IsSelfAdjoint.of_nonneg ((N y).nonneg b)).star_eq]
  · simp [hw]

/-- The real expectation value `Re Tr(scoreOperator G M N * ρ)` equals `gameScore G` of the
Born-rule correlation generated by `(ρ, M, N)`. -/
theorem re_trace_scoreOperator_mul_eq_gameScore {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {dA dB : ℕ} (G : NonLocalGame X Y A B)
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B) :
    (CStarMatrix.trace (scoreOperator G M N * ρ)).re =
      gameScore G (quantumCorrelation ρ hρ M N) := by
  rw [CStarMatrix.trace_mul_comm]
  have htr : CStarMatrix.trace (ρ * scoreOperator G M N) =
      ∑ x : X, ∑ y : Y, (G.pi x y : ℂ) * ∑ a : A, ∑ b : B,
        if G.win x y a b then CStarMatrix.trace (ρ * kron (M x a) (N y b)) else 0 := by
    simp only [scoreOperator_def, Finset.mul_sum, CStarMatrix.trace_sum, CStarMatrix.mul_smul,
      CStarMatrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun x _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun y _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun b _ ↦ ?_
    by_cases hw : G.win x y a b <;> simp [hw]
  rw [htr]
  simp only [Complex.re_sum, gameScore_def, quantumCorrelation_prob]
  refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
  refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
  rw [Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.re_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun a _ ↦ ?_
  refine Finset.sum_congr (M := ℝ) rfl fun b _ ↦ ?_
  by_cases hw : G.win x y a b <;> simp [hw]

/-- The trace of a product of two self-adjoint matrices has zero imaginary part. -/
theorem im_trace_mul_eq_zero_of_isSelfAdjoint {H : Type*} [Fintype H]
    {S tau : CStarMatrix H H ℂ} (hS : IsSelfAdjoint S) (htau : IsSelfAdjoint tau) :
    (CStarMatrix.trace (S * tau)).im = 0 := by
  have hconj : star (CStarMatrix.trace (S * tau)) = CStarMatrix.trace (S * tau) := by
    calc star (CStarMatrix.trace (S * tau))
        = CStarMatrix.trace ((S * tau).conjTranspose) :=
          (CStarMatrix.trace_conjTranspose (S * tau)).symm
      _ = CStarMatrix.trace (tau.conjTranspose * S.conjTranspose) := by
          rw [CStarMatrix.conjTranspose_mul]
      _ = CStarMatrix.trace (tau * S) := by
          simp only [← CStarMatrix.star_eq_conjTranspose, htau.star_eq, hS.star_eq]
      _ = CStarMatrix.trace (S * tau) := CStarMatrix.trace_mul_comm tau S
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- **Noise-tolerance (POVM `NonLocalGame` version)**: a non-local game `G` with fixed local
POVMs `(M, N)` is `(η, Φ)`-noise-tolerant on reference state `ρ_ref` if the noisy output state
`Φ η ρ_ref` violates `G`'s classical bound. -/
def NoiseTolerant {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) {dA dB : ℕ}
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B)
    (Φ : unitInterval → QuantumChannel (Fin dA × Fin dB) (Fin dA × Fin dB))
    (ρ_ref : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ_ref) (η : unitInterval) : Prop :=
  ViolatesGame G (quantumCorrelation (Φ η ρ_ref) ((Φ η).map_isDensityMatrix hρ) M N)

/-- Definitional unfolding of `NoiseTolerant`. -/
theorem noiseTolerant_def {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) {dA dB : ℕ}
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B)
    (Φ : unitInterval → QuantumChannel (Fin dA × Fin dB) (Fin dA × Fin dB))
    (ρ_ref : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ_ref) (η : unitInterval) :
    NoiseTolerant G M N Φ ρ_ref hρ η =
      ViolatesGame G (quantumCorrelation (Φ η ρ_ref) ((Φ η).map_isDensityMatrix hρ) M N) :=
  by rfl

/-- **Noise-tolerance (Hermitian score-operator version)**: a score bound `ω_c` and Hermitian
score operator `S` are `(η, Φ)`-noise-tolerant on reference state `ρ_ref` if
`ω_c < Re Tr(S · Φ η ρ_ref)`. -/
def NoiseTolerantOp {H : Type*} [Fintype H] (ωc : ℝ) (S : CStarMatrix H H ℂ)
    (Φ : unitInterval → QuantumChannel H H) (ρ_ref : CStarMatrix H H ℂ) (η : unitInterval) :
    Prop :=
  ωc < (CStarMatrix.trace (S * Φ η ρ_ref)).re

/-- Definitional unfolding of `NoiseTolerantOp`. -/
theorem noiseTolerantOp_def {H : Type*} [Fintype H] (ωc : ℝ) (S : CStarMatrix H H ℂ)
    (Φ : unitInterval → QuantumChannel H H) (ρ_ref : CStarMatrix H H ℂ) (η : unitInterval) :
    NoiseTolerantOp ωc S Φ ρ_ref η = (ωc < (CStarMatrix.trace (S * Φ η ρ_ref)).re) := by rfl

/-- When `S` is Hermitian and `ρ_ref` is a density matrix, `NoiseTolerantOp` agrees with the
complex order inequality `(ωc : ℂ) < Tr(S · Φ η ρ_ref)`. -/
theorem noiseTolerantOp_iff_lt_trace {H : Type*} [Fintype H] {ωc : ℝ}
    {S : CStarMatrix H H ℂ} (hS : IsSelfAdjoint S)
    (Φ : unitInterval → QuantumChannel H H) {ρ_ref : CStarMatrix H H ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ_ref) (η : unitInterval) :
    NoiseTolerantOp ωc S Φ ρ_ref η ↔ ((ωc : ℂ) < CStarMatrix.trace (S * Φ η ρ_ref)) := by
  have htau_sa : IsSelfAdjoint (Φ η ρ_ref) :=
    IsSelfAdjoint.of_nonneg ((Φ η).map_isDensityMatrix hρ).nonneg
  have him := im_trace_mul_eq_zero_of_isSelfAdjoint hS htau_sa
  rw [noiseTolerantOp_def, Complex.lt_def]
  simp [him]

/-- The POVM version `NoiseTolerant` for `(G, M, N)` coincides with the Hermitian score-operator
version `NoiseTolerantOp` for `(classicalBound G, scoreOperator G M N)`. -/
theorem noiseTolerant_iff_noiseTolerantOp {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) {dA dB : ℕ}
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B)
    (Φ : unitInterval → QuantumChannel (Fin dA × Fin dB) (Fin dA × Fin dB))
    (ρ_ref : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ_ref) (η : unitInterval) :
    NoiseTolerant G M N Φ ρ_ref hρ η ↔
      NoiseTolerantOp (classicalBound G) (scoreOperator G M N) Φ ρ_ref η := by
  rw [noiseTolerant_def, violatesGame_def, noiseTolerantOp_def,
    re_trace_scoreOperator_mul_eq_gameScore G ((Φ η).map_isDensityMatrix hρ) M N]

/-- A visibility-indexed quantum channel `Φ₂` on `H₂` is a *CPTP extension* of `Φ₁` on `H₁` if
there exist CPTP embedding and reduction channels `ι : QuantumChannel H₁ H₂` and
`proj : QuantumChannel H₂ H₁` with `proj ∘ ι = id` such that `proj` intertwines `Φ₂ η` with
`Φ₁ η` at every visibility `η : unitInterval`. -/
@[expose] def IsVisibilityChannelExtension {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (Φ₁ : unitInterval → QuantumChannel H₁ H₁)
    (Φ₂ : unitInterval → QuantumChannel H₂ H₂) : Prop :=
  ∃ (ι : QuantumChannel H₁ H₂) (proj : QuantumChannel H₂ H₁),
    proj.comp ι = QuantumChannel.id H₁ ∧
    ∀ η : unitInterval, proj.comp (Φ₂ η) = (Φ₁ η).comp proj

/-- Two visibility-indexed quantum channels `Φ₁` and `Φ₂` are *compatible* if one is a
visibility-preserving CPTP extension of the other. -/
@[expose] def CompatibleNoiseChannels {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (Φ₁ : unitInterval → QuantumChannel H₁ H₁)
    (Φ₂ : unitInterval → QuantumChannel H₂ H₂) : Prop :=
  IsVisibilityChannelExtension Φ₁ Φ₂ ∨ IsVisibilityChannelExtension Φ₂ Φ₁

/-- Every visibility-indexed channel is compatible with itself. -/
theorem compatibleNoiseChannels_refl {H : Type*} [Fintype H]
    (Φ : unitInterval → QuantumChannel H H) : CompatibleNoiseChannels Φ Φ :=
  Or.inl ⟨QuantumChannel.id H, QuantumChannel.id H, QuantumChannel.ext fun _ ↦ rfl,
    fun _ ↦ QuantumChannel.ext fun _ ↦ rfl⟩

/-- Channel compatibility is symmetric. -/
theorem compatibleNoiseChannels_symm {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    {Φ₁ : unitInterval → QuantumChannel H₁ H₁}
    {Φ₂ : unitInterval → QuantumChannel H₂ H₂} :
    CompatibleNoiseChannels Φ₁ Φ₂ ↔ CompatibleNoiseChannels Φ₂ Φ₁ :=
  Or.comm

/-- Appending a fixed auxiliary density matrix `tau` defines a CPTP quantum channel
`X ↦ kron X tau`. -/
noncomputable def kronAppendChannel (H₁ H₂ : Type*) [Fintype H₁] [Fintype H₂] [DecidableEq H₁]
    (tau : CStarMatrix H₂ H₂ ℂ) (htau : CStarMatrix.IsDensityMatrix tau) :
    QuantumChannel H₁ (H₁ × H₂) :=
  let K : PUnit.{1} → CStarMatrix (H₁ × PUnit.{1}) H₁ ℂ := fun _ ↦
    CStarMatrix.ofMatrix (Matrix.of fun p j ↦ if p.1 = j then 1 else 0)
  have hK : ∑ s : PUnit.{1}, (K s).conjTranspose * K s = 1 := by
    ext i j
    rw [Fintype.sum_unique, CStarMatrix.mul_apply, Fintype.sum_prod_type]
    simp only [K, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, apply_ite, star_one, star_zero]
    rw [Finset.sum_eq_single i]
    · simp [CStarMatrix.one_apply]
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  ((QuantumChannel.id H₁).kronecker (QuantumChannel.replace tau htau)).comp
    (QuantumChannel.ofSchrodingerKraus K hK)

/-- `kronAppendChannel` acts as `X ↦ kron X tau`. -/
@[simp] theorem kronAppendChannel_apply (H₁ H₂ : Type*) [Fintype H₁] [Fintype H₂]
    [DecidableEq H₁] (tau : CStarMatrix H₂ H₂ ℂ) (htau : CStarMatrix.IsDensityMatrix tau)
    (X : CStarMatrix H₁ H₁ ℂ) :
    kronAppendChannel H₁ H₂ tau htau X = kron X tau := by
  let K : PUnit.{1} → CStarMatrix (H₁ × PUnit.{1}) H₁ ℂ := fun _ ↦
    CStarMatrix.ofMatrix (Matrix.of fun p j ↦ if p.1 = j then 1 else 0)
  have hι₀ : CStarMatrix.schrodingerKrausMap K X =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm X ⊗ₖ (1 : Matrix PUnit PUnit ℂ)) := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    rw [CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_unique]
    have hL (b : H₁) : (K PUnit.unit * X) (i, PUnit.unit) b = X i b := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
      · simp [K]
      · intro r _ hr; simp [K, hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
    · rw [hL, CStarMatrix.conjTranspose_apply]; simp [K, Matrix.kroneckerMap]
    · intro r _ hr; rw [hL, CStarMatrix.conjTranspose_apply]; simp [K, hr.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  change ((QuantumChannel.id H₁).kronecker (QuantumChannel.replace tau htau))
    (CStarMatrix.schrodingerKrausMap K X) = kron X tau
  rw [hι₀, QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
    Equiv.apply_symm_apply, QuantumChannel.replace_apply,
    show (CStarMatrix.ofMatrix 1 : CStarMatrix PUnit PUnit ℂ) = 1 from rfl,
    CStarMatrix.trace_one, Fintype.card_punit, Nat.cast_one, one_smul]
  rfl

/-- `depolarizing2Qubit` and `depolarizing4Qubit` are compatible visibility-indexed channels. -/
theorem compatibleNoiseChannels_depolarizing2Qubit_depolarizing4Qubit :
    CompatibleNoiseChannels
      (fun η : unitInterval ↦ depolarizing2Qubit η η.2.1 η.2.2)
      (fun η : unitInterval ↦ depolarizing4Qubit η η.2.1 η.2.2) := by
  refine Or.inl ⟨kronAppendChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2) eprState
    isDensityMatrix_eprState, QuantumChannel.partialTraceRight (Fin 2 × Fin 2) (Fin 2 × Fin 2),
    ?_, fun η ↦ QuantumChannel.partialTraceRight_comp_kronecker _ _⟩
  ext X i j
  simp only [QuantumChannel.comp_apply, QuantumChannel.partialTraceRight_apply,
    CStarMatrix.partialTraceRightCP_apply, kronAppendChannel_apply, kron_apply,
    ← Finset.mul_sum, QuantumChannel.id_apply]
  rw [show ∑ k : Fin 2 × Fin 2, eprState k k = 1 from isDensityMatrix_eprState.trace_eq_one,
    mul_one]

/-- **Symmetric two-game noise-tolerance comparison**: given compatible visibility-indexed
channels `Φ₁, Φ₂`, score operators `S₁, S₂`, reference states `ρ₁, ρ₂`, local bounds `ωc₁, ωc₂`,
and visibility `η`:
- `.gt`: game 1 is strictly more `η`-tolerant than game 2;
- `.lt`: game 2 is strictly more `η`-tolerant than game 1;
- `.eq`: both games have the same `η`-tolerance status. -/
@[expose] def CompareNoiseTolerance {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (ωc₁ : ℝ) (S₁ : CStarMatrix H₁ H₁ ℂ) (Φ₁ : unitInterval → QuantumChannel H₁ H₁)
    (ρ₁ : CStarMatrix H₁ H₁ ℂ)
    (ωc₂ : ℝ) (S₂ : CStarMatrix H₂ H₂ ℂ) (Φ₂ : unitInterval → QuantumChannel H₂ H₂)
    (ρ₂ : CStarMatrix H₂ H₂ ℂ)
    (η : unitInterval) (ord : Ordering) : Prop :=
  CompatibleNoiseChannels Φ₁ Φ₂ ∧
    match ord with
    | .gt => NoiseTolerantOp ωc₁ S₁ Φ₁ ρ₁ η ∧ ¬ NoiseTolerantOp ωc₂ S₂ Φ₂ ρ₂ η
    | .lt => ¬ NoiseTolerantOp ωc₁ S₁ Φ₁ ρ₁ η ∧ NoiseTolerantOp ωc₂ S₂ Φ₂ ρ₂ η
    | .eq => NoiseTolerantOp ωc₁ S₁ Φ₁ ρ₁ η ↔ NoiseTolerantOp ωc₂ S₂ Φ₂ ρ₂ η

/-- `CompareNoiseTolerance` is symmetric upon swapping the two games and flipping `ord`. -/
theorem compareNoiseTolerance_symm {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (ωc₁ : ℝ) (S₁ : CStarMatrix H₁ H₁ ℂ) (Φ₁ : unitInterval → QuantumChannel H₁ H₁)
    (ρ₁ : CStarMatrix H₁ H₁ ℂ)
    (ωc₂ : ℝ) (S₂ : CStarMatrix H₂ H₂ ℂ) (Φ₂ : unitInterval → QuantumChannel H₂ H₂)
    (ρ₂ : CStarMatrix H₂ H₂ ℂ)
    (η : unitInterval) (ord : Ordering) :
    CompareNoiseTolerance ωc₁ S₁ Φ₁ ρ₁ ωc₂ S₂ Φ₂ ρ₂ η ord ↔
      CompareNoiseTolerance ωc₂ S₂ Φ₂ ρ₂ ωc₁ S₁ Φ₁ ρ₁ η ord.swap := by
  simp only [CompareNoiseTolerance]
  rw [compatibleNoiseChannels_symm]
  cases ord <;> simp [Ordering.swap, and_comm, iff_comm]

/-- For compatible channels, `CompareNoiseTolerance` partitions into a unique `Ordering`. -/
theorem compareNoiseTolerance_trichotomy {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (ωc₁ : ℝ) (S₁ : CStarMatrix H₁ H₁ ℂ) (Φ₁ : unitInterval → QuantumChannel H₁ H₁)
    (ρ₁ : CStarMatrix H₁ H₁ ℂ)
    (ωc₂ : ℝ) (S₂ : CStarMatrix H₂ H₂ ℂ) (Φ₂ : unitInterval → QuantumChannel H₂ H₂)
    (ρ₂ : CStarMatrix H₂ H₂ ℂ)
    (hcompat : CompatibleNoiseChannels Φ₁ Φ₂) (η : unitInterval) :
    ∃! ord : Ordering, CompareNoiseTolerance ωc₁ S₁ Φ₁ ρ₁ ωc₂ S₂ Φ₂ ρ₂ η ord := by
  by_cases h₁ : NoiseTolerantOp ωc₁ S₁ Φ₁ ρ₁ η <;>
    by_cases h₂ : NoiseTolerantOp ωc₂ S₂ Φ₂ ρ₂ η
  · refine ⟨.eq, ⟨hcompat, by simp [h₁, h₂]⟩, fun o ho ↦ ?_⟩
    cases o <;> simp_all [CompareNoiseTolerance]
  · refine ⟨.gt, ⟨hcompat, h₁, h₂⟩, fun o ho ↦ ?_⟩
    cases o <;> simp_all [CompareNoiseTolerance]
  · refine ⟨.lt, ⟨hcompat, h₁, h₂⟩, fun o ho ↦ ?_⟩
    cases o <;> simp_all [CompareNoiseTolerance]
  · refine ⟨.eq, ⟨hcompat, by simp [h₁, h₂]⟩, fun o ho ↦ ?_⟩
    cases o <;> simp_all [CompareNoiseTolerance]

end NoiseTolerance

/-! ### Half-Up Rounding and Binomial Convincingness -/

section Convincingness

/-- Round a real number to the nearest natural number with ties rounded up:
`roundHalfUp x = ⌊x + 1 / 2⌋₊`. -/
noncomputable def roundHalfUp (x : ℝ) : ℕ :=
  ⌊x + 1 / 2⌋₊

/-- Definitional unfolding of `roundHalfUp`. -/
theorem roundHalfUp_def (x : ℝ) : roundHalfUp x = ⌊x + 1 / 2⌋₊ := by rfl

/-- For `0 ≤ x`, the rounding error `|roundHalfUp x - x|` is at most `1 / 2`. -/
theorem abs_roundHalfUp_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |(roundHalfUp x : ℝ) - x| ≤ 1 / 2 := by
  have hle : (roundHalfUp x : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hlt : x + 1 / 2 < (roundHalfUp x : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- `roundHalfUp` is monotone. -/
theorem roundHalfUp_mono : Monotone roundHalfUp :=
  fun _ _ hxy ↦ Nat.floor_mono (by linarith)

/-- For `p ≤ 1`, `roundHalfUp (n * p) ≤ n`. -/
theorem roundHalfUp_mul_le (n : ℕ) {p : ℝ} (hp : p ≤ 1) :
    roundHalfUp ((n : ℝ) * p) ≤ n := by
  have hlt : (n : ℝ) * p + 1 / 2 < ((n + 1 : ℕ) : ℝ) := by
    have hn_mul : (n : ℝ) * p ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
    push_cast
    linarith
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero n)).2 hlt)

/-- `roundHalfUp` fixes natural numbers. -/
@[simp] theorem roundHalfUp_natCast (m : ℕ) : roundHalfUp (m : ℝ) = m := by
  rw [roundHalfUp_def, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- **Binomial convincingness**: the upper-tailed binomial probability
`Bin(n, ωc).real (Ici (roundHalfUp (n * ωv)))` testing `ωv` against `ωc` over `n` rounds. -/
noncomputable def convincingness (n : ℕ) (ωc ωv : unitInterval) : ℝ :=
  Bin(n, ωc).real (Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ))))

/-- Definitional unfolding of `convincingness`. -/
theorem convincingness_def (n : ℕ) (ωc ωv : unitInterval) :
    convincingness n ωc ωv = Bin(n, ωc).real (Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ)))) := by rfl

/-- Explicit binomial tail sum formula for `convincingness`. -/
theorem convincingness_eq_sum (n : ℕ) (ωc ωv : unitInterval) :
    convincingness n ωc ωv =
      ∑ j ∈ Finset.Icc (roundHalfUp ((n : ℝ) * (ωv : ℝ))) n,
        (n.choose j : ℝ) * (ωc : ℝ) ^ j * (1 - (ωc : ℝ)) ^ (n - j) := by
  rw [convincingness_def]
  change Bin(n, ωc).real {k | roundHalfUp ((n : ℝ) * (ωv : ℝ)) ≤ k} = _
  rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta ωc,
    TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta ωc]

/-- `convincingness` is always nonnegative. -/
theorem convincingness_nonneg (n : ℕ) (ωc ωv : unitInterval) : 0 ≤ convincingness n ωc ωv :=
  measureReal_nonneg

/-- `convincingness` is always at most `1`. -/
theorem convincingness_le_one (n : ℕ) (ωc ωv : unitInterval) : convincingness n ωc ωv ≤ 1 :=
  measureReal_le_one

/-- Increasing the observed score `ωv` decreases the p-value `convincingness`. -/
theorem convincingness_antitone_right (n : ℕ) (ωc : unitInterval) :
    Antitone (convincingness n ωc) := fun _ _ hωv ↦ by
  simp only [convincingness_def]
  exact measureReal_mono (Set.Ici_subset_Ici.mpr (roundHalfUp_mono
    (mul_le_mul_of_nonneg_left hωv (Nat.cast_nonneg n))))

/-- Increasing the null classical bound `ωc` increases the p-value `convincingness`. -/
theorem convincingness_mono_left (n : ℕ) (ωv : unitInterval) :
    Monotone (fun ωc ↦ convincingness n ωc ωv) := by
  intro ωc₁ ωc₂ hωc
  simp only [convincingness_def]
  set k : ℕ := roundHalfUp ((n : ℝ) * (ωv : ℝ))
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ by ext; simp, probReal_univ, probReal_univ]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hcompl : (Set.Ici k : Set ℕ) = (Set.Iic m)ᶜ := by
      ext j; simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic]; omega
    have hcdf (p : unitInterval) : Bin(n, p).real (Set.Iic m) = cdf Bin(ℝ, n, p) (m : ℝ) := by
      rw [Measure.cdf_map_natCast Bin(n, p) (Nat.cast_nonneg m), Nat.floor_natCast]
    rw [hcompl, probReal_compl_eq_one_sub .of_discrete,
      probReal_compl_eq_one_sub .of_discrete, hcdf ωc₁, hcdf ωc₂]
    linarith [TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob n hωc (m : ℝ)]

/-- Whenever `ωc < 1` and `1 ≤ roundHalfUp (n * ωv)`, `convincingness` is strictly less than
`1`. -/
theorem convincingness_lt_one_of_pos {n : ℕ} {ωc ωv : unitInterval} (hωc : (ωc : ℝ) < 1)
    (hk : 1 ≤ roundHalfUp ((n : ℝ) * (ωv : ℝ))) : convincingness n ωc ωv < 1 := by
  rw [convincingness_def]
  have hsub : Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ))) ⊆ ({0} : Set ℕ)ᶜ := fun j hj ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ici] at hj ⊢; omega
  have hle : Bin(n, ωc).real (Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ)))) ≤
      1 - (1 - (ωc : ℝ)) ^ n := by
    calc Bin(n, ωc).real (Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ))))
        ≤ Bin(n, ωc).real ({0} : Set ℕ)ᶜ := measureReal_mono hsub
      _ = 1 - Bin(n, ωc).real ({0} : Set ℕ) := probReal_compl_eq_one_sub .of_discrete
      _ = 1 - (1 - (ωc : ℝ)) ^ n := by rw [binomial_real_zero]
  linarith [pow_pos (sub_pos.mpr hωc) n]

/-- Whenever `0 < ωc`, `convincingness n ωc ωv` is strictly positive. -/
theorem convincingness_pos_of_pos (n : ℕ) {ωc : unitInterval} (ωv : unitInterval)
    (hωc : 0 < (ωc : ℝ)) : 0 < convincingness n ωc ωv := by
  rw [convincingness_def]
  have hmem : n ∈ Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ))) :=
    roundHalfUp_mul_le n (unitInterval.le_one ωv)
  have hle : (ωc : ℝ) ^ n ≤ Bin(n, ωc).real (Set.Ici (roundHalfUp ((n : ℝ) * (ωv : ℝ)))) := by
    calc (ωc : ℝ) ^ n = Bin(n, ωc).real {n} := (binomial_real_self n ωc).symm
      _ ≤ _ := measureReal_mono (Set.singleton_subset_iff.mpr hmem)
  exact lt_of_lt_of_le (pow_pos hωc n) hle

/-- Canonical `unitInterval` embedding of `classicalBound G`. -/
@[expose] noncomputable def classicalBoundUnit {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B) : unitInterval :=
  ⟨classicalBound G, by
    obtain ⟨a0⟩ := ‹Nonempty A›
    obtain ⟨b0⟩ := ‹Nonempty B›
    have hnn : 0 ≤ detScore G (fun _ ↦ a0) (fun _ ↦ b0) :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
        by_cases hw : G.win x y a0 b0 <;> simp [hw, G.pi_nonneg x y]
    exact ⟨hnn.trans (detScore_le_classicalBound G _ _),
      (classicalBound_le_iff G).mpr (detScore_le_one G)⟩⟩

/-- Canonical `unitInterval` embedding of `gameScore G P`. -/
@[expose] def gameScoreUnit {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) : unitInterval :=
  ⟨gameScore G P, gameScore_nonneg G P, gameScore_le_one G P⟩

/-- Underlying real value of `classicalBoundUnit G`. -/
@[simp] theorem classicalBoundUnit_coe {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B) :
    ((classicalBoundUnit G : unitInterval) : ℝ) = classicalBound G := by rfl

/-- Underlying real value of `gameScoreUnit G P`. -/
@[simp] theorem gameScoreUnit_coe {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) (P : Correlation X Y A B) :
    ((gameScoreUnit G P : unitInterval) : ℝ) = gameScore G P := by rfl

/-- Convincingness of a non-local game `G` and observed correlation `P` over `n` rounds. -/
@[expose] noncomputable def gameConvincingness (n : ℕ) {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B)
    (P : Correlation X Y A B) : ℝ :=
  convincingness n (classicalBoundUnit G) (gameScoreUnit G P)

/-- Definitional unfolding of `gameConvincingness`. -/
theorem gameConvincingness_def (n : ℕ) {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B)
    (P : Correlation X Y A B) :
    gameConvincingness n G P =
      convincingness n (classicalBoundUnit G) (gameScoreUnit G P) := by rfl

end Convincingness

/-! ### Pinsker Inequality, Binary-KL Chernoff, and Hoeffding Tail Bounds -/

section HoeffdingAndConvApprox

/-- **Pinsker inequality for binary KL divergence**: for `p ∈ (0, 1)` and `q ∈ [0, 1]`,
`2 * (q - p) ^ 2 ≤ InformationTheory.binaryKLDiv q p`. -/
theorem two_mul_sq_le_binaryKLDiv {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Icc 0 1) :
    2 * (q - p) ^ 2 ≤ InformationTheory.binaryKLDiv q p := by
  let g : ℝ → ℝ := fun x ↦ InformationTheory.binaryKLDiv x p - 2 * (x - p) ^ 2
  let g' : ℝ → ℝ := fun x ↦
    Real.log x - Real.log p - Real.log (1 - x) + Real.log (1 - p) - 4 * (x - p)
  have hg_cont : Continuous g := by
    have hkl : Continuous (fun x : ℝ ↦ InformationTheory.binaryKLDiv x p) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hpt : ContinuousAt (Function.uncurry InformationTheory.binaryKLDiv) (x, p) :=
        InformationTheory.continuousOn_binaryKLDiv_prod.continuousAt
          (prod_mem_nhds (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 x) (Ioo_mem_nhds hp.1 hp.2))
      have harg : ContinuousAt (fun y : ℝ ↦ (y, p)) x :=
        continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (g := Function.uncurry InformationTheory.binaryKLDiv)
        (f := fun y : ℝ ↦ (y, p)) (x := x) hpt harg
    exact hkl.sub (by fun_prop)
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hp0 : p ≠ 0 := hp.1.ne'
    have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
    let f : ℝ → ℝ := fun t ↦
      t * (Real.log t - Real.log p) + (1 - t) * (Real.log (1 - t) - Real.log (1 - p)) -
        2 * (t - p) ^ 2
    have hf_eq : f =ᶠ[𝓝 x] g := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      dsimp only [f, g]
      rw [InformationTheory.binaryKLDiv_def, Real.log_div ht.1.ne' hp0,
        Real.log_div (sub_pos.mpr ht.2).ne' h1p]
    have h1 := (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx0).sub_const (Real.log p))
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have h2 := hsub.mul ((hsub.log h1x).sub_const (Real.log (1 - p)))
    have h3 := ((hasDerivAt_pow 2 (x - p)).comp x ((hasDerivAt_id x).sub_const p)).const_mul 2
    refine (((h1.add h2).sub h3).congr_of_eventuallyEq hf_eq.symm).congr_deriv ?_
    dsimp only [g', id]
    field_simp [hx0, h1x]
    ring
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (x⁻¹ + (1 - x)⁻¹ - 4) x := fun x hx ↦ by
    have hlog1 := Real.hasDerivAt_log hx.1.ne'
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hlog2 := hsub.log (sub_pos.mpr hx.2).ne'
    have hlin := ((hasDerivAt_id x).sub_const p).const_mul 4
    refine (((((hlog1.sub_const _).sub hlog2).add_const _).sub hlin)).congr_deriv ?_
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      ?_
    intro x hx'
    have hx'' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx'
    rw [(hg'_deriv x hx'').deriv]
    have h1x : 0 < 1 - x := sub_pos.mpr hx''.2
    have hid : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
      field_simp [hx''.1.ne', h1x.ne']; ring
    rw [hid]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hx''.1.le h1x.le)
  have hgp : g p = 0 := by
    dsimp only [g]
    rw [InformationTheory.binaryKLDiv_self, sub_self, sq, mul_zero, mul_zero, sub_zero]
  have hg'p : g' p = 0 := by dsimp only [g']; ring
  suffices h : 0 ≤ g q by dsimp only [g] at h; linarith
  rcases le_total p q with hpq | hqp
  · have hg_mono : MonotoneOn g (Set.Icc p 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p 1) hg_cont.continuousOn
        (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        exact (hg_deriv x ⟨hp.1.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hx.1, hx.2⟩
        rw [(hg_deriv x hx01).deriv, ← hg'p]
        exact hg'_mono hp hx01 hx.1.le
    exact hgp ▸ hg_mono ⟨le_rfl, hp.2.le⟩ ⟨hpq, hq.2⟩ hpq
  · have hg_anti : AntitoneOn g (Set.Icc 0 p) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 p) hg_cont.continuousOn
        (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        exact (hg_deriv x ⟨hx.1, hx.2.trans hp.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp.2⟩
        rw [(hg_deriv x hx01).deriv, ← hg'p]
        exact hg'_mono hx01 hp hx.2.le
    exact hgp ▸ hg_anti ⟨hq.1, hqp⟩ ⟨hp.1.le, le_rfl⟩ hqp

private lemma binomial_measure_setup (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ (ω i : ℝ))
        (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin n)),
        AEMeasurable (fun ω : Fin n → ℕ ↦ (ω i : ℝ))
          (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p))) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)),
          (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin n)),
        ∫ ω, (ω i : ℝ) ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p))) = (n : ℝ) * (p : ℝ) ∧
      HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p)
        (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
  let μ : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  have hindep : iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ (ω i : ℝ)) μ := by
    simpa [μ, Function.comp_def] using (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) μ := fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i).aemeasurable
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
    have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
    have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
      measurableSet_setOfPred.mp isClosed_Icc.measurableSet
    rw [hlaw.ae_iff hm, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
      (by simp) (by simp)
  have hmean : (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (ω i : ℝ) ∂μ) =
      (n : ℝ) * (p : ℝ) := by
    have hcoord : ∀ i : Fin n, ∫ ω, (ω i : ℝ) ∂μ = (p : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i)
    simp [hcoord]
  have hsum_law : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  exact ⟨hindep, hmeas, hbdd, hmean, hsum_law⟩

/-- **Binary-KL binomial upper-tail bound**: for `1 ≤ n`, `p ∈ (0, 1)`, `k ≤ n`, and
`p ≤ k / n`, `Bin(n, p).real (Ici k) ≤ exp (-n * binaryKLDiv (k / n) p)`. -/
theorem binomial_real_Ici_le_exp_neg_mul_binaryKLDiv {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) {k : ℕ} (hpk : (p : ℝ) ≤ (k : ℝ) / (n : ℝ)) (hkn : k ≤ n) :
    Bin(n, p).real (Set.Ici k) ≤
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ)) := by
  obtain ⟨hindep, hmeas, hbdd, hmean, hsum_law⟩ := binomial_measure_setup n p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprob : Bin(n, p).real (Set.Ici k) =
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)).real
        {ω | ((k : ℝ) / (n : ℝ)) * ((Finset.univ : Finset (Fin n)).card : ℝ) ≤
          ∑ i : Fin n, (ω i : ℝ)} := by
    change Bin(n, p).real {j | k ≤ j} = _
    rw [← hsum_law.measureReal_eq (p := fun j : ℕ ↦ k ≤ j) .of_discrete]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Finset.card_fin, div_mul_cancel₀ _ hn_pos.ne',
      ← Nat.cast_sum, Nat.cast_le]
  rw [hprob]
  have hkl :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
      hindep (s := Finset.univ) (p := (p : ℝ)) (q := (k : ℝ) / (n : ℝ)) hmeas hbdd hp.1 hp.2
      (by simpa [Finset.card_fin] using hmean.le) hpk
      (div_le_one_of_le₀ (by exact_mod_cast hkn) hn_pos.le)
  simpa [Finset.card_fin] using hkl

private lemma binomial_real_Ici_eq_zero_of_lt {n k : ℕ} (p : unitInterval) (hnk : n < k) :
    Bin(n, p).real (Set.Ici k) = 0 := by
  change Bin(n, p).real {j | k ≤ j} = 0
  rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p]
  refine TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right ?_ _ _
  have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
  linarith

/-- **Hoeffding upper-tail inequality for `Bin(n, p)`** (covering interior `0 < p < 1`,
endpoints `p = 0, 1`, and `n < k`): for `1 ≤ n` and `p ≤ k / n`,
`Bin(n, p).real (Ici k) ≤ exp (-2 * n * (k / n - p) ^ 2)`. -/
theorem binomial_real_Ici_le_hoeffding {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {k : ℕ}
    (hpk : (p : ℝ) ≤ (k : ℝ) / (n : ℝ)) :
    Bin(n, p).real (Set.Ici k) ≤ Real.exp (-2 * (n : ℝ) * ((k : ℝ) / (n : ℝ) - (p : ℝ)) ^ 2) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [binomial_real_Ici_eq_zero_of_lt p hnk]; exact (Real.exp_pos _).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, zero_div, ← hp0, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hsub : Set.Ici k ⊆ ({0} : Set ℕ)ᶜ := fun j hj ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ici] at hj ⊢; omega
      have h0 : Bin(n, p).real (Set.Ici k) = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        calc Bin(n, p).real (Set.Ici k)
            ≤ Bin(n, p).real ({0} : Set ℕ)ᶜ := measureReal_mono hsub
          _ = 1 - Bin(n, p).real ({0} : Set ℕ) := probReal_compl_eq_one_sub .of_discrete
          _ = 0 := by rw [binomial_real_zero, ← hp0, sub_zero, one_pow, sub_self]
      rw [h0]; exact (Real.exp_pos _).le
  rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp_lt1
  · have hkn_eq : k = n := by
      have : (n : ℝ) ≤ (k : ℝ) := (one_le_div hn_pos).1 (hp1 ▸ hpk)
      have : n ≤ k := by exact_mod_cast this
      omega
    subst hkn_eq
    rw [div_self hn_pos.ne', hp1, sub_self]
    norm_num
  have hkl := binomial_real_Ici_le_exp_neg_mul_binaryKLDiv hn ⟨hp_pos, hp_lt1⟩ hpk hkn
  have hpinsker := two_mul_sq_le_binaryKLDiv ⟨hp_pos, hp_lt1⟩
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast hkn) hn_pos.le⟩
  exact hkl.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- **Hoeffding lower-tail inequality for `Bin(n, p)`** (covering interior `0 < p < 1` and both
endpoints `p = 0, 1`): for `1 ≤ n` and `k / n ≤ p`,
`Bin(n, p).real (Iic k) ≤ exp (-2 * n * (k / n - p) ^ 2)`. -/
theorem binomial_real_Iic_le_hoeffding {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {k : ℕ}
    (hkp : (k : ℝ) / (n : ℝ) ≤ (p : ℝ)) :
    Bin(n, p).real (Set.Iic k) ≤ Real.exp (-2 * (n : ℝ) * ((k : ℝ) / (n : ℝ) - (p : ℝ)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkn : k ≤ n := by exact_mod_cast (div_le_one hn_pos).1 (hkp.trans (unitInterval.le_one p))
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
  · have hk0 : k = 0 := by
      have hk_le : (k : ℝ) ≤ 0 := by simpa [← hp0] using (div_le_iff₀ hn_pos).1 hkp
      exact_mod_cast le_antisymm hk_le (Nat.cast_nonneg k)
    subst hk0
    simp only [Nat.cast_zero, zero_div, ← hp0, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp_lt1
  · rcases hkn.eq_or_lt with rfl | hk_lt
    · rw [div_self hn_pos.ne', hp1, sub_self]; norm_num
    · have hsub : Set.Iic k ⊆ ({n} : Set ℕ)ᶜ := fun j hj ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Iic] at hj ⊢; omega
      have h0 : Bin(n, p).real (Set.Iic k) = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        calc Bin(n, p).real (Set.Iic k)
            ≤ Bin(n, p).real ({n} : Set ℕ)ᶜ := measureReal_mono hsub
          _ = 1 - Bin(n, p).real ({n} : Set ℕ) := probReal_compl_eq_one_sub .of_discrete
          _ = 0 := by rw [binomial_real_self, hp1, one_pow, sub_self]
      rw [h0]; exact (Real.exp_pos _).le
  obtain ⟨hindep, hmeas, hbdd, hmean, hsum_law⟩ := binomial_measure_setup n p
  have hprob : Bin(n, p).real (Set.Iic k) =
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)).real
        {ω | ∑ i : Fin n, (ω i : ℝ) ≤
          ((k : ℝ) / (n : ℝ)) * ((Finset.univ : Finset (Fin n)).card : ℝ)} := by
    change Bin(n, p).real {j | j ≤ k} = _
    rw [← hsum_law.measureReal_eq (p := fun j : ℕ ↦ j ≤ k) .of_discrete]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Finset.card_fin, div_mul_cancel₀ _ hn_pos.ne',
      ← Nat.cast_sum, Nat.cast_le]
  rw [hprob]
  have hkl :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
      hindep (s := Finset.univ) (p := (p : ℝ)) (q := (k : ℝ) / (n : ℝ)) hmeas hbdd hp_pos hp_lt1
      (by simpa [Finset.card_fin] using hmean.ge) (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hkp
  have hpinsker := two_mul_sq_le_binaryKLDiv ⟨hp_pos, hp_lt1⟩
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, hkp.trans (unitInterval.le_one p)⟩
  simp only [Finset.card_fin] at hkl ⊢
  exact hkl.trans (Real.exp_le_exp.mpr (by nlinarith))

private lemma sub_inv_two_mul_le_roundHalfUp_div {n : ℕ} (hn : 1 ≤ n) (ωv : unitInterval) :
    (ωv : ℝ) - 1 / (2 * (n : ℝ)) ≤
      (roundHalfUp ((n : ℝ) * (ωv : ℝ)) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hround := abs_roundHalfUp_sub_le (mul_nonneg hn_pos.le (unitInterval.nonneg ωv))
  rw [le_div_iff₀ hn_pos]
  calc ((ωv : ℝ) - 1 / (2 * (n : ℝ))) * (n : ℝ)
      = (n : ℝ) * (ωv : ℝ) - 1 / 2 := by field_simp [hn_pos.ne']
    _ ≤ (roundHalfUp ((n : ℝ) * (ωv : ℝ)) : ℝ) := by linarith [(abs_le.mp hround).1]

/-- **Repaired Hoeffding bound for `convincingness` (before dropping rounding)**: for `1 ≤ n`
and `ωc + 1 / (2 * n) ≤ ωv`,
`convincingness n ωc ωv ≤ exp (-2 * n * (roundHalfUp (n * ωv) / n - ωc) ^ 2)`. -/
theorem convincingness_le_hoeffding {n : ℕ} (hn : 1 ≤ n) {ωc ωv : unitInterval}
    (h : (ωc : ℝ) + 1 / (2 * (n : ℝ)) ≤ (ωv : ℝ)) :
    convincingness n ωc ωv ≤
      Real.exp (-2 * (n : ℝ) *
        ((roundHalfUp ((n : ℝ) * (ωv : ℝ)) : ℝ) / (n : ℝ) - (ωc : ℝ)) ^ 2) :=
  binomial_real_Ici_le_hoeffding hn ωc
    (by linarith [sub_inv_two_mul_le_roundHalfUp_div hn ωv])

/-- **Simplified exponential convincingness bound**: for `ωc < ωv` and `1 ≤ n` satisfying
`1 / (2 * n) ≤ (1 - 1 / √2) * (ωv - ωc)`,
`convincingness n ωc ωv ≤ exp (-n * (ωv - ωc) ^ 2)`. -/
theorem convincingness_le_exp_neg_mul_sq {n : ℕ} (hn : 1 ≤ n) {ωc ωv : unitInterval}
    (hcv : (ωc : ℝ) < (ωv : ℝ))
    (hn_large : 1 / (2 * (n : ℝ)) ≤ (1 - 1 / Real.sqrt 2) * ((ωv : ℝ) - (ωc : ℝ))) :
    convincingness n ωc ωv ≤ Real.exp (-(n : ℝ) * ((ωv : ℝ) - (ωc : ℝ)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc_lt1 : 1 - 1 / Real.sqrt 2 < 1 := by
    linarith [div_pos one_pos (by positivity : 0 < Real.sqrt 2)]
  have hhalf : (ωc : ℝ) + 1 / (2 * (n : ℝ)) ≤ (ωv : ℝ) := by
    have hmul := mul_le_of_le_one_left (sub_nonneg.mpr hcv.le) hc_lt1.le
    linarith
  have hhoeff := convincingness_le_hoeffding hn hhalf
  have hdiv := sub_inv_two_mul_le_roundHalfUp_div hn ωv
  set r : ℝ := (roundHalfUp ((n : ℝ) * (ωv : ℝ)) : ℝ) / (n : ℝ)
  have hgap : (1 / Real.sqrt 2) * ((ωv : ℝ) - (ωc : ℝ)) ≤ r - (ωc : ℝ) := by
    linarith [show ((ωv : ℝ) - (ωc : ℝ)) - (1 - 1 / Real.sqrt 2) * ((ωv : ℝ) - (ωc : ℝ)) =
      (1 / Real.sqrt 2) * ((ωv : ℝ) - (ωc : ℝ)) by ring]
  have hsq : ((ωv : ℝ) - (ωc : ℝ)) ^ 2 ≤ 2 * (r - (ωc : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hcv.le)) hgap 2
    have h2 : ((1 / Real.sqrt 2) * ((ωv : ℝ) - (ωc : ℝ))) ^ 2 =
        (1 / 2 : ℝ) * ((ωv : ℝ) - (ωc : ℝ)) ^ 2 := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    linarith
  exact hhoeff.trans (Real.exp_le_exp.mpr (by nlinarith))

private lemma tendsto_one_div_two_mul_natCast :
    Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

/-- **Asymptotic vanishing for violating games (`ωc < ωv`)**: `convincingness n ωc ωv → 0` as
`n → ∞`. -/
theorem tendsto_convincingness_zero_of_lt {ωc ωv : unitInterval} (hcv : (ωc : ℝ) < (ωv : ℝ)) :
    Tendsto (fun n : ℕ ↦ convincingness n ωc ωv) atTop (𝓝 0) := by
  have hgap_pos : 0 < (ωv : ℝ) - (ωc : ℝ) := sub_pos.mpr hcv
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc_pos : 0 < (1 - 1 / Real.sqrt 2) * ((ωv : ℝ) - (ωc : ℝ)) :=
    mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr hsqrt2_gt1)) hgap_pos
  have hev_bd : ∀ᶠ n : ℕ in atTop,
      convincingness n ωc ωv ≤ Real.exp (-(n : ℝ) * ((ωv : ℝ) - (ωc : ℝ)) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_one_div_two_mul_natCast.eventually (ge_mem_nhds hc_pos)] with n hn hnl
    exact convincingness_le_exp_neg_mul_sq hn hcv hnl
  have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ((ωv : ℝ) - (ωc : ℝ)) ^ 2))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul := tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hgap_pos))
    simpa only [Function.comp_def, neg_mul] using hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun n ↦ convincingness_nonneg n ωc ωv) hev_bd

/-- **Asymptotic unit limit below the classical bound (`ωv < ωc`)**: when `ωv < ωc`,
`convincingness n ωc ωv → 1` as `n → ∞`. -/
theorem tendsto_convincingness_one_of_gt {ωc ωv : unitInterval} (hvc : (ωv : ℝ) < (ωc : ℝ)) :
    Tendsto (fun n : ℕ ↦ convincingness n ωc ωv) atTop (𝓝 1) := by
  have hgap_pos : 0 < (ωc : ℝ) - (ωv : ℝ) := sub_pos.mpr hvc
  have hc_pos : 0 < ((ωc : ℝ) - (ωv : ℝ)) / 2 := half_pos hgap_pos
  have hev_bd : ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-(n : ℝ) * ((ωc : ℝ) - (ωv : ℝ)) ^ 2 / 2) ≤ convincingness n ωc ωv := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_one_div_two_mul_natCast.eventually (ge_mem_nhds hc_pos)] with n hn hnl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set k : ℕ := roundHalfUp ((n : ℝ) * (ωv : ℝ))
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have h1 : convincingness n ωc ωv = 1 := by
        rw [convincingness_def, show roundHalfUp ((n : ℝ) * (ωv : ℝ)) = 0 from hk0,
          show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ by ext; simp, probReal_univ]
      rw [h1]; linarith [Real.exp_pos (-(n : ℝ) * ((ωc : ℝ) - (ωv : ℝ)) ^ 2 / 2)]
    · have hcompl : (Set.Ici k : Set ℕ) = (Set.Iic (k - 1))ᶜ := by
        ext j; simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic]; omega
      have hconv : convincingness n ωc ωv = 1 - Bin(n, ωc).real (Set.Iic (k - 1)) := by
        rw [convincingness_def, show roundHalfUp ((n : ℝ) * (ωv : ℝ)) = k from rfl, hcompl,
          probReal_compl_eq_one_sub .of_discrete]
      have hround := abs_roundHalfUp_sub_le (mul_nonneg hn_pos.le (unitInterval.nonneg ωv))
      have hdiv_le : ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (ωv : ℝ) + 1 / (2 * (n : ℝ)) := by
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        rw [div_le_iff₀ hn_pos]
        calc ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := hkm1
          _ ≤ (n : ℝ) * (ωv : ℝ) + 1 / 2 := by linarith [(abs_le.mp hround).2]
          _ = ((ωv : ℝ) + 1 / (2 * (n : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne']
      have hdiv_le2 : ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (ωc : ℝ) - ((ωc : ℝ) - (ωv : ℝ)) / 2 :=
        calc ((k - 1 : ℕ) : ℝ) / (n : ℝ)
            ≤ (ωv : ℝ) + 1 / (2 * (n : ℝ)) := hdiv_le
          _ ≤ (ωv : ℝ) + ((ωc : ℝ) - (ωv : ℝ)) / 2 := add_le_add le_rfl hnl
          _ = (ωc : ℝ) - ((ωc : ℝ) - (ωv : ℝ)) / 2 := by ring
      have hhoeff :=
        binomial_real_Iic_le_hoeffding hn ωc (hdiv_le2.trans (sub_le_self _ hc_pos.le))
      have hgap_le : ((ωc : ℝ) - (ωv : ℝ)) / 2 ≤ (ωc : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ) :=
        (sub_sub_cancel (ωc : ℝ) (((ωc : ℝ) - (ωv : ℝ)) / 2)).symm.trans_le
          (sub_le_sub_left hdiv_le2 (ωc : ℝ))
      have hsq : (((ωc : ℝ) - (ωv : ℝ)) / 2) ^ 2 ≤
          (((k - 1 : ℕ) : ℝ) / (n : ℝ) - (ωc : ℝ)) ^ 2 :=
        (pow_le_pow_left₀ hc_pos.le hgap_le 2).trans_eq (by ring)
      have hexp : Real.exp (-2 * (n : ℝ) * (((k - 1 : ℕ) : ℝ) / (n : ℝ) - (ωc : ℝ)) ^ 2) ≤
          Real.exp (-(n : ℝ) * ((ωc : ℝ) - (ωv : ℝ)) ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonpos_left hsq (by linarith [hn_pos] : -2 * (n : ℝ) ≤ 0)
        exact hmul.trans_eq (by ring)
      exact hconv ▸ sub_le_sub_left (hhoeff.trans hexp) 1
  have hexp_tend : Tendsto
      (fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ) * ((ωc : ℝ) - (ωv : ℝ)) ^ 2 / 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ((ωc : ℝ) - (ωv : ℝ)) ^ 2 / 2))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hmul := tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos (sq_pos_of_pos hgap_pos) two_pos))
      simpa only [Function.comp_def, neg_mul, neg_div, mul_div_assoc] using hmul
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_tend tendsto_const_nhds hev_bd
    (Eventually.of_forall fun n ↦ convincingness_le_one n ωc ωv)

/-- **Lord's strict inequality at the exact integer mean (`ωv = ωc = m / n`)**: when `1 ≤ m < n`
and `n * ωc = m`, `1 / 2 < convincingness n ωc ωc`. -/
theorem one_half_lt_convincingness_at_eq {n m : ℕ} {ωc : unitInterval} (hm : 1 ≤ m)
    (hmn : m < n) (hnp : (n : ℝ) * (ωc : ℝ) = (m : ℝ)) :
    1 / 2 < convincingness n ωc ωc := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : (ωc : ℝ) = (m : ℝ) / (n : ℝ) := (eq_div_iff hn_pos.ne').2 (by linarith)
  rw [convincingness_def, hnp, roundHalfUp_natCast]
  exact ProbabilityTheory.one_half_lt_binomial_real_Ici_of_eq_div hm hmn hp

/-- Game-level exponential decay corollary: whenever correlation `P` violates `G`,
`gameConvincingness n G P → 0` exponentially in `n`. -/
theorem tendsto_gameConvincingness_zero_of_violates {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {G : NonLocalGame X Y A B}
    {P : Correlation X Y A B} (hviol : ViolatesGame G P) :
    Tendsto (fun n : ℕ ↦ gameConvincingness n G P) atTop (𝓝 0) :=
  tendsto_convincingness_zero_of_lt hviol

/-- Noisy-channel exponential decay corollary: whenever `(G, M, N)` is `(η, Φ)`-noise-tolerant on
`ρ_ref`, `gameConvincingness` at `Φ η ρ_ref` converges to `0` as `n → ∞`. -/
theorem tendsto_gameConvincingness_zero_of_noiseTolerant {X Y A B : Type*} [Fintype X]
    [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {G : NonLocalGame X Y A B} {dA dB : ℕ}
    {M : X → QuantumObservable (Fin dA) A} {N : Y → QuantumObservable (Fin dB) B}
    {Φ : unitInterval → QuantumChannel (Fin dA × Fin dB) (Fin dA × Fin dB)}
    {ρ_ref : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {hρ : CStarMatrix.IsDensityMatrix ρ_ref} {η : unitInterval}
    (htol : NoiseTolerant G M N Φ ρ_ref hρ η) :
    Tendsto (fun n : ℕ ↦
      gameConvincingness n G
        (quantumCorrelation (Φ η ρ_ref) ((Φ η).map_isDensityMatrix hρ) M N))
      atTop (𝓝 0) :=
  tendsto_gameConvincingness_zero_of_violates htol

end HoeffdingAndConvApprox

/-! ### 4-Axis Non-Local Game Configuration (`Figure 2`, `Figure 3`) -/

section GameConfiguration

/-- **4-axis configuration of a 2-player non-local game**: for fixed question/answer alphabets
`(X, Y, A, B)`, bundles
- **Axes I & III (game)**: `game : NonLocalGame X Y A B` (weights `π` and win coefficients `V`);
- **Axis II (state)**: local Hilbert dimensions `(dA, dB)` and bipartite density matrix `state`;
- **Axis IV (measurements)**: local POVM families `aliceMeas` and `bobMeas`. -/
structure GameConfiguration (X Y A B : Type*) [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] where
  /-- Axes I & III: question weights `π` and winning predicate `V`. -/
  game : NonLocalGame X Y A B
  /-- Alice's local Hilbert-space dimension `dA`. -/
  dA : ℕ
  /-- Bob's local Hilbert-space dimension `dB`. -/
  dB : ℕ
  /-- Axis II: bipartite quantum state `ρ` on `Fin dA × Fin dB`. -/
  state : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- Density-matrix validity of `state`. -/
  isDensity : CStarMatrix.IsDensityMatrix state
  /-- Axis IV: Alice's local POVMs indexed by questions `x : X`. -/
  aliceMeas : X → QuantumObservable (Fin dA) A
  /-- Axis IV: Bob's local POVMs indexed by questions `y : Y`. -/
  bobMeas : Y → QuantumObservable (Fin dB) B

/-- Born-rule correlation generated by a `GameConfiguration`. -/
@[expose] noncomputable def GameConfiguration.correlation {X Y A B : Type*} [Fintype X]
    [Fintype Y] [Fintype A] [Fintype B] (C : GameConfiguration X Y A B) :
    Correlation X Y A B :=
  quantumCorrelation C.state C.isDensity C.aliceMeas C.bobMeas

/-- Definitional unfolding of `GameConfiguration.correlation`. -/
theorem GameConfiguration.correlation_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B) :
    C.correlation = quantumCorrelation C.state C.isDensity C.aliceMeas C.bobMeas := by rfl

/-- Entrywise Born-rule probability of `C.correlation`. -/
@[simp] theorem GameConfiguration.correlation_prob {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (x : X) (y : Y) (a : A) (b : B) :
    C.correlation.prob x y a b =
      (CStarMatrix.trace (C.state * kron (C.aliceMeas x a) (C.bobMeas y b))).re := by rfl

/-- Expected winning score `ω(G)` of a `GameConfiguration`. -/
@[expose] noncomputable def GameConfiguration.score {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B) : ℝ :=
  gameScore C.game C.correlation

/-- Definitional unfolding of `GameConfiguration.score`. -/
theorem GameConfiguration.score_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B) :
    C.score = gameScore C.game C.correlation := by rfl

/-- The score of a `GameConfiguration` equals `Re Tr(scoreOperator G M N * ρ)`. -/
theorem GameConfiguration.score_eq_re_trace {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B) :
    C.score =
      (CStarMatrix.trace (scoreOperator C.game C.aliceMeas C.bobMeas * C.state)).re :=
  (re_trace_scoreOperator_mul_eq_gameScore C.game C.isDensity C.aliceMeas C.bobMeas).symm

/-- Binomial convincingness `C_G` of a `GameConfiguration` over `n` rounds. -/
@[expose] noncomputable def GameConfiguration.convincingness {X Y A B : Type*} [Fintype X]
    [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (C : GameConfiguration X Y A B) (n : ℕ) : ℝ :=
  gameConvincingness n C.game C.correlation

/-- Definitional unfolding of `GameConfiguration.convincingness`. -/
theorem GameConfiguration.convincingness_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (C : GameConfiguration X Y A B) (n : ℕ) :
    C.convincingness n = gameConvincingness n C.game C.correlation := by rfl

/-- Vary Axis II (`state`) while holding Axes I, III, and IV fixed. -/
@[expose] def GameConfiguration.withState {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : GameConfiguration X Y A B where
  game := C.game
  dA := C.dA
  dB := C.dB
  state := ρ
  isDensity := hρ
  aliceMeas := C.aliceMeas
  bobMeas := C.bobMeas

/-- `withState` preserves `game`. -/
@[simp] theorem GameConfiguration.withState_game {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : (C.withState ρ hρ).game = C.game := by rfl

/-- `withState` preserves `dA`. -/
@[simp] theorem GameConfiguration.withState_dA {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : (C.withState ρ hρ).dA = C.dA := by rfl

/-- `withState` preserves `dB`. -/
@[simp] theorem GameConfiguration.withState_dB {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : (C.withState ρ hρ).dB = C.dB := by rfl

/-- `withState` replaces `state` by `ρ`. -/
@[simp] theorem GameConfiguration.withState_state {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : (C.withState ρ hρ).state = ρ := by rfl

/-- `withState` preserves `aliceMeas`. -/
@[simp] theorem GameConfiguration.withState_aliceMeas {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : (C.withState ρ hρ).aliceMeas = C.aliceMeas := by rfl

/-- `withState` preserves `bobMeas`. -/
@[simp] theorem GameConfiguration.withState_bobMeas {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) : (C.withState ρ hρ).bobMeas = C.bobMeas := by rfl

/-- Varying Axis II (`withState`) leaves the score operator `scoreOperator` invariant, so the
resulting score is `Re Tr(scoreOperator C.game C.aliceMeas C.bobMeas * ρ)`. -/
theorem GameConfiguration.withState_score_eq_re_trace {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (ρ : CStarMatrix (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (C.withState ρ hρ).score =
      (CStarMatrix.trace (scoreOperator C.game C.aliceMeas C.bobMeas * ρ)).re :=
  (C.withState ρ hρ).score_eq_re_trace

/-- Vary Axes I & III (`game`) while holding Axes II and IV fixed. -/
@[expose] def GameConfiguration.withGame {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : GameConfiguration X Y A B where
  game := G
  dA := C.dA
  dB := C.dB
  state := C.state
  isDensity := C.isDensity
  aliceMeas := C.aliceMeas
  bobMeas := C.bobMeas

/-- `withGame` replaces `game` by `G`. -/
@[simp] theorem GameConfiguration.withGame_game {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : (C.withGame G).game = G := by rfl

/-- `withGame` preserves `dA`. -/
@[simp] theorem GameConfiguration.withGame_dA {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : (C.withGame G).dA = C.dA := by rfl

/-- `withGame` preserves `dB`. -/
@[simp] theorem GameConfiguration.withGame_dB {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : (C.withGame G).dB = C.dB := by rfl

/-- `withGame` preserves `state`. -/
@[simp] theorem GameConfiguration.withGame_state {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : (C.withGame G).state = C.state := by rfl

/-- `withGame` preserves `aliceMeas`. -/
@[simp] theorem GameConfiguration.withGame_aliceMeas {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : (C.withGame G).aliceMeas = C.aliceMeas := by rfl

/-- `withGame` preserves `bobMeas`. -/
@[simp] theorem GameConfiguration.withGame_bobMeas {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (G : NonLocalGame X Y A B) : (C.withGame G).bobMeas = C.bobMeas := by rfl

/-- Vary Axis III (`win` coefficients) while keeping Axis I (`pi`), Axis II (`state`), and
Axis IV (`aliceMeas`, `bobMeas`) fixed. -/
@[expose] def GameConfiguration.withWin {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (V : X → Y → A → B → Bool) : GameConfiguration X Y A B :=
  C.withGame { C.game with win := V }

/-- Definitional unfolding of `GameConfiguration.withWin`. -/
theorem GameConfiguration.withWin_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (V : X → Y → A → B → Bool) :
    C.withWin V = C.withGame { C.game with win := V } := by
  exact Eq.refl (C.withWin V)

/-- `withWin` sets `game.win` to `V` while keeping `game.pi` fixed. -/
@[simp] theorem GameConfiguration.withWin_game {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (V : X → Y → A → B → Bool) :
    (C.withWin V).game = { C.game with win := V } := by
  exact Eq.refl (C.withWin V).game

/-- Apply a quantum noise channel `Φ` to Axis II (`state`) while keeping Axes I, III, and IV
fixed. -/
@[expose] def GameConfiguration.withChannel {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (Φ : QuantumChannel (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB)) :
    GameConfiguration X Y A B :=
  C.withState (Φ C.state) (Φ.map_isDensityMatrix C.isDensity)

/-- Definitional unfolding of `GameConfiguration.withChannel`. -/
theorem GameConfiguration.withChannel_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (Φ : QuantumChannel (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB)) :
    C.withChannel Φ = C.withState (Φ C.state) (Φ.map_isDensityMatrix C.isDensity) := by rfl

/-- `withChannel` updates `state` to `Φ C.state`. -/
@[simp] theorem GameConfiguration.withChannel_state {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (C : GameConfiguration X Y A B)
    (Φ : QuantumChannel (Fin C.dA × Fin C.dB) (Fin C.dA × Fin C.dB)) :
    (C.withChannel Φ).state = Φ C.state := by rfl

/-- For a violating configuration (`classicalBound C.game < C.score`), `C.convincingness n`
decays exponentially in `n`. -/
theorem GameConfiguration.convincingness_le_exp_neg_mul_sq {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (C : GameConfiguration X Y A B) {n : ℕ} (hn : 1 ≤ n)
    (hviol : classicalBound C.game < C.score)
    (hn_large : 1 / (2 * (n : ℝ)) ≤ (1 - 1 / Real.sqrt 2) * (C.score - classicalBound C.game)) :
    C.convincingness n ≤ Real.exp (-(n : ℝ) * (C.score - classicalBound C.game) ^ 2) := by
  simpa [GameConfiguration.convincingness, gameConvincingness_def,
    GameConfiguration.score_def] using
    Papers.arxiv_2505_13537.convincingness_le_exp_neg_mul_sq
      (ωc := classicalBoundUnit C.game) (ωv := gameScoreUnit C.game C.correlation)
      hn hviol hn_large

/-- If `C` violates `C.game`, `C.convincingness n → 0` as `n → ∞`. -/
theorem GameConfiguration.tendsto_convincingness_zero_of_lt {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (C : GameConfiguration X Y A B) (hviol : classicalBound C.game < C.score) :
    Tendsto C.convincingness atTop (𝓝 0) := by
  have heq : C.convincingness = fun n ↦
      Papers.arxiv_2505_13537.convincingness n
        (classicalBoundUnit C.game) (gameScoreUnit C.game C.correlation) :=
    funext fun n ↦ by rw [GameConfiguration.convincingness_def, gameConvincingness_def]
  rw [heq]
  exact Papers.arxiv_2505_13537.tendsto_convincingness_zero_of_lt
    (ωc := classicalBoundUnit C.game) (ωv := gameScoreUnit C.game C.correlation) hviol

/-- If `C` scores strictly below `classicalBound C.game`, `C.convincingness n → 1` as `n → ∞`. -/
theorem GameConfiguration.tendsto_convincingness_one_of_gt {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (C : GameConfiguration X Y A B) (hsub : C.score < classicalBound C.game) :
    Tendsto C.convincingness atTop (𝓝 1) := by
  have heq : C.convincingness = fun n ↦
      Papers.arxiv_2505_13537.convincingness n
        (classicalBoundUnit C.game) (gameScoreUnit C.game C.correlation) :=
    funext fun n ↦ by rw [GameConfiguration.convincingness_def, gameConvincingness_def]
  rw [heq]
  exact Papers.arxiv_2505_13537.tendsto_convincingness_one_of_gt
    (ωc := classicalBoundUnit C.game) (ωv := gameScoreUnit C.game C.correlation) hsub

end GameConfiguration

end Papers.arxiv_2505_13537
