module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20991.SimultaneousAndRestricted

/-!
# Section V: Pure-State CQ-Channel DI Capacity and Concrete Qubit Non-Vacuity Witnesses

This module formalizes Section V, Theorem V.1 of
Colomer, Deppe, Boche, and Winter (`arXiv:2504.20991v2`), proving that for any pure-state
classical-quantum channel $W : X \to \mathcal{S}_0(B)$ (where every output
$W_x = |\psi_x\rangle\langle\psi_x|$ is a pure state satisfying $W_x^2 = W_x$), the slightly
superlinear deterministic identification capacity is given exactly by
$$\dot{C}_{\mathrm{DI}}(W)
  = \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  = \frac{1}{2}\underline{d}_M\!\left(\widetilde{\mathcal{X}}\right).$$
We also construct concrete qubit pure-state and simultaneous DI channel witnesses, including a
continuous pure-state qubit arc channel $W_{\mathrm{arc}} : [0, 1] \to \mathcal{S}_0(\mathbb{C}^2)$
with $\underline{d}_M(\widetilde{\mathcal{X}}) = \overline{d}_M(\widetilde{\mathcal{X}}) = 1$ and
$\dot{C}_{\mathrm{DI}}(W_{\mathrm{arc}}) = 1 / 2 > 0$.

## Main results

- `Papers.arxiv_2504_20991.IsPureState`, `Papers.arxiv_2504_20991.IsPureCQChannel`:
  pure quantum states ($\rho \in \mathcal{S}(B)$ with $\rho^2 = \rho$) and pure-state cq-channels.
- `Papers.arxiv_2504_20991.IsPureState.sqrt_eq_self`,
  `Papers.arxiv_2504_20991.IsPureCQChannel.sqrtOutputStateSet_eq_outputStateSet`:
  on pure states $\sqrt{\rho} = \rho$, so
  $\sqrt{\widetilde{\mathcal{X}}} = \widetilde{\mathcal{X}}$.
- `Papers.arxiv_2504_20991.IsPureCQChannel.directDICode`,
  `Papers.arxiv_2504_20991.IsPureCQChannel.exists_diCode_card_ge_of_le_packingNumber`:
  direct pure-state decoding construction $E_j = W_{u_j}^n$ with zero Type I error and exponential
  Type II error $\mathrm{Tr}(W_{u_j}^n E_k) \le \exp(-\frac{t}{4} n \varepsilon^2)$.
- `Papers.arxiv_2504_20991.superlinearDICapacity_eq_half_lowerMinkowskiDim_of_isPureCQChannel`
  (Theorem V.1):
  $$\dot{C}_{\mathrm{DI}}(W)
    = \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
    = \frac{1}{2}\underline{d}_M\!\left(\widetilde{\mathcal{X}}\right).$$
- `Papers.arxiv_2504_20991.superlinearDICapacity_qubitPureArcChannel`:
  concrete continuous pure-state qubit channel with
  $\underline{d}_M(\widetilde{\mathcal{X}}) = \overline{d}_M(\widetilde{\mathcal{X}}) = 1$ and
  $\dot{C}_{\mathrm{DI}}(W_{\mathrm{arc}}) = 1 / 2$.

## Attribution

The mathematical content formalized in this file is due to Pau Colomer, Christian Deppe,
Holger Boche, and Andreas Winter, *"Quantum Hypothesis Testing Lemma for Deterministic
Identification over Quantum Channels"*, `arXiv:2504.20991v2` (2025), licensed under CC BY 4.0.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Bornology Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Pure Quantum States and Pure-State CQ-Channels -/

/-- A quantum state $\rho \in \mathcal{S}(B)$ is a *pure state* ($\rho \in \mathcal{S}_0(B)$) if it
is an idempotent density matrix ($\rho^2 = \rho$, i.e., a rank-$1$ orthogonal projection
$|\psi\rangle\langle\psi|$). -/
def IsPureState {B : Type*} [Fintype B] (ρ : Matrix B B ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ρ * ρ = ρ

/-- Definitional expansion of `IsPureState`. -/
theorem isPureState_def {B : Type*} [Fintype B] (ρ : Matrix B B ℂ) :
    IsPureState ρ = (ρ.IsDensityMatrix ∧ ρ * ρ = ρ) := rfl

/-- Logical equivalence for `IsPureState`. -/
@[simp, grind =]
theorem isPureState_iff {B : Type*} [Fintype B] {ρ : Matrix B B ℂ} :
    IsPureState ρ ↔ ρ.IsDensityMatrix ∧ ρ * ρ = ρ := Iff.rfl

/-- Every pure state is a density matrix. -/
theorem IsPureState.isDensityMatrix {B : Type*} [Fintype B] {ρ : Matrix B B ℂ}
    (hρ : IsPureState ρ) : ρ.IsDensityMatrix := hρ.1

/-- Every pure state is idempotent ($\rho^2 = \rho$). -/
theorem IsPureState.mul_self {B : Type*} [Fintype B] {ρ : Matrix B B ℂ}
    (hρ : IsPureState ρ) : ρ * ρ = ρ := hρ.2

attribute [local instance] Classical.propDecidable in
/-- On a pure state $\rho \in \mathcal{S}_0(B)$, the matrix square root is the identity:
$\sqrt{\rho} = \rho$. -/
theorem IsPureState.sqrt_eq_self {B : Type*} [Fintype B] {ρ : Matrix B B ℂ}
    (hρ : IsPureState ρ) : CFC.sqrt ρ = ρ := by
  calc CFC.sqrt ρ
      = CFC.sqrt (ρ * ρ) := by rw [hρ.mul_self]
    _ = ρ := CFC.sqrt_mul_self ρ hρ.isDensityMatrix.posSemidef.nonneg

/-- Every pure state $\rho \in \mathcal{S}_0(B)$ is a valid quantum effect ($0 \le \rho \le 1$). -/
theorem IsPureState.isEffect {B : Type*} [Fintype B] [DecidableEq B] {ρ : Matrix B B ℂ}
    (hρ : IsPureState ρ) : ρ.PosSemidef ∧ (1 - ρ).PosSemidef := by
  refine ⟨hρ.isDensityMatrix.posSemidef, ?_⟩
  have h1 : (1 - ρ)ᴴ * (1 - ρ) = 1 - ρ := by
    rw [conjTranspose_sub, conjTranspose_one, hρ.isDensityMatrix.isHermitian.eq,
      sub_mul, one_mul, mul_sub, mul_one, hρ.mul_self]
    abel
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - ρ)

/-- **Pure-state equivalence**: a matrix $\rho \in \mathrm{Matrix}\,B\,B\,\mathbb{C}$ satisfies
`IsPureState ρ` ($\rho \in \mathcal{S}(B)$ and $\rho^2 = \rho$) if and only if
$\rho = |\psi\rangle\langle\psi|$ (`Matrix.pureStateDensity ψ`) for a unit vector
$\psi \in \mathbb{C}^B$, matching the paper's $\mathcal{S}_0(B) = \{|\psi\rangle\langle\psi|\}$. -/
theorem isPureState_iff_exists_pureStateDensity {B : Type*} [Fintype B] {ρ : Matrix B B ℂ} :
    IsPureState ρ ↔ ∃ ψ : EuclideanSpace ℂ B, ‖ψ‖ = 1 ∧ ρ = Matrix.pureStateDensity ψ := by
  classical
  constructor
  · intro hρ
    have hH : ρ.IsHermitian := hρ.isDensityMatrix.isHermitian
    let U : Matrix B B ℂ := (hH.eigenvectorUnitary : Matrix B B ℂ)
    let d : B → ℝ := hH.eigenvalues
    have hU_mul : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
    have hU_mul' : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    have hspec : ρ = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
      simpa [U, d, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
    have hdiag_idem :
        Matrix.diagonal (fun i ↦ (d i : ℂ)) * Matrix.diagonal (fun i ↦ (d i : ℂ)) =
          Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
      have h1 : Uᴴ * (ρ * ρ) * U = Uᴴ * ρ * U := by rw [hρ.mul_self]
      have h2 : Uᴴ * ρ * U = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
        rw [hspec]
        simp only [← Matrix.mul_assoc]
        rw [hU_mul', Matrix.one_mul, Matrix.mul_assoc, hU_mul', Matrix.mul_one]
      have h3 : Uᴴ * (ρ * ρ) * U =
          Matrix.diagonal (fun i ↦ (d i : ℂ)) * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
        calc Uᴴ * (ρ * ρ) * U
            = (Uᴴ * ρ * U) * (Uᴴ * ρ * U) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul]
          _ = Matrix.diagonal (fun i ↦ (d i : ℂ)) * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
                rw [h2]
      exact h3.symm.trans (h1.trans h2)
    have hd_zero_or_one : ∀ i : B, d i = 0 ∨ d i = 1 := fun i ↦ by
      have h := congrFun (congrFun hdiag_idem i) i
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at h
      have hre : d i * d i = d i := by exact_mod_cast h
      have hfac : d i * (d i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hd_nonneg : ∀ i : B, 0 ≤ d i := fun i ↦ by
      rcases hd_zero_or_one i with h | h <;> linarith
    have hsum_d : ∑ i : B, d i = 1 := by
      have htr : ρ.trace = ∑ i : B, (d i : ℂ) := by
        rw [hspec, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
      have hre : RCLike.re ρ.trace = ∑ i : B, d i := by
        rw [htr, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
      linarith [hρ.isDensityMatrix.re_trace]
    have hex_one : ∃ i₀ : B, d i₀ = 1 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : B, d i = 0 := Finset.sum_eq_zero fun i _ ↦
        (hd_zero_or_one i).resolve_right (hall i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_one
    have hd_other : ∀ j : B, j ≠ i₀ → d j = 0 := fun j hj ↦ by
      rcases hd_zero_or_one j with h0 | h1
      · exact h0
      · exfalso
        have hpair : d i₀ + d j ≤ ∑ i : B, d i := by
          have hsub : ({i₀, j} : Finset B) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hd_nonneg i)
          rwa [Finset.sum_pair hj.symm] at hle
        linarith
    let ψ : EuclideanSpace ℂ B := WithLp.toLp 2 (fun a : B ↦ U a i₀)
    have hψ_norm_sq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (Uᴴ * U) i₀ i₀ = 1 := by rw [hU_mul', Matrix.one_apply_eq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
      have hre := congrArg RCLike.re h1
      rw [map_sum, RCLike.one_re] at hre
      have hterm (a : B) : RCLike.re (star (U a i₀) * U a i₀) = ‖U a i₀‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change (star (U a i₀) * U a i₀).re = _
        simp [Complex.mul_re]
      simp_rw [hterm] at hre
      simpa [ψ] using hre
    have hψ_norm : ‖ψ‖ = 1 := by
      nlinarith [norm_nonneg ψ, hψ_norm_sq]
    refine ⟨ψ, hψ_norm, ?_⟩
    ext a b
    rw [hspec, Matrix.pureStateDensity_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [ψ, hi₀]
    · intro j _ hj
      simp [hd_other j hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨Matrix.isDensityMatrix_pureStateDensity hψ,
      Matrix.pureStateDensity_mul_self_of_norm_eq_one hψ⟩

/-- For a pure state $\rho \in \mathcal{S}_0(B)$, $\mathrm{re}\,\mathrm{Tr}(\rho^2) = 1$
(Section V, Eq. 523–526). -/
theorem IsPureState.re_trace_mul_self {B : Type*} [Fintype B] {ρ : Matrix B B ℂ}
    (hρ : IsPureState ρ) : RCLike.re (ρ * ρ).trace = 1 := by
  rw [hρ.mul_self, hρ.isDensityMatrix.re_trace]

/-- For any two pure states $\rho, \sigma \in \mathcal{S}_0(B)$,
$$\|\rho - \sigma\|_2^2 = 2\left(1 - \mathrm{re}\,\mathrm{Tr}(\rho \sigma)\right).$$ -/
theorem IsPureState.frobenius_norm_sub_sq {B : Type*} [Fintype B] [DecidableEq B]
    {ρ σ : Matrix B B ℂ} (hρ : IsPureState ρ) (hσ : IsPureState σ) :
    ‖ρ - σ‖ ^ 2 = 2 * (1 - RCLike.re (ρ * σ).trace) := by
  simpa only [hρ.sqrt_eq_self, hσ.sqrt_eq_self] using
    frobenius_norm_sqrt_sub_sqrt_sq hρ.isDensityMatrix hσ.isDensityMatrix

/-- A classical-quantum channel $W : X \to \mathcal{S}_0(B)$ is a *pure-state cq-channel*
(Section V) if every output state $W_x$ is a pure quantum state. -/
def IsPureCQChannel {X B : Type*} [Fintype B] (W : X → Matrix B B ℂ) : Prop :=
  ∀ x : X, IsPureState (W x)

/-- Definitional expansion of `IsPureCQChannel`. -/
theorem isPureCQChannel_def {X B : Type*} [Fintype B] (W : X → Matrix B B ℂ) :
    IsPureCQChannel W = (∀ x : X, IsPureState (W x)) := rfl

/-- Logical equivalence for `IsPureCQChannel`. -/
@[simp, grind =]
theorem isPureCQChannel_iff {X B : Type*} [Fintype B] {W : X → Matrix B B ℂ} :
    IsPureCQChannel W ↔ ∀ x : X, IsPureState (W x) := Iff.rfl

/-- Pointwise projection for `IsPureCQChannel`. -/
theorem IsPureCQChannel.apply {X B : Type*} [Fintype B] {W : X → Matrix B B ℂ}
    (hW : IsPureCQChannel W) (x : X) : IsPureState (W x) := hW x

/-- Every pure-state cq-channel is a cq-channel. -/
theorem IsPureCQChannel.isCQChannel {X B : Type*} [Fintype B] {W : X → Matrix B B ℂ}
    (hW : IsPureCQChannel W) : IsCQChannel W :=
  fun x ↦ (hW x).isDensityMatrix

/-- For a pure-state cq-channel $W$, the square-root output state space coincides with the output
state space: $\sqrt{\widetilde{\mathcal{X}}} = \widetilde{\mathcal{X}}$ (Section V). -/
theorem IsPureCQChannel.sqrtOutputStateSet_eq_outputStateSet {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W) :
    sqrtOutputStateSet W = outputStateSet W := by
  ext σ
  simp only [mem_sqrtOutputStateSet_iff, mem_outputStateSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hW.apply x).sqrt_eq_self ▸ hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (hW.apply x).sqrt_eq_self.symm ▸ hx⟩⟩

/-- Every $n$-fold product output state $W_{x^n}$ of a pure-state cq-channel $W$ is a pure state. -/
theorem IsPureCQChannel.isPureState_cqChannelExtend {X B : Type*} [Fintype B]
    {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W) (n : ℕ) (x : Fin n → X) :
    IsPureState (cqChannelExtend W n x) := by
  refine ⟨hW.isCQChannel.isDensityMatrix_cqChannelExtend n x, ?_⟩
  rw [cqChannelExtend_def, Matrix.piKronecker_mul]
  congr 1; funext i
  exact (hW.apply (x i)).mul_self

attribute [local instance] Classical.propDecidable in
/-- On an $n$-fold product output state of a pure-state cq-channel,
$\sqrt{W_{x^n}} = W_{x^n}$. -/
theorem IsPureCQChannel.sqrt_cqChannelExtend_eq_self {X B : Type*} [Fintype B]
    {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W) (n : ℕ) (x : Fin n → X) :
    CFC.sqrt (cqChannelExtend W n x) = cqChannelExtend W n x :=
  (hW.isPureState_cqChannelExtend n x).sqrt_eq_self

/-! ### 2. Direct Pure-State DI Code Construction and Section V, Theorem V.1 -/

/-- For a pure-state cq-channel $W$, the overlap $\mathrm{re}\,\mathrm{Tr}(W_{x^n} W_{{x'}^n})$
between two product output states satisfies
$$\mathrm{re}\,\mathrm{Tr}(W_{x^n} W_{{x'}^n})
  = \prod_{i=1}^n \left(1 - \frac{1}{2}\|\sqrt{W_{x_i}} - \sqrt{W_{x_i'}}\|_2^2\right)
  \le \exp\!\left(-\frac{1}{4}\sum_{i=1}^n \|\sqrt{W_{x_i}} - \sqrt{W_{x_i'}}\|_2^2\right).$$ -/
theorem IsPureCQChannel.re_trace_cqChannelExtend_mul_le_exp {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W)
    (n : ℕ) (x x' : Fin n → X) :
    RCLike.re (cqChannelExtend W n x * cqChannelExtend W n x').trace ≤
      Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin n, ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2) := by
  have h1 :
      RCLike.re (cqChannelExtend W n x * cqChannelExtend W n x').trace =
        ∏ i : Fin n, (1 - (1 / 2 : ℝ) * ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2) := by
    simpa only [hW.sqrt_cqChannelExtend_eq_self] using
      hW.isCQChannel.re_trace_sqrt_cqChannelExtend_mul n x x'
  rw [h1, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hsq := frobenius_norm_sqrt_sub_sqrt_sq
      (hW.isCQChannel.apply (x i)) (hW.isCQChannel.apply (x' i))
    have haff := (re_trace_sqrt_mul_sqrt_mem_Icc
      (hW.isCQChannel.apply (x i)) (hW.isCQChannel.apply (x' i))).1
    linarith
  · have hle := Real.add_one_le_exp
      (-(1 / 4 : ℝ) * ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2)
    have hnn : 0 ≤ ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2 := sq_nonneg _
    linarith

/-- **Section V Direct Pure-State DI Code Construction** (proof of Theorem V.1, lines 521–542):
for a pure-state cq-channel $W$, choosing the pure-state projections $E_j = W_{u_j}^n$ as decoding
effects yields zero Type I error ($\mathrm{re}\,\mathrm{Tr}(W_{u_j}^n E_j) = 1 \ge 1 - \lambda_1$
for any $\lambda_1 \ge 0$) and Type II error $\mathrm{re}\,\mathrm{Tr}(W_{u_j}^n E_k) \le \lambda_2$
whenever the pairwise overlaps are bounded by $\lambda_2$. -/
def IsPureCQChannel.directDICode {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W) {n N : ℕ} {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (u : Fin N → Fin n → X)
    (hII : ∀ j k : Fin N, j ≠ k →
      RCLike.re (cqChannelExtend W n (u j) * cqChannelExtend W n (u k)).trace ≤ lam₂) :
    DICode W n N lam₁ lam₂ where
  u := u
  E j := cqChannelExtend W n (u j)
  effect j := (hW.isPureState_cqChannelExtend n (u j)).isEffect
  typeI_le j := by
    rw [(hW.isPureState_cqChannelExtend n (u j)).re_trace_mul_self]
    linarith
  typeII_le := hII

/-- **Section V, Equations (544)–(547)**: finite-blocklength packing-to-DI-code cardinality bound
for a pure-state cq-channel $W$. Whenever $M \le \Pi_\varepsilon(\sqrt{\widetilde{\mathcal{X}}})$
and $\exp(-\frac{t}{4} n \varepsilon^2) \le \lambda_2$, the direct pure-state decoder constructs an
$(n, N, \lambda_1, \lambda_2)$-DI code of size $N \ge 2^{-n} M^{n(1 - t)}$. -/
theorem IsPureCQChannel.exists_diCode_card_ge_of_le_packingNumber {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W)
    {n M : ℕ} (hM_pos : 1 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ε : ℝ≥0} (hε0 : 0 < ε)
    (hpack_M : (M : ℕ∞) ≤ Metric.packingNumber ε (sqrtOutputStateSet W))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ + lam₂ < 1)
    (hscale : Real.exp (-(t / 4) * (n : ℝ) * (ε : ℝ) ^ 2) ≤ lam₂) :
    (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) ≤
      (maxDICodeSize W n lam₁ lam₂ : ℝ) := by
  classical
  have hpack_fin : Metric.packingNumber ε (sqrtOutputStateSet W) ≠ ⊤ :=
    packingNumber_ne_top_of_totallyBounded hW.isCQChannel.totallyBounded_sqrtOutputStateSet hε0
  let Pset : Set (Matrix B B ℂ) := Metric.maximalSeparatedSet ε (sqrtOutputStateSet W)
  have hP_sub : Pset ⊆ sqrtOutputStateSet W := Metric.maximalSeparatedSet_subset
  have hP_sep : Metric.IsSeparated ε Pset := Metric.isSeparated_maximalSeparatedSet
  have hP_card : Pset.encard = Metric.packingNumber ε (sqrtOutputStateSet W) :=
    Metric.encard_maximalSeparatedSet hpack_fin
  have hP_fin : Pset.Finite := Set.encard_ne_top_iff.mp (hP_card ▸ hpack_fin)
  let P : Finset (Matrix B B ℂ) := hP_fin.toFinset
  have hM_le_P : M ≤ P.card := by
    have h1 : (M : ℕ∞) ≤ (P.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hP_card]
      exact hpack_M
    exact Nat.cast_le.mp h1
  have : Nonempty P := by
    have hP_pos : 0 < P.card := lt_of_lt_of_le Nat.zero_lt_one (hM_pos.trans hM_le_P)
    rcases Finset.card_pos.mp hP_pos with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩⟩
  have hex_x (a : P) : ∃ x : X, CFC.sqrt (W x) = a.1 :=
    mem_sqrtOutputStateSet_iff.mp (hP_sub ((Set.Finite.mem_toFinset hP_fin).mp a.2))
  choose x_of hx_of using hex_x
  obtain ⟨Ct, hCt_ham, hCt_card⟩ := exists_hammingSeparated_code_card_ge (A := P) n ht0
  let eCt : Fin Ct.card ≃ {v : Fin n → P // v ∈ Ct} := Ct.equivFin.symm
  let u : Fin Ct.card → Fin n → X := fun j i ↦ x_of ((eCt j).1 i)
  have hII (j k : Fin Ct.card) (hjk : j ≠ k) :
      RCLike.re (cqChannelExtend W n (u j) * cqChannelExtend W n (u k)).trace ≤ lam₂ := by
    have hne_v : (eCt j).1 ≠ (eCt k).1 := fun h ↦ hjk (eCt.injective (Subtype.ext h))
    have hham := hCt_ham (eCt j).1 (eCt j).2 (eCt k).1 (eCt k).2 hne_v
    have hcoord (i : Fin n) :
        (if (eCt j).1 i ≠ (eCt k).1 i then (ε : ℝ) ^ 2 else 0) ≤
          ‖CFC.sqrt (W (u j i)) - CFC.sqrt (W (u k i))‖ ^ 2 := by
      split_ifs with hne_i
      · have hne_val : ((eCt j).1 i).1 ≠ ((eCt k).1 i).1 := fun h ↦ hne_i (Subtype.ext h)
        have hmem_j : ((eCt j).1 i).1 ∈ Pset :=
          (Set.Finite.mem_toFinset hP_fin).mp ((eCt j).1 i).2
        have hmem_k : ((eCt k).1 i).1 ∈ Pset :=
          (Set.Finite.mem_toFinset hP_fin).mp ((eCt k).1 i).2
        have hdist : (ε : ℝ) < dist ((eCt j).1 i).1 ((eCt k).1 i).1 := by
          have hed : (ε : ℝ≥0∞) < edist ((eCt j).1 i).1 ((eCt k).1 i).1 :=
            hP_sep hmem_j hmem_k hne_val
          rwa [edist_dist, ENNReal.coe_lt_ofReal] at hed
        rw [dist_eq_norm, ← hx_of ((eCt j).1 i), ← hx_of ((eCt k).1 i)] at hdist
        exact pow_le_pow_left₀ (NNReal.coe_nonneg ε) hdist.le 2
      · positivity
    have hsum_ge :
        t * (n : ℝ) * (ε : ℝ) ^ 2 ≤
          ∑ i : Fin n, ‖CFC.sqrt (W (u j i)) - CFC.sqrt (W (u k i))‖ ^ 2 := by
      calc t * (n : ℝ) * (ε : ℝ) ^ 2
          ≤ (hammingDist (eCt j).1 (eCt k).1 : ℝ) * (ε : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hham (sq_nonneg _)
        _ = ∑ i : Fin n, (if (eCt j).1 i ≠ (eCt k).1 i then (ε : ℝ) ^ 2 else 0) := by
            rw [hammingDist, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, ‖CFC.sqrt (W (u j i)) - CFC.sqrt (W (u k i))‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
    refine (hW.re_trace_cqChannelExtend_mul_le_exp n (u j) (u k)).trans ?_
    exact (Real.exp_le_exp.mpr (by linarith)).trans hscale
  have hcode : Nonempty (DICode W n Ct.card lam₁ lam₂) :=
    ⟨hW.directDICode hlam₁ u hII⟩
  have hCt_le_max : Ct.card ≤ maxDICodeSize W n lam₁ lam₂ :=
    le_csSup (hW.isCQChannel.bddAbove_diCode_set n hlam) hcode
  have hM_le_card : (M : ℝ) ≤ (Fintype.card P : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast hM_le_P
  have hrpow : (M : ℝ) ^ ((n : ℝ) * (1 - t)) ≤ (Fintype.card P : ℝ) ^ ((n : ℝ) * (1 - t)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_card
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ht1))
  calc (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t))
      ≤ (2 : ℝ) ^ (-(n : ℝ)) * (Fintype.card P : ℝ) ^ ((n : ℝ) * (1 - t)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ (Ct.card : ℝ) := hCt_card
    _ ≤ (maxDICodeSize W n lam₁ lam₂ : ℝ) := by exact_mod_cast hCt_le_max

private lemma pure_diRate_ge_of_le_maxDICodeSize {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) {n M : ℕ} (hn2 : 2 ≤ n)
    {α s t c lam₁ lam₂ : ℝ} (ht1 : t ≤ 1) (hc_pos : 0 < c)
    (hM_ge : c * (n : ℝ) ^ (α * s) ≤ (M : ℝ))
    (hcode_ge : (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) ^ ((n : ℝ) * (1 - t)) ≤
      (maxDICodeSize W n lam₁ lam₂ : ℝ)) :
    α * (1 - t) * s + ((1 - t) * Real.logb 2 c - 1) / Real.logb 2 (n : ℝ) ≤
      diRate W n lam₁ lam₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast hn2)
  have hbase_pos : 0 < c * (n : ℝ) ^ (α * s) :=
    mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
  have hmax_ge :
      (2 : ℝ) ^ (-(n : ℝ)) * (c * (n : ℝ) ^ (α * s)) ^ ((n : ℝ) * (1 - t)) ≤
        (maxDICodeSize W n lam₁ lam₂ : ℝ) := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hcode_ge
    exact Real.rpow_le_rpow hbase_pos.le hM_ge (mul_nonneg hn_pos.le (sub_nonneg.mpr ht1))
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hmax_ge
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow two_pos one_lt_two.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hbase_pos,
    Real.logb_mul hc_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog
  rw [diRate_def, le_div_iff₀ (mul_pos hn_pos hlogn_pos)]
  calc (α * (1 - t) * s + ((1 - t) * Real.logb 2 c - 1) / Real.logb 2 (n : ℝ)) *
          ((n : ℝ) * Real.logb 2 (n : ℝ))
      = -(n : ℝ) + ((n : ℝ) * (1 - t)) * (Real.logb 2 c + α * s * Real.logb 2 (n : ℝ)) := by
        field_simp [hlogn_pos.ne']; ring
    _ ≤ Real.logb 2 (maxDICodeSize W n lam₁ lam₂ : ℝ) := hlog

/-- **Section V, Equation (555)**: for any pure-state cq-channel $W$ and any error thresholds
$\lambda_1 \ge 0$, $\lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$,
$$\frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right) \le
  \liminf_{n \to \infty} \frac{\log_2 N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}.$$ -/
theorem IsPureCQChannel.half_lowerMinkowskiDim_le_liminf_diRate {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ + lam₂ < 1) :
    (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ≤
      liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop := by
  rcases eq_or_lt_of_le (lowerMinkowskiDim_nonneg (sqrtOutputStateSet W)) with hd0 | hd_pos
  · rw [← hd0, mul_zero]
    exact le_liminf_of_le (hW.isCQChannel.isBoundedUnder_diRate hlam).isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ diRate_nonneg W n lam₁ lam₂)
  · suffices hmain : ∀ (s : ℝ≥0) (t α : ℝ),
        0 < s → (s : ℝ) < lowerMinkowskiDim (sqrtOutputStateSet W) →
        0 < t → t < 1 → 0 < α → α < 1 / 2 →
        α * (1 - t) * (s : ℝ) ≤ liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop by
      have hhalf : ∀ (s : ℝ≥0) (t : ℝ),
          0 < s → (s : ℝ) < lowerMinkowskiDim (sqrtOutputStateSet W) →
          0 < t → t < 1 →
          (1 / 2 : ℝ) * (1 - t) * (s : ℝ) ≤ liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop := by
        intro s t hs_pos hs_lt ht_pos ht_lt1
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        have hts_pos : 0 < (1 - t) * (s : ℝ) :=
          mul_pos (sub_pos.mpr ht_lt1) (NNReal.coe_pos.mpr hs_pos)
        let α : ℝ := max (1 / 4) (1 / 2 - η / (2 * ((1 - t) * (s : ℝ))))
        have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hα_lt : α < 1 / 2 := max_lt (by norm_num) (sub_lt_self _ (by positivity))
        have hle := hmain s t α hs_pos hs_lt ht_pos ht_lt1 hα_pos hα_lt
        have hα_ge : 1 / 2 - η / (2 * ((1 - t) * (s : ℝ))) ≤ α := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hα_ge hts_pos.le
        rw [sub_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hts_pos.ne'] at hmul
        linarith
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      let s_real : ℝ := max (lowerMinkowskiDim (sqrtOutputStateSet W) / 2)
        (lowerMinkowskiDim (sqrtOutputStateSet W) - η / 2)
      have hs_pos : 0 < s_real := lt_of_lt_of_le (half_pos hd_pos) (le_max_left _ _)
      have hs_lt : s_real < lowerMinkowskiDim (sqrtOutputStateSet W) :=
        max_lt (half_lt_self hd_pos) (sub_lt_self _ (half_pos hη))
      let s : ℝ≥0 := Real.toNNReal s_real
      have hs_coe : (s : ℝ) = s_real := Real.coe_toNNReal s_real hs_pos.le
      let t : ℝ := min (1 / 2) (η / (2 * lowerMinkowskiDim (sqrtOutputStateSet W)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη (mul_pos two_pos hd_pos))
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hle := hhalf s t (Real.toNNReal_pos.mpr hs_pos) (hs_coe.trans_lt hs_lt) ht_pos ht_lt1
      have hts_ge : lowerMinkowskiDim (sqrtOutputStateSet W) - η ≤ (1 - t) * (s : ℝ) := by
        rw [hs_coe]
        have h1 : lowerMinkowskiDim (sqrtOutputStateSet W) - η / 2 ≤ s_real := le_max_right _ _
        have h2 : t * (2 * lowerMinkowskiDim (sqrtOutputStateSet W)) ≤ η :=
          (le_div_iff₀ (mul_pos two_pos hd_pos)).mp (min_le_right _ _)
        have h3 : t * s_real ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left hs_lt.le ht_pos.le
          linarith
        linarith
      linarith
    intro s t α hs_pos hs_lt ht_pos ht_lt1 hα_pos hα_lt
    have hs_enn_lt : (s : ℝ≥0∞) < Metric.lowerBoxDim (sqrtOutputStateSet W) := by
      rw [← ENNReal.ofReal_toReal hW.isCQChannel.lowerBoxDim_sqrtOutputStateSet_lt_top.ne,
        ← lowerMinkowskiDim_def]
      exact (ENNReal.ofReal_coe_nnreal ▸
        (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hs_lt)
    have hnot_low : ¬ Metric.HasLowerBoxScaling 1 s (sqrtOutputStateSet W) :=
      fun h ↦ hs_enn_lt.not_ge (Metric.lowerBoxDim_le_of_hasLowerBoxScaling h)
    rw [Metric.hasLowerBoxScaling_iff, not_and, not_forall] at hnot_low
    rcases hnot_low hW.isCQChannel.isBounded_sqrtOutputStateSet with ⟨δ₀, hδ₀_imp⟩
    rw [not_imp, not_exists] at hδ₀_imp
    rcases hδ₀_imp with ⟨hδ₀_pos, hforall_ε⟩
    let L : ℝ := max 0 (-Real.log lam₂) + 1
    have hL_pos : 0 < L := by positivity
    let κ : ℝ := Real.sqrt (4 * L / t)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
    let c : ℝ := κ ^ (-(s : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hκ_pos _
    have hev : ∀ᶠ n : ℕ in atTop,
        α * (1 - t) * (s : ℝ) + ((1 - t) * Real.logb 2 c - 1) / Real.logb 2 (n : ℝ) ≤
          diRate W n lam₁ lam₂ := by
      let N₁ : ℕ := Nat.ceil ((κ / (δ₀ : ℝ)) ^ (1 / α)) + 1
      filter_upwards [eventually_ge_atTop (max 2 N₁)] with n hn
      have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_N₁ : N₁ ≤ n := (le_max_right _ _).trans hn
      let ε_real : ℝ := κ * (n : ℝ) ^ (-α)
      have hε_real_pos : 0 < ε_real := mul_pos hκ_pos (Real.rpow_pos_of_pos hn_pos _)
      have hε_le_δ₀ : ε_real ≤ (δ₀ : ℝ) := by
        have hceil : Nat.ceil ((κ / (δ₀ : ℝ)) ^ (1 / α)) ≤ n := by omega
        have h1 : (κ / (δ₀ : ℝ)) ^ (1 / α) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have h2 : κ / (δ₀ : ℝ) ≤ (n : ℝ) ^ α := by
          have hpow := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
          have hcancel : ((κ / (δ₀ : ℝ)) ^ (1 / α)) ^ α = κ / (δ₀ : ℝ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
          rwa [hcancel] at hpow
        have h3 : κ ≤ (n : ℝ) ^ α * (δ₀ : ℝ) :=
          (div_le_iff₀ (NNReal.coe_pos.mpr hδ₀_pos)).mp h2
        dsimp [ε_real]
        rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith
      let ε : ℝ≥0 := Real.toNNReal ε_real
      have hε0 : 0 < ε := Real.toNNReal_pos.mpr hε_real_pos
      have hεδ₀ : ε ≤ δ₀ := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε_real_pos.le]; exact hε_le_δ₀
      have hcov_gt :
          ↑(1 * ε⁻¹ ^ (s : ℝ)) < (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) := by
        by_contra! hle
        exact hforall_ε ε ⟨hε0, hεδ₀, hle⟩
      have hε_coe : (ε : ℝ) = ε_real := Real.coe_toNNReal _ hε_real_pos.le
      have hpack_fin : Metric.packingNumber ε (sqrtOutputStateSet W) ≠ ⊤ :=
        packingNumber_ne_top_of_totallyBounded hW.isCQChannel.totallyBounded_sqrtOutputStateSet hε0
      let M : ℕ := (Metric.packingNumber ε (sqrtOutputStateSet W)).toNat
      have hpack_M : (M : ℕ∞) ≤ Metric.packingNumber ε (sqrtOutputStateSet W) := by
        rw [ENat.natCast_toNat hpack_fin]
      have hM_ge : c * (n : ℝ) ^ (α * (s : ℝ)) ≤ (M : ℝ) := by
        have hle_pack :
            (Metric.coveringNumber ε (sqrtOutputStateSet W) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
          have :=
            ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber ε (sqrtOutputStateSet W))
          simpa [M, ENat.natCast_toNat hpack_fin] using this
        have hlt_M := hcov_gt.trans_le hle_pack
        rw [one_mul, ← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt_M
        push_cast at hlt_M
        have hinv_eq : (ε : ℝ)⁻¹ = κ⁻¹ * (n : ℝ) ^ α := by
          rw [hε_coe]; dsimp [ε_real]
          rw [mul_inv, Real.rpow_neg hn_pos.le, inv_inv]
        have hrpow : ((ε : ℝ)⁻¹) ^ (s : ℝ) = c * (n : ℝ) ^ (α * (s : ℝ)) := by
          rw [hinv_eq, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hκ_pos.le, ← Real.rpow_neg hκ_pos.le,
            ← Real.rpow_mul hn_pos.le]
        linarith
      have hM_pos : 1 ≤ M := by
        by_contra! hM0
        have h0 : M = 0 := by omega
        have : (M : ℝ) = 0 := by simp [h0]
        have : 0 < c * (n : ℝ) ^ (α * (s : ℝ)) :=
          mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
        linarith
      have hscale : Real.exp (-(t / 4) * (n : ℝ) * (ε : ℝ) ^ 2) ≤ lam₂ := by
        have hpow_ge1 : 1 ≤ (n : ℝ) ^ (1 - 2 * α) :=
          Real.one_le_rpow hn1_real (by linarith)
        have hprod_eq :
            (n : ℝ) * ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (1 - 2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn_pos.le]
          conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1; push_cast; ring
        have hprod_ge : 4 * L ≤ t * (n : ℝ) * (ε : ℝ) ^ 2 := by
          rw [hε_coe]; dsimp [ε_real]
          calc 4 * L
              = t * (4 * L / t) * 1 := by field_simp [ht_pos.ne']
            _ ≤ t * (4 * L / t) * (n : ℝ) ^ (1 - 2 * α) :=
                mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
            _ = t * (n : ℝ) * (κ * (n : ℝ) ^ (-α)) ^ 2 := by
                dsimp [κ]
                rw [mul_pow, Real.sq_sqrt (by positivity), ← hprod_eq]
                ring
        have hL_ge : -Real.log lam₂ ≤ L := by
          dsimp [L]; linarith [le_max_right 0 (-Real.log lam₂)]
        have hexp_le : -(t / 4) * (n : ℝ) * (ε : ℝ) ^ 2 ≤ Real.log lam₂ := by
          linarith
        exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log hlam₂)
      have hcode_ge :=
        hW.exists_diCode_card_ge_of_le_packingNumber hM_pos ht_pos.le ht_lt1.le hε0 hpack_M
          hlam₁ hlam hscale
      exact pure_diRate_ge_of_le_maxDICodeSize W hn2 ht_lt1.le hc_pos hM_ge hcode_ge
    rw [← (tendsto_add_div_logb_nat (α * (1 - t) * (s : ℝ))
      ((1 - t) * Real.logb 2 c - 1)).liminf_eq]
    exact liminf_le_liminf hev
      ((tendsto_add_div_logb_nat _ _).isBoundedUnder_ge)
      (hW.isCQChannel.isBoundedUnder_diRate hlam).isCoboundedUnder_ge

/-- For any pure-state cq-channel $W$,
$$\frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  \le \dot{C}_{\mathrm{DI}}(W).$$ -/
theorem IsPureCQChannel.half_lowerMinkowskiDim_le_superlinearDICapacity {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W) :
    (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ≤ superlinearDICapacity W := by
  have hne_set :
      ({R : ℝ | ∃ lam₁ > 0, ∃ lam₂ > 0, lam₁ + lam₂ < 1 ∧
        R = liminf (fun n : ℕ ↦ diRate W n lam₁ lam₂) atTop}).Nonempty :=
    ⟨_, 1 / 3, by norm_num, 1 / 3, by norm_num, by norm_num, rfl⟩
  refine le_csInf hne_set ?_
  rintro R ⟨lam₁, hlam₁, lam₂, hlam₂, hlam, rfl⟩
  exact hW.half_lowerMinkowskiDim_le_liminf_diRate hlam₁.le hlam₂ hlam

/-- **Section V, Theorem V.1**: for any pure-state classical-quantum
channel $W : X \to \mathcal{S}_0(B)$ (where $W_x = |\psi_x\rangle\langle\psi_x|$ is a pure state
for every $x \in X$), the slightly superlinear deterministic identification capacity is given
exactly by
$$\dot{C}_{\mathrm{DI}}(W)
  = \frac{1}{2}\underline{d}_M\!\left(\sqrt{\widetilde{\mathcal{X}}}\right)
  = \frac{1}{2}\underline{d}_M\!\left(\widetilde{\mathcal{X}}\right).$$ -/
theorem superlinearDICapacity_eq_half_lowerMinkowskiDim_of_isPureCQChannel {X B : Type*}
    [Fintype B] [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsPureCQChannel W) :
    superlinearDICapacity W = (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) ∧
    superlinearDICapacity W = (1 / 2 : ℝ) * lowerMinkowskiDim (outputStateSet W) := by
  have hcap := cq_di_capacity_bounds hW.isCQChannel (lam₁ := 1 / 3) (lam₂ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hle : superlinearDICapacity W ≤ (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) :=
    hcap.2.1.trans hcap.2.2
  have heq : superlinearDICapacity W = (1 / 2 : ℝ) * lowerMinkowskiDim (sqrtOutputStateSet W) :=
    le_antisymm hle hW.half_lowerMinkowskiDim_le_superlinearDICapacity
  exact ⟨heq, by rwa [hW.sqrtOutputStateSet_eq_outputStateSet] at heq⟩

/-! ### 3. Concrete Qubit Pure-State Arc Channel and Simultaneous DI Code Witnesses -/

/-- The $2 \times 2$ rank-$1$ projection matrix
$\begin{pmatrix} c^2 & c s \\ c s & s^2 \end{pmatrix}$ associated with a real pair $(c, s)$. -/
def pureQubitMatrix (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    (((if i = 0 then c else s) * (if j = 0 then c else s) : ℝ) : ℂ)

/-- Whenever $c^2 + s^2 = 1$, `pureQubitMatrix c s` is a pure quantum state on `Fin 2`. -/
theorem isPureState_pureQubitMatrix {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsPureState (pureQubitMatrix c s) := by
  have hherm : (pureQubitMatrix c s).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, pureQubitMatrix, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  have hidem : pureQubitMatrix c s * pureQubitMatrix c s = pureQubitMatrix c s := by
    ext i j
    simp only [pureQubitMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_cast
    linear_combination ((if i = 0 then c else s) * (if j = 0 then c else s)) * hcs
  have hpsd : (pureQubitMatrix c s).PosSemidef := by
    have h1 : (pureQubitMatrix c s)ᴴ * pureQubitMatrix c s = pureQubitMatrix c s := by
      rw [hherm.eq, hidem]
    rw [← h1]
    exact Matrix.posSemidef_conjTranspose_mul_self (pureQubitMatrix c s)
  have htr : (pureQubitMatrix c s).trace = 1 := by
    simp only [pureQubitMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_cast
    linear_combination hcs
  exact ⟨Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩, hidem⟩

/-- Trace of the product of two `pureQubitMatrix` states:
$$\mathrm{re}\,\mathrm{Tr}(\mathrm{pureQubitMatrix}\,c_1\,s_1 \cdot
  \mathrm{pureQubitMatrix}\,c_2\,s_2) = (c_1 c_2 + s_1 s_2)^2.$$ -/
theorem re_trace_pureQubitMatrix_mul (c₁ s₁ c₂ s₂ : ℝ) :
    RCLike.re (pureQubitMatrix c₁ s₁ * pureQubitMatrix c₂ s₂).trace =
      (c₁ * c₂ + s₁ * s₂) ^ 2 := by
  have htr :
      (pureQubitMatrix c₁ s₁ * pureQubitMatrix c₂ s₂).trace =
        (((c₁ * c₂ + s₁ * s₂) ^ 2 : ℝ) : ℂ) := by
    simp only [pureQubitMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_cast
    ring
  rw [htr]
  exact Complex.ofReal_re _

/-- Squared Frobenius distance between two `pureQubitMatrix` states with
$c_1^2 + s_1^2 = 1$ and $c_2^2 + s_2^2 = 1$:
$$\|\mathrm{pureQubitMatrix}\,c_1\,s_1 - \mathrm{pureQubitMatrix}\,c_2\,s_2\|_2^2
  = \left((c_1 - c_2)^2 + (s_1 - s_2)^2\right) (1 + c_1 c_2 + s_1 s_2).$$ -/
theorem frobenius_norm_pureQubitMatrix_sub_sq {c₁ s₁ c₂ s₂ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    ‖pureQubitMatrix c₁ s₁ - pureQubitMatrix c₂ s₂‖ ^ 2 =
      ((c₁ - c₂) ^ 2 + (s₁ - s₂) ^ 2) * (1 + c₁ * c₂ + s₁ * s₂) := by
  rw [(isPureState_pureQubitMatrix h₁).frobenius_norm_sub_sq (isPureState_pureQubitMatrix h₂),
    re_trace_pureQubitMatrix_mul]
  have hdiff : (c₁ - c₂) ^ 2 + (s₁ - s₂) ^ 2 = 2 * (1 - (c₁ * c₂ + s₁ * s₂)) := by
    linear_combination h₁ + h₂
  rw [hdiff]
  ring

/-- The arc map $t \mapsto \mathrm{pureQubitMatrix}\,(t/2)\,\sqrt{1 - (t/2)^2}$ from $\mathbb{R}$
to `Matrix (Fin 2) (Fin 2) ℂ`. -/
def qubitPureArcMap (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pureQubitMatrix (t / 2) (Real.sqrt (1 - (t / 2) ^ 2))

/-- The continuous pure-state qubit cq-channel
$W_{\mathrm{arc}} : [0, 1] \to \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,2)\,\mathbb{C}$
defined by restricting `qubitPureArcMap` to $X = [0, 1]$. -/
def qubitPureArcChannel (x : Set.Icc (0 : ℝ) 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitPureArcMap x.1

/-- `qubitPureArcChannel` is a pure-state cq-channel on `Fin 2`. -/
theorem isPureCQChannel_qubitPureArcChannel : IsPureCQChannel qubitPureArcChannel := by
  intro ⟨t, ht0, ht1⟩
  refine isPureState_pureQubitMatrix ?_
  have hle : (t / 2) ^ 2 ≤ 1 := by
    have : 0 ≤ t / 2 := by linarith
    have : t / 2 ≤ 1 := by linarith
    exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans_eq (one_pow 2)
  rw [Real.sq_sqrt (sub_nonneg.mpr hle)]
  ring

/-- The output state set of `qubitPureArcChannel` is `qubitPureArcMap '' Set.Icc 0 1`. -/
theorem outputStateSet_qubitPureArcChannel :
    outputStateSet qubitPureArcChannel = qubitPureArcMap '' Set.Icc (0 : ℝ) 1 := by
  rw [outputStateSet_def]
  ext σ
  simp [qubitPureArcChannel]

/-- `qubitPureArcMap` is $(2, 1)$-bi-Lipschitz on $[0, 1] \subseteq \mathbb{R}$: for all
$t_1, t_2 \in [0, 1]$,
$$\frac{1}{2}|t_1 - t_2| \le \|\mathrm{qubitPureArcMap}\,t_1 - \mathrm{qubitPureArcMap}\,t_2\|_2
  \le |t_1 - t_2|.$$ -/
theorem biLipschitzOnWith_qubitPureArcMap :
    BiLipschitzOnWith 2 1 qubitPureArcMap (Set.Icc (0 : ℝ) 1) := by
  rw [biLipschitzOnWith_iff_dist]
  intro t₁ ht₁ t₂ ht₂
  let c₁ : ℝ := t₁ / 2
  let s₁ : ℝ := Real.sqrt (1 - c₁ ^ 2)
  let c₂ : ℝ := t₂ / 2
  let s₂ : ℝ := Real.sqrt (1 - c₂ ^ 2)
  have hc₁_0 : 0 ≤ c₁ := by dsimp [c₁]; linarith [ht₁.1]
  have hc₁_half : c₁ ≤ 1 / 2 := by dsimp [c₁]; linarith [ht₁.2]
  have hc₂_0 : 0 ≤ c₂ := by dsimp [c₂]; linarith [ht₂.1]
  have hc₂_half : c₂ ≤ 1 / 2 := by dsimp [c₂]; linarith [ht₂.2]
  have hc₁_sq_le : c₁ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hc₁_0 hc₁_half 2
  have hc₂_sq_le : c₂ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hc₂_0 hc₂_half 2
  have hs₁_0 : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_0 : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₁_sq : s₁ ^ 2 = 1 - c₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hs₂_sq : s₂ ^ 2 = 1 - c₂ ^ 2 := Real.sq_sqrt (by linarith)
  have h₁ : c₁ ^ 2 + s₁ ^ 2 = 1 := by linarith
  have h₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by linarith
  have hs₁_ge : 1 / 2 ≤ s₁ :=
    le_of_pow_le_pow_left₀ two_ne_zero hs₁_0 (by linarith)
  have hs₂_ge : 1 / 2 ≤ s₂ :=
    le_of_pow_le_pow_left₀ two_ne_zero hs₂_0 (by linarith)
  have hnorm_sq :
      ‖qubitPureArcMap t₁ - qubitPureArcMap t₂‖ ^ 2 =
        ((c₁ - c₂) ^ 2 + (s₁ - s₂) ^ 2) * (1 + c₁ * c₂ + s₁ * s₂) :=
    frobenius_norm_pureQubitMatrix_sub_sq h₁ h₂
  have hfactor_ge : 1 ≤ 1 + c₁ * c₂ + s₁ * s₂ := by
    linarith [mul_nonneg hc₁_0 hc₂_0, mul_nonneg hs₁_0 hs₂_0]
  have hlo_sq : ((1 / 2 : ℝ) * |t₁ - t₂|) ^ 2 ≤ ‖qubitPureArcMap t₁ - qubitPureArcMap t₂‖ ^ 2 := by
    calc ((1 / 2 : ℝ) * |t₁ - t₂|) ^ 2
        = (c₁ - c₂) ^ 2 * 1 := by rw [mul_pow, sq_abs]; dsimp [c₁, c₂]; ring
      _ ≤ ((c₁ - c₂) ^ 2 + (s₁ - s₂) ^ 2) * (1 + c₁ * c₂ + s₁ * s₂) :=
          mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) hfactor_ge zero_le_one
            (add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ‖qubitPureArcMap t₁ - qubitPureArcMap t₂‖ ^ 2 := hnorm_sq.symm
  have hhi_sq : ‖qubitPureArcMap t₁ - qubitPureArcMap t₂‖ ^ 2 ≤ |t₁ - t₂| ^ 2 := by
    have hs_sum_sq : 1 ≤ (s₁ + s₂) ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ s₁ + s₂) 2
    have hc_sum_sq : (c₁ + c₂) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by linarith) (by linarith : c₁ + c₂ ≤ 1) 2
    have hs_le_c : (s₁ - s₂) ^ 2 ≤ (c₁ - c₂) ^ 2 := by
      calc (s₁ - s₂) ^ 2
          = (s₁ - s₂) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (s₁ - s₂) ^ 2 * (s₁ + s₂) ^ 2 :=
            mul_le_mul_of_nonneg_left hs_sum_sq (sq_nonneg _)
        _ = (s₁ ^ 2 - s₂ ^ 2) ^ 2 := by ring
        _ = (c₁ ^ 2 - c₂ ^ 2) ^ 2 := by rw [hs₁_sq, hs₂_sq]; ring
        _ = (c₁ - c₂) ^ 2 * (c₁ + c₂) ^ 2 := by ring
        _ ≤ (c₁ - c₂) ^ 2 * 1 := mul_le_mul_of_nonneg_left hc_sum_sq (sq_nonneg _)
        _ = (c₁ - c₂) ^ 2 := mul_one _
    have hfactor_le : 1 + c₁ * c₂ + s₁ * s₂ ≤ 2 := by
      have hid : 2 * (1 + c₁ * c₂ + s₁ * s₂) = 4 - ((c₁ - c₂) ^ 2 + (s₁ - s₂) ^ 2) := by
        linear_combination h₁ + h₂
      linarith [sq_nonneg (c₁ - c₂), sq_nonneg (s₁ - s₂)]
    calc ‖qubitPureArcMap t₁ - qubitPureArcMap t₂‖ ^ 2
        = ((c₁ - c₂) ^ 2 + (s₁ - s₂) ^ 2) * (1 + c₁ * c₂ + s₁ * s₂) := hnorm_sq
      _ ≤ ((c₁ - c₂) ^ 2 + (c₁ - c₂) ^ 2) * 2 :=
          mul_le_mul (by linarith) hfactor_le (by linarith)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = |t₁ - t₂| ^ 2 := by rw [sq_abs]; dsimp [c₁, c₂]; ring
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat, NNReal.coe_one, one_mul]
  refine ⟨?_, le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) hhi_sq⟩
  have hlo := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hlo_sq
  linarith

/-- The lower Minkowski dimension of the output state space of `qubitPureArcChannel` is $1$. -/
@[simp]
theorem lowerMinkowskiDim_qubitPureArcChannel :
    lowerMinkowskiDim (outputStateSet qubitPureArcChannel) = 1 := by
  rw [lowerMinkowskiDim_def, outputStateSet_qubitPureArcChannel,
    biLipschitzOnWith_qubitPureArcMap.lowerBoxDim_image, Metric.lowerBoxDim_Icc_zero_one,
    ENNReal.toReal_one]

/-- The upper Minkowski dimension of the output state space of `qubitPureArcChannel` is $1$. -/
@[simp]
theorem upperMinkowskiDim_qubitPureArcChannel :
    upperMinkowskiDim (outputStateSet qubitPureArcChannel) = 1 := by
  rw [upperMinkowskiDim_def, outputStateSet_qubitPureArcChannel,
    biLipschitzOnWith_qubitPureArcMap.upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one,
    ENNReal.toReal_one]

/-- **Concrete Non-Vacuity Witness for Theorem V.1 and Theorem IV.2**: the continuous pure-state
qubit channel `qubitPureArcChannel` has slightly superlinear deterministic identification capacity
$$\dot{C}_{\mathrm{DI}}(W_{\mathrm{arc}}) = \frac{1}{2} > 0$$
and optimistic DI capacity
$$\dot{C}_{\mathrm{DI}}^{\mathrm{opt}}(W_{\mathrm{arc}}) \in
  \left[\frac{1}{4}, \frac{1}{2}\right].$$ -/
theorem superlinearDICapacity_qubitPureArcChannel :
    superlinearDICapacity qubitPureArcChannel = 1 / 2 ∧
    optimisticDICapacity qubitPureArcChannel ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  have hpure :=
    (superlinearDICapacity_eq_half_lowerMinkowskiDim_of_isPureCQChannel
      isPureCQChannel_qubitPureArcChannel).2
  rw [lowerMinkowskiDim_qubitPureArcChannel, mul_one] at hpure
  have hopt := optimistic_cq_di_capacity_bounds isPureCQChannel_qubitPureArcChannel.isCQChannel
    (lam₁ := 1 / 3) (lam₂ := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [isPureCQChannel_qubitPureArcChannel.sqrtOutputStateSet_eq_outputStateSet,
    upperMinkowskiDim_qubitPureArcChannel, mul_one, mul_one] at hopt
  exact ⟨hpure, ⟨hopt.1, hopt.2.1.trans hopt.2.2⟩⟩

/-- **Concrete Non-Vacuity Witness for `SimultaneousDICode`, `DICode`, `RestrictedQuantumDICode`,
and `QuantumInformation.IsQuantumChannel`**: there exists a non-degenerate $2$-message,
blocklength-$1$ simultaneous DI code with zero Type I and Type II errors ($\lambda_1 = \lambda_2 =
0$)
over the orthogonal qubit cq-channel $b \mapsto |b\rangle\langle b|$ ($b \in \mathrm{Fin}\,2$),
together with a $2$-message `RestrictedQuantumDICode` over the identity quantum channel on
`Fin 2`. -/
theorem exists_qubit_simultaneous_and_restricted_diCode :
    ∃ (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsPureCQChannel W ∧
      QuantumInformation.IsQuantumChannel
        (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∧
      Nonempty (SimultaneousDICode W 1 2 0 0) ∧
      Nonempty (RestrictedQuantumDICode
        (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
        (Set.range W) 1 2 0 0) := by
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun b ↦ if b = 0 then pureQubitMatrix 1 0 else pureQubitMatrix 0 1
  have hW : IsPureCQChannel W := by
    intro b
    dsimp [W]
    split_ifs <;> exact isPureState_pureQubitMatrix (by norm_num)
  let D : Fin 2 → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    fun m ↦ cqChannelExtend W 1 (fun _ ↦ m)
  have hD_povm : QuantumInformation.IsPOVM D := by
    rw [QuantumInformation.isPOVM_iff]
    refine ⟨fun m ↦ (hW.isPureState_cqChannelExtend 1 (fun _ ↦ m)).isDensityMatrix.posSemidef, ?_⟩
    ext f g
    rw [Fin.sum_univ_two]
    have hf0 : f = fun _ ↦ f 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    have hg0 : g = fun _ ↦ g 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rcases Fin.exists_fin_two.mp ⟨f 0, rfl⟩ with hf | hf <;>
      rcases Fin.exists_fin_two.mp ⟨g 0, rfl⟩ with hg | hg
    · have hfg : f = g := hf0.trans (hg0.symm ▸ by rw [hf, hg])
      subst hfg
      simp [D, cqChannelExtend_def, Matrix.piKronecker_apply, W, pureQubitMatrix, hf]
    · have hne : f ≠ g := fun h ↦ by
        have := congrFun h 0; rw [hf, hg] at this; exact Fin.zero_ne_one this
      simp [D, cqChannelExtend_def, Matrix.piKronecker_apply, W, pureQubitMatrix, hf, hg, hne]
    · have hne : f ≠ g := fun h ↦ by
        have := congrFun h 0; rw [hf, hg] at this; exact Fin.zero_ne_one.symm this
      simp [D, cqChannelExtend_def, Matrix.piKronecker_apply, W, pureQubitMatrix, hf, hg, hne]
    · have hfg : f = g := hf0.trans (hg0.symm ▸ by rw [hf, hg])
      subst hfg
      simp [D, cqChannelExtend_def, Matrix.piKronecker_apply, W, pureQubitMatrix, hf]
  have horth (j k : Fin 2) (hjk : j ≠ k) :
      RCLike.re (cqChannelExtend W 1 (fun _ ↦ j) * D k).trace = 0 := by
    have hmul : cqChannelExtend W 1 (fun _ ↦ j) * D k = 0 := by
      dsimp [D]
      rw [cqChannelExtend_def, cqChannelExtend_def, Matrix.piKronecker_mul]
      ext f g
      simp only [Matrix.piKronecker_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.prod_singleton, Matrix.zero_apply]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · rcases Fin.exists_fin_two.mp ⟨f 0, rfl⟩ with hf | hf <;>
          rcases Fin.exists_fin_two.mp ⟨g 0, rfl⟩ with hg | hg <;>
          simp [W, pureQubitMatrix, Matrix.mul_apply, Fin.sum_univ_two, hf, hg]
      · rcases Fin.exists_fin_two.mp ⟨f 0, rfl⟩ with hf | hf <;>
          rcases Fin.exists_fin_two.mp ⟨g 0, rfl⟩ with hg | hg <;>
          simp [W, pureQubitMatrix, Matrix.mul_apply, Fin.sum_univ_two, hf, hg]
      · exact absurd rfl hjk
    rw [hmul, Matrix.trace_zero, map_zero]
  let simCode : SimultaneousDICode W 1 2 0 0 := {
    u := fun j _ ↦ j
    E := D
    effect := fun j ↦ (hW.isPureState_cqChannelExtend 1 (fun _ ↦ j)).isEffect
    typeI_le := fun j ↦ by
      change 1 - 0 ≤ RCLike.re (cqChannelExtend W 1 (fun _ ↦ j) *
        cqChannelExtend W 1 (fun _ ↦ j)).trace
      rw [(hW.isPureState_cqChannelExtend 1 (fun _ ↦ j)).re_trace_mul_self, sub_zero]
    typeII_le := fun j k hjk ↦ (horth j k hjk).le
    numOutcomes := 2
    D := D
    povm := hD_povm
    coarseGrain := fun j ↦ {j}
    E_eq := fun j ↦ (Finset.sum_singleton D j).symm
  }
  let restCode : RestrictedQuantumDICode
      (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (Set.range W) 1 2 0 0 := {
    ρ := fun j _ ↦ ⟨W j, Set.mem_range_self j⟩
    E := D
    effect := simCode.effect
    typeI_le := fun j ↦ by
      simpa [channelTensorPower_piKronecker, cqChannelExtend_def] using simCode.typeI_le j
    typeII_le := fun j k hjk ↦ by
      simpa [channelTensorPower_piKronecker, cqChannelExtend_def] using simCode.typeII_le j k hjk
  }
  exact ⟨W, hW, QuantumInformation.isQuantumChannel_id, ⟨simCode⟩, ⟨restCode⟩⟩

/-- **Counterexample to the literal un-logged middle expression in Theorem IV.4
(`Arxiv.tex:498`)**: Theorem IV.4 prints
$\limsup_{n\to\infty}\frac{1}{n\log n} N_{\mathrm{DI}}(n,\lambda_1,\lambda_2) \le
\frac{1}{2}\overline{d}_M(\sqrt{\widetilde{\mathcal{X}}})$ with `\log` omitted before
$N_{\mathrm{DI}}(n,\lambda_1,\lambda_2)$. For the orthogonal pure-state qubit channel
$W : \mathrm{Fin}\,2 \to \mathcal{S}_0(\mathbb{C}^2)$ ($0 \mapsto |0\rangle\langle 0|$,
$1 \mapsto |1\rangle\langle 1|$), $\overline{d}_M(\sqrt{\widetilde{\mathcal{X}}}) = 0$, whereas
for every $\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$ we have
$N_{\mathrm{DI}}(n, \lambda_1, \lambda_2) \ge 2^n$ for all $n$, so the un-logged quotient
$\frac{N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)}{n \log_2 n}$ diverges to $+\infty$
(with `EReal` $\limsup$ equal to $\top > 0$). The repaired statement with $\log_2$ is proved in
`optimistic_cq_di_capacity_bounds`. -/
theorem optimistic_unlogged_rate_diverges_orthogonalQubit :
    ∃ (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsPureCQChannel W ∧
      upperMinkowskiDim (sqrtOutputStateSet W) = 0 ∧
      ∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → 0 < lam₂ → lam₁ + lam₂ < 1 →
        Tendsto
          (fun n : ℕ ↦ (maxDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
          atTop atTop ∧
        limsup
          (fun n : ℕ ↦
            (((maxDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal))
          atTop = ⊤ := by
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun b ↦ if b = 0 then pureQubitMatrix 1 0 else pureQubitMatrix 0 1
  have hW : IsPureCQChannel W := by
    intro b
    dsimp [W]
    split_ifs <;> exact isPureState_pureQubitMatrix (by norm_num)
  have hW_orth : ∀ b₁ b₂ : Fin 2, b₁ ≠ b₂ → W b₁ * W b₂ = 0 := by
    intro b₁ b₂ hne
    fin_cases b₁ <;> fin_cases b₂
    · exact absurd rfl hne
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W, pureQubitMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W, pureQubitMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd rfl hne
  have hdim_zero : upperMinkowskiDim (sqrtOutputStateSet W) = 0 := by
    rw [hW.sqrtOutputStateSet_eq_outputStateSet, upperMinkowskiDim_def, outputStateSet_def,
      (Set.finite_range W).upperBoxDim_eq_zero, ENNReal.toReal_zero]
  refine ⟨W, hW, hdim_zero, fun {lam₁ lam₂} hlam₁ hlam₂ hlam ↦ ?_⟩
  have hcard_ge : ∀ n : ℕ, 2 ^ n ≤ maxDICodeSize W n lam₁ lam₂ := fun n ↦ by
    have hcard_fn : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp
    let e : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
      (Fintype.equivFinOfCardEq hcard_fn).symm
    let code : DICode W n (2 ^ n) lam₁ lam₂ :=
      hW.directDICode hlam₁.le (fun j ↦ e j) fun j k hjk ↦ by
        have hne_seq : e j ≠ e k := fun h ↦ hjk (e.injective h)
        have hex : ∃ i : Fin n, e j i ≠ e k i := by
          by_contra hall
          push Not at hall
          exact hne_seq (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hmul0 : cqChannelExtend W n (e j) * cqChannelExtend W n (e k) = 0 := by
          rw [cqChannelExtend_def, cqChannelExtend_def, Matrix.piKronecker_mul]
          ext f g
          simp only [Matrix.piKronecker_apply, Matrix.zero_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [hW_orth (e j i₀) (e k i₀) hi₀, Matrix.zero_apply]
        rw [hmul0, Matrix.trace_zero, map_zero]
        exact hlam₂.le
    exact le_csSup (hW.isCQChannel.bddAbove_diCode_set n hlam) ⟨code⟩
  have htend :
      Tendsto
        (fun n : ℕ ↦ (maxDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
        atTop atTop := by
    have hc_pos : 0 < (Real.log 2 / 3) ^ 3 := by positivity
    have hlin : Tendsto (fun n : ℕ ↦ (Real.log 2 / 3) ^ 3 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast hn)
    have hlogn_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hn_pos h2n
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
    have hpow_ge : (Real.log 2 / 3) ^ 3 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := by
      set x : ℝ := (Real.log 2 / 3) * (n : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have h1 : x ^ 3 ≤ (x + 1) ^ 3 := by gcongr; linarith
      have h2 : (x + 1) ^ 3 ≤ (Real.exp x) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) 3
      have h3 : (Real.exp x) ^ 3 = (2 : ℝ) ^ n := by
        rw [← Real.exp_nat_mul]
        have hexp : (3 : ℕ) * x = (n : ℕ) * Real.log 2 := by
          dsimp [x]; ring
        rw [hexp, Real.exp_nat_mul, Real.exp_log two_pos]
      have hx3 : x ^ 3 = (Real.log 2 / 3) ^ 3 * (n : ℝ) ^ 3 := by
        dsimp [x]; ring
      linarith
    have hdenom_le : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hdenom_pos : 0 < (n : ℝ) * Real.logb 2 (n : ℝ) := mul_pos hn_pos hlogn_pos
    have hN_ge : (2 : ℝ) ^ n ≤ (maxDICodeSize W n lam₁ lam₂ : ℝ) := by
      exact_mod_cast hcard_ge n
    rw [le_div_iff₀ hdenom_pos]
    calc (Real.log 2 / 3) ^ 3 * (n : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ))
        ≤ (Real.log 2 / 3) ^ 3 * (n : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = (Real.log 2 / 3) ^ 3 * (n : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ n := hpow_ge
      _ ≤ (maxDICodeSize W n lam₁ lam₂ : ℝ) := hN_ge
  refine ⟨htend, ?_⟩
  let g : ℕ → EReal := fun n ↦
    (((maxDICodeSize W n lam₁ lam₂ : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal)
  change limsup g atTop = ⊤
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hr : ∀ᶠ n : ℕ in atTop, (((r + 1 : ℝ) : EReal)) ≤ g n :=
    (tendsto_atTop.mp htend (r + 1)).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn
  have hle : (((r + 1 : ℝ) : EReal)) ≤ limsup g atTop :=
    le_limsup_of_frequently_le hr.frequently
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle

end Papers.arxiv_2504_20991
