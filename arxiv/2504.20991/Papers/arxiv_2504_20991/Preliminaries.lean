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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.ProductBoxDimension
public import Papers.arxiv_2504_20991.ClassicalHTL
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Preliminaries for Quantum Hypothesis Testing and Deterministic Identification

This module formalizes the classical-quantum channel definitions, entropy-typical projectors,
truncated states, deterministic identification (DI) codes, and output state spaces from Sections I
and II of *Quantum Hypothesis Testing Lemma for Deterministic Identification over Quantum Channels*
(`arXiv:2504.20991v2`), using the canonical `Matrix.IsDensityMatrix`, `Matrix.vonNeumannEntropyTwo`,
and `QuantumInformation.IsPOVM` carriers (with quantum effects represented directly via
`Matrix.PosSemidef`), all proved under standard Lean axioms:

1. **Classical-quantum (cq) channels, entropy-typical projectors, and truncated states**:
   `IsCQChannel`, $n$-fold memoryless extensions `cqChannelExtend`, additivity of base-$2$ von
   Neumann entropy `Matrix.vonNeumannEntropyTwo`, spectral diagonalization of `cqChannelExtend`,
   the entropy-typical projector $\Pi_{x^n}^\delta$ (`entropyTypicalProjector`), the truncated
   state $\widetilde{W}_{x^n} = \Pi_{x^n}^\delta W_{x^n} \Pi_{x^n}^\delta$ (`truncatedState`), and
   the three foundational operator and trace inequalities of Section II
   (`truncatedState_le_cqChannelExtend`, `re_trace_mul_entropyTypicalProjector_ge`,
   `smul_entropyTypicalProjector_le_truncatedState`, and
   `truncatedState_le_smul_entropyTypicalProjector`).
2. **Deterministic identification (DI) codes and square-root output state spaces**:
   general and simultaneous DI codes (`DICode`, `SimultaneousDICode`) built on `Matrix.PosSemidef`
   effects and canonical `QuantumInformation.IsPOVM`, maximum code sizes (`maxDICodeSize`,
   `maxSimDICodeSize`), and output and square-root output state sets (`outputStateSet`,
   `sqrtOutputStateSet`, `IsCQChannel.isBounded_sqrtOutputStateSet`).

## Main declarations

- `Papers.arxiv_2504_20991.IsCQChannel`, `Papers.arxiv_2504_20991.cqChannelExtend`,
  `Papers.arxiv_2504_20991.typicalInterval`,
  `Papers.arxiv_2504_20991.entropyTypicalProjector`, `Papers.arxiv_2504_20991.truncatedState`,
  `Papers.arxiv_2504_20991.posSemidef_diagonal_of_nonneg`,
  `Papers.arxiv_2504_20991.IsCQChannel.truncatedState_le_cqChannelExtend`,
  `Papers.arxiv_2504_20991.IsCQChannel.re_trace_mul_entropyTypicalProjector_ge`,
  `Papers.arxiv_2504_20991.IsCQChannel.smul_entropyTypicalProjector_le_truncatedState`,
  `Papers.arxiv_2504_20991.IsCQChannel.truncatedState_le_smul_entropyTypicalProjector`
- `Papers.arxiv_2504_20991.DICode`, `Papers.arxiv_2504_20991.maxDICodeSize`,
  `Papers.arxiv_2504_20991.SimultaneousDICode`, `Papers.arxiv_2504_20991.maxSimDICodeSize`,
  `Papers.arxiv_2504_20991.outputStateSet`, `Papers.arxiv_2504_20991.sqrtOutputStateSet`

## Source correspondence

- Section I, Definition I.2: `DICode`, `maxDICodeSize`, `SimultaneousDICode`,
  `maxSimDICodeSize`
- Section II, Entropy-typical projector definition and Equations (1)–(3):
  `entropyTypicalProjector`, `truncatedState`, `IsCQChannel.truncatedState_le_cqChannelExtend`,
  `IsCQChannel.re_trace_mul_entropyTypicalProjector_ge`,
  `IsCQChannel.smul_entropyTypicalProjector_le_truncatedState`,
  `IsCQChannel.truncatedState_le_smul_entropyTypicalProjector`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Classical-Quantum Channels, Entropy-Typical Projector & Section II Equations (1)–(3) -/

/-- A map $W : X \to \mathrm{Matrix}\,B\,B\,\mathbb{C}$ is a *classical-quantum (cq) channel* if
every output $W_x$ is a density matrix (positive semidefinite with unit trace). -/
def IsCQChannel {X B : Type*} [Fintype B] (W : X → Matrix B B ℂ) : Prop :=
  ∀ x, (W x).IsDensityMatrix

/-- Definitional expansion of `IsCQChannel`. -/
theorem isCQChannel_def {X B : Type*} [Fintype B] (W : X → Matrix B B ℂ) :
    IsCQChannel W = ∀ x, (W x).IsDensityMatrix := rfl

/-- Logical equivalence for `IsCQChannel`. -/
@[simp, grind =]
theorem isCQChannel_iff {X B : Type*} [Fintype B] {W : X → Matrix B B ℂ} :
    IsCQChannel W ↔ ∀ x, (W x).IsDensityMatrix := Iff.rfl

/-- Every output $W_x$ of a cq-channel is a density matrix. -/
theorem IsCQChannel.apply {X B : Type*} [Fintype B] {W : X → Matrix B B ℂ}
    (hW : IsCQChannel W) (x : X) : (W x).IsDensityMatrix := hW x

/-- The $n$-fold memoryless extension $W^n : X^n \to \mathrm{Matrix}\,(B^n)\,(B^n)\,\mathbb{C}$
mapping an input sequence $x^n = (x_1, \dots, x_n)$ to the tensor product
$W_{x^n} = W_{x_1} \otimes \cdots \otimes W_{x_n}$. -/
def cqChannelExtend {X B : Type*} (W : X → Matrix B B ℂ) (n : ℕ)
    (x : Fin n → X) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  Matrix.piKronecker (fun i : Fin n ↦ W (x i))

/-- Definitional expansion of `cqChannelExtend`. -/
theorem cqChannelExtend_def {X B : Type*} (W : X → Matrix B B ℂ) (n : ℕ)
    (x : Fin n → X) :
    cqChannelExtend W n x = Matrix.piKronecker (fun i : Fin n ↦ W (x i)) := rfl

/-- Every output state $W_{x^n}$ of the $n$-fold extension of a cq-channel is a density matrix. -/
theorem IsCQChannel.isDensityMatrix_cqChannelExtend {X B : Type*} [Fintype B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) :
    (cqChannelExtend W n x).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.piKronecker fun i ↦ (hW.apply (x i)).posSemidef, ?_⟩
  rw [cqChannelExtend_def, Matrix.trace_piKronecker]
  exact Finset.prod_eq_one fun i _ ↦ (hW.apply (x i)).trace

/-- For a Hermitian matrix $\rho$, `Matrix.vonNeumannEntropyTwo ρ` equals the base-$2$ Shannon
entropy `vecEntropy2` of its eigenvalue vector. -/
theorem vonNeumannEntropyTwo_eq_vecEntropy2_eigenvalues {m : Type*} [Fintype m]
    [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropyTwo = vecEntropy2 hρ.eigenvalues := by
  rw [Matrix.vonNeumannEntropyTwo_def, hρ.vonNeumannEntropy_eq_sum_negMulLog,
    vecEntropy2_eq_sum_negMulLog_div]

private lemma isHermitian_diagonal_ofReal {m : Type*} [DecidableEq m] (d : m → ℝ) :
    (Matrix.diagonal (fun i : m ↦ (d i : ℂ))).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma cfc_diagonal_real {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i : m ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i : m ↦ (f (d i) : ℂ)) := by
  have hd : (Matrix.diagonal (fun i : m ↦ (d i : ℂ))).IsHermitian :=
    isHermitian_diagonal_ofReal d
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun m ℂ).toBasis.ext fun k ↦ ?_)
  have heig :
      toEuclideanLin (Matrix.diagonal (fun i : m ↦ (d i : ℂ)))
        (EuclideanSpace.basisFun m ℂ k) =
      (d k : ℂ) • EuclideanSpace.basisFun m ℂ k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hd.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma cfc_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    {U D : Matrix m m ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hD : D.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (U * D * Uᴴ) = U * cfc f D * Uᴴ := by
  have hUDU : (U * D * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hU1).mpr hD
  have hinter : (U * D * Uᴴ) * U = U * D := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hU1, mul_one]
  have hcfc := hUDU.cfc_mul_eq_mul_cfc hD hinter f
  calc cfc f (U * D * Uᴴ)
      = cfc f (U * D * Uᴴ) * (U * Uᴴ) := by rw [hU2, mul_one]
    _ = (cfc f (U * D * Uᴴ) * U) * Uᴴ := by rw [← Matrix.mul_assoc (cfc f (U * D * Uᴴ)) U Uᴴ]
    _ = U * cfc f D * Uᴴ := by rw [hcfc]

private lemma piKronecker_diagonal_real {B : Type*} [DecidableEq B] {n : ℕ}
    (p : Fin n → B → ℝ) :
    Matrix.piKronecker (fun i : Fin n ↦ Matrix.diagonal (fun b : B ↦ (p i b : ℂ))) =
      Matrix.diagonal (fun σ : Fin n → B ↦ ((prodProb p σ : ℝ) : ℂ)) := by
  ext σ τ
  rw [Matrix.piKronecker_apply, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h; simp [prodProb_def]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma cqChannelExtend_eq_unitary_conj_diagonal {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) :
    let U : Matrix (Fin n → B) (Fin n → B) ℂ :=
      Matrix.piKronecker (fun i : Fin n ↦ (((hW.apply (x i)).isHermitian.eigenvectorUnitary :
        unitaryGroup B ℂ) : Matrix B B ℂ))
    let p : Fin n → B → ℝ := fun i ↦ (hW.apply (x i)).isHermitian.eigenvalues
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      cqChannelExtend W n x =
        U * Matrix.diagonal (fun σ : Fin n → B ↦ ((prodProb p σ : ℝ) : ℂ)) * Uᴴ := by
  intro U p
  let uMat (i : Fin n) : Matrix B B ℂ :=
    (((hW.apply (x i)).isHermitian.eigenvectorUnitary : unitaryGroup B ℂ) : Matrix B B ℂ)
  have hUi_left (i : Fin n) : (uMat i)ᴴ * uMat i = 1 := by
    simpa only [uMat, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self (hW.apply (x i)).isHermitian.eigenvectorUnitary
  have hUi_right (i : Fin n) : uMat i * (uMat i)ᴴ = 1 := by
    simpa only [uMat, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self (hW.apply (x i)).isHermitian.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := by
    change (Matrix.piKronecker uMat)ᴴ * Matrix.piKronecker uMat = 1
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    simp_rw [hUi_left, Matrix.piKronecker_one]
  have hU2 : U * Uᴴ = 1 := by
    change Matrix.piKronecker uMat * (Matrix.piKronecker uMat)ᴴ = 1
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    simp_rw [hUi_right, Matrix.piKronecker_one]
  refine ⟨hU1, hU2, ?_⟩
  rw [← piKronecker_diagonal_real p]
  dsimp [U, cqChannelExtend]
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext i
  exact (hW.apply (x i)).isHermitian.spectral_theorem

private lemma cfc_cqChannelExtend_eq_unitary_conj {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) (f : ℝ → ℝ) :
    let U : Matrix (Fin n → B) (Fin n → B) ℂ :=
      Matrix.piKronecker (fun i : Fin n ↦ (((hW.apply (x i)).isHermitian.eigenvectorUnitary :
        unitaryGroup B ℂ) : Matrix B B ℂ))
    let p : Fin n → B → ℝ := fun i ↦ (hW.apply (x i)).isHermitian.eigenvalues
    cfc f (cqChannelExtend W n x) =
      U * Matrix.diagonal (fun σ : Fin n → B ↦ ((f (prodProb p σ) : ℝ) : ℂ)) * Uᴴ := by
  obtain ⟨hU1, hU2, hdecomp⟩ := cqChannelExtend_eq_unitary_conj_diagonal hW n x
  intro U p
  have hD := isHermitian_diagonal_ofReal (fun σ : Fin n → B ↦ prodProb p σ)
  change cfc f (cqChannelExtend W n x) = _
  rw [hdecomp, cfc_unitary_conj hU1 hU2 hD f, cfc_diagonal_real]

private lemma trace_cfc_cqChannelExtend {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) (f : ℝ → ℝ) :
    (cfc f (cqChannelExtend W n x)).trace =
      ∑ σ : Fin n → B,
        ((f (prodProb (fun i ↦ (hW.apply (x i)).isHermitian.eigenvalues) σ) : ℝ) : ℂ) := by
  obtain ⟨hU1, _, _⟩ := cqChannelExtend_eq_unitary_conj_diagonal hW n x
  rw [cfc_cqChannelExtend_eq_unitary_conj hW n x f,
    Matrix.trace_conj_of_conjTranspose_mul_self hU1, Matrix.trace_diagonal]

/-- Additivity of base-$2$ von Neumann entropy for $n$-fold product output states of a cq-channel:
$S(W_{x^n}) = \sum_{i=1}^n S(W_{x_i})$. -/
theorem IsCQChannel.vonNeumannEntropyTwo_cqChannelExtend {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) :
    (cqChannelExtend W n x).vonNeumannEntropyTwo =
      ∑ i : Fin n, (W (x i)).vonNeumannEntropyTwo := by
  let p : Fin n → B → ℝ := fun i ↦ (hW.apply (x i)).isHermitian.eigenvalues
  have hp_sum (i : Fin n) : ∑ b : B, p i b = 1 := by
    have htr := (hW.apply (x i)).re_trace
    rw [(hW.apply (x i)).isHermitian.trace_eq_sum_eigenvalues, map_sum] at htr
    simpa [p] using htr
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropy_def,
    trace_cfc_cqChannelExtend hW n x Real.negMulLog, map_sum]
  have hre :
      (∑ σ : Fin n → B, RCLike.re ((Real.negMulLog (prodProb p σ) : ℝ) : ℂ)) / Real.log 2 =
        vecEntropy2 (prodProb p) := by
    rw [vecEntropy2_eq_sum_negMulLog_div]; rfl
  rw [hre, vecEntropy2_prodProb hp_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (vonNeumannEntropyTwo_eq_vecEntropy2_eigenvalues (hW.apply (x i)).isHermitian).symm

/-- Nonnegativity of `(cqChannelExtend W n x).vonNeumannEntropyTwo`. -/
theorem IsCQChannel.vonNeumannEntropyTwo_cqChannelExtend_nonneg {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) :
    0 ≤ (cqChannelExtend W n x).vonNeumannEntropyTwo :=
  (hW.isDensityMatrix_cqChannelExtend n x).vonNeumannEntropyTwo_nonneg

/-- Upper bound $S(W_{x^n}) \le n \log_2 |B|$ on the base-$2$ von Neumann entropy of an $n$-fold
cq-channel output state. -/
theorem IsCQChannel.vonNeumannEntropyTwo_cqChannelExtend_le {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) :
    (cqChannelExtend W n x).vonNeumannEntropyTwo ≤ (n : ℝ) * Real.logb 2 (Fintype.card B) := by
  rw [hW.vonNeumannEntropyTwo_cqChannelExtend]
  calc ∑ i : Fin n, (W (x i)).vonNeumannEntropyTwo
      ≤ ∑ _i : Fin n, Real.logb 2 (Fintype.card B) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.logb] using (hW.apply (x i)).vonNeumannEntropyTwo_le_log_card
    _ = (n : ℝ) * Real.logb 2 (Fintype.card B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

attribute [local instance] Classical.propDecidable in
/-- The matrix square root `CFC.sqrt` distributes over `cqChannelExtend`:
$\sqrt{W_{x^n}} = \bigotimes_{i=1}^n \sqrt{W_{x_i}}$. -/
theorem IsCQChannel.sqrt_cqChannelExtend {X B : Type*} [Fintype B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x : Fin n → X) :
    CFC.sqrt (cqChannelExtend W n x) =
      Matrix.piKronecker (fun i : Fin n ↦ CFC.sqrt (W (x i))) := by
  let p : Fin n → B → ℝ := fun i ↦ (hW.apply (x i)).isHermitian.eigenvalues
  let U_i : Fin n → Matrix B B ℂ := fun i ↦
    (((hW.apply (x i)).isHermitian.eigenvectorUnitary : unitaryGroup B ℂ) : Matrix B B ℂ)
  have hp_nn (i : Fin n) (b : B) : 0 ≤ p i b := (hW.apply (x i)).posSemidef.eigenvalues_nonneg b
  have hsqrt_ext : CFC.sqrt (cqChannelExtend W n x) =
      cfc Real.sqrt (cqChannelExtend W n x) := by
    rw [CFC.sqrt_eq_real_sqrt _ (hW.isDensityMatrix_cqChannelExtend n x).posSemidef.nonneg,
      cfcₙ_eq_cfc]
  rw [hsqrt_ext, cfc_cqChannelExtend_eq_unitary_conj hW n x Real.sqrt]
  have hdiag_sqrt :
      Matrix.diagonal (fun σ : Fin n → B ↦ ((Real.sqrt (prodProb p σ) : ℝ) : ℂ)) =
        Matrix.piKronecker (fun i : Fin n ↦
          Matrix.diagonal (fun b : B ↦ ((Real.sqrt (p i b) : ℝ) : ℂ))) := by
    rw [piKronecker_diagonal_real]
    congr 1; funext σ
    rw [prodProb_def, prodProb_def, Real.sqrt_prod _ fun i _ ↦ hp_nn i (σ i)]
  change Matrix.piKronecker U_i *
      Matrix.diagonal (fun σ : Fin n → B ↦ ((Real.sqrt (prodProb p σ) : ℝ) : ℂ)) *
      (Matrix.piKronecker U_i)ᴴ = _
  rw [hdiag_sqrt, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul]
  congr 1; funext i
  have hWi := (hW.apply (x i)).isHermitian
  have hsqrt_i : CFC.sqrt (W (x i)) = cfc Real.sqrt (W (x i)) := by
    rw [CFC.sqrt_eq_real_sqrt _ (hW.apply (x i)).posSemidef.nonneg, cfcₙ_eq_cfc]
  rw [hsqrt_i, hWi.cfc_eq Real.sqrt, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The entropy-typical eigenvalue interval
$[2^{-S - \delta\sqrt{n}}, 2^{-S + \delta\sqrt{n}}]$. -/
def typicalInterval (S δ : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc ((2 : ℝ) ^ (-S - δ * Real.sqrt n)) ((2 : ℝ) ^ (-S + δ * Real.sqrt n))

/-- Definitional expansion of `typicalInterval`. -/
theorem typicalInterval_def (S δ : ℝ) (n : ℕ) :
    typicalInterval S δ n =
      Set.Icc ((2 : ℝ) ^ (-S - δ * Real.sqrt n)) ((2 : ℝ) ^ (-S + δ * Real.sqrt n)) := rfl

/-- Membership characterization for `typicalInterval`. -/
@[simp, grind =]
theorem mem_typicalInterval_iff {S δ : ℝ} {n : ℕ} {t : ℝ} :
    t ∈ typicalInterval S δ n ↔
      (2 : ℝ) ^ (-S - δ * Real.sqrt n) ≤ t ∧ t ≤ (2 : ℝ) ^ (-S + δ * Real.sqrt n) := Iff.rfl

/-- The **entropy-typical projector**
$\Pi_{x^n}^\delta = \{S(W_{x^n}) - \delta\sqrt{n} \le -\log_2 W_{x^n} \le
S(W_{x^n}) + \delta\sqrt{n}\}$ of $W_{x^n}$, defined via the continuous functional calculus as the
spectral projector of $W_{x^n}$ onto
$[2^{-S(W_{x^n}) - \delta\sqrt{n}}, 2^{-S(W_{x^n}) + \delta\sqrt{n}}]$. -/
def entropyTypicalProjector {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  cfc ((typicalInterval (cqChannelExtend W n x).vonNeumannEntropyTwo δ n).indicator 1)
    (cqChannelExtend W n x)

/-- Definitional expansion of `entropyTypicalProjector`. -/
theorem entropyTypicalProjector_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    entropyTypicalProjector W n δ x =
      cfc ((typicalInterval (cqChannelExtend W n x).vonNeumannEntropyTwo δ n).indicator 1)
        (cqChannelExtend W n x) := rfl

/-- A complex diagonal matrix with nonnegative real entries is positive semidefinite. -/
theorem posSemidef_diagonal_of_nonneg {m : Type*} [DecidableEq m]
    (d : m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i : m ↦ (d i : ℂ))).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ by change (0 : ℂ) ≤ (d i : ℂ); exact_mod_cast hd i

attribute [local instance] Classical.propDecidable in
/-- For a diagonal matrix with nonnegative real entries $d(i) \ge 0$, `CFC.sqrt` is the diagonal
matrix with entries $\sqrt{d(i)}$. -/
theorem cfc_sqrt_diagonal_of_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal (fun i : m ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i : m ↦ (Real.sqrt (d i) : ℂ)) := by
  rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_diagonal_of_nonneg d hd).nonneg,
    cfcₙ_eq_cfc, cfc_diagonal_real]

/-- For a diagonal channel $x \mapsto \mathrm{diag}(p(x, \cdot))$, its $n$-fold memoryless
extension is the diagonal matrix of product probabilities `prodProb`. -/
theorem cqChannelExtend_diagonal_eq {X Y : Type*} [DecidableEq Y]
    (p : X → Y → ℝ) (n : ℕ) (x : Fin n → X) :
    cqChannelExtend (fun x ↦ Matrix.diagonal (fun y : Y ↦ (p x y : ℂ))) n x =
      Matrix.diagonal (fun σ : Fin n → Y ↦ ((prodProb (fun i ↦ p (x i)) σ : ℝ) : ℂ)) :=
  piKronecker_diagonal_real (fun i ↦ p (x i))

/-- For a diagonal channel $x \mapsto \mathrm{diag}(p(x, \cdot))$, the entropy-typical projector
$\Pi_{x^n}^\delta$ is the diagonal $\{0, 1\}$-matrix indicating membership of the product
probability $\prod_{i=1}^n p(x_i, \sigma_i)$ in `typicalInterval`. -/
theorem entropyTypicalProjector_diagonal_eq {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : X → Y → ℝ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    entropyTypicalProjector (fun x ↦ Matrix.diagonal (fun y : Y ↦ (p x y : ℂ))) n δ x =
      Matrix.diagonal (fun σ : Fin n → Y ↦
        (((typicalInterval
            (cqChannelExtend
              (fun x ↦ Matrix.diagonal (fun y : Y ↦ (p x y : ℂ))) n x).vonNeumannEntropyTwo
            δ n).indicator (1 : ℝ → ℝ) (prodProb (fun i ↦ p (x i)) σ) : ℝ) : ℂ)) := by
  rw [entropyTypicalProjector_def]
  conv_lhs => enter [2]; rw [cqChannelExtend_diagonal_eq]
  rw [cfc_diagonal_real]

/-- The **truncated state** $\widetilde{W}_{x^n} = \Pi_{x^n}^\delta W_{x^n} \Pi_{x^n}^\delta$. -/
def truncatedState {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  entropyTypicalProjector W n δ x * cqChannelExtend W n x * entropyTypicalProjector W n δ x

/-- Definitional expansion of `truncatedState`. -/
theorem truncatedState_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    truncatedState W n δ x =
      entropyTypicalProjector W n δ x * cqChannelExtend W n x *
        entropyTypicalProjector W n δ x := rfl

private lemma indicator_one_nonneg (Ω : Set ℝ) (t : ℝ) : 0 ≤ Ω.indicator (1 : ℝ → ℝ) t := by
  by_cases ht : t ∈ Ω <;> simp [ht]

private lemma indicator_one_le_one (Ω : Set ℝ) (t : ℝ) : Ω.indicator (1 : ℝ → ℝ) t ≤ 1 := by
  by_cases ht : t ∈ Ω <;> simp [ht]

private lemma indicator_one_mul_self (Ω : Set ℝ) (t : ℝ) :
    Ω.indicator (1 : ℝ → ℝ) t * Ω.indicator (1 : ℝ → ℝ) t = Ω.indicator (1 : ℝ → ℝ) t := by
  by_cases ht : t ∈ Ω <;> simp [ht]

/-- The entropy-typical projector $\Pi_{x^n}^\delta$ is positive semidefinite. -/
theorem posSemidef_entropyTypicalProjector {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    (entropyTypicalProjector W n δ x).PosSemidef :=
  Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ indicator_one_nonneg _ t

/-- The entropy-typical projector $\Pi_{x^n}^\delta$ is Hermitian. -/
theorem isHermitian_entropyTypicalProjector {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    (entropyTypicalProjector W n δ x).IsHermitian :=
  (posSemidef_entropyTypicalProjector W n δ x).isHermitian

/-- Idempotency of the entropy-typical projector: $(\Pi_{x^n}^\delta)^2 = \Pi_{x^n}^\delta$. -/
@[simp]
theorem entropyTypicalProjector_mul_self {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    entropyTypicalProjector W n δ x * entropyTypicalProjector W n δ x =
      entropyTypicalProjector W n δ x := by
  rw [entropyTypicalProjector_def]
  set ρ := cqChannelExtend W n x
  set ind := (typicalInterval ρ.vonNeumannEntropyTwo δ n).indicator (1 : ℝ → ℝ)
  rw [← cfc_mul ind ind ρ (ρ.finite_real_spectrum.continuousOn ind)
    (ρ.finite_real_spectrum.continuousOn ind)]
  exact cfc_congr fun t _ ↦ indicator_one_mul_self _ t

/-- The complementary projector $1 - \Pi_{x^n}^\delta$ is positive semidefinite
($\Pi_{x^n}^\delta \le 1$). -/
theorem one_sub_entropyTypicalProjector_posSemidef {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    (1 - entropyTypicalProjector W n δ x).PosSemidef := by
  set ρ := cqChannelExtend W n x
  have hρ := (hW.isDensityMatrix_cqChannelExtend n x).isHermitian
  set ind := (typicalInterval ρ.vonNeumannEntropyTwo δ n).indicator (1 : ℝ → ℝ)
  have hsub : 1 - entropyTypicalProjector W n δ x = cfc (fun t : ℝ ↦ 1 - ind t) ρ := by
    rw [entropyTypicalProjector_def, ← cfc_const_one ℝ ρ hρ.isSelfAdjoint,
      ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) ind ρ
        (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)]
  rw [hsub]
  exact Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ sub_nonneg.mpr (indicator_one_le_one _ t)

/-- The output state $W_{x^n}$ commutes with its entropy-typical projector $\Pi_{x^n}^\delta$. -/
theorem IsCQChannel.commute_cqChannelExtend_entropyTypicalProjector {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ)
    (x : Fin n → X) :
    Commute (cqChannelExtend W n x) (entropyTypicalProjector W n δ x) := by
  have hρ := (hW.isDensityMatrix_cqChannelExtend n x).isHermitian
  rw [Commute, SemiconjBy, entropyTypicalProjector_def, hρ.mul_cfc, hρ.cfc_mul]
  exact cfc_congr fun t _ ↦ mul_comm t _

/-- Because $\Pi_{x^n}^\delta$ commutes with $W_{x^n}$ and is idempotent, the truncated state
equals $W_{x^n} \Pi_{x^n}^\delta = \Pi_{x^n}^\delta W_{x^n}$. -/
theorem IsCQChannel.truncatedState_eq_mul {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    truncatedState W n δ x = cqChannelExtend W n x * entropyTypicalProjector W n δ x := by
  rw [truncatedState_def, ← (hW.commute_cqChannelExtend_entropyTypicalProjector n δ x).eq,
    Matrix.mul_assoc, entropyTypicalProjector_mul_self]

/-- Functional calculus representation of the truncated state $\widetilde{W}_{x^n}$. -/
theorem IsCQChannel.truncatedState_eq_cfc {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    truncatedState W n δ x =
      cfc (fun t : ℝ ↦ t *
        (typicalInterval (cqChannelExtend W n x).vonNeumannEntropyTwo δ n).indicator 1 t)
        (cqChannelExtend W n x) := by
  rw [hW.truncatedState_eq_mul, entropyTypicalProjector_def,
    (hW.isDensityMatrix_cqChannelExtend n x).isHermitian.mul_cfc]

/-- The truncated state $\widetilde{W}_{x^n}$ is positive semidefinite. -/
theorem IsCQChannel.posSemidef_truncatedState {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    (truncatedState W n δ x).PosSemidef := by
  rw [hW.truncatedState_eq_cfc]
  refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
  by_cases ht : t ∈ typicalInterval (cqChannelExtend W n x).vonNeumannEntropyTwo δ n
  · have hlo : 0 ≤ t := (Real.rpow_pos_of_pos two_pos _).le.trans (mem_typicalInterval_iff.mp ht).1
    simp [Set.indicator_of_mem ht, hlo]
  · simp [Set.indicator_of_notMem ht]

/-- The truncated state $\widetilde{W}_{x^n}$ is Hermitian. -/
theorem IsCQChannel.isHermitian_truncatedState {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    (truncatedState W n δ x).IsHermitian :=
  (hW.posSemidef_truncatedState n δ x).isHermitian

/-- **Section II, Equation (1)**: the truncated state is dominated by the
full output state in the Loewner order, $\widetilde{W}_{x^n} \le W_{x^n}$. -/
theorem IsCQChannel.truncatedState_le_cqChannelExtend {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    (cqChannelExtend W n x - truncatedState W n δ x).PosSemidef := by
  set ρ := cqChannelExtend W n x
  have hρ := hW.isDensityMatrix_cqChannelExtend n x
  set ind := (typicalInterval ρ.vonNeumannEntropyTwo δ n).indicator (1 : ℝ → ℝ)
  have hdiff : ρ - truncatedState W n δ x = cfc (fun t : ℝ ↦ t - t * ind t) ρ := by
    rw [hW.truncatedState_eq_cfc]
    conv_lhs => enter [1]; rw [← cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
    rw [← cfc_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ t * ind t) ρ
      (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)]
  rw [hdiff]
  refine Matrix.posSemidef_cfc_of_nonneg fun t ht ↦ ?_
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨σ, rfl⟩ := ht
  have hnn : 0 ≤ hρ.isHermitian.eigenvalues σ := hρ.posSemidef.eigenvalues_nonneg σ
  have hle : ind (hρ.isHermitian.eigenvalues σ) ≤ 1 := indicator_one_le_one _ _
  nlinarith

/-- **Section II, Equation (2)**: for
$0 < \delta \le \sqrt{n} \log_2 |B|$,
$$\mathrm{Tr}(W_{x^n} \Pi_{x^n}^\delta) \ge 1 - 2 \exp_2(-\delta^2 / (36 K(|B|))).$$ -/
theorem IsCQChannel.re_trace_mul_entropyTypicalProjector_ge {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (x : Fin n → X) :
    1 - typicalityError (Fintype.card B) δ ≤
      RCLike.re (cqChannelExtend W n x * entropyTypicalProjector W n δ x).trace := by
  classical
  let p : Fin n → B → ℝ := fun i ↦ (hW.apply (x i)).isHermitian.eigenvalues
  have hp_nn (i : Fin n) (b : B) : 0 ≤ p i b := (hW.apply (x i)).posSemidef.eigenvalues_nonneg b
  have hp_sum (i : Fin n) : ∑ b : B, p i b = 1 := by
    have htr := (hW.apply (x i)).re_trace
    rw [(hW.apply (x i)).isHermitian.trace_eq_sum_eigenvalues, map_sum] at htr
    simpa [p] using htr
  have hS : (cqChannelExtend W n x).vonNeumannEntropyTwo = ∑ i : Fin n, vecEntropy2 (p i) := by
    rw [hW.vonNeumannEntropyTwo_cqChannelExtend]
    exact Finset.sum_congr rfl fun i _ ↦
      vonNeumannEntropyTwo_eq_vecEntropy2_eigenvalues (hW.apply (x i)).isHermitian
  rw [← hW.truncatedState_eq_mul, hW.truncatedState_eq_cfc,
    trace_cfc_cqChannelExtend hW n x, map_sum]
  have hsum_eq :
      (∑ σ : Fin n → B,
          RCLike.re
            ((prodProb p σ *
              (typicalInterval (cqChannelExtend W n x).vonNeumannEntropyTwo δ n).indicator 1
                (prodProb p σ) : ℝ) : ℂ)) =
        ∑ σ ∈ Finset.univ.filter (fun y : Fin n → B ↦
            (2 : ℝ) ^ (-(∑ i : Fin n, vecEntropy2 (p i)) - δ * Real.sqrt n) ≤ prodProb p y ∧
            prodProb p y ≤ (2 : ℝ) ^ (-(∑ i : Fin n, vecEntropy2 (p i)) + δ * Real.sqrt n)),
          prodProb p σ := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : prodProb p σ ∈ typicalInterval (∑ i : Fin n, vecEntropy2 (p i)) δ n
    · simp [mem_typicalInterval_iff.mp h]
    · simp [show ¬ ((2 : ℝ) ^ (-(∑ i : Fin n, vecEntropy2 (p i)) -
        δ * Real.sqrt n) ≤ prodProb p σ ∧ prodProb p σ ≤
        (2 : ℝ) ^ (-(∑ i : Fin n, vecEntropy2 (p i)) + δ * Real.sqrt n)) from
        fun h' ↦ h (mem_typicalInterval_iff.mpr h')]
  change 1 - typicalityError (Fintype.card B) δ ≤
    ∑ σ : Fin n → B,
      RCLike.re
        ((prodProb p σ *
          (typicalInterval (cqChannelExtend W n x).vonNeumannEntropyTwo δ n).indicator 1
            (prodProb p σ) : ℝ) : ℂ)
  rw [hsum_eq]
  exact one_sub_typicalityError_le_sum_prodProb_typical hp_nn hp_sum hδ_pos hδ_le

/-- **Section II, Equation (3), lower bound**:
$$2^{-S(W_{x^n}) - \delta\sqrt{n}} \Pi_{x^n}^\delta \le \widetilde{W}_{x^n}.$$ -/
theorem IsCQChannel.smul_entropyTypicalProjector_le_truncatedState {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ)
    (x : Fin n → X) :
    (truncatedState W n δ x -
      (2 : ℝ) ^ (-(cqChannelExtend W n x).vonNeumannEntropyTwo - δ * Real.sqrt n) •
        entropyTypicalProjector W n δ x).PosSemidef := by
  set ρ := cqChannelExtend W n x
  set S := ρ.vonNeumannEntropyTwo
  set c_lo : ℝ := (2 : ℝ) ^ (-S - δ * Real.sqrt n)
  set ind := (typicalInterval S δ n).indicator (1 : ℝ → ℝ)
  have hdiff : truncatedState W n δ x - c_lo • entropyTypicalProjector W n δ x =
      cfc (fun t : ℝ ↦ t * ind t - c_lo * ind t) ρ := by
    rw [hW.truncatedState_eq_cfc, entropyTypicalProjector_def,
      ← cfc_smul c_lo ind ρ (ρ.finite_real_spectrum.continuousOn _),
      ← cfc_sub (fun t : ℝ ↦ t * ind t) (fun t : ℝ ↦ c_lo • ind t) ρ
        (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)]
    rfl
  rw [hdiff]
  refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
  by_cases ht : t ∈ typicalInterval S δ n
  · dsimp [ind]
    rw [Set.indicator_of_mem ht, Pi.one_apply, mul_one, mul_one, sub_nonneg]
    exact (mem_typicalInterval_iff.mp ht).1
  · simp [ind, Set.indicator_of_notMem ht]

/-- **Section II, Equation (3), upper bound**:
$$\widetilde{W}_{x^n} \le 2^{-S(W_{x^n}) + \delta\sqrt{n}} \Pi_{x^n}^\delta.$$ -/
theorem IsCQChannel.truncatedState_le_smul_entropyTypicalProjector {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ)
    (x : Fin n → X) :
    ((2 : ℝ) ^ (-(cqChannelExtend W n x).vonNeumannEntropyTwo + δ * Real.sqrt n) •
        entropyTypicalProjector W n δ x -
      truncatedState W n δ x).PosSemidef := by
  set ρ := cqChannelExtend W n x
  set S := ρ.vonNeumannEntropyTwo
  set c_hi : ℝ := (2 : ℝ) ^ (-S + δ * Real.sqrt n)
  set ind := (typicalInterval S δ n).indicator (1 : ℝ → ℝ)
  have hdiff : c_hi • entropyTypicalProjector W n δ x - truncatedState W n δ x =
      cfc (fun t : ℝ ↦ c_hi * ind t - t * ind t) ρ := by
    rw [hW.truncatedState_eq_cfc, entropyTypicalProjector_def,
      ← cfc_smul c_hi ind ρ (ρ.finite_real_spectrum.continuousOn _),
      ← cfc_sub (fun t : ℝ ↦ c_hi • ind t) (fun t : ℝ ↦ t * ind t) ρ
        (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)]
    rfl
  rw [hdiff]
  refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
  by_cases ht : t ∈ typicalInterval S δ n
  · dsimp [ind]
    rw [Set.indicator_of_mem ht, Pi.one_apply, mul_one, mul_one, sub_nonneg]
    exact (mem_typicalInterval_iff.mp ht).2
  · simp [ind, Set.indicator_of_notMem ht]

/-! ### 2. Definition I.2, Simultaneous Codes, Capacities & Minkowski Dimension -/

/-- The entropy-typical projector $\Pi_{x^n}^\delta$ of a cq-channel is a quantum effect
($0 \le \Pi_{x^n}^\delta \le \mathbf{1}$). -/
theorem IsCQChannel.isEffect_entropyTypicalProjector {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (δ : ℝ)
    (x : Fin n → X) :
    (entropyTypicalProjector W n δ x).PosSemidef ∧
      (1 - entropyTypicalProjector W n δ x).PosSemidef :=
  ⟨posSemidef_entropyTypicalProjector W n δ x,
   one_sub_entropyTypicalProjector_posSemidef hW n δ x⟩

/-- **Deterministic identification (DI) code** (Section I, Definition I.2): an
$(n, N, \lambda_1, \lambda_2)$-DI code for a classical-quantum channel $W : X \to \mathcal{S}(B)$
consists of $N$ codewords $u_j \in X^n$ and quantum effects $0 \le E_j \le \mathbf{1}$ on $B^n$
satisfying $\mathrm{Tr}(W_{u_j}^n E_j) \ge 1 - \lambda_1$ and
$\mathrm{Tr}(W_{u_j}^n E_k) \le \lambda_2$ for all $j \ne k$. -/
@[ext]
structure DICode {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n N : ℕ) (lam₁ lam₂ : ℝ) where
  /-- Codewords $u_j \in X^n$ for $j \in [N]$. -/
  u : Fin N → Fin n → X
  /-- Decoding quantum effects $E_j$ on $B^n$ for $j \in [N]$. -/
  E : Fin N → Matrix (Fin n → B) (Fin n → B) ℂ
  /-- Each decoder $E_j$ is a valid quantum effect $0 \le E_j \le \mathbf{1}$. -/
  effect : ∀ j, (E j).PosSemidef ∧ (1 - E j).PosSemidef
  /-- Type I (missed-identification) error bound $\mathrm{Tr}(W_{u_j}^n E_j) \ge 1 - \lambda_1$. -/
  typeI_le : ∀ j, 1 - lam₁ ≤ RCLike.re (cqChannelExtend W n (u j) * E j).trace
  /-- Type II (false-identification) error bound $\mathrm{Tr}(W_{u_j}^n E_k) \le \lambda_2$ for
  $j \ne k$. -/
  typeII_le : ∀ j k, j ≠ k → RCLike.re (cqChannelExtend W n (u j) * E k).trace ≤ lam₂

/-- The maximum number $N_{\mathrm{DI}}(n, \lambda_1, \lambda_2)$ of identifiable messages for an
$(n, N, \lambda_1, \lambda_2)$-DI code over $W$. -/
def maxDICodeSize {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) : ℕ :=
  sSup {N : ℕ | Nonempty (DICode W n N lam₁ lam₂)}

/-- Definitional expansion of `maxDICodeSize`. -/
theorem maxDICodeSize_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) :
    maxDICodeSize W n lam₁ lam₂ = sSup {N : ℕ | Nonempty (DICode W n N lam₁ lam₂)} := rfl

/-- Any coarse-graining $\sum_{m \in S} D_m$ of a POVM $D$ is a quantum effect. -/
theorem isEffect_sum_of_isPOVM {M m : Type*} [Fintype M] [DecidableEq m]
    {D : M → Matrix m m ℂ} (hD : QuantumInformation.IsPOVM D) (S : Finset M) :
    (∑ y ∈ S, D y).PosSemidef ∧ (1 - ∑ y ∈ S, D y).PosSemidef := by
  classical
  have ⟨hpos, hsum⟩ := QuantumInformation.isPOVM_iff.mp hD
  refine ⟨posSemidef_sum S fun y _ ↦ hpos y, ?_⟩
  have hcomp : 1 - ∑ y ∈ S, D y = ∑ y ∈ Finset.univ \ S, D y := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ S), hsum]
  rw [hcomp]
  exact posSemidef_sum (Finset.univ \ S) fun y _ ↦ hpos y

/-- **Simultaneous deterministic identification (DI) code** (Section I): an
$(n, N, \lambda_1, \lambda_2)$-DI code whose decoding effects $E_j$ are all obtained by
coarse-graining a single fixed POVM $(D_m)_{m \in \mathcal{M}}$ on $B^n$ as
$E_j = \sum_{m \in \mathcal{M}_j} D_m$. -/
@[ext]
structure SimultaneousDICode {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n N : ℕ) (lam₁ lam₂ : ℝ) extends DICode W n N lam₁ lam₂ where
  /-- Number of outcomes $|\mathcal{M}|$ of the shared POVM. -/
  numOutcomes : ℕ
  /-- Shared POVM $(D_m)_{m \in [\mathrm{numOutcomes}]}$ on $B^n$. -/
  D : Fin numOutcomes → Matrix (Fin n → B) (Fin n → B) ℂ
  /-- `D` is a valid POVM. -/
  povm : QuantumInformation.IsPOVM D
  /-- Coarse-graining subset $\mathcal{M}_j \subseteq [\mathrm{numOutcomes}]$ for each
  message $j$. -/
  coarseGrain : Fin N → Finset (Fin numOutcomes)
  /-- Each decoding effect $E_j$ is the coarse-grained sum $\sum_{m \in \mathcal{M}_j} D_m$. -/
  E_eq : ∀ j, E j = ∑ m ∈ coarseGrain j, D m

/-- The maximum number $N_{\mathrm{DI}}^{\mathrm{sim}}(n, \lambda_1, \lambda_2)$ of identifiable
messages for a simultaneous $(n, N, \lambda_1, \lambda_2)$-DI code over $W$. -/
def maxSimDICodeSize {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) : ℕ :=
  sSup {N : ℕ | Nonempty (SimultaneousDICode W n N lam₁ lam₂)}

/-- Definitional expansion of `maxSimDICodeSize`. -/
theorem maxSimDICodeSize_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) (n : ℕ) (lam₁ lam₂ : ℝ) :
    maxSimDICodeSize W n lam₁ lam₂ =
      sSup {N : ℕ | Nonempty (SimultaneousDICode W n N lam₁ lam₂)} := rfl

/-- The set of single-letter output quantum states $\widetilde{\mathcal{X}} = W(\mathcal{X})$. -/
def outputStateSet {X B : Type*} (W : X → Matrix B B ℂ) : Set (Matrix B B ℂ) :=
  Set.range W

/-- Definitional expansion of `outputStateSet`. -/
theorem outputStateSet_def {X B : Type*} (W : X → Matrix B B ℂ) :
    outputStateSet W = Set.range W := rfl

/-- Membership characterization for `outputStateSet`. -/
@[simp, grind =]
theorem mem_outputStateSet_iff {X B : Type*} {W : X → Matrix B B ℂ} {σ : Matrix B B ℂ} :
    σ ∈ outputStateSet W ↔ ∃ x : X, W x = σ := Iff.rfl

/-- The square-root output state space
$\sqrt{\widetilde{\mathcal{X}}} = \{\sqrt{\sigma} : \sigma \in \widetilde{\mathcal{X}}\}$. -/
def sqrtOutputStateSet {X B : Type*} [Fintype B] [DecidableEq B] (W : X → Matrix B B ℂ) :
    Set (Matrix B B ℂ) :=
  (fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' outputStateSet W

/-- Definitional expansion of `sqrtOutputStateSet`. -/
theorem sqrtOutputStateSet_def {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) :
    sqrtOutputStateSet W = (fun σ : Matrix B B ℂ ↦ CFC.sqrt σ) '' outputStateSet W := rfl

/-- Range characterization of `sqrtOutputStateSet`:
$\sqrt{\widetilde{\mathcal{X}}} = \{\sqrt{W_x} : x \in \mathcal{X}\}$. -/
theorem sqrtOutputStateSet_eq_range {X B : Type*} [Fintype B] [DecidableEq B]
    (W : X → Matrix B B ℂ) :
    sqrtOutputStateSet W = Set.range (fun x : X ↦ CFC.sqrt (W x)) := by
  rw [sqrtOutputStateSet_def, outputStateSet_def, ← Set.range_comp]; rfl

/-- Membership characterization for `sqrtOutputStateSet`. -/
@[simp, grind =]
theorem mem_sqrtOutputStateSet_iff {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} {A : Matrix B B ℂ} :
    A ∈ sqrtOutputStateSet W ↔ ∃ x : X, CFC.sqrt (W x) = A := by
  rw [sqrtOutputStateSet_eq_range, Set.mem_range]

/-- For every density matrix $\rho$, $\|\sqrt{\rho}\|_2 = 1$ in the Frobenius norm. -/
theorem frobenius_norm_sqrt_of_isDensityMatrix {B : Type*} [Fintype B] [DecidableEq B]
    {ρ : Matrix B B ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖CFC.sqrt ρ‖ = 1 := by
  have hsqrt_pos : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsq : ‖CFC.sqrt ρ‖ ^ 2 = 1 := by
    rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      hsqrt_pos.isHermitian.eq, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, hρ.re_trace]
  nlinarith [norm_nonneg (CFC.sqrt ρ)]

/-- The square-root output state space $\sqrt{\widetilde{\mathcal{X}}}$ of any cq-channel is
metrically bounded in the Frobenius norm. -/
theorem IsCQChannel.isBounded_sqrtOutputStateSet {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) :
    Bornology.IsBounded (sqrtOutputStateSet W) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Matrix B B ℂ)).mpr ⟨1, ?_⟩
  intro A hA
  obtain ⟨x, rfl⟩ := mem_sqrtOutputStateSet_iff.mp hA
  rw [Metric.mem_closedBall, dist_zero_right, frobenius_norm_sqrt_of_isDensityMatrix (hW.apply x)]

end Papers.arxiv_2504_20991
