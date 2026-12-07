module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2501_18236.SemanticSecurity

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Papers.arxiv_2501_18236.AuxiliaryResults
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Wireless MIMO RIS System Model and RIS-Assisted Wiretap Channel

This module formalizes the wireless multiple-input multiple-output (MIMO) reconfigurable
intelligent surface (RIS) communication model with spatial separation and orthogonal combiners
(SSOC), the discrete-time memoryless multi-eavesdropper RIS-assisted wiretap channel
$T_{\mathrm{RIS}}$, and the i.i.d. random wiretap codebook ensemble and block-channel divergence
tensorization bridges from `arXiv:2501.18236v1` under standard Lean axioms.

## Source correspondence

In `arXiv:2501.18236v1`:
- `sections/3-System_Model.tex:2-65`, Subsection 3.1, Eqs. (5)–(9):
  `effectiveRISMatrix`, `bobReceivedSignal`, `eveReceivedSignal`,
  `bobReceivedSignal_eq_ssoc`, `combinerExtract`, `directLinkGain`, `risLinkGain`,
  `combinerExtract_bobReceivedSignal_direct`, `combinerExtract_bobReceivedSignal_ris`,
  `combinerExtract_bobReceivedSignal_ssoc`, `combiner_isotropic_covariance_orthog`,
  `exists_nondegenerate_wireless_ssoc`.
- `sections/3-System_Model.tex:70-98`, Subsection 3.2 ($T_{\mathrm{RIS}}$ and Eq. (10)):
  `RISWiretapChannel`, `RISWiretapChannel.bobKernel`, `RISWiretapChannel.bobKernel_apply_prod`,
  `RISWiretapChannel.toWiretapChannel`, `RISWiretapChannel.bobMarginal`,
  `RISWiretapChannel.eveMarginal`, `blockMeasure`, `memorylessKernel_comp_blockMeasure`,
  `RISWiretapChannel.memorylessKernel_bob_comp_blockMeasure`,
  `RISWiretapChannel.memorylessKernel_eve_comp_blockMeasure`, `risEveCondOutput`,
  `exists_nondegenerate_risWiretapChannel`.
- Random codebook ensemble and memoryless block-channel tensorization infrastructure:
  `codebookEnc`, `randomCodebookMeasure`, `iIndepFun_codewords`,
  `map_codeword_randomCodebookMeasure`, `indepFun_codewords_of_ne`,
  `map_codeword_pair_randomCodebookMeasure`, `blockJointEquiv`, `map_blockJointEquiv_compProd`,
  `map_blockJointEquiv_prod`, `ac_block_compProd`, `ae_memorylessKernel_ac`,
  `hellingerIntegral_block_compProd`, `renyiDiv_block_compProd`, `mutualInfo_block_compProd`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix ProbabilityTheory

namespace Papers.arxiv_2501_18236

/-! ### Wireless MIMO RIS communication model with spatial separation and orthogonal combiners -/

section WirelessModel

/-- Effective RIS-assisted MIMO channel matrix $\mathbf{H}_{AB} +
\mathbf{H}_{RB} \mathrm{diag}(\boldsymbol{\theta}) \mathbf{H}_{AR}$. -/
noncomputable def effectiveRISMatrix {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ)
    (θ : Fin N → ℂ) (H_AR : Matrix (Fin N) (Fin N_t) ℂ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  H_AB + H_RB * Matrix.diagonal θ * H_AR
/-- Definitional unfolding of `effectiveRISMatrix`. -/
theorem effectiveRISMatrix_def {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ)
    (θ : Fin N → ℂ) (H_AR : Matrix (Fin N) (Fin N_t) ℂ) :
    effectiveRISMatrix H_AB H_RB θ H_AR = H_AB + H_RB * Matrix.diagonal θ * H_AR := by rfl
/-- Entrywise evaluation of `effectiveRISMatrix`. -/
@[simp] theorem effectiveRISMatrix_apply {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ)
    (θ : Fin N → ℂ) (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (i : Fin N_r) (k : Fin N_t) :
    effectiveRISMatrix H_AB H_RB θ H_AR i k =
      H_AB i k + (H_RB * Matrix.diagonal θ * H_AR) i k := by rfl

/-- Single-channel-use received vector at Bob
$Y = (\mathbf{H}_{AB} + \mathbf{H}_{RB}\boldsymbol{\theta}\mathbf{H}_{AR})
(\mathbf{p}_1 X_1 + \mathbf{p}_2 X_2) + E_{AB}$. -/
noncomputable def bobReceivedSignal {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ)
    (E_AB : Fin N_r → ℂ) : Fin N_r → ℂ :=
  effectiveRISMatrix H_AB H_RB θ H_AR *ᵥ (X₁ • p₁ + X₂ • p₂) + E_AB
/-- Definitional unfolding of `bobReceivedSignal`. -/
theorem bobReceivedSignal_def {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ) (E_AB : Fin N_r → ℂ) :
    bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB =
      effectiveRISMatrix H_AB H_RB θ H_AR *ᵥ (X₁ • p₁ + X₂ • p₂) + E_AB := by rfl
/-- Coordinatewise evaluation of `bobReceivedSignal`. -/
@[simp] theorem bobReceivedSignal_apply {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ)
    (E_AB : Fin N_r → ℂ) (i : Fin N_r) :
    bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB i =
      (effectiveRISMatrix H_AB H_RB θ H_AR *ᵥ (X₁ • p₁ + X₂ • p₂)) i + E_AB i := by rfl

/-- Single-channel-use received vector at an eavesdropper
$Z_j = (\mathbf{H}_{AE_j} + \mathbf{H}_{RE_j}\boldsymbol{\theta}\mathbf{H}_{AR})
(\mathbf{p}_1 X_1 + \mathbf{p}_2 X_2) + E_{AE_j}$. -/
noncomputable def eveReceivedSignal {N_r N_t N : ℕ}
    (H_AEj : Matrix (Fin N_r) (Fin N_t) ℂ) (H_REj : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ)
    (E_AEj : Fin N_r → ℂ) : Fin N_r → ℂ :=
  effectiveRISMatrix H_AEj H_REj θ H_AR *ᵥ (X₁ • p₁ + X₂ • p₂) + E_AEj
/-- Definitional unfolding of `eveReceivedSignal`. -/
theorem eveReceivedSignal_def {N_r N_t N : ℕ}
    (H_AEj : Matrix (Fin N_r) (Fin N_t) ℂ) (H_REj : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ)
    (E_AEj : Fin N_r → ℂ) :
    eveReceivedSignal H_AEj H_REj θ H_AR p₁ p₂ X₁ X₂ E_AEj =
      effectiveRISMatrix H_AEj H_REj θ H_AR *ᵥ (X₁ • p₁ + X₂ • p₂) + E_AEj := by rfl
/-- Coordinatewise evaluation of `eveReceivedSignal`. -/
@[simp] theorem eveReceivedSignal_apply {N_r N_t N : ℕ}
    (H_AEj : Matrix (Fin N_r) (Fin N_t) ℂ) (H_REj : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ)
    (E_AEj : Fin N_r → ℂ) (i : Fin N_r) :
    eveReceivedSignal H_AEj H_REj θ H_AR p₁ p₂ X₁ X₂ E_AEj i =
      (effectiveRISMatrix H_AEj H_REj θ H_AR *ᵥ (X₁ • p₁ + X₂ • p₂)) i + E_AEj i := by rfl

/-- Under precoder null-space isolation
$\mathbf{H}_{RB}\boldsymbol{\theta}\mathbf{H}_{AR}\mathbf{p}_1 = 0$ and
$\mathbf{H}_{AB}\mathbf{p}_2 = 0$, Bob's received vector simplifies to the sum of the direct
stream, the RIS-assisted stream, and additive noise. -/
theorem bobReceivedSignal_eq_ssoc {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (X₁ X₂ : ℂ) (E_AB : Fin N_r → ℂ)
    (h_p₁ : (H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₁ = 0) (h_p₂ : H_AB *ᵥ p₂ = 0) :
    bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB =
      X₁ • (H_AB *ᵥ p₁) + X₂ • ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂) + E_AB := by
  rw [bobReceivedSignal_def, effectiveRISMatrix_def, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, h_p₁, h_p₂, smul_zero, smul_zero, add_zero, zero_add]

/-- Linear receive combiner extraction $\mathbf{v}^H \mathbf{y}$ over $\mathbb{C}^{N_r}$. -/
noncomputable def combinerExtract {N_r : ℕ} (v y : Fin N_r → ℂ) : ℂ := star v ⬝ᵥ y
/-- Definitional unfolding of `combinerExtract`. -/
theorem combinerExtract_def {N_r : ℕ} :
    combinerExtract (N_r := N_r) = fun v y ↦ star v ⬝ᵥ y := by rfl
/-- Evaluation of `combinerExtract` as the Hermitian dot product `star v ⬝ᵥ y`. -/
@[simp] theorem combinerExtract_apply {N_r : ℕ} (v y : Fin N_r → ℂ) :
    combinerExtract v y = star v ⬝ᵥ y := by rfl

/-- Scalar direct-link gain $\alpha_{AB,1} = \mathbf{v}_1^H \mathbf{H}_{AB} \mathbf{p}_1$. -/
noncomputable def directLinkGain {N_r N_t : ℕ}
    (v₁ : Fin N_r → ℂ) (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (p₁ : Fin N_t → ℂ) : ℂ :=
  star v₁ ⬝ᵥ (H_AB *ᵥ p₁)
/-- Definitional unfolding of `directLinkGain`. -/
theorem directLinkGain_def {N_r N_t : ℕ} :
    directLinkGain (N_r := N_r) (N_t := N_t) = fun v₁ H_AB p₁ ↦ star v₁ ⬝ᵥ (H_AB *ᵥ p₁) := by rfl
/-- Evaluation of `directLinkGain`. -/
@[simp] theorem directLinkGain_apply {N_r N_t : ℕ}
    (v₁ : Fin N_r → ℂ) (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (p₁ : Fin N_t → ℂ) :
    directLinkGain v₁ H_AB p₁ = star v₁ ⬝ᵥ (H_AB *ᵥ p₁) := by rfl

/-- Scalar RIS-assisted link gain $\alpha_{AB,2}^{(\boldsymbol{\theta})} =
\mathbf{v}_2^H \mathbf{H}_{RB} \boldsymbol{\theta} \mathbf{H}_{AR} \mathbf{p}_2$. -/
noncomputable def risLinkGain {N_r N_t N : ℕ}
    (v₂ : Fin N_r → ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₂ : Fin N_t → ℂ) : ℂ :=
  star v₂ ⬝ᵥ ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂)
/-- Definitional unfolding of `risLinkGain`. -/
theorem risLinkGain_def {N_r N_t N : ℕ} :
    risLinkGain (N_r := N_r) (N_t := N_t) (N := N) =
      fun v₂ H_RB θ H_AR p₂ ↦ star v₂ ⬝ᵥ ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂) := by rfl
/-- Evaluation of `risLinkGain`. -/
@[simp] theorem risLinkGain_apply {N_r N_t N : ℕ}
    (v₂ : Fin N_r → ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₂ : Fin N_t → ℂ) :
    risLinkGain v₂ H_RB θ H_AR p₂ =
      star v₂ ⬝ᵥ ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂) := by rfl

/-- Direct-stream combiner extraction: under precoder null-space isolation and cross-nulling of the
RIS-assisted path by $\mathbf{v}_1$, Bob's first combiner output equals
$\alpha_{AB,1} X_1 + E_{AB,1}$. -/
theorem combinerExtract_bobReceivedSignal_direct {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (v₁ : Fin N_r → ℂ) (X₁ X₂ : ℂ)
    (E_AB : Fin N_r → ℂ) (h_p₁ : (H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₁ = 0)
    (h_p₂ : H_AB *ᵥ p₂ = 0) (h_v₁ : star v₁ ⬝ᵥ ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂) = 0) :
    combinerExtract v₁ (bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB) =
      directLinkGain v₁ H_AB p₁ * X₁ + combinerExtract v₁ E_AB := by
  rw [bobReceivedSignal_eq_ssoc H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB h_p₁ h_p₂,
    combinerExtract_apply, combinerExtract_apply, directLinkGain_apply, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul, h_v₁, smul_zero, add_zero, smul_eq_mul,
    mul_comm]
/-- RIS-stream combiner extraction: under precoder null-space isolation and cross-nulling of the
direct path by $\mathbf{v}_2$, Bob's second combiner output equals
$\alpha_{AB,2}^{(\boldsymbol{\theta})} X_2 + E_{AB,2}$. -/
theorem combinerExtract_bobReceivedSignal_ris {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (v₂ : Fin N_r → ℂ) (X₁ X₂ : ℂ)
    (E_AB : Fin N_r → ℂ) (h_p₁ : (H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₁ = 0)
    (h_p₂ : H_AB *ᵥ p₂ = 0) (h_v₂ : star v₂ ⬝ᵥ (H_AB *ᵥ p₁) = 0) :
    combinerExtract v₂ (bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB) =
      risLinkGain v₂ H_RB θ H_AR p₂ * X₂ + combinerExtract v₂ E_AB := by
  rw [bobReceivedSignal_eq_ssoc H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB h_p₁ h_p₂,
    combinerExtract_apply, combinerExtract_apply, risLinkGain_apply, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul, h_v₂, smul_zero, zero_add, smul_eq_mul,
    mul_comm]
/-- Joint orthogonal-combiner decomposition of Bob's received signal into two decoupled scalar
streams $Y_1 = \alpha_{AB,1} X_1 + E_{AB,1}$ and
$Y_2 = \alpha_{AB,2}^{(\boldsymbol{\theta})} X_2 + E_{AB,2}$. -/
theorem combinerExtract_bobReceivedSignal_ssoc {N_r N_t N : ℕ}
    (H_AB : Matrix (Fin N_r) (Fin N_t) ℂ) (H_RB : Matrix (Fin N_r) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_AR : Matrix (Fin N) (Fin N_t) ℂ) (p₁ p₂ : Fin N_t → ℂ) (v₁ v₂ : Fin N_r → ℂ)
    (X₁ X₂ : ℂ) (E_AB : Fin N_r → ℂ) (h_p₁ : (H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₁ = 0)
    (h_p₂ : H_AB *ᵥ p₂ = 0) (h_v₁ : star v₁ ⬝ᵥ ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂) = 0)
    (h_v₂ : star v₂ ⬝ᵥ (H_AB *ᵥ p₁) = 0) :
    combinerExtract v₁ (bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB) =
        directLinkGain v₁ H_AB p₁ * X₁ + combinerExtract v₁ E_AB ∧
      combinerExtract v₂ (bobReceivedSignal H_AB H_RB θ H_AR p₁ p₂ X₁ X₂ E_AB) =
        risLinkGain v₂ H_RB θ H_AR p₂ * X₂ + combinerExtract v₂ E_AB :=
  ⟨combinerExtract_bobReceivedSignal_direct H_AB H_RB θ H_AR p₁ p₂ v₁ X₁ X₂ E_AB h_p₁ h_p₂ h_v₁,
    combinerExtract_bobReceivedSignal_ris H_AB H_RB θ H_AR p₁ p₂ v₂ X₁ X₂ E_AB h_p₁ h_p₂ h_v₂⟩

/-- Noise-covariance orthogonality: for orthogonal receive combiners $\mathbf{v}_1^H \mathbf{v}_2 =
0$, the cross-covariance quadratic form $\mathbf{v}_1^H (\sigma^2 \mathbf{I}_{N_r}) \mathbf{v}_2$
under isotropic receiver noise vanishes. -/
theorem combiner_isotropic_covariance_orthog {N_r : ℕ} {v₁ v₂ : Fin N_r → ℂ}
    (h_orth : star v₁ ⬝ᵥ v₂ = 0) (σSq : ℂ) :
    star v₁ ⬝ᵥ (((σSq : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ)) *ᵥ v₂) = 0 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h_orth, smul_zero]

/-- Non-degenerate $2 \times 2$ MIMO RIS wireless instantiation: there exist $2 \times 2$ complex
channel matrices $\mathbf{H}_{AB}, \mathbf{H}_{AR}, \mathbf{H}_{RB}$, unit-modulus RIS phase shifts
$\boldsymbol{\theta} : \mathrm{Fin}\,2 \to \mathbb{C}$, nonzero precoders $\mathbf{p}_1,
\mathbf{p}_2$, and orthonormal combiners $\mathbf{v}_1, \mathbf{v}_2$ satisfying all four SSOC
null-space and cross-nulling conditions with both link gains strictly nonzero. -/
theorem exists_nondegenerate_wireless_ssoc :
    ∃ (H_AB H_AR H_RB : Matrix (Fin 2) (Fin 2) ℂ) (θ p₁ p₂ v₁ v₂ : Fin 2 → ℂ),
      (∀ i, ‖θ i‖ = 1) ∧ p₁ ≠ 0 ∧ p₂ ≠ 0 ∧
      star v₁ ⬝ᵥ v₁ = 1 ∧ star v₂ ⬝ᵥ v₂ = 1 ∧ star v₁ ⬝ᵥ v₂ = 0 ∧
      (H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₁ = 0 ∧ H_AB *ᵥ p₂ = 0 ∧
      star v₁ ⬝ᵥ ((H_RB * Matrix.diagonal θ * H_AR) *ᵥ p₂) = 0 ∧
      star v₂ ⬝ᵥ (H_AB *ᵥ p₁) = 0 ∧
      directLinkGain v₁ H_AB p₁ ≠ 0 ∧ risLinkGain v₂ H_RB θ H_AR p₂ ≠ 0 := by
  have h_ris_p₂ : (!![(0 : ℂ), 0; 0, 1] * Matrix.diagonal ![1, Complex.I] * !![0, 0; 0, 1]) *ᵥ
      ![0, 1] = ![0, Complex.I] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two, dotProduct]
  refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], !![0, 0; 0, 1], ![1, Complex.I],
    ![1, 0], ![0, 1], ![1, 0], ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · exact fun h ↦ one_ne_zero (congrFun h 0)
  · exact fun h ↦ one_ne_zero (congrFun h 1)
  · simp [Fin.sum_univ_two, dotProduct]
  · simp [Fin.sum_univ_two, dotProduct]
  · simp [Fin.sum_univ_two, dotProduct]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct]
  · rw [h_ris_p₂]; simp [Fin.sum_univ_two, dotProduct]
  · simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct]
  · simp [directLinkGain_apply, Matrix.mulVec, Fin.sum_univ_two, dotProduct]
  · rw [risLinkGain_apply, h_ris_p₂]; simp [Fin.sum_univ_two, dotProduct, Complex.I_ne_zero]

end WirelessModel

/-! ### Discrete-time memoryless RIS-assisted wiretap channel $T_{\mathrm{RIS}}$ -/

/-- A discrete-time memoryless RIS-assisted multi-eavesdropper wiretap channel $T_{\mathrm{RIS}}$
with RIS parameter space `Θ`, stream input alphabet `X`, stream output alphabet `Y` at Bob, and `d`
eavesdroppers with output alphabets `Z j`. -/
structure RISWiretapChannel (Θ X Y : Type*) (d : ℕ) (Z : Fin d → Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [∀ j, MeasurableSpace (Z j)] where
  /-- Direct-link Markov transition kernel $K_{AB,1}$ from Alice to Bob. -/
  directBobKernel : Kernel X Y
  /-- RIS-assisted Markov transition kernel $K_{AB,2}^{(\boldsymbol{\theta})}$ from Alice to Bob. -/
  risBobKernel : Θ → Kernel X Y
  /-- Eavesdropper Markov transition kernel $K_{AE_j}^{(\boldsymbol{\theta})}$ from `X × X` to
  Eve$_j$'s output space `Z j`. -/
  eveKernel : Θ → ∀ j : Fin d, Kernel (X × X) (Z j)
  /-- Markov property of the direct Alice-to-Bob kernel. -/
  isMarkov_directBob : IsMarkovKernel directBobKernel := by infer_instance
  /-- Markov property of the RIS-assisted Alice-to-Bob kernel for each configuration `θ`. -/
  isMarkov_risBob : ∀ θ, IsMarkovKernel (risBobKernel θ) := by infer_instance
  /-- Markov property of each Alice-to-Eve$_j$ kernel for each configuration `θ` and index `j`. -/
  isMarkov_eve : ∀ θ j, IsMarkovKernel (eveKernel θ j) := by infer_instance

attribute [instance] RISWiretapChannel.isMarkov_directBob
  RISWiretapChannel.isMarkov_risBob RISWiretapChannel.isMarkov_eve

section RISChannelAPI
variable {Θ X Y : Type*} {d : ℕ} {Z : Fin d → Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [∀ j, MeasurableSpace (Z j)]

/-- Combined parallel Alice-to-Bob Markov kernel
$K_{AB}^{(\boldsymbol{\theta})} = K_{AB,1} \parallel K_{AB,2}^{(\boldsymbol{\theta})}$. -/
noncomputable def RISWiretapChannel.bobKernel (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) :
    Kernel (X × X) (Y × Y) := T.directBobKernel ∥ₖ T.risBobKernel θ
/-- Definitional unfolding of `RISWiretapChannel.bobKernel`. -/
theorem RISWiretapChannel.bobKernel_def (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) :
    T.bobKernel θ = T.directBobKernel ∥ₖ T.risBobKernel θ := by rfl
/-- The parallel Alice-to-Bob kernel `T.bobKernel θ` is a Markov kernel for every `θ : Θ`. -/
instance instIsMarkovKernelRISBobKernel (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) :
    IsMarkovKernel (T.bobKernel θ) := by rw [T.bobKernel_def]; infer_instance
/-- Evaluating `T.bobKernel θ` at `(x₁, x₂)` yields the product of the stream output laws. -/
@[simp] theorem RISWiretapChannel.bobKernel_apply (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (x : X × X) : T.bobKernel θ x = (T.directBobKernel x.1).prod (T.risBobKernel θ x.2) := by
  rw [T.bobKernel_def, Kernel.parallelComp_apply]
/-- Product-event factorization $K_{AB}^{(\boldsymbol{\theta})}(A_1 \times A_2, (x_1, x_2)) =
K_{AB,1}(A_1, x_1) \, K_{AB,2}^{(\boldsymbol{\theta})}(A_2, x_2)$ of Bob's channel under SSOC. -/
theorem RISWiretapChannel.bobKernel_apply_prod (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (x₁ x₂ : X) (A₁ A₂ : Set Y) :
    T.bobKernel θ (x₁, x₂) (A₁ ×ˢ A₂) = T.directBobKernel x₁ A₁ * T.risBobKernel θ x₂ A₂ := by
  rw [T.bobKernel_apply, Measure.prod_prod]

/-- Specialization of `T : RISWiretapChannel Θ X Y d Z` at RIS configuration `θ` and eavesdropper
`j : Fin d` to a single-eavesdropper `WiretapChannel (X × X) (Y × Y) (Z j)`. -/
noncomputable def RISWiretapChannel.toWiretapChannel (T : RISWiretapChannel Θ X Y d Z)
    (θ : Θ) (j : Fin d) : WiretapChannel (X × X) (Y × Y) (Z j) where
  bobKernel := T.bobKernel θ
  eveKernel := T.eveKernel θ j
/-- Definitional unfolding of `RISWiretapChannel.toWiretapChannel`. -/
theorem RISWiretapChannel.toWiretapChannel_def (T : RISWiretapChannel Θ X Y d Z)
    (θ : Θ) (j : Fin d) :
    T.toWiretapChannel θ j = { bobKernel := T.bobKernel θ, eveKernel := T.eveKernel θ j } := by rfl
/-- Bob's kernel in `T.toWiretapChannel θ j` is `T.bobKernel θ`. -/
@[simp] theorem RISWiretapChannel.toWiretapChannel_bobKernel (T : RISWiretapChannel Θ X Y d Z)
    (θ : Θ) (j : Fin d) : (T.toWiretapChannel θ j).bobKernel = T.bobKernel θ := by rfl
/-- Eve's kernel in `T.toWiretapChannel θ j` is `T.eveKernel θ j`. -/
@[simp] theorem RISWiretapChannel.toWiretapChannel_eveKernel (T : RISWiretapChannel Θ X Y d Z)
    (θ : Θ) (j : Fin d) : (T.toWiretapChannel θ j).eveKernel = T.eveKernel θ j := by rfl

/-- Single-letter output marginal $Q_{\boldsymbol{Y}} = K_{AB}^{(\boldsymbol{\theta})} \circ
Q_{\boldsymbol{X}}$ at Bob induced by an input distribution `Q_X` on `X × X`. -/
noncomputable def RISWiretapChannel.bobMarginal (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q_X : Measure (X × X)) : Measure (Y × Y) := T.bobKernel θ ∘ₘ Q_X
/-- Definitional unfolding of `RISWiretapChannel.bobMarginal`. -/
theorem RISWiretapChannel.bobMarginal_def (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q_X : Measure (X × X)) : T.bobMarginal θ Q_X = T.bobKernel θ ∘ₘ Q_X := by rfl
/-- When `Q_X` is a probability measure, `T.bobMarginal θ Q_X` is a probability measure. -/
instance instIsProbabilityMeasureBobMarginal (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X] :
    IsProbabilityMeasure (T.bobMarginal θ Q_X) := by rw [T.bobMarginal_def]; infer_instance
/-- Integral formula $Q_{\boldsymbol{Y}}(A) = \int K_{AB}^{(\boldsymbol{\theta})}(A, \boldsymbol{x})
\, Q_{\boldsymbol{X}}(d\boldsymbol{x})$ for measurable events $A \subseteq Y \times Y$. -/
theorem RISWiretapChannel.bobMarginal_apply (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q_X : Measure (X × X)) {A : Set (Y × Y)} (hA : MeasurableSet A) :
    T.bobMarginal θ Q_X A = ∫⁻ x, T.bobKernel θ x A ∂Q_X := by
  rw [T.bobMarginal_def, Measure.bind_apply hA (Kernel.aemeasurable _)]
/-- Under a product input distribution $Q_1 \times Q_2$, Bob's output marginal factors as
$(K_{AB,1} \circ Q_1) \times (K_{AB,2}^{(\boldsymbol{\theta})} \circ Q_2)$. -/
theorem RISWiretapChannel.bobMarginal_prod (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (Q₁ Q₂ : Measure X) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    T.bobMarginal θ (Q₁.prod Q₂) =
      (T.directBobKernel ∘ₘ Q₁).prod (T.risBobKernel θ ∘ₘ Q₂) := by
  symm; refine Measure.prod_eq fun A₁ A₂ hA₁ hA₂ ↦ ?_
  rw [T.bobMarginal_apply θ (Q₁.prod Q₂) (hA₁.prod hA₂)]
  simp_rw [show ∀ x : X × X, T.bobKernel θ x (A₁ ×ˢ A₂) =
      T.directBobKernel x.1 A₁ * T.risBobKernel θ x.2 A₂ from
    fun x ↦ T.bobKernel_apply_prod θ x.1 x.2 A₁ A₂]
  rw [lintegral_prod_mul (T.directBobKernel.measurable_coe hA₁).aemeasurable
      ((T.risBobKernel θ).measurable_coe hA₂).aemeasurable,
    Measure.bind_apply hA₁ (Kernel.aemeasurable _), Measure.bind_apply hA₂ (Kernel.aemeasurable _)]

/-- Single-letter output marginal $Q_{\boldsymbol{Z}_j} = K_{AE_j}^{(\boldsymbol{\theta})} \circ
Q_{\boldsymbol{X}}$ at Eve$_j$ induced by an input distribution `Q_X` on `X × X`. -/
noncomputable def RISWiretapChannel.eveMarginal (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (j : Fin d) (Q_X : Measure (X × X)) : Measure (Z j) := T.eveKernel θ j ∘ₘ Q_X
/-- Definitional unfolding of `RISWiretapChannel.eveMarginal`. -/
theorem RISWiretapChannel.eveMarginal_def (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (j : Fin d) (Q_X : Measure (X × X)) :
    T.eveMarginal θ j Q_X = T.eveKernel θ j ∘ₘ Q_X := by rfl
/-- When `Q_X` is a probability measure, `T.eveMarginal θ j Q_X` is a probability measure. -/
instance instIsProbabilityMeasureEveMarginal (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (j : Fin d) (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X] :
    IsProbabilityMeasure (T.eveMarginal θ j Q_X) := by rw [T.eveMarginal_def]; infer_instance
/-- Integral formula $Q_{\boldsymbol{Z}_j}(A) =
\int K_{AE_j}^{(\boldsymbol{\theta})}(A, \boldsymbol{x})\,Q_{\boldsymbol{X}}(d\boldsymbol{x})$ for
measurable events $A \subseteq Z_j$. -/
theorem RISWiretapChannel.eveMarginal_apply (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (j : Fin d) (Q_X : Measure (X × X)) {A : Set (Z j)} (hA : MeasurableSet A) :
    T.eveMarginal θ j Q_X A = ∫⁻ x, T.eveKernel θ j x A ∂Q_X := by
  rw [T.eveMarginal_def, Measure.bind_apply hA (Kernel.aemeasurable _)]

/-- Homogeneous $n$-fold product measure $Q^n$ on `Fin n → α`. -/
noncomputable def blockMeasure {α : Type*} [MeasurableSpace α] (Q : Measure α) (n : ℕ) :
    Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ Q)
/-- Definitional unfolding of `blockMeasure`. -/
theorem blockMeasure_def {α : Type*} [MeasurableSpace α] (Q : Measure α) (n : ℕ) :
    blockMeasure Q n = Measure.pi (fun _ : Fin n ↦ Q) := by rfl
/-- For $\sigma$-finite `Q`, `blockMeasure Q n` is $\sigma$-finite. -/
instance instSigmaFiniteBlockMeasure {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [SigmaFinite Q] (n : ℕ) : SigmaFinite (blockMeasure Q n) := by
  rw [blockMeasure_def]; infer_instance
/-- For a probability measure `Q`, `blockMeasure Q n` is a probability measure. -/
instance instIsProbabilityMeasureBlockMeasure {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (n : ℕ) : IsProbabilityMeasure (blockMeasure Q n) := by
  rw [blockMeasure_def]; infer_instance
/-- Evaluating `blockMeasure Q n` on a cylinder rectangle `Set.univ.pi A`. -/
@[simp] theorem blockMeasure_pi {α : Type*} [MeasurableSpace α] (Q : Measure α) [SigmaFinite Q]
    (n : ℕ) (A : Fin n → Set α) :
    blockMeasure Q n (Set.univ.pi A) = ∏ i, Q (A i) := by rw [blockMeasure_def, Measure.pi_pi]
/-- Pushing `blockMeasure Q n` through `memorylessKernel n κ` yields `blockMeasure (κ ∘ₘ Q) n`. -/
theorem memorylessKernel_comp_blockMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] (Q : Measure α) [IsProbabilityMeasure Q] :
    memorylessKernel n κ ∘ₘ blockMeasure Q n = blockMeasure (κ ∘ₘ Q) n := by
  rw [blockMeasure_def, blockMeasure_def, memorylessKernel_comp_pi]
/-- Pushing `blockMeasure Q_X n` through Bob's $n$-letter memoryless channel yields
`blockMeasure (T.bobMarginal θ Q_X) n`. -/
theorem RISWiretapChannel.memorylessKernel_bob_comp_blockMeasure (T : RISWiretapChannel Θ X Y d Z)
    (θ : Θ) (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X] (n : ℕ) :
    memorylessKernel n (T.bobKernel θ) ∘ₘ blockMeasure Q_X n =
      blockMeasure (T.bobMarginal θ Q_X) n := by
  rw [T.bobMarginal_def, memorylessKernel_comp_blockMeasure]
/-- Pushing `blockMeasure Q_X n` through Eve$_j$'s $n$-letter memoryless channel yields
`blockMeasure (T.eveMarginal θ j Q_X) n`. -/
theorem RISWiretapChannel.memorylessKernel_eve_comp_blockMeasure (T : RISWiretapChannel Θ X Y d Z)
    (θ : Θ) (j : Fin d) (Q_X : Measure (X × X)) [IsProbabilityMeasure Q_X] (n : ℕ) :
    memorylessKernel n (T.eveKernel θ j) ∘ₘ blockMeasure Q_X n =
      blockMeasure (T.eveMarginal θ j Q_X) n := by
  rw [T.eveMarginal_def, memorylessKernel_comp_blockMeasure]

/-- Conditional $n$-letter output distribution
$P_{\boldsymbol{Z}_j^n \mid \boldsymbol{X}^n(m,\cdot)}$ at Eve$_j$ induced by a codebook `enc` and
local randomness distribution `P_W` at RIS parameter `θ`. -/
noncomputable def risEveCondOutput (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (j : Fin d)
    {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X × X)) (P_W : Measure (Fin L₁)) (m : Fin L) :
    Measure (Fin n → Z j) := eveCondOutput (T.eveKernel θ j) enc P_W m
/-- Definitional unfolding of `risEveCondOutput` in terms of `eveCondOutput`. -/
theorem risEveCondOutput_def (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (j : Fin d)
    {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X × X)) (P_W : Measure (Fin L₁)) (m : Fin L) :
    risEveCondOutput T θ j enc P_W m = eveCondOutput (T.eveKernel θ j) enc P_W m := by rfl
/-- Evaluating `risEveCondOutput` on an event `A ⊆ (Fin n → Z j)`. -/
@[simp] theorem risEveCondOutput_apply (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (j : Fin d)
    {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X × X)) (P_W : Measure (Fin L₁)) (m : Fin L)
    (A : Set (Fin n → Z j)) :
    risEveCondOutput T θ j enc P_W m A =
      ∑ w : Fin L₁, P_W {w} * memorylessKernel n (T.eveKernel θ j) (enc m w) A := by
  rw [risEveCondOutput_def T θ j, eveCondOutput_apply]
/-- Real-valued evaluation of `risEveCondOutput` when `P_W` is a finite measure. -/
theorem risEveCondOutput_real_apply (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (j : Fin d)
    {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X × X)) (P_W : Measure (Fin L₁))
    [IsFiniteMeasure P_W] (m : Fin L) (A : Set (Fin n → Z j)) :
    (risEveCondOutput T θ j enc P_W m).real A =
      ∑ w : Fin L₁, P_W.real {w} * (memorylessKernel n (T.eveKernel θ j) (enc m w)).real A := by
  rw [risEveCondOutput_def T θ j, eveCondOutput_real_apply]
/-- Evaluation of `risEveCondOutput` under uniform local randomness `unifFinMeasure L₁`. -/
theorem risEveCondOutput_unif (T : RISWiretapChannel Θ X Y d Z) (θ : Θ) (j : Fin d)
    {n L L₁ : ℕ} [NeZero L₁] (enc : Fin L → Fin L₁ → (Fin n → X × X)) (m : Fin L)
    (A : Set (Fin n → Z j)) :
    (risEveCondOutput T θ j enc (unifFinMeasure L₁) m).real A =
      (L₁ : ℝ)⁻¹ * ∑ w : Fin L₁, (memorylessKernel n (T.eveKernel θ j) (enc m w)).real A := by
  rw [risEveCondOutput_def T θ j, eveCondOutput_unif]
/-- When `P_W` is a probability measure, `risEveCondOutput` is a probability measure. -/
instance instIsProbabilityMeasureRISEveCondOutput (T : RISWiretapChannel Θ X Y d Z) (θ : Θ)
    (j : Fin d) {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X × X))
    (P_W : Measure (Fin L₁)) [IsProbabilityMeasure P_W] (m : Fin L) :
    IsProbabilityMeasure (risEveCondOutput T θ j enc P_W m) := by
  rw [risEveCondOutput_def]; infer_instance

/-- Non-degenerate multi-eavesdropper `RISWiretapChannel` instantiation with distinct RIS-dependent
Bob transition laws and distinct eavesdropper transition laws across `j : Fin 2`. -/
theorem exists_nondegenerate_risWiretapChannel :
    ∃ (T : RISWiretapChannel ℝ ℝ ℝ 2 (fun _ ↦ ℝ)) (θ₁ θ₂ : ℝ) (x : ℝ × ℝ),
      T.bobKernel θ₁ x ≠ T.bobKernel θ₂ x ∧ T.eveKernel θ₁ 0 x ≠ T.eveKernel θ₁ 1 x := by
  refine ⟨{
    directBobKernel := Kernel.id
    risBobKernel := fun θ ↦ Kernel.deterministic (fun x : ℝ ↦ x + θ) (measurable_id.add_const θ)
    eveKernel := fun θ j ↦ Kernel.deterministic
      (fun x : ℝ × ℝ ↦ x.1 + ((j : ℕ) + 1 : ℝ) * θ * x.2)
      (measurable_fst.add (measurable_const.mul measurable_snd)) }, 1, 2, (0, 1), ?_, ?_⟩
  · intro h
    have hset := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {(0, 2)}) h
    simp only [RISWiretapChannel.bobKernel_apply, Kernel.id_apply, Kernel.deterministic_apply,
      Measure.prod_apply, measurableSet_singleton] at hset
    norm_num at hset
  · intro h
    have hset := congrArg (fun μ : Measure ℝ ↦ μ {1}) h
    norm_num [Kernel.deterministic_apply] at hset

end RISChannelAPI

/-! ### Random wiretap codebook ensemble -/

section RandomCodebook

/-- Curried encoder view `(m, w) ↦ C (m, w)` of a codebook table
`C : Fin L × Fin L₁ → Fin n → α`. -/
def codebookEnc {α : Type*} {n L L₁ : ℕ} (C : Fin L × Fin L₁ → Fin n → α) :
    Fin L → Fin L₁ → Fin n → α := Function.curry C
/-- Definitional unfolding of `codebookEnc`. -/
theorem codebookEnc_def {α : Type*} {n L L₁ : ℕ} :
    codebookEnc (α := α) (n := n) (L := L) (L₁ := L₁) = Function.curry := by rfl
/-- Evaluating `codebookEnc C m w` returns `C (m, w)`. -/
@[simp] theorem codebookEnc_apply {α : Type*} {n L L₁ : ℕ} (C : Fin L × Fin L₁ → Fin n → α)
    (m : Fin L) (w : Fin L₁) : codebookEnc C m w = C (m, w) := by rfl

variable {α : Type*} [MeasurableSpace α]

/-- Product probability law of an i.i.d. random wiretap codebook drawing $L \times L_1$ codewords
independently from $Q_X^n$. -/
noncomputable def randomCodebookMeasure (Q_X : Measure α) (n L L₁ : ℕ) :
    Measure (Fin L × Fin L₁ → Fin n → α) :=
  Measure.pi (fun _ : Fin L × Fin L₁ ↦ blockMeasure Q_X n)
/-- Definitional unfolding of `randomCodebookMeasure`. -/
theorem randomCodebookMeasure_def (Q_X : Measure α) (n L L₁ : ℕ) :
    randomCodebookMeasure Q_X n L L₁ =
      Measure.pi (fun _ : Fin L × Fin L₁ ↦ blockMeasure Q_X n) := by rfl
/-- When `Q_X` is a probability measure, `randomCodebookMeasure Q_X n L L₁` is a probability
measure. -/
instance instIsProbabilityMeasureRandomCodebookMeasure (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    (n L L₁ : ℕ) : IsProbabilityMeasure (randomCodebookMeasure Q_X n L L₁) := by
  rw [randomCodebookMeasure_def]; infer_instance
/-- Coordinate projection `C ↦ C p` on the codebook space is measurable. -/
theorem measurable_codeword {n L L₁ : ℕ} (p : Fin L × Fin L₁) :
    Measurable (fun C : Fin L × Fin L₁ → Fin n → α ↦ C p) := measurable_pi_apply p
/-- Mutual independence of all $L \times L_1$ codewords under `randomCodebookMeasure Q_X n L L₁`. -/
theorem iIndepFun_codewords (Q_X : Measure α) [IsProbabilityMeasure Q_X] (n L L₁ : ℕ) :
    iIndepFun (fun (p : Fin L × Fin L₁) (C : Fin L × Fin L₁ → Fin n → α) ↦ C p)
      (randomCodebookMeasure Q_X n L L₁) := by
  rw [randomCodebookMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
/-- Marginal distribution of any single codeword `C p` under `randomCodebookMeasure Q_X n L L₁` is
`blockMeasure Q_X n`. -/
theorem map_codeword_randomCodebookMeasure (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    (n L L₁ : ℕ) (p : Fin L × Fin L₁) :
    (randomCodebookMeasure Q_X n L L₁).map (fun C ↦ C p) = blockMeasure Q_X n := by
  rw [randomCodebookMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin L × Fin L₁ ↦ blockMeasure Q_X n) p).map_eq
/-- Pairwise independence of distinct codewords `C p` and `C p'` (`p ≠ p'`) under
`randomCodebookMeasure Q_X n L L₁`. -/
theorem indepFun_codewords_of_ne (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    {n L L₁ : ℕ} {p p' : Fin L × Fin L₁} (hp : p ≠ p') :
    IndepFun (fun C ↦ C p) (fun C ↦ C p') (randomCodebookMeasure Q_X n L L₁) :=
  (iIndepFun_codewords Q_X n L L₁).indepFun hp
/-- Joint pushforward of any two distinct codewords `(C p, C p')` (`p ≠ p'`) under
`randomCodebookMeasure Q_X n L L₁` is `(blockMeasure Q_X n).prod (blockMeasure Q_X n)`. -/
theorem map_codeword_pair_randomCodebookMeasure (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    {n L L₁ : ℕ} {p p' : Fin L × Fin L₁} (hp : p ≠ p') :
    ((randomCodebookMeasure Q_X n L L₁).map fun C ↦ (C p, C p')) =
      (blockMeasure Q_X n).prod (blockMeasure Q_X n) := by
  rw [randomCodebookMeasure_def]
  exact (TauCeti.measurePreserving_eval_pair
    (fun _ : Fin L × Fin L₁ ↦ blockMeasure Q_X n) hp).map_eq

end RandomCodebook

/-! ### Memoryless block joint measure equivalence and Rényi / mutual-information tensorization -/

section BlockBridges

/-- Coordinatewise measurable equivalence between pairs of length-`n` blocks
`(Fin n → α) × (Fin n → β)` and length-`n` blocks of pairs `Fin n → α × β`. -/
def blockJointEquiv (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] (n : ℕ) :
    ((Fin n → α) × (Fin n → β)) ≃ᵐ (Fin n → α × β) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Coordinate evaluation of `blockJointEquiv`. -/
@[simp] theorem blockJointEquiv_apply (n : ℕ) (p : (Fin n → α) × (Fin n → β)) (i : Fin n) :
    blockJointEquiv α β n p i = (p.1 i, p.2 i) := by rfl
/-- Evaluation of `(blockJointEquiv α β n).symm`. -/
@[simp] theorem blockJointEquiv_symm_apply (n : ℕ) (f : Fin n → α × β) :
    (blockJointEquiv α β n).symm f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := by rfl
/-- The $n$-fold memoryless product of a constant probability kernel `Kernel.const α Q` is the
constant kernel `Kernel.const (Fin n → α) (blockMeasure Q n)`. -/
@[simp] theorem memorylessKernel_const (n : ℕ) (Q : Measure β) [IsProbabilityMeasure Q] :
    memorylessKernel n (Kernel.const α Q) = Kernel.const (Fin n → α) (blockMeasure Q n) := by
  ext x s hs; rw [memorylessKernel_apply, Kernel.const_apply, blockMeasure_def]
  simp only [Kernel.const_apply]

private lemma probMeasure_eq_of_subsingleton {Ω : Type*} [MeasurableSpace Ω] [Subsingleton Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _hs; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    rw [huniv, measure_univ, measure_univ]

private lemma countablyGenerated_fin_pi {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    ∀ n : ℕ, MeasurableSpace.CountablyGenerated (Fin n → Ω)
  | 0 => inferInstance
  | n + 1 =>
    have := countablyGenerated_fin_pi (Ω := Ω) n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    e.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e

/-- Pushing the $n$-letter input-output joint measure `blockMeasure Q_X n ⊗ₘ memorylessKernel n κ`
along `blockJointEquiv α β n` yields the $n$-fold product measure `blockMeasure (Q_X ⊗ₘ κ) n`. -/
theorem map_blockJointEquiv_compProd (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ).map (blockJointEquiv α β n) =
      blockMeasure (Q_X ⊗ₘ κ) n := by
  induction n with
  | zero =>
    have : IsProbabilityMeasure
        ((blockMeasure Q_X 0 ⊗ₘ memorylessKernel 0 κ).map (blockJointEquiv α β 0)) :=
      (Measure.isProbabilityMeasure_map_iff
        (blockJointEquiv α β 0).measurable.aemeasurable).mpr inferInstance
    exact probMeasure_eq_of_subsingleton _ _
  | succ n ih =>
    let eαβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α × β) 0
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
    let μL := (blockMeasure Q_X (n + 1) ⊗ₘ memorylessKernel (n + 1) κ).map
      (blockJointEquiv α β (n + 1))
    suffices hmap : μL.map eαβ = (blockMeasure (Q_X ⊗ₘ κ) (n + 1)).map eαβ by
      calc μL = (μL.map eαβ).map eαβ.symm := by
              rw [Measure.map_map eαβ.symm.measurable eαβ.measurable, eαβ.symm_comp_self,
                Measure.map_id]
        _ = ((blockMeasure (Q_X ⊗ₘ κ) (n + 1)).map eαβ).map eαβ.symm := by rw [hmap]
        _ = blockMeasure (Q_X ⊗ₘ κ) (n + 1) := by
              rw [Measure.map_map eαβ.symm.measurable eαβ.measurable, eαβ.symm_comp_self,
                Measure.map_id]
    have hR : (blockMeasure (Q_X ⊗ₘ κ) (n + 1)).map eαβ =
        (Q_X ⊗ₘ κ).prod (blockMeasure (Q_X ⊗ₘ κ) n) := by
      rw [blockMeasure_def, blockMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q_X ⊗ₘ κ) 0).map_eq
    rw [hR]; symm; refine Measure.prod_eq fun S T hS hT ↦ ?_
    have hL_rect : (μL.map eαβ) (S ×ˢ T) =
        (blockMeasure Q_X (n + 1) ⊗ₘ memorylessKernel (n + 1) κ)
          ((eαβ ∘ blockJointEquiv α β (n + 1)) ⁻¹' (S ×ˢ T)) := by
      rw [Measure.map_apply eαβ.measurable (hS.prod hT),
        Measure.map_apply (blockJointEquiv α β (n + 1)).measurable
          (eαβ.measurable (hS.prod hT))]; rfl
    rw [hL_rect, Measure.compProd_apply
      ((eαβ.measurable.comp (blockJointEquiv α β (n + 1)).measurable) (hS.prod hT))]
    have hslice : ∀ x : Fin (n + 1) → α,
        memorylessKernel (n + 1) κ x
          (Prod.mk x ⁻¹' ((eαβ ∘ blockJointEquiv α β (n + 1)) ⁻¹' (S ×ˢ T))) =
          κ (x 0) (Prod.mk (x 0) ⁻¹' S) * memorylessKernel n κ (fun j ↦ x j.succ)
            (Prod.mk (fun j ↦ x j.succ) ⁻¹' (blockJointEquiv α β n ⁻¹' T)) := fun x ↦ by
      have hβ_map : (memorylessKernel (n + 1) κ x).map eβ =
          (κ (x 0)).prod (memorylessKernel n κ (fun j ↦ x j.succ)) := by
        rw [memorylessKernel_apply, memorylessKernel_apply]
        exact (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ (x i)) 0).map_eq
      have hrem : ∀ z : Fin (n + 1) → β, Fin.removeNth 0 (blockJointEquiv α β (n + 1) (x, z)) =
          blockJointEquiv α β n (fun j ↦ x j.succ, Fin.removeNth 0 z) := fun z ↦ by
        ext j <;> simp [Fin.removeNth, Fin.tail]
      have hpre_eq : Prod.mk x ⁻¹' ((eαβ ∘ blockJointEquiv α β (n + 1)) ⁻¹' (S ×ˢ T)) =
          eβ ⁻¹' ((Prod.mk (x 0) ⁻¹' S) ×ˢ
            (Prod.mk (fun j ↦ x j.succ) ⁻¹' (blockJointEquiv α β n ⁻¹' T))) := by
        ext z; simp only [mem_preimage, Function.comp_apply, mem_prod, eαβ, eβ,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          blockJointEquiv_apply, hrem z]
      rw [hpre_eq, ← Measure.map_apply eβ.measurable ((measurable_prodMk_left hS).prod
        (measurable_prodMk_left ((blockJointEquiv α β n).measurable hT))), hβ_map,
        Measure.prod_prod]
    simp_rw [hslice]
    have hα_mp : MeasurePreserving eα.symm
        (Q_X.prod (blockMeasure Q_X n)) (blockMeasure Q_X (n + 1)) := by
      rw [blockMeasure_def, blockMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q_X) 0).symm eα
    have hf₁ : Measurable (fun x₀ : α ↦ κ x₀ (Prod.mk x₀ ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left hS
    have hf₂ : Measurable (fun x' : Fin n → α ↦
        memorylessKernel n κ x' (Prod.mk x' ⁻¹' (blockJointEquiv α β n ⁻¹' T))) :=
      Kernel.measurable_kernel_prodMk_left ((blockJointEquiv α β n).measurable hT)
    have hprod_meas : Measurable (fun x : Fin (n + 1) → α ↦
        κ (x 0) (Prod.mk (x 0) ⁻¹' S) * memorylessKernel n κ (fun j ↦ x j.succ)
          (Prod.mk (fun j ↦ x j.succ) ⁻¹' (blockJointEquiv α β n ⁻¹' T))) :=
      (hf₁.comp (measurable_pi_apply 0)).mul
        (hf₂.comp (Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply j.succ))
    rw [← hα_mp.map_eq, lintegral_map hprod_meas eα.symm.measurable]
    have heval : ∀ p : α × (Fin n → α),
        κ (eα.symm p 0) (Prod.mk (eα.symm p 0) ⁻¹' S) *
            memorylessKernel n κ (fun j ↦ eα.symm p j.succ)
              (Prod.mk (fun j ↦ eα.symm p j.succ) ⁻¹' (blockJointEquiv α β n ⁻¹' T)) =
          κ p.1 (Prod.mk p.1 ⁻¹' S) *
            memorylessKernel n κ p.2 (Prod.mk p.2 ⁻¹' (blockJointEquiv α β n ⁻¹' T)) := by
      intro p; simp [eα]
    simp_rw [heval]
    rw [lintegral_prod_mul hf₁.aemeasurable hf₂.aemeasurable, ← Measure.compProd_apply hS,
      ← Measure.compProd_apply ((blockJointEquiv α β n).measurable hT),
      ← Measure.map_apply (blockJointEquiv α β n).measurable hT, ih]
/-- Pushing `(blockMeasure Q_X n).prod (blockMeasure Q_out n)` along `blockJointEquiv α β n` yields
`blockMeasure (Q_X.prod Q_out) n`. -/
theorem map_blockJointEquiv_prod (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    (Q_out : Measure β) [IsProbabilityMeasure Q_out] (n : ℕ) :
    ((blockMeasure Q_X n).prod (blockMeasure Q_out n)).map (blockJointEquiv α β n) =
      blockMeasure (Q_X.prod Q_out) n := by
  have hL : (blockMeasure Q_X n).prod (blockMeasure Q_out n) =
      blockMeasure Q_X n ⊗ₘ memorylessKernel n (Kernel.const α Q_out) := by
    rw [memorylessKernel_const, Measure.compProd_const]
  rw [hL, map_blockJointEquiv_compProd, Measure.compProd_const]

private lemma ac_blockMeasure {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (n : ℕ) :
    blockMeasure P n ≪ blockMeasure Q n := by
  induction n with
  | zero => rw [probMeasure_eq_of_subsingleton (blockMeasure P 0) (blockMeasure Q 0)]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    have hP : (blockMeasure P (n + 1)).map e = P.prod (blockMeasure P n) := by
      rw [blockMeasure_def, blockMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq
    have hQ : (blockMeasure Q (n + 1)).map e = Q.prod (blockMeasure Q n) := by
      rw [blockMeasure_def, blockMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq
    have hmap : (blockMeasure P (n + 1)).map e ≪ (blockMeasure Q (n + 1)).map e := by
      rw [hP, hQ]; exact hPQ.prod ih
    simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
      hmap.map e.symm.measurable

/-- Block absolute-continuity transfer: if `Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)`, then the $n$-letter
joint measure `blockMeasure Q_X n ⊗ₘ memorylessKernel n κ` is absolutely continuous with respect to
`(blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n)`. -/
theorem ac_block_compProd {Q_X : Measure α} [IsProbabilityMeasure Q_X]
    {κ : Kernel α β} [IsMarkovKernel κ]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) (n : ℕ) :
    blockMeasure Q_X n ⊗ₘ memorylessKernel n κ ≪
      (blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n) := by
  let e := blockJointEquiv α β n
  have hmap : (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ).map e ≪
      ((blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n)).map e := by
    rw [map_blockJointEquiv_compProd, map_blockJointEquiv_prod]; exact ac_blockMeasure h_ac n
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    hmap.map e.symm.measurable
/-- Fiberwise $n$-letter kernel absolute continuity: when `β` is countably generated and
`Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)`, for `blockMeasure Q_X n`-almost every codeword `x`,
`memorylessKernel n κ x ≪ blockMeasure (κ ∘ₘ Q_X) n`. -/
theorem ae_memorylessKernel_ac [MeasurableSpace.CountablyGenerated β]
    {Q_X : Measure α} [IsProbabilityMeasure Q_X] {κ : Kernel α β} [IsMarkovKernel κ]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) (n : ℕ) :
    ∀ᵐ x ∂blockMeasure Q_X n, memorylessKernel n κ x ≪ blockMeasure (κ ∘ₘ Q_X) n := by
  have := countablyGenerated_fin_pi (Ω := β) n
  have hcomp : blockMeasure Q_X n ⊗ₘ memorylessKernel n κ ≪
      blockMeasure Q_X n ⊗ₘ Kernel.const (Fin n → α) (blockMeasure (κ ∘ₘ Q_X) n) := by
    rw [Measure.compProd_const]; exact ac_block_compProd h_ac n
  simpa [Kernel.const_apply] using hcomp.kernel_of_compProd

/-- Invariance of the Hellinger integral under a measurable equivalence on finite measures. -/
theorem hellingerIntegral_map_measurableEquiv {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (r : ℝ) (P Q : Measure Ω₁) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (e : Ω₁ ≃ᵐ Ω₂) :
    hellingerIntegral r (P.map e) (Q.map e) = hellingerIntegral r P Q := by
  let : IsFiniteMeasure (P.map e) :=
    ⟨by rw [Measure.map_apply e.measurable .univ]; exact measure_lt_top P _⟩
  let : IsFiniteMeasure (Q.map e) :=
    ⟨by rw [Measure.map_apply e.measurable .univ]; exact measure_lt_top Q _⟩
  rcases lt_or_ge r 0 with hr | hr0
  · rw [hellingerIntegral_of_neg hr, hellingerIntegral_of_neg hr]
  · rcases le_or_gt r 1 with hr1 | hr1
    · refine le_antisymm ?_ (hellingerIntegral_le_map hr0 hr1 e.measurable)
      simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
        hellingerIntegral_le_map (μ := P.map e) (ν := Q.map e) hr0 hr1 e.symm.measurable
    · refine le_antisymm (hellingerIntegral_map_le hr1 e.measurable) ?_
      simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
        hellingerIntegral_map_le (μ := P.map e) (ν := Q.map e) hr1 e.symm.measurable
/-- $n$-fold multiplicativity of the Hellinger integral on `blockMeasure`: for `0 ≤ r`,
$H_r(P^n \Vert Q^n) = H_r(P \Vert Q)^n$. -/
theorem hellingerIntegral_blockMeasure {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 ≤ r)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    hellingerIntegral r (blockMeasure P n) (blockMeasure Q n) = (hellingerIntegral r P Q) ^ n := by
  induction n with
  | zero =>
    rw [probMeasure_eq_of_subsingleton (blockMeasure P 0) (blockMeasure Q 0),
      hellingerIntegral_self _ hr, measure_univ, pow_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    have hP : (blockMeasure P (n + 1)).map e = P.prod (blockMeasure P n) := by
      rw [blockMeasure_def, blockMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq
    have hQ : (blockMeasure Q (n + 1)).map e = Q.prod (blockMeasure Q n) := by
      rw [blockMeasure_def, blockMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq
    rw [← hellingerIntegral_map_measurableEquiv r _ _ e, hP, hQ]
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [hellingerIntegral_prod_of_le_one hr hr1, ih, pow_succ']
    · rw [hellingerIntegral_prod_of_one_lt hr1 (IsProbabilityMeasure.ne_zero P)
        (IsProbabilityMeasure.ne_zero (blockMeasure P n)), ih, pow_succ']
/-- $n$-fold multiplicativity of the Hellinger integral of order `0 ≤ r` between the $n$-letter
channel joint law and the product of marginals. -/
theorem hellingerIntegral_block_compProd {r : ℝ} (hr : 0 ≤ r)
    (Q_X : Measure α) [IsProbabilityMeasure Q_X] (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    hellingerIntegral r (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ)
        ((blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n)) =
      hellingerIntegral r (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) ^ n := by
  rw [← hellingerIntegral_map_measurableEquiv r _ _ (blockJointEquiv α β n),
    map_blockJointEquiv_compProd, map_blockJointEquiv_prod, hellingerIntegral_blockMeasure hr]
/-- $n$-fold additivity of extended-order Rényi divergence $r \in [0, \infty]$ between the
$n$-letter channel joint law and the product of marginals. -/
theorem renyiDiv_block_compProd (r : ℝ≥0∞)
    (Q_X : Measure α) [IsProbabilityMeasure Q_X] (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    renyiDiv r (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ)
        ((blockMeasure Q_X n).prod (blockMeasure (κ ∘ₘ Q_X) n)) =
      (n : ℝ≥0∞) * renyiDiv r (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) := by
  rw [← renyiDiv_map_measurableEquiv r (blockJointEquiv α β n),
    map_blockJointEquiv_compProd, map_blockJointEquiv_prod, blockMeasure_def, blockMeasure_def,
    renyiDiv_pi_const]
/-- $n$-fold additivity of mutual information across a memoryless block channel:
$I(X^n; Z^n) = n \, I(X; Z)$. -/
theorem mutualInfo_block_compProd (Q_X : Measure α) [IsProbabilityMeasure Q_X]
    (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    mutualInfo (blockMeasure Q_X n ⊗ₘ memorylessKernel n κ) =
      (n : ℝ≥0∞) * mutualInfo (Q_X ⊗ₘ κ) := by
  rw [mutualInfo_compProd, memorylessKernel_comp_blockMeasure, ← renyiDiv_one,
    renyiDiv_block_compProd, renyiDiv_one, ← mutualInfo_compProd]

end BlockBridges

end Papers.arxiv_2501_18236
