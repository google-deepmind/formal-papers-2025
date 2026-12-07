module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Kosut, Daniel A. Lidar, Herschel
   Rabitz, "A Fundamental Bound for Robust Quantum Gate Control", arXiv:2507.01215 (v2),
   https://arxiv.org/abs/2507.01215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2507_01215.AveragingBound
public import Papers.arxiv_2507_01215.FidelityDistance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lindblad, Ancilla, Multilevel, and Crosstalk Extensions of Gate-Control Bounds

Extensions of the open-system quantum gate-control uncertainty framework to differential Lindblad
master equations via column-stacking Roth vectorization, tripartite system-ancilla-bath error
correction architectures, multilevel leakage Hamiltonians on `nS ⊕ nE`, and spectator-qubit
crosstalk Hamiltonians on `nS × nQ`, proved under standard Lean axioms.

## Source correspondence & formalization notes

Corresponds to Appendix C (`\label{sec:extend}`, lines 2765–3099) of `arXiv:2507.01215v2`:
C.2 (`\label{eq:rhos}`–`\label{eq:R evo}`), C.3 (`\label{eq:SABsys}`–`\label{eq:Ham sb ab}`),
C.4 (`\label{eq:Hmult}`–`\label{eq:TOmunc mlev}`), and C.5 (`\label{eq:Hcross}`–
`\label{eq:TOmunc cross}`).
In `\label{eq:R evo}` (lines 2876–2888), `\dot{V}(t)` includes the coherent-error generator
`-i Φ_S(t)ᴴ A_coh(t) Φ_S(t)` when `H_Scoh ≠ 0` (`hasDerivWithinAt_lindblad_interaction_vec`,
`exists_counterexample_lindblad_ode_nonzero_coh`), and `G_ℓ(t) = Φ_S(t)ᴴ D_ℓ Φ_S(t)` conjugates
`L_ℓ` via `U_S(t)ᴴ L_ℓ U_S(t)` with transpose on `Mᵀ ⊗ I_S` rather than `I_S ⊗ Mᵀ`
(`lindbladIntDissipator_eq`, `exists_counterexample_lindblad_intDissipator_unrepaired`).
-/
public section
noncomputable section
namespace Papers.arxiv_2507_01215
open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

/-- Real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealExtensions {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

section Helpers
private theorem isHermitian_kronecker {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]
private theorem isHermitian_sum {m ι : Type*} [Fintype ι] (f : ι → Matrix m m ℂ)
    (hf : ∀ i, (f i).IsHermitian) : (∑ i, f i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).eq
private theorem isBoundedBilinearMap_kronecker (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsBoundedBilinearMap ℝ (fun p : Matrix m m ℂ × Matrix n n ℂ ↦ p.1 ⊗ₖ p.2) :=
  { add_left := add_kronecker, smul_left := smul_kronecker, add_right := kronecker_add
    smul_right := kronecker_smul
    bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using l2_opNorm_kronecker_le A B⟩ }
private theorem hasDerivWithinAt_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m m ℂ} {B : ℝ → Matrix n n ℂ} {A' : Matrix m m ℂ} {B' : Matrix n n ℂ}
    {s : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' s t) (hB : HasDerivWithinAt B B' s t) :
    HasDerivWithinAt (fun τ ↦ A τ ⊗ₖ B τ) (A' ⊗ₖ B t + A t ⊗ₖ B') s t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  simpa [IsBoundedBilinearMap.deriv, Function.comp_def, add_comm] using
    (((isBoundedBilinearMap_kronecker m n).hasFDerivAt (A t, B t)).comp_hasFDerivWithinAt t
      (hA.hasFDerivWithinAt.prodMk hB.hasFDerivWithinAt)).hasDerivWithinAt
private def matrixCLM {n E : Type*} [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix n n ℂ →ₗ[ℝ] E) : Matrix n n ℂ →L[ℝ] E :=
  let _ : FiniteDimensional ℝ (Matrix n n ℂ) := Module.Finite.trans ℂ _
  f.toContinuousLinearMap
private def vecCLM (n : Type*) [Fintype n] : Matrix n n ℂ →L[ℝ] (n × n → ℂ) :=
  matrixCLM { toFun := Matrix.vec, map_add' := vec_add, map_smul' := fun r M ↦ vec_smul r M }
private def mulVecConstCLM {d : Type*} [Fintype d] (v : d → ℂ) : Matrix d d ℂ →L[ℝ] (d → ℂ) :=
  matrixCLM { toFun := (· *ᵥ v), map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ v
              map_smul' := fun r M ↦ smul_mulVec r M v }
private def mapStarCLM (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  matrixCLM { toFun := (·.map star), map_add' := fun _ _ ↦ by ext i j; simp
              map_smul' := fun _ _ ↦ by ext i j; simp [Complex.real_smul] }
private theorem continuousOn_conj_mul {m : Type*} [Fintype m] {U M : ℝ → Matrix m m ℂ} {T : ℝ}
    (hU : ContinuousOn U (Icc 0 T)) (hM : ContinuousOn M (Icc 0 T)) :
    ContinuousOn (fun t ↦ (U t)ᴴ * M t * U t) (Icc 0 T) := by
  classical
  have hU' : ContinuousOn (fun t ↦ (U t)ᴴ) (Icc 0 T) := by
    simpa [Function.comp_def] using (conjTransposeCLM m).continuous.comp_continuousOn hU
  exact (hU'.mul hM).mul hU
private theorem continuousOn_interactionUncertaintyHam {nS nB α : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nB] [Fintype α] {U_S H_Scoh : ℝ → Matrix nS nS ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) {T : ℝ} (hUS : ContinuousOn U_S (Icc 0 T))
    (hHS : ContinuousOn H_Scoh (Icc 0 T)) (hUB : ContinuousOn U_B (Icc 0 T)) :
    ContinuousOn (interactionUncertaintyHam U_S H_Scoh U_B S B) (Icc 0 T) := by
  classical
  have hk := (isBoundedBilinearMap_kronecker nS nB).continuous
  rw [funext (interactionUncertaintyHam_apply U_S H_Scoh U_B S B),
    funext (interactionCoherentHam_apply _ _), funext (interactionCouplingHam_apply _ _ _ _)]
  refine (hk.comp_continuousOn ((continuousOn_conj_mul hUS hHS).prodMk continuousOn_const)).add
    (continuousOn_finsetSum Finset.univ fun a _ ↦ ?_)
  simpa only [Function.comp_def, interactionSysOp_apply, interactionBathOp_apply] using
    hk.comp_continuousOn ((continuousOn_conj_mul hUS continuousOn_const).prodMk
      (continuousOn_conj_mul hUB continuousOn_const))
private theorem performanceLimitBound_le_fidelities_of_bipartite {nSys nB α : Type*}
    [Fintype nSys] [Fintype nB] [DecidableEq nSys] [DecidableEq nB] [Nonempty nSys] [Nonempty nB]
    [Fintype α] {W_S : Matrix nSys nSys ℂ} {H_S H_Scoh U_S : ℝ → Matrix nSys nSys ℂ}
    {H_B : Matrix nB nB ℂ} {U_B : ℝ → Matrix nB nB ℂ} {S : α → Matrix nSys nSys ℂ}
    {B : α → Matrix nB nB ℂ} {U : ℝ → Matrix (nSys × nB) (nSys × nB) ℂ}
    {T Om_unc Om_avg Om_dev : ℝ} (hT : 0 < T) (hW : W_S ∈ Matrix.unitaryGroup nSys ℂ)
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hU : IsSchrodingerPropagator
      (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B)) U T)
    (hnom : nominalFidelity W_S (U_S T) = 1) (hScoh_cont : ContinuousOn H_Scoh (Icc 0 T))
    (hScoh_herm : ∀ t ∈ Icc 0 T, (H_Scoh t).IsHermitian)
    (hS_herm : ∀ a, (S a).IsHermitian) (hB_herm : ∀ a, (B a).IsHermitian)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖interactionUncertaintyHam U_S H_Scoh U_B S B t‖ ≤ Om_unc)
    (hOm_avg : ‖timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B)‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖interactionUncertaintyHam U_S H_Scoh U_B S B t -
        timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B)‖ ≤ Om_dev) :
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        worstCaseFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) ∧
      performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        averageFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) := by
  set H_tilde := interactionUncertaintyHam U_S H_Scoh U_B S B
  set U_tilde := interactionUnitary U_S U_B U
  have hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian := fun t ht ↦
    isHermitian_interactionUncertaintyHam U_S H_Scoh U_B (hScoh_herm t ht) hS_herm hB_herm
  have hU_tilde := isSchrodingerPropagator_interactionUnitary hUS hHS hUB hHB hU
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_interactionUnitary_sub_one_le_exp_sub_one hT (continuousOn_interactionUncertaintyHam S B
      (isSchrodingerPropagator_iff.mp hUS).1 hScoh_cont (isSchrodingerPropagator_iff.mp hUB).1)
      hH_herm hU_tilde hOm_unc hOm_avg hOm_dev).2 2
  have hplb : performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      worstCaseFidelity (U_tilde T) :=
    (show _ ≤ wcFidelityLowerBound (U_tilde T) by
      rw [performanceLimitBound_def, wcFidelityLowerBound_def]
      exact max_le_max_right 0 (by linarith)).trans
      (wcFidelityLowerBound_le_worstCaseFidelity (hU_tilde.mem_unitaryGroup hH_herm T hT_mem)).1
  have hfid_eq := bipartiteStateFidelity_eq_of_nominalFidelity_eq_one U_B U T hW
    (hUS.mem_unitaryGroup hHS T hT_mem) hnom
  exact ⟨hfid_eq.2.1.symm ▸ hplb,
    hfid_eq.2.2.symm ▸ hplb.trans (norm_trace_div_card_le_averageFidelity (U_tilde T)).2⟩
end Helpers
/-! ### 1. Lindblad master equation, Roth vectorization, equation (83) notes, and Grönwall bound -/
section LindbladExtension
variable {nS nB m : Type*} [Fintype nS]
/-- Reduced system density matrix `Tr_B(|ψ⟩⟨ψ|)` obtained by tracing out the bath from `ψ`. -/
def reducedSystemDensity [Fintype nB] (ψ : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) :
    Matrix nS nS ℂ := (pureStateDensity ψ).partialTraceRight
theorem reducedSystemDensity_def [Fintype nB] (ψ : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) :
    reducedSystemDensity ψ = (pureStateDensity ψ).partialTraceRight := by rfl
/-- Tracing out the bath from a pure bipartite unit state yields a valid system density matrix. -/
theorem isDensityMatrix_reducedSystemDensity [Fintype nB]
    (ψ : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) : (reducedSystemDensity ψ).IsDensityMatrix := by
  have h := isDensityMatrix_pureStateDensity ψ; rw [Matrix.isDensityMatrix_iff] at h ⊢
  exact ⟨h.1.partialTraceRight, by rw [reducedSystemDensity_def, trace_partialTraceRight, h.2]⟩
/-- Single Lindblad jump channel `𝓛_ℓ(ρ) = L ρ Lᴴ - (1 / 2) (Lᴴ L ρ + ρ Lᴴ L)`. -/
def lindbladChannel (L ρ : Matrix nS nS ℂ) : Matrix nS nS ℂ :=
  L * ρ * Lᴴ - ((2⁻¹ : ℝ) : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))
@[simp] theorem lindbladChannel_apply (L ρ : Matrix nS nS ℂ) :
    lindbladChannel L ρ = L * ρ * Lᴴ - ((2⁻¹ : ℝ) : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) := by rfl
/-- Every single-operator Lindblad jump channel `lindbladChannel L ρ` has trace zero. -/
theorem trace_lindbladChannel (L ρ : Matrix nS nS ℂ) : (lindbladChannel L ρ).trace = 0 := by
  rw [lindbladChannel_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_comm (L * ρ) Lᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm ρ (Lᴴ * L)]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]; ring
/-- A single Lindblad jump channel preserves Hermiticity of the operator `ρ`. -/
theorem isHermitian_lindbladChannel {ρ : Matrix nS nS ℂ} (L : Matrix nS nS ℂ) (hρ : ρ.IsHermitian) :
    (lindbladChannel L ρ).IsHermitian := by
  rw [Matrix.IsHermitian, lindbladChannel_apply, conjTranspose_sub, conjTranspose_mul (L * ρ) Lᴴ,
    conjTranspose_mul L ρ, conjTranspose_conjTranspose, hρ.eq, ← Matrix.mul_assoc L ρ Lᴴ,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_add,
    conjTranspose_mul (Lᴴ * L) ρ, conjTranspose_mul ρ (Lᴴ * L), conjTranspose_mul Lᴴ L,
    conjTranspose_conjTranspose, hρ.eq, add_comm (ρ * (Lᴴ * L))]
/-- Total Lindblad dissipator superoperator `𝓛(ρ) = ∑ ℓ, γ_ℓ 𝓛_ℓ(ρ)` with real rates `γ`. -/
def lindbladSuperop [Fintype m] (γ : m → ℝ) (L : m → Matrix nS nS ℂ) (ρ : Matrix nS nS ℂ) :
    Matrix nS nS ℂ := ∑ l, (γ l : ℂ) • lindbladChannel (L l) ρ
@[simp] theorem lindbladSuperop_apply [Fintype m] (γ : m → ℝ) (L : m → Matrix nS nS ℂ) (ρ) :
    lindbladSuperop γ L ρ = ∑ l, (γ l : ℂ) • lindbladChannel (L l) ρ := by rfl
/-- The total Lindblad dissipator `lindbladSuperop γ L ρ` has trace zero. -/
theorem trace_lindbladSuperop [Fintype m] (γ : m → ℝ) (L : m → Matrix nS nS ℂ)
    (ρ : Matrix nS nS ℂ) : (lindbladSuperop γ L ρ).trace = 0 := by
  rw [lindbladSuperop_apply, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [Matrix.trace_smul, trace_lindbladChannel, smul_zero]
/-- The total Lindblad dissipator with real rates `γ` preserves Hermiticity of `ρ`. -/
theorem isHermitian_lindbladSuperop [Fintype m] (γ : m → ℝ) (L : m → Matrix nS nS ℂ)
    {ρ : Matrix nS nS ℂ} (hρ : ρ.IsHermitian) : (lindbladSuperop γ L ρ).IsHermitian := by
  rw [Matrix.IsHermitian, lindbladSuperop_apply, conjTranspose_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [conjTranspose_smul, star_def, conj_ofReal, (isHermitian_lindbladChannel (L l) hρ).eq]
/-- Differential Lindblad master equation solution predicate on `[0, T]`. -/
def IsLindbladSolution [Fintype m] (H_bar : ℝ → Matrix nS nS ℂ) (γ : m → ℝ)
    (L : m → Matrix nS nS ℂ) (ρ_S : ℝ → Matrix nS nS ℂ) (T : ℝ) : Prop :=
  ContinuousOn ρ_S (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt ρ_S
    (-Complex.I • (H_bar t * ρ_S t - ρ_S t * H_bar t) + lindbladSuperop γ L (ρ_S t)) (Icc 0 T) t
@[simp] theorem isLindbladSolution_iff [Fintype m] {H_bar : ℝ → Matrix nS nS ℂ} {γ : m → ℝ}
    {L : m → Matrix nS nS ℂ} {ρ_S : ℝ → Matrix nS nS ℂ} {T : ℝ} :
    IsLindbladSolution H_bar γ L ρ_S T ↔ ContinuousOn ρ_S (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ρ_S (-Complex.I • (H_bar t * ρ_S t - ρ_S t * H_bar t) +
        lindbladSuperop γ L (ρ_S t)) (Icc 0 T) t := by rfl
variable [DecidableEq nS]
omit [Fintype nS] in
/-- Vectorized commutator superoperator `A = I_S ⊗ H_bar - H_barᵀ ⊗ I_S` on `nS × nS`. -/
def lindbladHamLift (H_bar : Matrix nS nS ℂ) : Matrix (nS × nS) (nS × nS) ℂ :=
  1 ⊗ₖ H_bar - H_barᵀ ⊗ₖ 1
omit [Fintype nS] in
@[simp] theorem lindbladHamLift_apply (H_bar : Matrix nS nS ℂ) :
    lindbladHamLift H_bar = (1 : Matrix nS nS ℂ) ⊗ₖ H_bar - H_barᵀ ⊗ₖ 1 := by rfl
/-- Vectorized single-channel Lindblad dissipator on `nS × nS`. -/
def lindbladDissipatorLift (L : Matrix nS nS ℂ) : Matrix (nS × nS) (nS × nS) ℂ :=
  L.map star ⊗ₖ L - ((2⁻¹ : ℝ) : ℂ) • (1 ⊗ₖ (Lᴴ * L) + (Lᴴ * L)ᵀ ⊗ₖ 1)
@[simp] theorem lindbladDissipatorLift_apply (L : Matrix nS nS ℂ) : lindbladDissipatorLift L =
    L.map star ⊗ₖ L - ((2⁻¹ : ℝ) : ℂ) • (1 ⊗ₖ (Lᴴ * L) + (Lᴴ * L)ᵀ ⊗ₖ 1) := by rfl
/-- Total vectorized Lindblad dissipator `D = ∑ ℓ, γ_ℓ D_ℓ` on `nS × nS`. -/
def lindbladTotalDissipatorLift [Fintype m] (γ : m → ℝ) (L : m → Matrix nS nS ℂ) :
    Matrix (nS × nS) (nS × nS) ℂ := ∑ l, (γ l : ℂ) • lindbladDissipatorLift (L l)
theorem lindbladTotalDissipatorLift_def [Fintype m] (γ : m → ℝ) (L : m → Matrix nS nS ℂ) :
    lindbladTotalDissipatorLift γ L = ∑ l, (γ l : ℂ) • lindbladDissipatorLift (L l) := by rfl
private theorem transpose_map_star {p q : Type*} (M : Matrix p q ℂ) : (M.map star)ᵀ = Mᴴ := by
  ext; rfl
private theorem conjTranspose_map_star {p q : Type*} (M : Matrix p q ℂ) : (M.map star)ᴴ = Mᵀ := by
  ext; simp
private theorem map_star_mul {l p q : Type*} [Fintype p] (A : Matrix l p ℂ) (B : Matrix p q ℂ) :
    (A * B).map star = A.map star * B.map star := by ext; simp [Matrix.mul_apply]
private theorem map_star_one {n : Type*} [DecidableEq n] : (1 : Matrix n n ℂ).map star = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
private theorem sum_mulVec {d : Type*} [Fintype m] [Fintype d]
    (M : m → Matrix d d ℂ) (v : d → ℂ) : (∑ l : m, M l) *ᵥ v = ∑ l : m, M l *ᵥ v := by
  ext p; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
/-- Column-stacking Roth vectorization of the commutator `[H_bar, ρ]` via `lindbladHamLift`. -/
theorem vec_commutator_eq_lindbladHamLift_mulVec (H_bar ρ : Matrix nS nS ℂ) :
    (H_bar * ρ - ρ * H_bar).vec = lindbladHamLift H_bar *ᵥ ρ.vec := by
  rw [lindbladHamLift_apply, Matrix.sub_mulVec, Matrix.kronecker_mulVec_vec,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.transpose_transpose, Matrix.vec_sub]
/-- Column-stacking vectorization of a single Lindblad channel via `lindbladDissipatorLift`. -/
theorem vec_lindbladChannel_eq_lindbladDissipatorLift_mulVec (L ρ : Matrix nS nS ℂ) :
    (lindbladChannel L ρ).vec = lindbladDissipatorLift L *ᵥ ρ.vec := by
  rw [lindbladDissipatorLift_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    transpose_map_star, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.transpose_transpose, ← Matrix.vec_add, ← Matrix.vec_smul, ← Matrix.vec_sub,
    lindbladChannel_apply]
/-- Column-stacking vectorization of `lindbladSuperop` via `lindbladTotalDissipatorLift`. -/
theorem vec_lindbladSuperop_eq_lindbladTotalDissipatorLift_mulVec [Fintype m]
    (γ : m → ℝ) (L : m → Matrix nS nS ℂ) (ρ : Matrix nS nS ℂ) :
    (lindbladSuperop γ L ρ).vec = lindbladTotalDissipatorLift γ L *ᵥ ρ.vec := by
  rw [lindbladSuperop_apply, lindbladTotalDissipatorLift_def, Matrix.vec_sum, sum_mulVec]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.vec_smul, Matrix.smul_mulVec, vec_lindbladChannel_eq_lindbladDissipatorLift_mulVec]
/-- Vectorized linear differential equation on `[0, T]` satisfied by an `IsLindbladSolution`. -/
theorem hasDerivWithinAt_vec_of_isLindbladSolution [Fintype m] {H_bar : ℝ → Matrix nS nS ℂ}
    {γ : m → ℝ} {L : m → Matrix nS nS ℂ} {ρ_S : ℝ → Matrix nS nS ℂ} {T : ℝ}
    (h : IsLindbladSolution H_bar γ L ρ_S T) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (ρ_S s).vec)
      ((-Complex.I • lindbladHamLift (H_bar t) + lindbladTotalDissipatorLift γ L) *ᵥ (ρ_S t).vec)
      (Icc 0 T) t := fun t ht ↦ by
  have hd := (vecCLM nS).hasFDerivAt.comp_hasDerivWithinAt t ((isLindbladSolution_iff.mp h).2 t ht)
  change HasDerivWithinAt (fun s ↦ (ρ_S s).vec)
    ((-Complex.I • (H_bar t * ρ_S t - ρ_S t * H_bar t) + lindbladSuperop γ L (ρ_S t)).vec)
    (Icc 0 T) t at hd
  rwa [Matrix.vec_add, Matrix.vec_smul, vec_commutator_eq_lindbladHamLift_mulVec,
    vec_lindbladSuperop_eq_lindbladTotalDissipatorLift_mulVec, ← Matrix.smul_mulVec,
    ← Matrix.add_mulVec] at hd
omit [Fintype nS] [DecidableEq nS] in
/-- Nominal unitary channel superoperator `Φ_S(t) = U_S(t)^* ⊗ U_S(t)` on `nS × nS`. -/
def lindbladNomSuperop (U_S : ℝ → Matrix nS nS ℂ) (t : ℝ) : Matrix (nS × nS) (nS × nS) ℂ :=
  (U_S t).map star ⊗ₖ U_S t
omit [Fintype nS] [DecidableEq nS] in
@[simp] theorem lindbladNomSuperop_apply (U_S : ℝ → Matrix nS nS ℂ) (t : ℝ) :
    lindbladNomSuperop U_S t = (U_S t).map star ⊗ₖ U_S t := by rfl
/-- Pointwise unitarity of `lindbladNomSuperop U_S t` when `U_S t` is unitary. -/
theorem lindbladNomSuperop_mem_unitaryGroup {U_S : ℝ → Matrix nS nS ℂ} {t : ℝ}
    (hU : U_S t ∈ Matrix.unitaryGroup nS ℂ) :
    lindbladNomSuperop U_S t ∈ Matrix.unitaryGroup (nS × nS) ℂ := by
  have hUU : U_S t * (U_S t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine kronecker_mem_unitaryGroup ?_ hU
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, show (U_S t).map star * ((U_S t).map star)ᴴ =
    (U_S t * (U_S t)ᴴ).map star from by rw [map_star_mul]; rfl, hUU, map_star_one]
/-- Interaction-picture Lindblad channel generator `G_ℓ(t) = Φ_S(t)ᴴ D_ℓ Φ_S(t)` on `nS × nS`. -/
def lindbladIntDissipator (U_S : ℝ → Matrix nS nS ℂ) (L : Matrix nS nS ℂ) (t : ℝ) :
    Matrix (nS × nS) (nS × nS) ℂ :=
  (lindbladNomSuperop U_S t)ᴴ * lindbladDissipatorLift L * lindbladNomSuperop U_S t
@[simp] theorem lindbladIntDissipator_apply (U_S : ℝ → Matrix nS nS ℂ) (L : Matrix nS nS ℂ)
    (t : ℝ) : lindbladIntDissipator U_S L t =
    (lindbladNomSuperop U_S t)ᴴ * lindbladDissipatorLift L * lindbladNomSuperop U_S t := by rfl
/-- Kronecker expansion of `lindbladIntDissipator U_S L t` when `U_S t` is unitary. -/
theorem lindbladIntDissipator_eq {U_S : ℝ → Matrix nS nS ℂ} (L : Matrix nS nS ℂ) {t : ℝ}
    (hU : U_S t ∈ Matrix.unitaryGroup nS ℂ) : lindbladIntDissipator U_S L t =
      ((U_S t)ᴴ * L * U_S t).map star ⊗ₖ ((U_S t)ᴴ * L * U_S t) - ((2⁻¹ : ℝ) : ℂ) •
        (1 ⊗ₖ ((U_S t)ᴴ * (Lᴴ * L) * U_S t) + ((U_S t)ᴴ * (Lᴴ * L) * U_S t)ᵀ ⊗ₖ 1) := by
  have hUU : (U_S t)ᴴ * U_S t = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hU_tr : (U_S t)ᵀ = ((U_S t)ᴴ).map star := by ext; simp
  have hUU_star : (U_S t)ᵀ * (U_S t).map star = 1 := by
    rw [hU_tr, ← map_star_mul, hUU, map_star_one]
  have hL_star : (U_S t)ᵀ * L.map star * (U_S t).map star = ((U_S t)ᴴ * L * U_S t).map star := by
    rw [hU_tr, ← map_star_mul, ← map_star_mul]
  have hM_tr : (U_S t)ᵀ * (Lᴴ * L)ᵀ * (U_S t).map star = ((U_S t)ᴴ * (Lᴴ * L) * U_S t)ᵀ := by
    rw [show (U_S t).map star = ((U_S t)ᴴ)ᵀ from by ext; rfl, ← transpose_mul, ← transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [lindbladIntDissipator_apply, lindbladNomSuperop_apply, conjTranspose_kronecker,
    conjTranspose_map_star, lindbladDissipatorLift_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, ← mul_kronecker_mul, Matrix.mul_one, hL_star, hUU_star, hM_tr, hUU]
/-- Counterexample on `Fin 2` (`IsSchrodingerPropagator H_S U_S T`, `0 < T`, Hermitian `H_S`) to the
unconjugated and mistransposed expansion of `G_ℓ(t) = Φ_S(t)ᴴ D_ℓ Φ_S(t)`. -/
theorem exists_counterexample_lindblad_intDissipator_unrepaired :
    ∃ (H_S U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ) (T t : ℝ),
      0 < T ∧ t ∈ Icc 0 T ∧ (∀ s ∈ Icc 0 T, (H_S s).IsHermitian) ∧
      IsSchrodingerPropagator H_S U_S T ∧
      lindbladIntDissipator U_S L t ≠
        (U_S t * L * U_S t).map star ⊗ₖ (U_S t * L * U_S t) - ((2⁻¹ : ℝ) : ℂ) •
          (1 ⊗ₖ (((U_S t)ᴴ * (Lᴴ * L) * U_S t)ᵀ) + ((U_S t)ᴴ * (Lᴴ * L) * U_S t) ⊗ₖ 1) := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let φ : ℝ → ℂ := fun s ↦ Complex.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (s : ℂ))
  let H_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (-(Real.pi / 2 : ℝ) : ℂ) • P₀
  let U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ φ s • P₀ + P₁
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0)
  have hHS : ∀ s ∈ Icc (0 : ℝ) 1, (H_S s).IsHermitian := fun _ _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_S, P₀]
  have hUS : IsSchrodingerPropagator H_S U_S 1 := by
    have hd : ∀ s : ℝ, HasDerivAt U_S (-Complex.I • (H_S s * U_S s)) s := fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (u : ℂ))
          (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
          (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
      have h1 := ((hlin.cexp).smul_const P₀).add_const P₁
      have heq : (φ s * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) • P₀ =
          -Complex.I • (H_S s * U_S s) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [H_S, U_S, P₀, P₁, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rwa [heq] at h1
    exact isSchrodingerPropagator_iff.mpr ⟨fun s _ ↦ (hd s).continuousAt.continuousWithinAt,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [U_S, φ, P₀, P₁],
      fun s _ ↦ (hd s).hasDerivWithinAt⟩
  have hUS1 : U_S 1 = Matrix.diagonal ![Complex.I, 1] := by
    have hφ1 : φ 1 = Complex.I := by
      have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_mul_I]; norm_cast; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simpa [φ, mul_comm] using hexp
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_S, hφ1, P₀, P₁]
  refine ⟨H_S, U_S, L, 1, 1, zero_lt_one, ⟨zero_le_one, le_rfl⟩, hHS, hUS, fun heq ↦ ?_⟩
  rw [lindbladIntDissipator_eq L (hUS.mem_unitaryGroup hHS 1 ⟨zero_le_one, le_rfl⟩), hUS1] at heq
  have h01 := congr_arg Complex.re (congr_fun₂ heq (0, 1) (1, 0))
  simp [L, Matrix.kroneckerMap_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01
variable [Fintype m] {H_S H_Scoh U_S : ℝ → Matrix nS nS ℂ} {γ : m → ℝ} {L : m → Matrix nS nS ℂ}
  {V : ℝ → Matrix (nS × nS) (nS × nS) ℂ} {T : ℝ}
/-- Vectorized Lindblad evolution from interaction propagator `V` including `H_Scoh`. -/
theorem hasDerivWithinAt_lindblad_interaction_vec (ρ_0 : Matrix nS nS ℂ)
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hV0 : V 0 = 1) (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      ((-Complex.I • ((lindbladNomSuperop U_S t)ᴴ * lindbladHamLift (H_Scoh t) *
        lindbladNomSuperop U_S t) + ∑ l, (γ l : ℂ) • lindbladIntDissipator U_S (L l) t) * V t)
      (Icc 0 T) t) :
    (lindbladNomSuperop U_S 0 * V 0) *ᵥ ρ_0.vec = ρ_0.vec ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (lindbladNomSuperop U_S s * V s) *ᵥ ρ_0.vec)
        ((-Complex.I • lindbladHamLift (H_S t + H_Scoh t) + lindbladTotalDissipatorLift γ L) *ᵥ
          ((lindbladNomSuperop U_S t * V t) *ᵥ ρ_0.vec)) (Icc 0 T) t := by
  rcases isSchrodingerPropagator_iff.mp hUS with ⟨_, hUS0, hUS_d⟩
  refine ⟨by rw [lindbladNomSuperop_apply, hUS0, map_star_one, one_kronecker_one, hV0,
      Matrix.mul_one, Matrix.one_mulVec], fun t ht ↦ ?_⟩
  have hΦ_r : lindbladNomSuperop U_S t * (lindbladNomSuperop U_S t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp (lindbladNomSuperop_mem_unitaryGroup (hUS.mem_unitaryGroup hHS t ht))
  have hdU_star : HasDerivWithinAt (fun s ↦ (U_S s).map star)
      (Complex.I • ((H_S t)ᵀ * (U_S t).map star)) (Icc 0 T) t := by
    have hd := (mapStarCLM nS).hasFDerivAt.comp_hasDerivWithinAt t (hUS_d t ht)
    change HasDerivWithinAt (fun s ↦ (U_S s).map star)
      ((-Complex.I • (H_S t * U_S t)).map star) (Icc 0 T) t at hd
    convert hd using 1; ext i j; simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.transpose_apply, smul_eq_mul, star_def, map_mul, map_neg, conj_I, neg_neg, map_sum]
    exact congr_arg (Complex.I * ·) (Finset.sum_congr rfl fun k _ ↦
      congr_arg (· * _) (congr_fun₂ (hHS t ht).eq k i).symm)
  have hdΦ : HasDerivWithinAt (lindbladNomSuperop U_S)
      (-Complex.I • (lindbladHamLift (H_S t) * lindbladNomSuperop U_S t)) (Icc 0 T) t := by
    rw [funext (lindbladNomSuperop_apply U_S)]
    convert hasDerivWithinAt_kronecker hdU_star (hUS_d t ht) using 1; dsimp only
    rw [smul_kronecker, kronecker_smul, lindbladHamLift_apply, Matrix.sub_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, smul_sub,
      neg_smul, neg_smul, sub_neg_eq_add, add_comm]
  set Φ := lindbladNomSuperop U_S t
  have hc : ∀ M, Φ * (Φᴴ * M * Φ) = M * Φ := fun M ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hΦ_r, Matrix.one_mul]
  have hdProd : HasDerivWithinAt (fun s ↦ lindbladNomSuperop U_S s * V s)
      ((-Complex.I • lindbladHamLift (H_S t + H_Scoh t) + lindbladTotalDissipatorLift γ L) *
        (Φ * V t)) (Icc 0 T) t := by
    convert hdΦ.mul (hV t ht) using 1
    have hs : Φ * ∑ l, (γ l : ℂ) • lindbladIntDissipator U_S (L l) t =
        lindbladTotalDissipatorLift γ L * Φ := by
      rw [Matrix.mul_sum, lindbladTotalDissipatorLift_def, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, lindbladIntDissipator_apply, hc]
    rw [← Matrix.mul_assoc Φ, Matrix.mul_add, Matrix.mul_smul, hc, hs]
    simp only [lindbladHamLift_apply, kronecker_add, transpose_add, add_kronecker, Matrix.add_mul,
      Matrix.sub_mul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc]; abel
  simpa [mulVecConstCLM, matrixCLM, Function.comp_def, ← Matrix.mulVec_mulVec] using
    (mulVecConstCLM ρ_0.vec).hasFDerivAt.comp_hasDerivWithinAt t hdProd
/-- Vectorized Lindblad evolution from interaction propagator `V` when `H_Scoh = 0`. -/
theorem hasDerivWithinAt_lindblad_interaction_vec_zero_coh (ρ_0 : Matrix nS nS ℂ)
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hV0 : V 0 = 1) (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      ((∑ l, (γ l : ℂ) • lindbladIntDissipator U_S (L l) t) * V t) (Icc 0 T) t) :
    (lindbladNomSuperop U_S 0 * V 0) *ᵥ ρ_0.vec = ρ_0.vec ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (lindbladNomSuperop U_S s * V s) *ᵥ ρ_0.vec)
        ((-Complex.I • lindbladHamLift (H_S t) + lindbladTotalDissipatorLift γ L) *ᵥ
          ((lindbladNomSuperop U_S t * V t) *ᵥ ρ_0.vec)) (Icc 0 T) t := by
  have h0 : lindbladHamLift (0 : Matrix nS nS ℂ) = 0 := by simp [lindbladHamLift_apply]
  simpa [add_zero] using hasDerivWithinAt_lindblad_interaction_vec (H_Scoh := 0) ρ_0 hUS hHS hV0
    fun t ht ↦ by simpa [h0] using hV t ht
/-- Counterexample on `Fin 2` where the `H_Scoh = 0` interaction ODE fails for `H_Scoh ≠ 0`. -/
theorem exists_counterexample_lindblad_ode_nonzero_coh :
    ∃ (H_S H_Scoh U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (γ : Fin 1 → ℝ)
      (L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (V : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (ρ_0 : Matrix (Fin 2) (Fin 2) ℂ), ρ_0.IsDensityMatrix ∧ IsSchrodingerPropagator H_S U_S 1 ∧
      (∀ t ∈ Icc 0 1, (H_S t).IsHermitian) ∧ (∀ t ∈ Icc 0 1, (H_Scoh t).IsHermitian) ∧
      H_Scoh ≠ 0 ∧ (∀ l, 0 ≤ γ l) ∧ V 0 = 1 ∧ (∀ t ∈ Icc 0 1,
        HasDerivWithinAt V ((∑ l, (γ l : ℂ) • lindbladIntDissipator U_S (L l) t) * V t)
          (Icc 0 1) t) ∧ ¬ HasDerivWithinAt (fun s ↦ (lindbladNomSuperop U_S s * V s) *ᵥ ρ_0.vec)
        ((-Complex.I • lindbladHamLift (H_S 0 + H_Scoh 0) + lindbladTotalDissipatorLift γ L) *ᵥ
          ((lindbladNomSuperop U_S 0 * V 0) *ᵥ ρ_0.vec)) (Icc 0 1) 0 := by
  let H_Scoh : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.diagonal ![1, -1]
  let ρ_0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun _ _ : Fin 2 ↦ (2⁻¹ : ℂ))
  have hρ : ρ_0.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨by
    convert (posSemidef_vecMulVec_self_star (1 : Fin 2 → ℂ)).smul (by positivity : (0 : ℝ) ≤ 2⁻¹)
    ext; simp [ρ_0, Complex.real_smul],
    by simp only [ρ_0, trace, diag_apply, of_apply, Fin.sum_univ_two]; norm_num⟩
  refine ⟨0, H_Scoh, fun _ ↦ 1, 0, 0, fun _ ↦ 1, ρ_0, hρ, isSchrodingerPropagator_iff.mpr
    ⟨continuousOn_const, rfl, fun t _ ↦ by simpa using hasDerivWithinAt_const t (Icc 0 1) 1⟩,
    fun _ _ ↦ isHermitian_zero, fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [H_Scoh],
    fun h ↦ by simpa [H_Scoh] using congr_fun₂ (congr_fun h 0) 0 0, fun _ ↦ le_rfl, rfl,
    fun t _ ↦ by simpa using hasDerivWithinAt_const t (Icc 0 1) 1, fun hd ↦ ?_⟩
  rw [show (fun s ↦ (lindbladNomSuperop (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) s * 1) *ᵥ
      ρ_0.vec) = fun _ ↦ ρ_0.vec by ext s; simp [lindbladNomSuperop_apply]] at hd
  have h0 := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv (Icc 0 1) hd
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) ρ_0.vec)
  simp only [Pi.zero_apply, zero_add, lindbladTotalDissipatorLift_def, ofReal_zero, zero_smul,
    Finset.sum_const_zero, add_zero, lindbladNomSuperop_apply, map_star_one, one_kronecker_one,
    mul_one, one_mulVec, smul_mulVec, ← vec_commutator_eq_lindbladHamLift_mulVec, ← vec_smul] at h0
  have h01 := congr_arg Complex.im (congr_fun h0 (0, 1))
  simp only [H_Scoh, ρ_0, vec] at h01; norm_num at h01
/-- Bellman-Grönwall operator-norm deviation bound for a linear propagator `V` on `[0, T]`. -/
theorem norm_lindblad_propagator_sub_one_le_exp_sub_one {d : Type*} [Fintype d] [DecidableEq d]
    {G V : ℝ → Matrix d d ℂ} (hT : 0 < T) (hG_cont : ContinuousOn G (Icc 0 T))
    (hV_cont : ContinuousOn V (Icc 0 T)) (hV0 : V 0 = 1)
    (hV_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (G t * V t) (Icc 0 T) t) :
    ‖V T - 1‖ ≤ Real.exp (∫ t in (0 : ℝ)..T, ‖G t‖) - 1 ∧
      ∀ Om_L : ℝ, (∀ t ∈ Icc 0 T, ‖G t‖ ≤ Om_L) → ‖V T - 1‖ ≤ Real.exp (T * Om_L) - 1 := by
  have hu_cont : ContinuousOn (fun s ↦ ‖V s - 1‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hV_cont.sub continuousOn_const)
  have hδ_cont : ContinuousOn (fun s ↦ ‖G s‖) (Icc 0 T) := continuous_norm.comp_continuousOn hG_cont
  have hu_le : ∀ r ∈ Icc 0 T, ‖V r - 1‖ ≤ ∫ s in 0..r, ‖G s‖ * (1 + ‖V s - 1‖) := fun r hr ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hV_cont.mono (Icc_subset_Icc_right hr.2))
      (fun s hs ↦ (hV_deriv s ⟨hs.1.le, hs.2.le.trans hr.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2)))
      (((hG_cont.mul hV_cont).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
    rw [hV0] at hftc; rw [← hftc]
    exact intervalIntegral.norm_integral_le_of_norm_le hr.1 (Filter.Eventually.of_forall fun s _ ↦
      by rw [show G s * V s = G s + G s * (V s - 1) by rw [mul_sub, mul_one, add_sub_cancel]]
         exact ((norm_add_le _ _).trans (add_le_add le_rfl (l2_opNorm_mul _ _))).trans_eq
           (mul_one_add _ _).symm) (((hδ_cont.mul (continuousOn_const.add hu_cont)).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
  have hbnd := bellman_gronwall_coddington_levinson hu_cont hδ_cont (fun _ _ ↦ norm_nonneg _)
    hu_le ⟨hT.le, le_rfl⟩
  refine ⟨hbnd, fun Om_L hOm ↦ hbnd.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)⟩
  exact (intervalIntegral.integral_mono_on hT.le (hδ_cont.intervalIntegrable_of_Icc hT.le)
    intervalIntegrable_const hOm).trans_eq (by simp [smul_eq_mul])
end LindbladExtension
/-! ### 2. Ancilla tripartite system-ancilla-bath extension -/
section AncillaExtension
variable {nS nA nB α β γ : Type*} [DecidableEq nS] [DecidableEq nA]
/-- Nominal system-ancilla Hamiltonian on `nS × nA`. -/
def ancillaNominalHam [Fintype α] (H_S : ℝ → Matrix nS nS ℂ) (H_A : ℝ → Matrix nA nA ℂ)
    (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ) (t : ℝ) : Matrix (nS × nA) (nS × nA) ℂ :=
  H_S t ⊗ₖ 1 + 1 ⊗ₖ H_A t + ∑ a, S' a ⊗ₖ A' a
@[simp] theorem ancillaNominalHam_apply [Fintype α] (H_S : ℝ → Matrix nS nS ℂ)
    (H_A : ℝ → Matrix nA nA ℂ) (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ) (t : ℝ) :
    ancillaNominalHam H_S H_A S' A' t = H_S t ⊗ₖ 1 + 1 ⊗ₖ H_A t + ∑ a, S' a ⊗ₖ A' a := by rfl
/-- Coherent error system-ancilla Hamiltonian on `nS × nA`. -/
def ancillaCoherentHam [Fintype α] (H_Scoh : ℝ → Matrix nS nS ℂ) (H_Acoh : ℝ → Matrix nA nA ℂ)
    (ε : α → ℝ) (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ) (t : ℝ) :
    Matrix (nS × nA) (nS × nA) ℂ :=
  H_Scoh t ⊗ₖ 1 + 1 ⊗ₖ H_Acoh t + ∑ a, (ε a : ℂ) • (S' a ⊗ₖ A' a)
@[simp] theorem ancillaCoherentHam_apply [Fintype α] (H_Scoh : ℝ → Matrix nS nS ℂ)
    (H_Acoh : ℝ → Matrix nA nA ℂ) (ε : α → ℝ) (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ)
    (t : ℝ) : ancillaCoherentHam H_Scoh H_Acoh ε S' A' t =
      H_Scoh t ⊗ₖ 1 + 1 ⊗ₖ H_Acoh t + ∑ a, (ε a : ℂ) • (S' a ⊗ₖ A' a) := by rfl
/-- Tripartite system-ancilla-bath coupling Hamiltonian on `(nS × nA) × nB`. -/
def ancillaBathCoupling [Fintype β] [Fintype γ] (S_b : β → Matrix nS nS ℂ)
    (B_S : β → Matrix nB nB ℂ) (A_g : γ → Matrix nA nA ℂ) (B_A : γ → Matrix nB nB ℂ) :
    Matrix ((nS × nA) × nB) ((nS × nA) × nB) ℂ :=
  (∑ b, (S_b b ⊗ₖ 1) ⊗ₖ B_S b) + (∑ g, (1 ⊗ₖ A_g g) ⊗ₖ B_A g)
theorem ancillaBathCoupling_def [Fintype β] [Fintype γ] (S_b : β → Matrix nS nS ℂ)
    (B_S : β → Matrix nB nB ℂ) (A_g : γ → Matrix nA nA ℂ) (B_A : γ → Matrix nB nB ℂ) :
    ancillaBathCoupling S_b B_S A_g B_A = (∑ b, (S_b b ⊗ₖ (1 : Matrix nA nA ℂ)) ⊗ₖ B_S b) +
      (∑ g, ((1 : Matrix nS nS ℂ) ⊗ₖ A_g g) ⊗ₖ B_A g) := by rfl
variable [DecidableEq nB] [Fintype α] [Fintype β] [Fintype γ]
/-- Total tripartite system-ancilla-bath Hamiltonian on `(nS × nA) × nB`. -/
def ancillaTotalHam (H_S : ℝ → Matrix nS nS ℂ) (H_A : ℝ → Matrix nA nA ℂ)
    (H_Scoh : ℝ → Matrix nS nS ℂ) (H_Acoh : ℝ → Matrix nA nA ℂ) (ε : α → ℝ)
    (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ) (H_B : Matrix nB nB ℂ)
    (S_b : β → Matrix nS nS ℂ) (B_S : β → Matrix nB nB ℂ) (A_g : γ → Matrix nA nA ℂ)
    (B_A : γ → Matrix nB nB ℂ) (t : ℝ) : Matrix ((nS × nA) × nB) ((nS × nA) × nB) ℂ :=
  (ancillaNominalHam H_S H_A S' A' t + ancillaCoherentHam H_Scoh H_Acoh ε S' A' t) ⊗ₖ 1 +
    ((1 : Matrix nS nS ℂ) ⊗ₖ (1 : Matrix nA nA ℂ)) ⊗ₖ H_B + ancillaBathCoupling S_b B_S A_g B_A
@[simp] theorem ancillaTotalHam_apply (H_S : ℝ → Matrix nS nS ℂ) (H_A : ℝ → Matrix nA nA ℂ)
    (H_Scoh : ℝ → Matrix nS nS ℂ) (H_Acoh : ℝ → Matrix nA nA ℂ) (ε : α → ℝ)
    (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ) (H_B : Matrix nB nB ℂ)
    (S_b : β → Matrix nS nS ℂ) (B_S : β → Matrix nB nB ℂ) (A_g : γ → Matrix nA nA ℂ)
    (B_A : γ → Matrix nB nB ℂ) (t : ℝ) :
    ancillaTotalHam H_S H_A H_Scoh H_Acoh ε S' A' H_B S_b B_S A_g B_A t =
      (ancillaNominalHam H_S H_A S' A' t + ancillaCoherentHam H_Scoh H_Acoh ε S' A' t) ⊗ₖ
        (1 : Matrix nB nB ℂ) + ((1 : Matrix nS nS ℂ) ⊗ₖ (1 : Matrix nA nA ℂ)) ⊗ₖ H_B +
        ancillaBathCoupling S_b B_S A_g B_A := by rfl
/-- Identification of `ancillaTotalHam` with `bipartiteHamiltonian` over `(nS × nA) × nB`. -/
theorem ancillaTotalHam_eq_bipartiteHamiltonian (H_S : ℝ → Matrix nS nS ℂ)
    (H_A : ℝ → Matrix nA nA ℂ) (H_Scoh : ℝ → Matrix nS nS ℂ) (H_Acoh : ℝ → Matrix nA nA ℂ)
    (ε : α → ℝ) (S' : α → Matrix nS nS ℂ) (A' : α → Matrix nA nA ℂ) (H_B : Matrix nB nB ℂ)
    (S_b : β → Matrix nS nS ℂ) (B_S : β → Matrix nB nB ℂ) (A_g : γ → Matrix nA nA ℂ)
    (B_A : γ → Matrix nB nB ℂ) (t : ℝ) :
    ancillaTotalHam H_S H_A H_Scoh H_Acoh ε S' A' H_B S_b B_S A_g B_A t =
      bipartiteHamiltonian (ancillaNominalHam H_S H_A S' A')
        (ancillaCoherentHam H_Scoh H_Acoh ε S' A') H_B
        (couplingHamiltonian (Sum.elim (fun b ↦ S_b b ⊗ₖ 1) (fun g ↦ 1 ⊗ₖ A_g g))
          (Sum.elim B_S B_A)) t := by
  rw [ancillaTotalHam_apply, bipartiteHamiltonian_apply, one_kronecker_one,
    ancillaBathCoupling_def, couplingHamiltonian_def, Fintype.sum_sum_type]; simp
variable [Fintype nS] [Fintype nA] [Fintype nB] {H_S H_Scoh : ℝ → Matrix nS nS ℂ}
  {H_A H_Acoh : ℝ → Matrix nA nA ℂ} {ε : α → ℝ} {S' : α → Matrix nS nS ℂ} {A' : α → Matrix nA nA ℂ}
  {U_SA : ℝ → Matrix (nS × nA) (nS × nA) ℂ} {H_B : Matrix nB nB ℂ} {U_B : ℝ → Matrix nB nB ℂ}
  {S_b : β → Matrix nS nS ℂ} {B_S : β → Matrix nB nB ℂ} {A_g : γ → Matrix nA nA ℂ}
  {B_A : γ → Matrix nB nB ℂ}
/-- Operator-norm bound on the tripartite system-ancilla-bath interaction Hamiltonian. -/
theorem ancilla_interactionUncertaintyHam_norm_le {t : ℝ}
    (hUSA : U_SA t ∈ Matrix.unitaryGroup (nS × nA) ℂ) (hUB : U_B t ∈ Matrix.unitaryGroup nB ℂ) :
    ‖interactionUncertaintyHam U_SA (ancillaCoherentHam H_Scoh H_Acoh ε S' A') U_B
        (Sum.elim (fun b ↦ S_b b ⊗ₖ 1) (fun g ↦ 1 ⊗ₖ A_g g)) (Sum.elim B_S B_A) t‖ ≤
      ‖ancillaCoherentHam H_Scoh H_Acoh ε S' A' t‖ +
        (∑ b : β, ‖S_b b‖ * ‖B_S b‖) + (∑ g : γ, ‖A_g g‖ * ‖B_A g‖) := by
  refine (interactionUncertaintyHam_norm_le _ _ hUSA hUB).trans ?_
  rw [Fintype.sum_sum_type, add_assoc]; refine add_le_add le_rfl (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ((l2_opNorm_kronecker_le _ _).trans
      ((mul_le_mul_of_nonneg_left l2_opNorm_one_le (norm_nonneg _)).trans_eq (mul_one _)))
      (norm_nonneg _)
  · exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right ((l2_opNorm_kronecker_le _ _).trans
      ((mul_le_mul_of_nonneg_right l2_opNorm_one_le (norm_nonneg _)).trans_eq (one_mul _)))
      (norm_nonneg _)
/-- Worst-case and average gate-fidelity lower bounds for the system-ancilla-bath model. -/
theorem ancilla_performanceLimitBound_le_fidelities [Nonempty nS] [Nonempty nA] [Nonempty nB]
    {W_SA : Matrix (nS × nA) (nS × nA) ℂ} {U : ℝ → Matrix ((nS × nA) × nB) ((nS × nA) × nB) ℂ}
    {T Om_unc Om_avg Om_dev : ℝ} (hT : 0 < T) (hW : W_SA ∈ Matrix.unitaryGroup (nS × nA) ℂ)
    (hUSA : IsSchrodingerPropagator (ancillaNominalHam H_S H_A S' A') U_SA T)
    (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian) (hHA : ∀ t ∈ Icc 0 T, (H_A t).IsHermitian)
    (hS' : ∀ a, (S' a).IsHermitian) (hA' : ∀ a, (A' a).IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hU : IsSchrodingerPropagator
      (ancillaTotalHam H_S H_A H_Scoh H_Acoh ε S' A' H_B S_b B_S A_g B_A) U T)
    (hnom : nominalFidelity W_SA (U_SA T) = 1)
    (hScoh_cont : ContinuousOn H_Scoh (Icc 0 T)) (hAcoh_cont : ContinuousOn H_Acoh (Icc 0 T))
    (hScoh_herm : ∀ t ∈ Icc 0 T, (H_Scoh t).IsHermitian)
    (hAcoh_herm : ∀ t ∈ Icc 0 T, (H_Acoh t).IsHermitian)
    (hSb : ∀ b, (S_b b).IsHermitian) (hBS : ∀ b, (B_S b).IsHermitian)
    (hAg : ∀ g, (A_g g).IsHermitian) (hBA : ∀ g, (B_A g).IsHermitian)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖ancillaCoherentHam H_Scoh H_Acoh ε S' A' t‖ +
        (∑ b : β, ‖S_b b‖ * ‖B_S b‖) + (∑ g : γ, ‖A_g g‖ * ‖B_A g‖) ≤ Om_unc)
    (hOm_avg : ‖timeAvg T (interactionUncertaintyHam U_SA
        (ancillaCoherentHam H_Scoh H_Acoh ε S' A') U_B
        (Sum.elim (fun b ↦ S_b b ⊗ₖ 1) (fun g ↦ 1 ⊗ₖ A_g g)) (Sum.elim B_S B_A))‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T,
      ‖interactionUncertaintyHam U_SA (ancillaCoherentHam H_Scoh H_Acoh ε S' A') U_B
          (Sum.elim (fun b ↦ S_b b ⊗ₖ 1) (fun g ↦ 1 ⊗ₖ A_g g)) (Sum.elim B_S B_A) t -
        timeAvg T (interactionUncertaintyHam U_SA (ancillaCoherentHam H_Scoh H_Acoh ε S' A') U_B
          (Sum.elim (fun b ↦ S_b b ⊗ₖ 1) (fun g ↦ 1 ⊗ₖ A_g g)) (Sum.elim B_S B_A))‖ ≤ Om_dev) :
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        worstCaseFidelity ((W_SA ⊗ₖ U_B T)ᴴ * U T) ∧
      performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        averageFidelity ((W_SA ⊗ₖ U_B T)ᴴ * U T) := by
  have hHSA_herm : ∀ t ∈ Icc 0 T, (ancillaNominalHam H_S H_A S' A' t).IsHermitian := fun t ht ↦
    ((isHermitian_kronecker (hHS t ht) isHermitian_one).add
      (isHermitian_kronecker isHermitian_one (hHA t ht))).add
      (isHermitian_sum _ fun a ↦ isHermitian_kronecker (hS' a) (hA' a))
  have hk := (isBoundedBilinearMap_kronecker nS nA).continuous
  have hHcoh_cont : ContinuousOn (ancillaCoherentHam H_Scoh H_Acoh ε S' A') (Icc 0 T) := by
    rw [funext (ancillaCoherentHam_apply H_Scoh H_Acoh ε S' A')]
    exact ((hk.comp_continuousOn (hScoh_cont.prodMk continuousOn_const)).add
      (hk.comp_continuousOn (continuousOn_const.prodMk hAcoh_cont))).add continuousOn_const
  have hHcoh_herm : ∀ t ∈ Icc 0 T, (ancillaCoherentHam H_Scoh H_Acoh ε S' A' t).IsHermitian :=
    fun t ht ↦ ((isHermitian_kronecker (hScoh_herm t ht) isHermitian_one).add
      (isHermitian_kronecker isHermitian_one (hAcoh_herm t ht))).add
      (isHermitian_sum _ fun a ↦ by
        rw [Matrix.IsHermitian, conjTranspose_smul, star_def, conj_ofReal,
          (isHermitian_kronecker (hS' a) (hA' a)).eq])
  rw [funext (ancillaTotalHam_eq_bipartiteHamiltonian H_S H_A H_Scoh H_Acoh ε S' A' H_B
    S_b B_S A_g B_A)] at hU
  exact performanceLimitBound_le_fidelities_of_bipartite hT hW hUSA hHSA_herm hUB hHB hU hnom
    hHcoh_cont hHcoh_herm
    (by rintro (b | g); exacts [isHermitian_kronecker (hSb b) isHermitian_one,
        isHermitian_kronecker isHermitian_one (hAg g)]) (by rintro (b | g); exacts [hBS b, hBA g])
    (fun t ht ↦ (ancilla_interactionUncertaintyHam_norm_le (hUSA.mem_unitaryGroup hHSA_herm t ht)
      (hUB.mem_unitaryGroup (fun _ _ ↦ hHB) t ht)).trans (hOm_unc t ht)) hOm_avg hOm_dev
end AncillaExtension
/-! ### 3. Multilevel systems extension -/
section MultilevelExtension
variable {nS nE nB α : Type*}
/-- Block multilevel system Hamiltonian `H_M(t) = [[H_S(t), H_SE], [H_SEᴴ, H_E]]` on `nS ⊕ nE`. -/
def multilevelSysHam (H_S : ℝ → Matrix nS nS ℂ) (H_SE : Matrix nS nE ℂ) (H_E : Matrix nE nE ℂ)
    (t : ℝ) : Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ := Matrix.fromBlocks (H_S t) H_SE H_SEᴴ H_E
@[simp] theorem multilevelSysHam_apply (H_S : ℝ → Matrix nS nS ℂ) (H_SE : Matrix nS nE ℂ)
    (H_E : Matrix nE nE ℂ) (t : ℝ) :
    multilevelSysHam H_S H_SE H_E t = Matrix.fromBlocks (H_S t) H_SE H_SEᴴ H_E := by rfl
/-- Multilevel system-bath coupling Hamiltonian `H_{M B} = ∑ α, M_α ⊗ B_α` on `(nS ⊕ nE) × nB`. -/
def multilevelCoupling [Fintype α] (M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ)
    (B : α → Matrix nB nB ℂ) : Matrix ((nS ⊕ nE) × nB) ((nS ⊕ nE) × nB) ℂ := ∑ a, M a ⊗ₖ B a
theorem multilevelCoupling_def [Fintype α] (M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ)
    (B : α → Matrix nB nB ℂ) : multilevelCoupling M B = ∑ a, M a ⊗ₖ B a := by rfl
/-- Block multilevel Hamiltonian `multilevelSysHam` is Hermitian when `H_S t` and `H_E` are. -/
theorem isHermitian_multilevelSysHam {H_S : ℝ → Matrix nS nS ℂ} (H_SE : Matrix nS nE ℂ)
    {H_E : Matrix nE nE ℂ} {t : ℝ} (hHS : (H_S t).IsHermitian) (hHE : H_E.IsHermitian) :
    (multilevelSysHam H_S H_SE H_E t).IsHermitian := by
  rw [IsHermitian, multilevelSysHam_apply, fromBlocks_conjTranspose, conjTranspose_conjTranspose,
    hHS.eq, hHE.eq]
variable [DecidableEq nS] [DecidableEq nE] [DecidableEq nB] [Fintype α]
/-- Total multilevel open-system Hamiltonian `H(t) = H_M(t) ⊗ I_B + I_M ⊗ H_B + H_{M B}`. -/
def multilevelTotalHam (H_S : ℝ → Matrix nS nS ℂ) (H_SE : Matrix nS nE ℂ) (H_E : Matrix nE nE ℂ)
    (H_B : Matrix nB nB ℂ) (M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ) (B : α → Matrix nB nB ℂ)
    (t : ℝ) : Matrix ((nS ⊕ nE) × nB) ((nS ⊕ nE) × nB) ℂ :=
  multilevelSysHam H_S H_SE H_E t ⊗ₖ 1 + 1 ⊗ₖ H_B + multilevelCoupling M B
@[simp] theorem multilevelTotalHam_apply (H_S : ℝ → Matrix nS nS ℂ) (H_SE : Matrix nS nE ℂ)
    (H_E : Matrix nE nE ℂ) (H_B : Matrix nB nB ℂ) (M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ)
    (B : α → Matrix nB nB ℂ) (t : ℝ) : multilevelTotalHam H_S H_SE H_E H_B M B t =
      multilevelSysHam H_S H_SE H_E t ⊗ₖ (1 : Matrix nB nB ℂ) +
        (1 : Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ) ⊗ₖ H_B + multilevelCoupling M B := by rfl
/-- Identification of `multilevelTotalHam` with `bipartiteHamiltonian` over `(nS ⊕ nE) × nB`. -/
theorem multilevelTotalHam_eq_bipartiteHamiltonian (H_S : ℝ → Matrix nS nS ℂ)
    (H_SE : Matrix nS nE ℂ) (H_E : Matrix nE nE ℂ) (H_B : Matrix nB nB ℂ)
    (M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ) (B : α → Matrix nB nB ℂ) (t : ℝ) :
    multilevelTotalHam H_S H_SE H_E H_B M B t =
      bipartiteHamiltonian (multilevelSysHam H_S H_SE H_E) 0 H_B (couplingHamiltonian M B) t := by
  simp [multilevelTotalHam_apply, bipartiteHamiltonian_apply, multilevelCoupling_def,
    couplingHamiltonian_def]
variable [Fintype nS] [Fintype nE] [Fintype nB] {H_S : ℝ → Matrix nS nS ℂ} {H_SE : Matrix nS nE ℂ}
  {H_E : Matrix nE nE ℂ} {U_M : ℝ → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ} {H_B : Matrix nB nB ℂ}
  {U_B : ℝ → Matrix nB nB ℂ} {M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ} {B : α → Matrix nB nB ℂ}
  {U : ℝ → Matrix ((nS ⊕ nE) × nB) ((nS ⊕ nE) × nB) ℂ}
/-- Interaction-picture Schrödinger evolution for the multilevel leakage model on `[0, T]`. -/
theorem isSchrodingerPropagator_multilevel_interaction {T : ℝ}
    (hUM : IsSchrodingerPropagator (multilevelSysHam H_S H_SE H_E) U_M T)
    (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian) (hHE : H_E.IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hU : IsSchrodingerPropagator (multilevelTotalHam H_S H_SE H_E H_B M B) U T) :
    IsSchrodingerPropagator (interactionUncertaintyHam U_M 0 U_B M B)
      (interactionUnitary U_M U_B U) T := by
  rw [funext (multilevelTotalHam_eq_bipartiteHamiltonian H_S H_SE H_E H_B M B)] at hU
  exact isSchrodingerPropagator_interactionUnitary hUM
    (fun t ht ↦ isHermitian_multilevelSysHam H_SE (hHS t ht) hHE) hUB hHB hU
/-- Intrinsic coupling norm bound and time-rescaled identity for multilevel bath coupling. -/
theorem multilevel_intrinsic_coupling_bound (M : α → Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ)
    (B : α → Matrix nB nB ℂ) {t T : ℝ} (hUM : U_M t ∈ Matrix.unitaryGroup (nS ⊕ nE) ℂ)
    (hUB : U_B t ∈ Matrix.unitaryGroup nB ℂ) (hT : 0 ≤ T) :
    ‖interactionUncertaintyHam U_M 0 U_B M B t‖ ≤ ∑ a : α, ‖M a‖ * ‖B a‖ ∧
      T * (∑ a : α, ‖M a‖ * ‖B a‖) = ∑ a : α, ‖M a‖ * ‖(T : ℂ) • B a‖ := by
  have hb := interactionUncertaintyHam_norm_le (H_Scoh := 0) M B hUM hUB
  rw [Pi.zero_apply, norm_zero, zero_add] at hb; refine ⟨hb, ?_⟩; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Complex.norm_of_nonneg hT]; ring
/-- Worst-case and average gate-fidelity lower bounds for the multilevel leakage model. -/
theorem multilevel_performanceLimitBound_le_fidelities [Nonempty nS] [Nonempty nB]
    {W_S : Matrix nS nS ℂ} {W_E : Matrix nE nE ℂ} {φ : ℂ} {T Om_unc Om_avg Om_dev : ℝ}
    (hT : 0 < T) (hWS : W_S ∈ Matrix.unitaryGroup nS ℂ) (hWE : W_E ∈ Matrix.unitaryGroup nE ℂ)
    (hφ : ‖φ‖ = 1) (hUMT : U_M T = φ • Matrix.fromBlocks W_S 0 0 W_E)
    (hUM : IsSchrodingerPropagator (multilevelSysHam H_S H_SE H_E) U_M T)
    (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian) (hHE : H_E.IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hU : IsSchrodingerPropagator (multilevelTotalHam H_S H_SE H_E H_B M B) U T)
    (hM_herm : ∀ a, (M a).IsHermitian) (hB_herm : ∀ a, (B a).IsHermitian)
    (hOm_unc : ∑ a : α, ‖M a‖ * ‖B a‖ ≤ Om_unc)
    (hOm_avg : ‖timeAvg T (interactionUncertaintyHam U_M 0 U_B M B)‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖interactionUncertaintyHam U_M 0 U_B M B t -
        timeAvg T (interactionUncertaintyHam U_M 0 U_B M B)‖ ≤ Om_dev) :
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        worstCaseFidelity (((Matrix.fromBlocks W_S 0 0 W_E) ⊗ₖ U_B T)ᴴ * U T) ∧
      performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        averageFidelity (((Matrix.fromBlocks W_S 0 0 W_E) ⊗ₖ U_B T)ᴴ * U T) := by
  let W_M : Matrix (nS ⊕ nE) (nS ⊕ nE) ℂ := Matrix.fromBlocks W_S 0 0 W_E
  have hWM : W_M ∈ Matrix.unitaryGroup (nS ⊕ nE) ℂ := by
    have hWS' : W_S * W_Sᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hWS
    have hWE' : W_E * W_Eᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hWE
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; dsimp only [W_M]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hWS', hWE', fromBlocks_one]
  have hHM_herm : ∀ t ∈ Icc 0 T, (multilevelSysHam H_S H_SE H_E t).IsHermitian :=
    fun t ht ↦ isHermitian_multilevelSysHam H_SE (hHS t ht) hHE
  have hnom : nominalFidelity W_M (U_M T) = 1 :=
    (nominalFidelity_eq_one_iff hWM (hUM.mem_unitaryGroup hHM_herm T ⟨hT.le, le_rfl⟩)).mpr
      ⟨φ, hφ, hUMT⟩
  rw [funext (multilevelTotalHam_eq_bipartiteHamiltonian H_S H_SE H_E H_B M B)] at hU
  exact performanceLimitBound_le_fidelities_of_bipartite hT hWM hUM hHM_herm hUB hHB hU hnom
    continuousOn_const (fun _ _ ↦ isHermitian_zero) hM_herm hB_herm
    (fun t ht ↦ (multilevel_intrinsic_coupling_bound M B (hUM.mem_unitaryGroup hHM_herm t ht)
      (hUB.mem_unitaryGroup (fun _ _ ↦ hHB) t ht) hT.le).1.trans hOm_unc) hOm_avg hOm_dev
end MultilevelExtension

/-! ### 4. Crosstalk spectator-qubit extension -/
section CrosstalkExtension
variable {nS nQ nB α : Type*}
/-- Crosstalk-and-bath coupling Hamiltonian `H_{X B} = ∑ α, X_α ⊗ B_α` on `(nS × nQ) × nB`. -/
def crosstalkCoupling [Fintype α] (X : α → Matrix (nS × nQ) (nS × nQ) ℂ)
    (B : α → Matrix nB nB ℂ) : Matrix ((nS × nQ) × nB) ((nS × nQ) × nB) ℂ := ∑ a, X a ⊗ₖ B a
theorem crosstalkCoupling_def [Fintype α] (X : α → Matrix (nS × nQ) (nS × nQ) ℂ)
    (B : α → Matrix nB nB ℂ) : crosstalkCoupling X B = ∑ a, X a ⊗ₖ B a := by rfl
variable [DecidableEq nS] [DecidableEq nQ]
/-- Main-plus-spectator nominal crosstalk Hamiltonian `H_X(t) = H_S(t) ⊗ I_Q + I_S ⊗ H_Q(t)`. -/
def crosstalkSysHam (H_S : ℝ → Matrix nS nS ℂ) (H_Q : ℝ → Matrix nQ nQ ℂ) (t : ℝ) :
    Matrix (nS × nQ) (nS × nQ) ℂ := H_S t ⊗ₖ 1 + 1 ⊗ₖ H_Q t
@[simp] theorem crosstalkSysHam_apply (H_S : ℝ → Matrix nS nS ℂ) (H_Q : ℝ → Matrix nQ nQ ℂ)
    (t : ℝ) : crosstalkSysHam H_S H_Q t =
      H_S t ⊗ₖ (1 : Matrix nQ nQ ℂ) + (1 : Matrix nS nS ℂ) ⊗ₖ H_Q t := by rfl
/-- Crosstalk nominal Hamiltonian `crosstalkSysHam` is Hermitian when `H_S t` and `H_Q t` are. -/
theorem isHermitian_crosstalkSysHam {H_S : ℝ → Matrix nS nS ℂ} {H_Q : ℝ → Matrix nQ nQ ℂ} {t : ℝ}
    (hHS : (H_S t).IsHermitian) (hHQ : (H_Q t).IsHermitian) :
    (crosstalkSysHam H_S H_Q t).IsHermitian :=
  (isHermitian_kronecker hHS isHermitian_one).add (isHermitian_kronecker isHermitian_one hHQ)
/-- Total crosstalk open-system Hamiltonian `H(t) = H_X(t) ⊗ I_B + I_X ⊗ H_B + H_{X B}`. -/
def crosstalkTotalHam [DecidableEq nB] [Fintype α] (H_S : ℝ → Matrix nS nS ℂ)
    (H_Q : ℝ → Matrix nQ nQ ℂ) (H_B : Matrix nB nB ℂ) (X : α → Matrix (nS × nQ) (nS × nQ) ℂ)
    (B : α → Matrix nB nB ℂ) (t : ℝ) : Matrix ((nS × nQ) × nB) ((nS × nQ) × nB) ℂ :=
  crosstalkSysHam H_S H_Q t ⊗ₖ 1 + 1 ⊗ₖ H_B + crosstalkCoupling X B
@[simp] theorem crosstalkTotalHam_apply [DecidableEq nB] [Fintype α] (H_S : ℝ → Matrix nS nS ℂ)
    (H_Q : ℝ → Matrix nQ nQ ℂ) (H_B : Matrix nB nB ℂ) (X : α → Matrix (nS × nQ) (nS × nQ) ℂ)
    (B : α → Matrix nB nB ℂ) (t : ℝ) :
    crosstalkTotalHam H_S H_Q H_B X B t = crosstalkSysHam H_S H_Q t ⊗ₖ (1 : Matrix nB nB ℂ) +
      (1 : Matrix (nS × nQ) (nS × nQ) ℂ) ⊗ₖ H_B + crosstalkCoupling X B := by rfl
/-- Identification of `crosstalkTotalHam` with `bipartiteHamiltonian` over `(nS × nQ) × nB`. -/
theorem crosstalkTotalHam_eq_bipartiteHamiltonian [DecidableEq nB] [Fintype α]
    (H_S : ℝ → Matrix nS nS ℂ) (H_Q : ℝ → Matrix nQ nQ ℂ) (H_B : Matrix nB nB ℂ)
    (X : α → Matrix (nS × nQ) (nS × nQ) ℂ) (B : α → Matrix nB nB ℂ) (t : ℝ) :
    crosstalkTotalHam H_S H_Q H_B X B t =
      bipartiteHamiltonian (crosstalkSysHam H_S H_Q) 0 H_B (couplingHamiltonian X B) t := by
  simp [crosstalkTotalHam_apply, bipartiteHamiltonian_apply, crosstalkCoupling_def,
    couplingHamiltonian_def]
variable [Fintype nS] [Fintype nQ] {H_S U_S : ℝ → Matrix nS nS ℂ} {H_Q U_Q : ℝ → Matrix nQ nQ ℂ}
/-- Kronecker product `U_S t ⊗ₖ U_Q t` solves the nominal crosstalk Schrödinger equation. -/
theorem isSchrodingerPropagator_crosstalk_nom {T : ℝ} (hUS : IsSchrodingerPropagator H_S U_S T)
    (hUQ : IsSchrodingerPropagator H_Q U_Q T) :
    IsSchrodingerPropagator (crosstalkSysHam H_S H_Q) (fun t ↦ U_S t ⊗ₖ U_Q t) T := by
  rcases isSchrodingerPropagator_iff.mp hUS with ⟨hUS_c, hUS0, hUS_d⟩
  rcases isSchrodingerPropagator_iff.mp hUQ with ⟨hUQ_c, hUQ0, hUQ_d⟩
  refine isSchrodingerPropagator_iff.mpr
    ⟨(isBoundedBilinearMap_kronecker nS nQ).continuous.comp_continuousOn (hUS_c.prodMk hUQ_c),
      by simp [hUS0, hUQ0], fun t ht ↦ ?_⟩
  convert hasDerivWithinAt_kronecker (hUS_d t ht) (hUQ_d t ht) using 1
  rw [smul_kronecker, kronecker_smul, crosstalkSysHam_apply, Matrix.add_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, smul_add]
/-- Unit nominal fidelities on `nS` and `nQ` imply global phase factorization on `nS × nQ`. -/
theorem crosstalk_nominalFidelity_phase_factorization [Nonempty nS] [Nonempty nQ]
    {W_S : Matrix nS nS ℂ} (T : ℝ) (hWS : W_S ∈ Matrix.unitaryGroup nS ℂ)
    (hUST : U_S T ∈ Matrix.unitaryGroup nS ℂ) (hUQT : U_Q T ∈ Matrix.unitaryGroup nQ ℂ)
    (hnomS : nominalFidelity W_S (U_S T) = 1)
    (hnomQ : nominalFidelity (1 : Matrix nQ nQ ℂ) (U_Q T) = 1) :
    (∃ φ_S φ_Q : ℂ, ‖φ_S‖ = 1 ∧ ‖φ_Q‖ = 1 ∧ U_S T ⊗ₖ U_Q T = (φ_S * φ_Q) • (W_S ⊗ₖ 1)) ∧
      nominalFidelity (W_S ⊗ₖ 1) (U_S T ⊗ₖ U_Q T) = 1 := by
  obtain ⟨φ_S, hφS, hS⟩ := (nominalFidelity_eq_one_iff hWS hUST).mp hnomS
  obtain ⟨φ_Q, hφQ, hQ⟩ := (nominalFidelity_eq_one_iff (Submonoid.one_mem _) hUQT).mp hnomQ
  have hprod : U_S T ⊗ₖ U_Q T = (φ_S * φ_Q) • (W_S ⊗ₖ (1 : Matrix nQ nQ ℂ)) := by
    rw [hS, hQ, smul_kronecker, kronecker_smul, smul_smul]
  exact ⟨⟨φ_S, φ_Q, hφS, hφQ, hprod⟩,
    (nominalFidelity_eq_one_iff (kronecker_mem_unitaryGroup hWS (Submonoid.one_mem _))
      (kronecker_mem_unitaryGroup hUST hUQT)).mpr
      ⟨φ_S * φ_Q, by rw [norm_mul, hφS, hφQ, mul_one], hprod⟩⟩
variable [Fintype nB] [DecidableEq nB] [Fintype α] {H_B : Matrix nB nB ℂ} {U_B : ℝ → Matrix nB nB ℂ}
  {X : α → Matrix (nS × nQ) (nS × nQ) ℂ} {B : α → Matrix nB nB ℂ}
  {U : ℝ → Matrix ((nS × nQ) × nB) ((nS × nQ) × nB) ℂ}
/-- Intrinsic coupling norm bound and time-rescaled identity for spectator-qubit crosstalk. -/
theorem crosstalk_intrinsic_coupling_bound (X : α → Matrix (nS × nQ) (nS × nQ) ℂ)
    (B : α → Matrix nB nB ℂ) {t T : ℝ} (hUS : U_S t ∈ Matrix.unitaryGroup nS ℂ)
    (hUQ : U_Q t ∈ Matrix.unitaryGroup nQ ℂ) (hUB : U_B t ∈ Matrix.unitaryGroup nB ℂ)
    (hT : 0 ≤ T) :
    ‖interactionUncertaintyHam (fun s ↦ U_S s ⊗ₖ U_Q s) 0 U_B X B t‖ ≤ ∑ a : α, ‖X a‖ * ‖B a‖ ∧
      T * (∑ a : α, ‖X a‖ * ‖B a‖) = ∑ a : α, ‖X a‖ * ‖(T : ℂ) • B a‖ := by
  have hb := interactionUncertaintyHam_norm_le (U_S := fun s ↦ U_S s ⊗ₖ U_Q s) (H_Scoh := 0) X B
    (kronecker_mem_unitaryGroup hUS hUQ) hUB
  rw [Pi.zero_apply, norm_zero, zero_add] at hb; refine ⟨hb, ?_⟩; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Complex.norm_of_nonneg hT]; ring
/-- Worst-case and average gate-fidelity lower bounds for the spectator-qubit crosstalk model. -/
theorem crosstalk_performanceLimitBound_le_fidelities [Nonempty nS] [Nonempty nQ] [Nonempty nB]
    {W_S : Matrix nS nS ℂ} {T Om_unc Om_avg Om_dev : ℝ} (hT : 0 < T)
    (hWS : W_S ∈ Matrix.unitaryGroup nS ℂ) (hUS : IsSchrodingerPropagator H_S U_S T)
    (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian) (hUQ : IsSchrodingerPropagator H_Q U_Q T)
    (hHQ : ∀ t ∈ Icc 0 T, (H_Q t).IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hU : IsSchrodingerPropagator (crosstalkTotalHam H_S H_Q H_B X B) U T)
    (hnomS : nominalFidelity W_S (U_S T) = 1)
    (hnomQ : nominalFidelity (1 : Matrix nQ nQ ℂ) (U_Q T) = 1)
    (hX_herm : ∀ a, (X a).IsHermitian) (hB_herm : ∀ a, (B a).IsHermitian)
    (hOm_unc : ∑ a : α, ‖X a‖ * ‖B a‖ ≤ Om_unc)
    (hOm_avg : ‖timeAvg T (interactionUncertaintyHam (fun s ↦ U_S s ⊗ₖ U_Q s) 0 U_B X B)‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖interactionUncertaintyHam (fun s ↦ U_S s ⊗ₖ U_Q s) 0 U_B X B t -
        timeAvg T (interactionUncertaintyHam (fun s ↦ U_S s ⊗ₖ U_Q s) 0 U_B X B)‖ ≤ Om_dev) :
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        worstCaseFidelity (((W_S ⊗ₖ (1 : Matrix nQ nQ ℂ)) ⊗ₖ U_B T)ᴴ * U T) ∧
      performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        averageFidelity (((W_S ⊗ₖ (1 : Matrix nQ nQ ℂ)) ⊗ₖ U_B T)ᴴ * U T) := by
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hHX_herm : ∀ t ∈ Icc 0 T, (crosstalkSysHam H_S H_Q t).IsHermitian :=
    fun t ht ↦ isHermitian_crosstalkSysHam (hHS t ht) (hHQ t ht)
  have hnomX := (crosstalk_nominalFidelity_phase_factorization T hWS
    (hUS.mem_unitaryGroup hHS T hT_mem) (hUQ.mem_unitaryGroup hHQ T hT_mem) hnomS hnomQ).2
  rw [funext (crosstalkTotalHam_eq_bipartiteHamiltonian H_S H_Q H_B X B)] at hU
  exact performanceLimitBound_le_fidelities_of_bipartite hT
    (kronecker_mem_unitaryGroup hWS (Submonoid.one_mem _))
    (isSchrodingerPropagator_crosstalk_nom hUS hUQ) hHX_herm hUB hHB hU hnomX
    continuousOn_const (fun _ _ ↦ isHermitian_zero) hX_herm hB_herm
    (fun t ht ↦ (crosstalk_intrinsic_coupling_bound X B (hUS.mem_unitaryGroup hHS t ht)
      (hUQ.mem_unitaryGroup hHQ t ht) (hUB.mem_unitaryGroup (fun _ _ ↦ hHB) t ht) hT.le).1.trans
      hOm_unc) hOm_avg hOm_dev
end CrosstalkExtension
end Papers.arxiv_2507_01215
