module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Defs
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

/-!
# Discretizations, Standing Assumptions, and Error Constants (`arXiv:2506.20308v2`)

This module formalizes the uniform time grid, pilot-driven Euler-Maruyama spatial sampling paths,
density-weighted moment functionals, discretized RDM loss, RDM noise moment conditions, explicit
truncation/stability/convergence constants, and the three standing assumption structures from
Appendix A of `arXiv:2506.20308v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_20308.timeGrid`, `emStep`, `emPath`: uniform time grid and Euler-Maruyama
  spatial sampling paths.
- `Papers.arxiv_2506_20308.momentFunctional`, `discreteRdmLoss`: density-weighted `p`-th moment
  functional `\mathbb{M}_n^p[\phi]` and time-discretized RDM loss `L_{\mathrm{rdm}, \pi}`.
- `Papers.arxiv_2506_20308.IsRdmNoise`: moment conditions on the noise vector `ξ`.
- `Papers.arxiv_2506_20308.growthExponentBarP`, `momentOrderBarM`, `mpvConst`, `noiseConstCxi`,
  `localTruncConst`, `stabilityConst2`, `stabilityConst1`, `convergenceConst1`,
  `convergenceConst2`: explicit error-analysis constants.
- `Papers.arxiv_2506_20308.PolyGrowthAssumptions`, `LipschitzNonlinearAssumptions`,
  `EulerMaruyamaMomentAssumptions`: standing regularity, Lipschitz, and Euler-Maruyama moment
  assumptions from Appendix A.

## Source correspondence

- Equations `(eq_condi_xi)`, `(eq_timepart)`, `(eq_pathX)` (`manuscript_r1.tex:400-587`).
- Equations `(eq_defMtp)`, `(assum_polygrow)`, `(eq_defbarp)`, `(eq_defSmu)`, `(eq_defCxi)`,
  `(eq_defCD)`, `(assum_Lip)`, `(assum_em)`, `(eq_estCh)`, `(eq_Cst1)`, `(eq_defL2v)`,
  `(eq_C1C2)` (`manuscript_r1.tex:1523-2029`).

## Formalization Notes

`PolyGrowthAssumptions` bounds derivatives over the repaired multi-index set `multiIndexSet24`;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

/-! ### Time Partition, Euler-Maruyama Sampling Paths, and Discrete Functionals -/

section Discretization

/-- Uniform time partition `t_n = n h` with step size `h = T / N` from Eq. (30). -/
noncomputable def timeGrid (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * (T / (N : ℝ))

theorem timeGrid_def (T : ℝ) (N : ℕ) :
    timeGrid T N = fun n : ℕ ↦ (n : ℝ) * (T / (N : ℝ)) := by rfl

@[simp, grind =]
theorem timeGrid_apply (T : ℝ) (N n : ℕ) :
    timeGrid T N n = (n : ℝ) * (T / (N : ℝ)) := by rfl

theorem timeGrid_zero (T : ℝ) (N : ℕ) : timeGrid T N 0 = 0 := by
  simp [timeGrid]

theorem timeGrid_self (T : ℝ) {N : ℕ} (hN : N ≠ 0) : timeGrid T N N = T := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [timeGrid, mul_div_cancel₀ _ hNr]

theorem timeGrid_succ (T : ℝ) (N n : ℕ) :
    timeGrid T N (n + 1) = timeGrid T N n + T / (N : ℝ) := by
  simp [timeGrid, add_mul]

/-- Single step of the pilot-driven Euler-Maruyama spatial sampling recursion Eq. (31). -/
noncomputable def emStep {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin d) :=
  x + rdmShift μ σ vHat h t x z

theorem emStep_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h t : ℝ) :
    emStep μ σ vHat h t = fun x z ↦ x + rdmShift μ σ vHat h t x z := by rfl

@[simp, grind =]
theorem emStep_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    emStep μ σ vHat h t x z = x + rdmShift μ σ vHat h t x z := by rfl

/-- Discrete-time Euler-Maruyama sample path `X_n` generated from initial state `X₀` and noise
sequence `ξSeq` according to Eq. (31). -/
noncomputable def emPath {Ω : Type*} {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (N : ℕ) (X₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, ω => X₀ ω
  | n + 1, ω =>
    emStep μ σ vHat (T / (N : ℝ)) (timeGrid T N n)
      (emPath μ σ vHat T N X₀ ξSeq n ω) (ξSeq (n + 1) ω)

@[simp, grind =]
theorem emPath_zero {Ω : Type*} {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (N : ℕ) (X₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)) (ω : Ω) :
    emPath μ σ vHat T N X₀ ξSeq 0 ω = X₀ ω := by rfl

@[simp, grind =]
theorem emPath_succ {Ω : Type*} {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (N : ℕ) (X₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) :
    emPath μ σ vHat T N X₀ ξSeq (n + 1) ω =
      emStep μ σ vHat (T / (N : ℝ)) (timeGrid T N n)
        (emPath μ σ vHat T N X₀ ξSeq n ω) (ξSeq (n + 1) ω) := by rfl

/-- Discrete `p`-th moment functional `\mathbb{M}_n^p[\phi]` weighted by the spatial density
`x ↦ P_{X_n}(x)` of `X_n` on the time partition `t_n = n (T / N)` from Eq. (84). -/
noncomputable def momentFunctional {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ℙ : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N n : ℕ) (p : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    |φ (timeGrid T N n) x| ^ p * (MeasureTheory.pdf (X n) ℙ volume x).toReal

theorem momentFunctional_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ℙ : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N n : ℕ) (p : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    momentFunctional ℙ X T N n p φ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        |φ (timeGrid T N n) x| ^ p * (MeasureTheory.pdf (X n) ℙ volume x).toReal := by rfl

/-- Time-discretized RDM loss `L_{\mathrm{rdm}, \pi}(\hat{v})` on the uniform partition `t_n` from
Eq. (152). -/
noncomputable def discreteRdmLoss {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ]
    {d q : ℕ} (ℙ : Measure Ω) (ℙξ : Measure Ωξ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : Ωξ → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : ℝ) (N : ℕ) (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  let h := T / (N : ℝ)
  (T / (N : ℝ)) * ∑ n ∈ Finset.range N,
    ∫ x : EuclideanSpace ℝ (Fin d),
      |∫ ω, rdmResidual μ σ f h vHat (timeGrid T N n) x (ξ ω) ∂ℙξ| ^ 2 *
        (MeasureTheory.pdf (X n) ℙ volume x).toReal

theorem discreteRdmLoss_def {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ]
    {d q : ℕ} (ℙ : Measure Ω) (ℙξ : Measure Ωξ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : Ωξ → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : ℝ) (N : ℕ) (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteRdmLoss ℙ ℙξ X ξ μ σ f T N vHat =
      (T / (N : ℝ)) * ∑ n ∈ Finset.range N,
        ∫ x : EuclideanSpace ℝ (Fin d),
          |∫ ω, rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n) x (ξ ω) ∂ℙξ| ^ 2 *
            (MeasureTheory.pdf (X n) ℙ volume x).toReal := by rfl

end Discretization

/-! ### Noise Conditions, Standing Assumptions, and Explicit Paper Constants -/

section AssumptionsAndConstants

/-- Moment conditions Eq. (7) on a `q`-dimensional random vector `ξ`:
zero first and third moments, identity covariance `𝔼[ξ_i ξ_j] = δ_{ij}`, and finite fourth
mixed absolute moments `𝔼[|ξ_i ξ_j ξ_k ξ_l|] < ∞`. -/
structure IsRdmNoise {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q)) : Prop where
  /-- `ℙ` is a probability measure. -/
  isProb : IsProbabilityMeasure ℙ
  /-- `ξ` is Borel measurable. -/
  measurable_ξ : Measurable ξ
  /-- Integrability of coordinate components (ensuring first moments are genuine integrals). -/
  integrable_coord : ∀ i : Fin q, Integrable (fun ω ↦ ξ ω i) ℙ
  /-- Zero mean `𝔼[ξ_i] = 0`. -/
  mean_zero : ∀ i : Fin q, ∫ ω, ξ ω i ∂ℙ = 0
  /-- Integrability of pairwise products. -/
  integrable_pair : ∀ i j : Fin q, Integrable (fun ω ↦ ξ ω i * ξ ω j) ℙ
  /-- Unit isotropic covariance `𝔼[ξ_i ξ_j] = δ_{ij}`. -/
  cov_kronecker : ∀ i j : Fin q, ∫ ω, ξ ω i * ξ ω j ∂ℙ = if i = j then 1 else 0
  /-- Integrability of triple products. -/
  integrable_triple : ∀ i j k : Fin q, Integrable (fun ω ↦ ξ ω i * ξ ω j * ξ ω k) ℙ
  /-- Vanishing third moments `𝔼[ξ_i ξ_j ξ_k] = 0`. -/
  third_moment_zero : ∀ i j k : Fin q, ∫ ω, ξ ω i * ξ ω j * ξ ω k ∂ℙ = 0
  /-- Finite fourth mixed moments `𝔼[|ξ_i ξ_j ξ_k ξ_l|] < ∞`. -/
  integrable_fourth : ∀ i j k l : Fin q,
    Integrable (fun ω ↦ |ξ ω i * ξ ω j * ξ ω k * ξ ω l|) ℙ

/-- Polynomial growth exponent `\bar{p} = p_v + 3 p_μ \max(1, p_v) + 3 p_σ \max(2, p_v)` from
Eq. (92). -/
noncomputable def growthExponentBarP (pv pμ pσ : ℝ) : ℝ :=
  pv + 3 * pμ * max 1 pv + 3 * pσ * max 2 pv

@[simp, grind =]
theorem growthExponentBarP_apply (pv pμ pσ : ℝ) :
    growthExponentBarP pv pμ pσ = pv + 3 * pμ * max 1 pv + 3 * pσ * max 2 pv := by rfl

/-- Moment order `\bar{m} = \max(2 p_v, 8)` from Eq. (88). -/
noncomputable def momentOrderBarM (pv : ℝ) : ℝ :=
  max (2 * pv) 8

@[simp, grind =]
theorem momentOrderBarM_apply (pv : ℝ) :
    momentOrderBarM pv = max (2 * pv) 8 := by rfl

/-- Convexity constant `M_{p_v} = \max(1, 3^{p_v - 1})` from Eq. (99). -/
noncomputable def mpvConst (pv : ℝ) : ℝ :=
  max 1 ((3 : ℝ) ^ (pv - 1))

@[simp, grind =]
theorem mpvConst_apply (pv : ℝ) :
    mpvConst pv = max 1 ((3 : ℝ) ^ (pv - 1)) := by rfl

/-- Noise moment constant `C_ξ` from Eq. (101). -/
noncomputable def noiseConstCxi {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q)) (pv : ℝ) : ℝ :=
  (1 + Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ)) *
    (1 + Real.sqrt (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
      ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2 ∂ℙ))

theorem noiseConstCxi_def {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q)) (pv : ℝ) :
    noiseConstCxi ℙ ξ pv =
      (1 + Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ)) *
        (1 + Real.sqrt (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
          ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2 ∂ℙ)) := by rfl

/-- Explicit local truncation constant `C_{\mathrm{loc}}` from Eq. (114). -/
noncomputable def localTruncConst {Ω : Type*} [MeasurableSpace Ω] (d q : ℕ)
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q)) (Cg pv : ℝ) : ℝ :=
  6 * (2 : ℝ) ^ 7 * Real.sqrt (d : ℝ) * Cg * (noiseConstCxi ℙ ξ pv) ^ 2 *
    (mpvConst pv) ^ 7 * (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) ^ 6

theorem localTruncConst_def {Ω : Type*} [MeasurableSpace Ω] (d q : ℕ)
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q)) (Cg pv : ℝ) :
    localTruncConst d q ℙ ξ Cg pv =
      6 * (2 : ℝ) ^ 7 * Real.sqrt (d : ℝ) * Cg * (noiseConstCxi ℙ ξ pv) ^ 2 *
        (mpvConst pv) ^ 7 * (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) ^ 6 := by rfl

/-- Stability exponent constant `C_{\mathrm{st2}} = 2 + 24 C_{\mathrm{nl}}^2 + 12 C_f^2` from
Eq. (139). -/
noncomputable def stabilityConst2 (Cnl Cf : ℝ) : ℝ :=
  2 + 24 * Cnl ^ 2 + 12 * Cf ^ 2

@[simp, grind =]
theorem stabilityConst2_apply (Cnl Cf : ℝ) :
    stabilityConst2 Cnl Cf = 2 + 24 * Cnl ^ 2 + 12 * Cf ^ 2 := by rfl

/-- Stability prefactor constant `C_{\mathrm{st1}}` from Eq. (150). -/
noncomputable def stabilityConst1 (Cloc CEM Cnl Cf : ℝ) : ℝ :=
  let Cst2 := stabilityConst2 Cnl Cf
  max (max (1 + Cst2) (3 * (1 + Cst2))) (96 * Cloc ^ 2 * (1 + CEM) * (1 + Cst2))

theorem stabilityConst1_def (Cloc CEM Cnl Cf : ℝ) :
    stabilityConst1 Cloc CEM Cnl Cf =
      max (max (1 + stabilityConst2 Cnl Cf) (3 * (1 + stabilityConst2 Cnl Cf)))
        (96 * Cloc ^ 2 * (1 + CEM) * (1 + stabilityConst2 Cnl Cf)) := by rfl

/-- Global convergence constant `C_1` from Eq. (157). -/
noncomputable def convergenceConst1 (Cloc CEM Cnl Cf : ℝ) : ℝ :=
  stabilityConst1 Cloc CEM Cnl Cf * max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM))

theorem convergenceConst1_def (Cloc CEM Cnl Cf : ℝ) :
    convergenceConst1 Cloc CEM Cnl Cf =
      stabilityConst1 Cloc CEM Cnl Cf * max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) := by rfl

/-- Global convergence exponent constant `C_2 = C_{\mathrm{st2}}` from Eq. (157). -/
noncomputable def convergenceConst2 (Cnl Cf : ℝ) : ℝ :=
  stabilityConst2 Cnl Cf

@[simp, grind =]
theorem convergenceConst2_apply (Cnl Cf : ℝ) :
    convergenceConst2 Cnl Cf = stabilityConst2 Cnl Cf := by rfl

/-- Standing regularity, polynomial-growth, and moment conditions (Assumption 1,
repaired on `multiIndexSet24`). -/
structure PolyGrowthAssumptions {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (T : ℝ) (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Cg pμ pσ pv : ℝ) : Prop where
  /-- Regularity `v ∈ C^{2,4}` on `[0, T] × ℝ^d`. -/
  reg_v : IsC24On T v
  /-- Borel measurability of the approximator `\hat{v}` on `ℝ × ℝ^d`. -/
  measurable_vHat : Measurable (Function.uncurry vHat)
  /-- Growth constant bound `C_{\mathrm{g}} ≥ 1`. -/
  one_le_Cg : 1 ≤ Cg
  /-- Nonnegativity of `p_μ`. -/
  pμ_nonneg : 0 ≤ pμ
  /-- Nonnegativity of `p_σ`. -/
  pσ_nonneg : 0 ≤ pσ
  /-- Nonnegativity of `p_v`. -/
  pv_nonneg : 0 ≤ pv
  /-- Polynomial growth of `μ` along `v` and `\hat{v}` (Eq. (85)). -/
  growth_μ : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ‖μ t x (v t x)‖ + ‖μ t x (vHat t x)‖ ≤ Cg * (1 + ‖x‖ ^ pμ)
  /-- Polynomial growth of `σ` along `v` and `\hat{v}` (Eq. (86)). -/
  growth_σ : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ‖σ t x (v t x)‖ + ‖σ t x (vHat t x)‖ ≤ Cg * (1 + ‖x‖ ^ pσ)
  /-- Polynomial growth of mixed derivatives `D^α v` for `α ∈ \mathcal{M}_{2,4}`
  (Eq. (87)). -/
  growth_deriv_v : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ∑ α ∈ multiIndexSet24 d, |multiDeriv α v t x| ≤ Cg * (1 + ‖x‖ ^ pv)
  /-- Basic RDM moment conditions Eq. (7) on `ξ`. -/
  rdm_noise : IsRdmNoise ℙ ξ
  /-- Finite componentwise moments of order `\bar{m} = \max(2 p_v, 8)`
  (Eq. (88)). -/
  integrable_barM : ∀ i : Fin q,
    Integrable (fun ω ↦ |ξ ω i| ^ momentOrderBarM pv) ℙ

/-- Lipschitz continuity and nonlinearity bound conditions. -/
structure LipschitzNonlinearAssumptions {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Cμ Cσ Cf Cnl : ℝ) : Prop where
  /-- Nonnegativity of `C_μ`. -/
  Cμ_nonneg : 0 ≤ Cμ
  /-- Nonnegativity of `C_σ`. -/
  Cσ_nonneg : 0 ≤ Cσ
  /-- Nonnegativity of `C_f`. -/
  Cf_nonneg : 0 ≤ Cf
  /-- Nonnegativity of `C_{\mathrm{nl}}`. -/
  Cnl_nonneg : 0 ≤ Cnl
  /-- Lipschitz bound on `μ(t, x, ·)` (Eq. (116)). -/
  lip_μ : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ),
    ‖μ t x y₁ - μ t x y₂‖ ≤ Cμ * |y₁ - y₂|
  /-- Lipschitz bound on `σ(t, x, ·)` in Frobenius norm (Eq. (117)). -/
  lip_σ : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ),
    ‖σ t x y₁ - σ t x y₂‖ ≤ Cσ * |y₁ - y₂|
  /-- Lipschitz bound on `f(t, x, ·)` (Eq. (118)). -/
  lip_f : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ),
    |f t x y₁ - f t x y₂| ≤ Cf * |y₁ - y₂|
  /-- Nonlinearity bound `C_μ |\partial_x v| + C_σ |σ(t, x, y)| |\partial_{xx} v| ≤ C_{\mathrm{nl}}`
  (Eq. (119)). -/
  nonlin_bound : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)) (y : ℝ),
    Cμ * ‖gradX v t x‖ + Cσ * ‖σ t x y‖ * ‖hessianX v t x‖ ≤ Cnl

/-- Euler-Maruyama moment bound and spatial density conditions. -/
structure EulerMaruyamaMomentAssumptions {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω)
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (N : ℕ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d))
    (ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q))
    (ξLaw : Measure (EuclideanSpace ℝ (Fin q)))
    (barP CEM : ℝ) : Prop where
  /-- `ℙ` is a probability measure on the sample-path space `Ω`. -/
  isProb : IsProbabilityMeasure ℙ
  /-- Lower bound `C_{\mathrm{EM}} ≥ 1`. -/
  one_le_CEM : 1 ≤ CEM
  /-- Measurability of `μ` ensuring well-defined Euler-Maruyama steps. -/
  measurable_μ : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ μ p.1 p.2.1 p.2.2)
  /-- Entrywise measurability of `σ`. -/
  measurable_σ : ∀ (i : Fin d) (j : Fin q),
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ σ p.1 p.2.1 p.2.2 i j)
  /-- Measurability of the initial sample `X₀`. -/
  measurable_X₀ : Measurable X₀
  /-- Measurability of each driving increment `ξSeq n`. -/
  measurable_ξSeq : ∀ n : ℕ, Measurable (ξSeq n)
  /-- Each increment `ξSeq (n + 1)` has law `ξLaw` (`ℙ.map (ξSeq (n + 1)) = ξLaw`). -/
  law_ξSeq : ∀ n < N, Measure.map (ξSeq (n + 1)) ℙ = ξLaw
  /-- Independence of `ξSeq (n + 1)` from the current state `X_n` in Eq. (31). -/
  indep_step : ∀ n < N, IndepFun (emPath μ σ vHat T N X₀ ξSeq n) (ξSeq (n + 1)) ℙ
  /-- Existence of spatial probability density `P_{X_n}` for `n ≤ N` (Eq. (84)). -/
  hasPDF_path : ∀ n ≤ N, HasPDF (emPath μ σ vHat T N X₀ ξSeq n) ℙ volume
  /-- Integrability of `|X_n|^{2 \bar{p}}` for `n ≤ N`. -/
  integrable_moment : ∀ n ≤ N,
    Integrable (fun ω ↦ ‖emPath μ σ vHat T N X₀ ξSeq n ω‖ ^ (2 * barP)) ℙ
  /-- Uniform `2 \bar{p}`-moment bound `\max_{0 ≤ n ≤ N} 𝔼[|X_n|^{2 \bar{p}}] ≤ C_{\mathrm{EM}}`. -/
  moment_bound : ∀ n ≤ N,
    ∫ ω, ‖emPath μ σ vHat T N X₀ ξSeq n ω‖ ^ (2 * barP) ∂ℙ ≤ CEM

end AssumptionsAndConstants

end Papers.arxiv_2506_20308
