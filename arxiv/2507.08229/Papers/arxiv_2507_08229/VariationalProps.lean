module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.WeightedNorms

/-!
# Variational Propositions, Spectral Sets, and Rayleigh Infima (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes Section 2 (Propositions 4, 5, and 6,
`Manuscript.tex:282–390`) and the spectral sets `\mathcal{C}`, `\mathcal{C}_\theta`,
`\mathcal{C}_{1,\theta}`, `\eta`, and Rayleigh infima `\Lambda_q`, `\tilde{\Lambda}_q`,
`\lambda_q` (both unconstrained and constrained to `\mathcal{C}`).

## Main declarations

* **Differentiability (Propositions 4 and 5, `Manuscript.tex:282–364`)**:
  `hasFDerivAt_pDirichletEnergy_w1p`, `contDiff_pDirichletEnergy_w1p`,
  `hasFDerivAt_weightedLpPower_real`, `contDiff_weightedLpPower_real`.
* **Spectral cones and zero-weight sets**:
  `coneC`, `coneCTheta`, `sphereC1Theta`, `zeroWeightSet_W`, `zeroWeightSet`,
  `zero_mem_zeroWeightSet_W`, `zero_mem_zeroWeightSet`, `zeroWeightSet_W_eq_preimage`,
  `coneC_eq_preimage`.
* **Rayleigh infima and `\eta`-complement characterizations (Proposition 6,
  `Manuscript.tex:369–390`)**:
  `Lambda_q_ennreal`, `Lambda_q`, `tildeLambda_q_ennreal`, `tildeLambda_q`,
  `lambda_q_ennreal`, `lambda_q`, `Lambda_q_constr_ennreal`, `Lambda_q_constr`,
  `tildeLambda_q_constr_ennreal`, `tildeLambda_q_constr`, `lambda_q_constr_ennreal`,
  `lambda_q_constr`, `Lambda_q_ennreal_eq_sInf_diff_zeroWeightSet`,
  `Lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet`,
  `tildeLambda_q_ennreal_eq_sInf_diff_zeroWeightSet`,
  `tildeLambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet`,
  `lambda_q_ennreal_eq_sInf_diff_zeroWeightSet`,
  `lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet`,
  `Lambda_q_le_div_K_q_W`, `Lambda_q_constr_le_div_K_q_W`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Definitions Eqs. (4)–(7) (`Manuscript.tex:148–178`).
* Proposition 4 (`Manuscript.tex:282–349`) and Proposition 5 (`Manuscript.tex:352–364`).
* Proposition 6 and Eqs. (20)–(22) (`Manuscript.tex:369–391`).

## Formalization notes

In `Manuscript.tex:160–171`, `\Lambda_q`, `\tilde{\Lambda}_q`, and `\lambda_q` are defined as
infima over the sign-change cones `\mathcal{C} \setminus \{0\}` and `\mathcal{C}_q \setminus \{0\}`,
which excludes positive principal eigenfunctions and fails in Lemma 9(iii),
Theorem 1, Corollary 1, and Theorems 2–3 (see `README.md#formalization-notes` and
`ErrataCounterexamples.lean`). Both the unconstrained infima (`Lambda_q`, `tildeLambda_q`,
`lambda_q`) and the paper's constrained infima (`Lambda_q_constr`, `tildeLambda_q_constr`,
`lambda_q_constr`) are formalized here.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Differentiability of $p$-Dirichlet and Weighted $L^p$ Functionals -/

section FunctionalDifferentiability

/-- Proposition 4 (`Manuscript.tex:282`): Fréchet derivative of `I_1(u) = (1/p) ∫_Ω |∇u|^p` on
`W^{1,p}(Ω)` for `1 < p < ∞`. -/
theorem hasFDerivAt_pDirichletEnergy_w1p {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (u : W1p volume Ω p) :
    HasFDerivAt (pDirichletEnergy : W1p volume Ω p → ℝ)
      (pLaplacePairingL hp1 hp_top u) u :=
  hasFDerivAt_pDirichletEnergy hp1 hp_top u

/-- Proposition 4 (`Manuscript.tex:282`): `C^1` regularity of `I_1(u) = (1/p) ∫_Ω |∇u|^p` on
`W^{1,p}(Ω)` for `1 < p < ∞`. -/
theorem contDiff_pDirichletEnergy_w1p {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ContDiff ℝ 1 (pDirichletEnergy : W1p volume Ω p → ℝ) :=
  contDiff_pDirichletEnergy hp1 hp_top

/-- Proposition 5 (`Manuscript.tex:352`): Fréchet derivative of `I_2(u) = (1/p) ∫_E c(x) |u|^p` on
`L^p(μ)` for `c ∈ L^∞(μ)` and `1 < p < ∞`. -/
theorem hasFDerivAt_weightedLpPower_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {c : α → ℝ} (hc : MemLp c ⊤ μ) (u : Lp ℝ p μ) :
    HasFDerivAt (weightedLpPower c p)
      (weightedLpPowerFDeriv hp1 hp_top hc.aestronglyMeasurable (memLp_top_ae_abs_le hc) u) u :=
  hasFDerivAt_weightedLpPower hp1 hp_top hc.aestronglyMeasurable (memLp_top_ae_abs_le hc) u

/-- Proposition 5 (`Manuscript.tex:352`): `C^1` regularity of `I_2(u) = (1/p) ∫_E c(x) |u|^p` on
`L^p(μ)` for `c ∈ L^∞(μ)` and `1 < p < ∞`. -/
theorem contDiff_weightedLpPower_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {c : α → ℝ} (hc : MemLp c ⊤ μ) :
    ContDiff ℝ 1 (weightedLpPower c p : Lp ℝ p μ → ℝ) :=
  contDiff_weightedLpPower hp1 hp_top hc.aestronglyMeasurable (memLp_top_ae_abs_le hc)

end FunctionalDifferentiability

/-! ### 2. Sign-Change Cones, Zero-Weight Sets, and Rayleigh Infima -/

section SpectralSetsAndInfima

/-- The sign-change cone `\mathcal{C} \subseteq W = W^{1,\max\{p,q\}}(\Omega)` (line 151). -/
@[nolint defsWithUnderscore]
def coneC {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    Set (W1p volume Ω (max p q)) :=
  {w | (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * (|W1p.value w x| ^ (q.toReal - 2) * W1p.value w x)) +
        ∫ x, ρ x * (|traceLq hΩ p q hq_top w x| ^ (q.toReal - 2) *
          traceLq hΩ p q hq_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0}

/-- Membership characterization for `coneC`. -/
@[simp, grind =]
theorem mem_coneC_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (w : W1p volume Ω (max p q)) :
    w ∈ coneC hΩ m ρ p q hq_top ↔
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * (|W1p.value w x| ^ (q.toReal - 2) * W1p.value w x)) +
        ∫ x, ρ x * (|traceLq hΩ p q hq_top w x| ^ (q.toReal - 2) *
          traceLq hΩ p q hq_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 := by rfl

/-- The sign-change cone `\mathcal{C}_\theta \subseteq W^{1,\theta}(\Omega)` (line 153). -/
@[nolint defsWithUnderscore]
def coneCTheta {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) :
    Set (W1p volume Ω θ) :=
  {w | (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * (|W1p.value w x| ^ (θ.toReal - 2) * W1p.value w x)) +
        ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hθ_top w x| ^ (θ.toReal - 2) *
          euclideanFrontierTraceLp hΩ hθ_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0}

/-- Membership characterization for `coneCTheta`. -/
@[simp, grind =]
theorem mem_coneCTheta_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) (w : W1p volume Ω θ) :
    w ∈ coneCTheta hΩ m ρ θ hθ_top ↔
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * (|W1p.value w x| ^ (θ.toReal - 2) * W1p.value w x)) +
        ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hθ_top w x| ^ (θ.toReal - 2) *
          euclideanFrontierTraceLp hΩ hθ_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 := by rfl

/-- The normalized slice `\mathcal{C}_{1,\theta}` (Eq. (4), `Manuscript.tex:157`). -/
@[nolint defsWithUnderscore]
def sphereC1Theta {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) :
    Set (W1p volume Ω θ) :=
  coneCTheta hΩ m ρ θ hθ_top ∩ {w | K_q hΩ m ρ θ hθ_top w = 1}

/-- Membership characterization for `sphereC1Theta`. -/
@[simp, grind =]
theorem mem_sphereC1Theta_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) (w : W1p volume Ω θ) :
    w ∈ sphereC1Theta hΩ m ρ θ hθ_top ↔
      w ∈ coneCTheta hΩ m ρ θ hθ_top ∧ K_q hΩ m ρ θ hθ_top w = 1 := by rfl

/-- The zero-weight set `\eta = \{w \in W \mid K_q(w) = 0\}` in `W`. -/
@[nolint defsWithUnderscore]
def zeroWeightSet_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    Set (W1p volume Ω (max p q)) :=
  {w | K_q_W hΩ m ρ p q hq_top w = 0}

/-- Membership characterization for `zeroWeightSet_W`. -/
@[simp, grind =]
theorem mem_zeroWeightSet_W_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (w : W1p volume Ω (max p q)) :
    w ∈ zeroWeightSet_W hΩ m ρ p q hq_top ↔ K_q_W hΩ m ρ p q hq_top w = 0 := by rfl

/-- The zero-weight set `\eta_q = \{w \in W^{1,q}(\Omega) \mid K_q(w) = 0\}` in
`W^{1,q}(\Omega)`. -/
@[nolint defsWithUnderscore]
def zeroWeightSet {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    Set (W1p volume Ω q) :=
  {w | K_q hΩ m ρ q hq_top w = 0}

/-- Membership characterization for `zeroWeightSet`. -/
@[simp, grind =]
theorem mem_zeroWeightSet_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (w : W1p volume Ω q) :
    w ∈ zeroWeightSet hΩ m ρ q hq_top ↔ K_q hΩ m ρ q hq_top w = 0 := by rfl

/-- `0` belongs to `zeroWeightSet_W`. -/
theorem zero_mem_zeroWeightSet_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    (0 : W1p volume Ω (max p q)) ∈ zeroWeightSet_W hΩ m ρ p q hq_top := by
  simp [K_q_W_zero]

/-- `0` belongs to `zeroWeightSet`. -/
theorem zero_mem_zeroWeightSet {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    (0 : W1p volume Ω q) ∈ zeroWeightSet hΩ m ρ q hq_top := by
  simp [K_q_zero]

/-- Preimage relation between `zeroWeightSet_W` and `zeroWeightSet`. -/
theorem zeroWeightSet_W_eq_preimage {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    zeroWeightSet_W hΩ m ρ p q hq_top =
      (toW1q hΩ p q) ⁻¹' zeroWeightSet hΩ m ρ q hq_top := by
  ext w
  rw [mem_zeroWeightSet_W_iff, mem_preimage, mem_zeroWeightSet_iff, K_q_W_def]

/-- `coneC` is the preimage of `coneCTheta` under `toW1q`. -/
theorem coneC_eq_preimage {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    coneC hΩ m ρ p q hq_top =
      (toW1q hΩ p q) ⁻¹' coneCTheta hΩ m ρ q hq_top := by
  ext w
  rw [mem_coneC_iff, mem_preimage, mem_coneCTheta_iff, traceLq_def hΩ p q hq_top w]
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * (|W1p.value w x| ^ (q.toReal - 2) * W1p.value w x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value (toW1q hΩ p q w) x| ^ (q.toReal - 2) *
          W1p.value (toW1q hΩ p q w) x) :=
    integral_congr_ae ((value_toW1q_ae hΩ p q w).symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1]

/-- Extended-real unconstrained principal Rayleigh infimum `\Lambda_q(m,\rho)` on
`W \setminus \{0\}`. -/
@[nolint defsWithUnderscore]
def Lambda_q_ennreal {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ w : W1p volume Ω (max p q), w ≠ 0 ∧
    r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)}

/-- Definitional unfolding of `Lambda_q_ennreal`. -/
theorem Lambda_q_ennreal_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    Lambda_q_ennreal hΩ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w : W1p volume Ω (max p q), w ≠ 0 ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)} := by rfl

/-- Real-valued unconstrained principal Rayleigh infimum `\Lambda_q(m,\rho)`. -/
@[nolint defsWithUnderscore]
def Lambda_q {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ :=
  (Lambda_q_ennreal hΩ c₂ m ρ p q hq_top).toReal

/-- Definitional unfolding of `Lambda_q`. -/
theorem Lambda_q_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    Lambda_q hΩ c₂ m ρ p q hq_top = (Lambda_q_ennreal hΩ c₂ m ρ p q hq_top).toReal := by rfl

/-- Extended-real unconstrained mixed Rayleigh infimum `\tilde{\Lambda}_q(m,\rho)` on
`W \setminus \{0\}`. -/
@[nolint defsWithUnderscore]
def tildeLambda_q_ennreal {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ w : W1p volume Ω (max p q), w ≠ 0 ∧
    r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
          (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)}

/-- Definitional unfolding of `tildeLambda_q_ennreal`. -/
theorem tildeLambda_q_ennreal_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w : W1p volume Ω (max p q), w ≠ 0 ∧
        r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
              (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)} := by rfl

/-- Real-valued unconstrained mixed Rayleigh infimum `\tilde{\Lambda}_q(m,\rho)`. -/
@[nolint defsWithUnderscore]
def tildeLambda_q {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ :=
  (tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top).toReal

/-- Definitional unfolding of `tildeLambda_q`. -/
theorem tildeLambda_q_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    tildeLambda_q hΩ c₁ c₂ m ρ p q hq_top =
      (tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top).toReal := by rfl

/-- Extended-real unconstrained `q`-Laplacian Rayleigh infimum `\lambda_q(m,\rho)` on
`W^{1,q}(\Omega) \setminus \{0\}`. -/
@[nolint defsWithUnderscore]
def lambda_q_ennreal {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ w : W1p volume Ω q, w ≠ 0 ∧
    r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
      ENNReal.ofReal (K_q hΩ m ρ q hq_top w)}

/-- Definitional unfolding of `lambda_q_ennreal`. -/
theorem lambda_q_ennreal_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    lambda_q_ennreal hΩ c₂ m ρ q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w : W1p volume Ω q, w ≠ 0 ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by rfl

/-- Real-valued unconstrained `q`-Laplacian Rayleigh infimum `\lambda_q(m,\rho)`. -/
@[nolint defsWithUnderscore]
def lambda_q {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) : ℝ :=
  (lambda_q_ennreal hΩ c₂ m ρ q hq_top).toReal

/-- Definitional unfolding of `lambda_q`. -/
theorem lambda_q_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    lambda_q hΩ c₂ m ρ q hq_top = (lambda_q_ennreal hΩ c₂ m ρ q hq_top).toReal := by rfl

/-- Extended-real constrained Rayleigh infimum over `\mathcal{C} \setminus \{0\}`
(Eq. (5), `Manuscript.tex:160`). -/
@[nolint defsWithUnderscore]
def Lambda_q_constr_ennreal {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ w ∈ coneC hΩ m ρ p q hq_top \ {0},
    r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)}

/-- Definitional unfolding of `Lambda_q_constr_ennreal`. -/
theorem Lambda_q_constr_ennreal_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    Lambda_q_constr_ennreal hΩ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ coneC hΩ m ρ p q hq_top \ {0},
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)} := by rfl

/-- Real-valued constrained Rayleigh infimum over `\mathcal{C} \setminus \{0\}`
(Eq. (5), `Manuscript.tex:160`). -/
@[nolint defsWithUnderscore]
def Lambda_q_constr {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ :=
  (Lambda_q_constr_ennreal hΩ c₂ m ρ p q hq_top).toReal

/-- Definitional unfolding of `Lambda_q_constr`. -/
theorem Lambda_q_constr_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    Lambda_q_constr hΩ c₂ m ρ p q hq_top =
      (Lambda_q_constr_ennreal hΩ c₂ m ρ p q hq_top).toReal := by rfl

/-- Extended-real constrained mixed Rayleigh infimum over `\mathcal{C} \setminus \{0\}`
(Eq. (6), `Manuscript.tex:164`). -/
@[nolint defsWithUnderscore]
def tildeLambda_q_constr_ennreal {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ w ∈ coneC hΩ m ρ p q hq_top \ {0},
    r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
          (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)}

/-- Definitional unfolding of `tildeLambda_q_constr_ennreal`. -/
theorem tildeLambda_q_constr_ennreal_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    tildeLambda_q_constr_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ coneC hΩ m ρ p q hq_top \ {0},
        r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
              (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)} := by rfl

/-- Real-valued constrained mixed Rayleigh infimum over `\mathcal{C} \setminus \{0\}`
(Eq. (6), `Manuscript.tex:164`). -/
@[nolint defsWithUnderscore]
def tildeLambda_q_constr {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) : ℝ :=
  (tildeLambda_q_constr_ennreal hΩ c₁ c₂ m ρ p q hq_top).toReal

/-- Definitional unfolding of `tildeLambda_q_constr`. -/
theorem tildeLambda_q_constr_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    tildeLambda_q_constr hΩ c₁ c₂ m ρ p q hq_top =
      (tildeLambda_q_constr_ennreal hΩ c₁ c₂ m ρ p q hq_top).toReal := by rfl

/-- Extended-real constrained `q`-Laplacian Rayleigh infimum over `\mathcal{C}_q \setminus \{0\}`
(Eq. (7), `Manuscript.tex:169`). -/
@[nolint defsWithUnderscore]
def lambda_q_constr_ennreal {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ w ∈ coneCTheta hΩ m ρ q hq_top \ {0},
    r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
      ENNReal.ofReal (K_q hΩ m ρ q hq_top w)}

/-- Definitional unfolding of `lambda_q_constr_ennreal`. -/
theorem lambda_q_constr_ennreal_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ coneCTheta hΩ m ρ q hq_top \ {0},
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by rfl

/-- Real-valued constrained `q`-Laplacian Rayleigh infimum over `\mathcal{C}_q \setminus \{0\}`
(Eq. (7), `Manuscript.tex:169`). -/
@[nolint defsWithUnderscore]
def lambda_q_constr {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) : ℝ :=
  (lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top).toReal

/-- Definitional unfolding of `lambda_q_constr`. -/
theorem lambda_q_constr_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    lambda_q_constr hΩ c₂ m ρ q hq_top =
      (lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top).toReal := by rfl

private lemma sInf_diff_zero_eq_sInf_diff_subset {α : Type*} [Zero α] {S Z : Set α}
    (h0Z : (0 : α) ∈ Z) (f : α → ℝ≥0∞) (hfZ : ∀ w ∈ Z, w ≠ 0 → f w = ⊤) :
    sInf {r : ℝ≥0∞ | ∃ w ∈ S \ {0}, r = f w} = sInf {r : ℝ≥0∞ | ∃ w ∈ S \ Z, r = f w} := by
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro r ⟨w, ⟨hwS, hwZ⟩, rfl⟩
    exact ⟨w, ⟨hwS, fun h0 ↦ hwZ (h0 ▸ h0Z)⟩, rfl⟩
  · refine le_sInf ?_
    rintro r ⟨w, ⟨hwS, hw0⟩, rfl⟩
    by_cases hwZ : w ∈ Z
    · rw [hfZ w hwZ hw0]; exact le_top
    · exact sInf_le ⟨w, ⟨hwS, hwZ⟩, rfl⟩

/-- Proposition 6 (`Manuscript.tex:369`, unconstrained): `Lambda_q_ennreal` equals the infimum
over `W \setminus \eta`. -/
theorem Lambda_q_ennreal_eq_sInf_diff_zeroWeightSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    Lambda_q_ennreal hΩ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∉ zeroWeightSet_W hΩ m ρ p q hq_top,
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)} := by
  have h1 : Lambda_q_ennreal hΩ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ (univ : Set (W1p volume Ω (max p q))) \ {0},
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)} := by
    simp [Lambda_q_ennreal]
  rw [h1, sInf_diff_zero_eq_sInf_diff_subset (zero_mem_zeroWeightSet_W hΩ m ρ p q hq_top)]
  · simp
  · intro w hwZ hw0
    have hwq : toW1q hΩ p q w ≠ 0 :=
      fun h0 ↦ hw0 (injective_toW1q hΩ p q (h0.trans (map_zero _).symm))
    have hEpos := weightedEnergy_pos_of_ne_zero hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos hwq
    have hK0 : ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) = 0 := by
      rw [(mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top w).mp hwZ, ENNReal.ofReal_zero]
    rw [hK0, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hEpos)]

/-- Proposition 6 (`Manuscript.tex:369`, constrained): `Lambda_q_constr_ennreal` equals the infimum
over `\mathcal{C} \setminus \eta`. -/
theorem Lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    Lambda_q_constr_ennreal hΩ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ coneC hΩ m ρ p q hq_top \ zeroWeightSet_W hΩ m ρ p q hq_top,
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)} := by
  rw [Lambda_q_constr_ennreal,
    sInf_diff_zero_eq_sInf_diff_subset (zero_mem_zeroWeightSet_W hΩ m ρ p q hq_top)]
  intro w hwZ hw0
  have hwq : toW1q hΩ p q w ≠ 0 :=
    fun h0 ↦ hw0 (injective_toW1q hΩ p q (h0.trans (map_zero _).symm))
  have hEpos := weightedEnergy_pos_of_ne_zero hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos hwq
  have hK0 : ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) = 0 := by
    rw [(mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top w).mp hwZ, ENNReal.ofReal_zero]
  rw [hK0, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hEpos)]

/-- Identity Eq. (21) (`Manuscript.tex:384`, unconstrained): `tildeLambda_q_ennreal` equals the
infimum over `W \setminus \eta`. -/
theorem tildeLambda_q_ennreal_eq_sInf_diff_zeroWeightSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (hc₁ : MemLp c₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₁_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x)
    (hc₁_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₁ x)
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x) :
    tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∉ zeroWeightSet_W hΩ m ρ p q hq_top,
        r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
              (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)} := by
  have h1 : tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ (univ : Set (W1p volume Ω (max p q))) \ {0},
        r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
              (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)} := by
    simp [tildeLambda_q_ennreal]
  rw [h1, sInf_diff_zero_eq_sInf_diff_subset (zero_mem_zeroWeightSet_W hΩ m ρ p q hq_top)]
  · simp
  · intro w hwZ hw0
    have hwp : toW1p hΩ p q w ≠ 0 :=
      fun h0 ↦ hw0 (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
    have hE1 := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁ hc₁_nn hc₁_pos hwp
    have hE2 := weightedEnergy_nonneg hc₂_nn (toW1q hΩ p q w)
    have hnum : 0 < (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w) :=
      add_pos_of_pos_of_nonneg (mul_pos (by positivity) hE1) (mul_nonneg (by positivity) hE2)
    have hK0 : ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w) = 0 := by
      rw [(mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top w).mp hwZ, mul_zero, ENNReal.ofReal_zero]
    rw [hK0, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hnum)]

/-- Identity Eq. (21) (`Manuscript.tex:384`, constrained): `tildeLambda_q_constr_ennreal` equals
the infimum over `\mathcal{C} \setminus \eta`. -/
theorem tildeLambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (hc₁ : MemLp c₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₁_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x)
    (hc₁_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₁ x)
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x) :
    tildeLambda_q_constr_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ coneC hΩ m ρ p q hq_top \ zeroWeightSet_W hΩ m ρ p q hq_top,
        r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
              (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w)} := by
  rw [tildeLambda_q_constr_ennreal,
    sInf_diff_zero_eq_sInf_diff_subset (zero_mem_zeroWeightSet_W hΩ m ρ p q hq_top)]
  intro w hwZ hw0
  have hwp : toW1p hΩ p q w ≠ 0 :=
    fun h0 ↦ hw0 (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  have hE1 := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁ hc₁_nn hc₁_pos hwp
  have hE2 := weightedEnergy_nonneg hc₂_nn (toW1q hΩ p q w)
  have hnum : 0 < (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
      (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w) :=
    add_pos_of_pos_of_nonneg (mul_pos (by positivity) hE1) (mul_nonneg (by positivity) hE2)
  have hK0 : ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w) = 0 := by
    rw [(mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top w).mp hwZ, mul_zero, ENNReal.ofReal_zero]
  rw [hK0, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hnum)]

/-- Identity Eq. (22) (`Manuscript.tex:388`, unconstrained): `lambda_q_ennreal` equals the infimum
over `W^{1,q}(\Omega) \setminus \eta_q`. -/
theorem lambda_q_ennreal_eq_sInf_diff_zeroWeightSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    lambda_q_ennreal hΩ c₂ m ρ q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∉ zeroWeightSet hΩ m ρ q hq_top,
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by
  have h1 : lambda_q_ennreal hΩ c₂ m ρ q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ (univ : Set (W1p volume Ω q)) \ {0},
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by
    simp [lambda_q_ennreal]
  rw [h1, sInf_diff_zero_eq_sInf_diff_subset (zero_mem_zeroWeightSet hΩ m ρ q hq_top)]
  · simp
  · intro w hwZ hw0
    have hEpos := weightedEnergy_pos_of_ne_zero hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos hw0
    have hK0 : ENNReal.ofReal (K_q hΩ m ρ q hq_top w) = 0 := by
      rw [(mem_zeroWeightSet_iff hΩ m ρ q hq_top w).mp hwZ, ENNReal.ofReal_zero]
    rw [hK0, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hEpos)]

/-- Identity Eq. (22) (`Manuscript.tex:388`, constrained): `lambda_q_constr_ennreal` equals the
infimum over `\mathcal{C}_q \setminus \eta_q`. -/
theorem lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top =
      sInf {r : ℝ≥0∞ | ∃ w ∈ coneCTheta hΩ m ρ q hq_top \ zeroWeightSet hΩ m ρ q hq_top,
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by
  rw [lambda_q_constr_ennreal,
    sInf_diff_zero_eq_sInf_diff_subset (zero_mem_zeroWeightSet hΩ m ρ q hq_top)]
  intro w hwZ hw0
  have hEpos := weightedEnergy_pos_of_ne_zero hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos hw0
  have hK0 : ENNReal.ofReal (K_q hΩ m ρ q hq_top w) = 0 := by
    rw [(mem_zeroWeightSet_iff hΩ m ρ q hq_top w).mp hwZ, ENNReal.ofReal_zero]
  rw [hK0, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hEpos)]

/-- Finiteness and Rayleigh quotient bound for `Lambda_q` on any `w ∈ W` with `0 < K_q_W w`. -/
theorem Lambda_q_le_div_K_q_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    {w : W1p volume Ω (max p q)} (hwK : 0 < K_q_W hΩ m ρ p q hq_top w) :
    Lambda_q_ennreal hΩ c₂ m ρ p q hq_top ≠ ⊤ ∧
      Lambda_q hΩ c₂ m ρ p q hq_top ≤
        weightedEnergy Ω c₂ q (toW1q hΩ p q w) / K_q_W hΩ m ρ p q hq_top w := by
  have hw0 : w ≠ 0 := fun h0 ↦ hwK.ne' (h0 ▸ K_q_W_zero hΩ m ρ p q hq_top)
  have hmem : ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) ∈
      {r : ℝ≥0∞ | ∃ v : W1p volume Ω (max p q), v ≠ 0 ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q v)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top v)} := ⟨w, hw0, rfl⟩
  have hle := sInf_le hmem
  have hne_top : ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hwK)
  refine ⟨ne_top_of_le_ne_top hne_top hle, ?_⟩
  rw [Lambda_q]
  refine (ENNReal.toReal_mono hne_top hle).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (weightedEnergy_nonneg hc₂_nn _),
    ENNReal.toReal_ofReal hwK.le]

/-- Finiteness and Rayleigh quotient bound for `Lambda_q_constr` on `w ∈ \mathcal{C}` with
`0 < K_q_W w`. -/
theorem Lambda_q_constr_le_div_K_q_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    {w : W1p volume Ω (max p q)} (hwC : w ∈ coneC hΩ m ρ p q hq_top)
    (hwK : 0 < K_q_W hΩ m ρ p q hq_top w) :
    Lambda_q_constr_ennreal hΩ c₂ m ρ p q hq_top ≠ ⊤ ∧
      Lambda_q_constr hΩ c₂ m ρ p q hq_top ≤
        weightedEnergy Ω c₂ q (toW1q hΩ p q w) / K_q_W hΩ m ρ p q hq_top w := by
  have hw0 : w ≠ 0 := fun h0 ↦ hwK.ne' (h0 ▸ K_q_W_zero hΩ m ρ p q hq_top)
  have hmem : ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) ∈
      {r : ℝ≥0∞ | ∃ v ∈ coneC hΩ m ρ p q hq_top \ {0},
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q v)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top v)} := ⟨w, ⟨hwC, hw0⟩, rfl⟩
  have hle := sInf_le hmem
  have hne_top : ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
      ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hwK)
  refine ⟨ne_top_of_le_ne_top hne_top hle, ?_⟩
  rw [Lambda_q_constr]
  refine (ENNReal.toReal_mono hne_top hle).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (weightedEnergy_nonneg hc₂_nn _),
    ENNReal.toReal_ofReal hwK.le]

end SpectralSetsAndInfima

end Papers.arxiv_2507_08229
