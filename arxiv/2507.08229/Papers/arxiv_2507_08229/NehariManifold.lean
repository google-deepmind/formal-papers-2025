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

public import Papers.arxiv_2507_08229.SpectrumSubcritical

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nehari Manifold and Boundedness of Minimizing Sequences ($p < q$) (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes the Nehari manifold setup and items
(i)–(ii) of Lemma 12 (`Manuscript.tex:586`) from Section 3 of `arXiv:2507.08229v1`:
* The Nehari constraint functional
  `g_\lambda(v) = \|v\|_{c_1,p}^p + \|v\|_{c_2,q}^q - \lambda K_q(v)`
  and Nehari manifold `\mathcal{N}_\lambda` (Eq. (36), `Manuscript.tex:578`).
* Identity Eq. (37) (`Manuscript.tex:583`): `J_\lambda(v) = \frac{q-p}{pq}\|v\|_{c_1,p}^p` on
  `\mathcal{N}_\lambda`.
* Fréchet differentiability and `C^1` regularity of `g_\lambda`, together with the transversality
  identity `\langle g'_\lambda(v), v \rangle = (p - q)\|v\|_{c_1,p}^p`
  (Eq. (54), `Manuscript.tex:733`).
* Lemma 12 (i)–(ii) (`Manuscript.tex:586–588`): when `p < q` and `\lambda > \Lambda_q`,
  `\mathcal{N}_\lambda` is nonempty and every minimizing sequence for `J_\lambda` on
  `\mathcal{N}_\lambda` is norm-bounded in `W = W^{1,\max\{p,q\}}(\Omega)`.

## Main declarations

* `nehariConstraint`, `nehariConstraint_def`, `NehariSet`, `mem_nehariSet_iff`,
  `rayleighFunctional_eq_of_mem_nehariSet`.
* `nehariConstraintFDeriv`, `hasFDerivAt_nehariConstraint`, `contDiff_nehariConstraint`,
  `nehariConstraintFDeriv_self_of_mem_nehariSet`, `nehariInf`.
* `nehariSet_nonempty_of_gt_Lambda_q`: Lemma 12 (i) (`Manuscript.tex:587`).
* `bddAbove_norm_of_minimizingSeq_nehariSet`: Lemma 12 (ii) (`Manuscript.tex:588`).

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`), lines 576–660 and 733
(Eqs. (36)–(38), Lemma 12 (i)–(ii), and Eq. (54)).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Nehari Manifold $\mathcal{N}_\lambda$ (Eq. (36), `Manuscript.tex:578`) -/

section NehariManifold

/-- The Nehari constraint functional
`g_\lambda(v) = \|v\|_{c_1,p}^p + \|v\|_{c_2,q}^q - \lambda K_q(v)`
(Eq. (36), `Manuscript.tex:578`). -/
@[nolint defsWithUnderscore]
def nehariConstraint {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) (v : W1p volume Ω (max p q)) : ℝ :=
  weightedEnergy Ω c₁ p (toW1p hΩ p q v) +
    weightedEnergy Ω c₂ q (toW1q hΩ p q v) -
    lam * K_q_W hΩ m ρ p q hq_top v

/-- Definitional unfolding of `nehariConstraint`. -/
theorem nehariConstraint_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) (v : W1p volume Ω (max p q)) :
    nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam v =
      weightedEnergy Ω c₁ p (toW1p hΩ p q v) +
        weightedEnergy Ω c₂ q (toW1q hΩ p q v) -
        lam * K_q_W hΩ m ρ p q hq_top v := by rfl

/-- The Nehari manifold `\mathcal{N}_\lambda = \{v \in W \setminus \{0\} \mid g_\lambda(v) = 0\}`
(Eq. (36), `Manuscript.tex:578`). -/
@[nolint defsWithUnderscore]
def NehariSet {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) : Set (W1p volume Ω (max p q)) :=
  {v | v ≠ 0 ∧ nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam v = 0}

/-- Membership characterization for `NehariSet`. -/
@[simp, grind =]
theorem mem_nehariSet_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) (v : W1p volume Ω (max p q)) :
    v ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam ↔
      v ≠ 0 ∧ nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam v = 0 := by rfl

/-- Identity Eq. (37) (`Manuscript.tex:583`): for `v \in \mathcal{N}_\lambda`,
`J_\lambda(v) = \frac{q - p}{pq} \|v\|_{c_1,p}^p`. -/
theorem rayleighFunctional_eq_of_mem_nehariSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {lam : ℝ} {v : W1p volume Ω (max p q)}
    (hv : v ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) :
    rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam v =
      ((q.toReal - p.toReal) / (p.toReal * q.toReal)) *
        weightedEnergy Ω c₁ p (toW1p hΩ p q v) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hcon := hv.2
  rw [nehariConstraint_def] at hcon
  rw [rayleighFunctional_def]
  set E₁ : ℝ := weightedEnergy Ω c₁ p (toW1p hΩ p q v)
  set E₂ : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q v)
  set K : ℝ := K_q_W hΩ m ρ p q hq_top v
  have hK : lam * K = E₁ + E₂ := by linarith
  calc (1 / p.toReal) * E₁ + (1 / q.toReal) * E₂ - (lam / q.toReal) * K
      = (1 / p.toReal) * E₁ + (1 / q.toReal) * E₂ - (1 / q.toReal) * (lam * K) := by ring
    _ = (1 / p.toReal) * E₁ + (1 / q.toReal) * E₂ - (1 / q.toReal) * (E₁ + E₂) := by rw [hK]
    _ = ((q.toReal - p.toReal) / (p.toReal * q.toReal)) * E₁ := by
        field_simp [hp_pos.ne', hq_pos.ne']; ring

/-- The Fréchet derivative of `nehariConstraint` at `v : W`. -/
@[nolint defsWithUnderscore]
def nehariConstraintFDeriv {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (lam : ℝ) (v : W1p volume Ω (max p q)) :
    W1p volume Ω (max p q) →L[ℝ] ℝ :=
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hm := (condC2_iff Ω m ρ).mp hc2 |>.1
  have hρ := (condC2_iff Ω m ρ).mp hc2 |>.2.1
  p.toReal • ((pLaplacePairingL hp1 hp_top (toW1p hΩ p q v) +
      ((weightedLpPowerFDeriv hp1 hp_top hc₁.aestronglyMeasurable
        (memLp_top_ae_abs_le hc₁) (W1p.valueL (toW1p hΩ p q v))).comp W1p.valueL)).comp
      (toW1p hΩ p q)) +
    q.toReal • ((pLaplacePairingL hq1 hq_top (toW1q hΩ p q v) +
      ((weightedLpPowerFDeriv hq1 hq_top hc₂.aestronglyMeasurable
        (memLp_top_ae_abs_le hc₂) (W1p.valueL (toW1q hΩ p q v))).comp W1p.valueL)).comp
      (toW1q hΩ p q)) -
    (lam * q.toReal) • (((weightedLpPowerFDeriv hq1 hq_top hm.aestronglyMeasurable
        (memLp_top_ae_abs_le hm) (W1p.valueL (toW1q hΩ p q v))).comp
        ((W1p.valueL).comp (toW1q hΩ p q))) +
      ((weightedLpPowerFDeriv hq1 hq_top hρ.aestronglyMeasurable
        (memLp_top_ae_abs_le hρ) (traceLq hΩ p q hq_top v)).comp (traceLq hΩ p q hq_top)))

/-- Evaluation of `nehariConstraintFDeriv`. -/
theorem nehariConstraintFDeriv_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (lam : ℝ) (v w : W1p volume Ω (max p q)) :
    nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam v w =
      (p.toReal * (pLaplacePairing (toW1p hΩ p q v) (toW1p hΩ p q w) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c₁ x * (|W1p.value (toW1p hΩ p q v) x| ^ (p.toReal - 2) *
              W1p.value (toW1p hΩ p q v) x) * W1p.value (toW1p hΩ p q w) x) +
        q.toReal * (pLaplacePairing (toW1q hΩ p q v) (toW1q hΩ p q w) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c₂ x * (|W1p.value (toW1q hΩ p q v) x| ^ (q.toReal - 2) *
              W1p.value (toW1q hΩ p q v) x) * W1p.value (toW1q hΩ p q w) x)) -
      (lam * q.toReal) *
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * (|W1p.value (toW1q hΩ p q v) x| ^ (q.toReal - 2) *
              W1p.value (toW1q hΩ p q v) x) * W1p.value (toW1q hΩ p q w) x) +
         ∫ x, ρ x * (|traceLq hΩ p q hq_top v x| ^ (q.toReal - 2) *
            traceLq hΩ p q hq_top v x) * traceLq hΩ p q hq_top w x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  simp only [nehariConstraintFDeriv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, pLaplacePairingL_apply, weightedLpPowerFDeriv_apply,
    W1p.valueL_apply, smul_eq_mul]

private lemma nehariConstraint_eq_expanded {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq1 : 1 < q) (hq_top : q ≠ ⊤) (lam : ℝ) (w : W1p volume Ω (max p q)) :
    weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
        weightedEnergy Ω c₂ q (toW1q hΩ p q w) -
        (lam * q.toReal) * (weightedLpPower m q (W1p.valueL (toW1q hΩ p q w)) +
          weightedLpPower ρ q (traceLq hΩ p q hq_top w)) =
      nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam w := by
  rw [nehariConstraint_def, kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top w]
  ring

/-- Fréchet differentiability of `nehariConstraint`. -/
theorem hasFDerivAt_nehariConstraint {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (lam : ℝ) (v : W1p volume Ω (max p q)) :
    HasFDerivAt (nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam)
      (nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam v) v := by
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hm := (condC2_iff Ω m ρ).mp hc2 |>.1
  have hρ := (condC2_iff Ω m ρ).mp hc2 |>.2.1
  let Tp : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω p := toW1p hΩ p q
  let Tq : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω q := toW1q hΩ p q
  let Ttr : W1p volume Ω (max p q) →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    traceLq hΩ p q hq_top
  have hd1 := (hasFDerivAt_weightedEnergy_w1p Ω hc₁ hp1 hp_top (Tp v)).comp
    v Tp.hasFDerivAt
  have hd2 := (hasFDerivAt_weightedEnergy_w1p Ω hc₂ hq1 hq_top (Tq v)).comp
    v Tq.hasFDerivAt
  have hd3 := (((hasFDerivAt_weightedLpPower_real hq1 hq_top hm
      (W1p.valueL (Tq v))).comp v (W1p.valueL.comp Tq).hasFDerivAt).add
    ((hasFDerivAt_weightedLpPower_real hq1 hq_top hρ (Ttr v)).comp
      v Ttr.hasFDerivAt)).const_mul (lam * q.toReal)
  exact ((hd1.add hd2).sub hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦
      (nehariConstraint_eq_expanded hΩ c₁ c₂ m ρ p q hq1 hq_top lam w).symm)

/-- `C^1` regularity of `nehariConstraint`. -/
theorem contDiff_nehariConstraint {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (lam : ℝ) :
    ContDiff ℝ 1 (nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam) := by
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hm := (condC2_iff Ω m ρ).mp hc2 |>.1
  have hρ := (condC2_iff Ω m ρ).mp hc2 |>.2.1
  let Tp : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω p := toW1p hΩ p q
  let Tq : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω q := toW1q hΩ p q
  let Ttr : W1p volume Ω (max p q) →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    traceLq hΩ p q hq_top
  have heq_fun : nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam =
      fun w : W1p volume Ω (max p q) ↦
        weightedEnergy Ω c₁ p (Tp w) +
        weightedEnergy Ω c₂ q (Tq w) -
        (lam * q.toReal) * (weightedLpPower m q (W1p.valueL (Tq w)) +
          weightedLpPower ρ q (Ttr w)) :=
    funext fun w ↦ (nehariConstraint_eq_expanded hΩ c₁ c₂ m ρ p q hq1 hq_top lam w).symm
  rw [heq_fun]
  have hc_d1 := (contDiff_weightedEnergy_w1p Ω hc₁ hp1 hp_top).comp Tp.contDiff
  have hc_d2 := (contDiff_weightedEnergy_w1p Ω hc₂ hq1 hq_top).comp Tq.contDiff
  have hc_d3 := (((contDiff_weightedLpPower_real hq1 hq_top hm).comp
      (W1p.valueL.comp Tq).contDiff).add
    ((contDiff_weightedLpPower_real hq1 hq_top hρ).comp
      Ttr.contDiff)).const_smul (lam * q.toReal)
  exact (hc_d1.add hc_d2).sub hc_d3

private lemma mul_abs_rpow_sub_two_self {θ : ℝ} (hθ : 1 < θ) (c y : ℝ) :
    c * (|y| ^ (θ - 2) * y) * y = c * |y| ^ θ := by
  have hy : (|y| ^ (θ - 2) * y) * y = |y| ^ θ := by
    rw [mul_assoc, ← sq y, ← sq_abs y]
    by_cases hy0 : y = 0
    · simp [hy0, (zero_lt_one.trans hθ).ne']
    · rw [← Real.rpow_natCast |y| 2, ← Real.rpow_add (abs_pos.mpr hy0)]
      congr 1; ring
  rw [mul_assoc, hy]

private lemma integral_mul_abs_rpow_sub_two_self {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c f : α → ℝ) {θ : ℝ} (hθ : 1 < θ) :
    ∫ x, c x * (|f x| ^ (θ - 2) * f x) * f x ∂μ = ∫ x, c x * |f x| ^ θ ∂μ :=
  integral_congr_ae (Eventually.of_forall fun x ↦ mul_abs_rpow_sub_two_self hθ (c x) (f x))

/-- Equation (54) (`Manuscript.tex:733`): along `v \in \mathcal{N}_\lambda`,
`\langle g'_\lambda(v), v \rangle = (p - q) \|v\|_{c_1,p}^p`. -/
theorem nehariConstraintFDeriv_self_of_mem_nehariSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {lam : ℝ} {v : W1p volume Ω (max p q)}
    (hv : v ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) :
    nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam v v =
      (p.toReal - q.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q v) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  let up : W1p volume Ω p := toW1p hΩ p q v
  let uq : W1p volume Ω q := toW1q hΩ p q v
  let utr := traceLq hΩ p q hq_top v
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have happ := nehariConstraintFDeriv_apply hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam v v
  have hp_pair : pLaplacePairing up up = ‖W1p.gradient up‖ ^ p.toReal :=
    pLaplacePairing_self hp1 hp_top up
  have hq_pair : pLaplacePairing uq uq = ‖W1p.gradient uq‖ ^ q.toReal :=
    pLaplacePairing_self hq1 hq_top uq
  have h1 := integral_mul_abs_rpow_sub_two_self μΩ c₁ (W1p.value up) hp_gt
  have h2 := integral_mul_abs_rpow_sub_two_self μΩ c₂ (W1p.value uq) hq_gt
  have h3 := integral_mul_abs_rpow_sub_two_self μΩ m (W1p.value uq) hq_gt
  have h4 := integral_mul_abs_rpow_sub_two_self σ ρ utr hq_gt
  have hE1 : ‖W1p.gradient up‖ ^ p.toReal + ∫ x, c₁ x * |W1p.value up x| ^ p.toReal ∂μΩ =
      weightedEnergy Ω c₁ p up := (weightedEnergy_def Ω c₁ p up).symm
  have hE2 : ‖W1p.gradient uq‖ ^ q.toReal + ∫ x, c₂ x * |W1p.value uq x| ^ q.toReal ∂μΩ =
      weightedEnergy Ω c₂ q uq := (weightedEnergy_def Ω c₂ q uq).symm
  have hK : (∫ x, m x * |W1p.value uq x| ^ q.toReal ∂μΩ) +
      ∫ x, ρ x * |utr x| ^ q.toReal ∂σ = K_q_W hΩ m ρ p q hq_top v := by
    have h1 := K_q_def hΩ m ρ q hq_top uq
    have h2 := K_q_W_def hΩ m ρ p q hq_top v
    have h3 : utr = euclideanFrontierTraceLp hΩ hq_top uq := traceLq_def hΩ p q hq_top v
    rw [h3]
    exact h1.symm.trans h2.symm
  have hpart1 : pLaplacePairing up up +
      (∫ x, c₁ x * (|W1p.value up x| ^ (p.toReal - 2) * W1p.value up x) * W1p.value up x ∂μΩ) =
      weightedEnergy Ω c₁ p up := by linarith only [hp_pair, h1, hE1]
  have hpart2 : pLaplacePairing uq uq +
      (∫ x, c₂ x * (|W1p.value uq x| ^ (q.toReal - 2) * W1p.value uq x) * W1p.value uq x ∂μΩ) =
      weightedEnergy Ω c₂ q uq := by linarith only [hq_pair, h2, hE2]
  have hpart3 : (∫ x, m x * (|W1p.value uq x| ^ (q.toReal - 2) * W1p.value uq x) *
        W1p.value uq x ∂μΩ) +
      (∫ x, ρ x * (|utr x| ^ (q.toReal - 2) * utr x) * utr x ∂σ) =
      K_q_W hΩ m ρ p q hq_top v := by linarith only [h3, h4, hK]
  have hcon : weightedEnergy Ω c₁ p up + weightedEnergy Ω c₂ q uq -
      lam * K_q_W hΩ m ρ p q hq_top v = 0 := by
    have h0 := (mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam v).mp hv |>.2
    exact (nehariConstraint_def hΩ c₁ c₂ m ρ p q hq_top lam v).symm.trans h0
  let E₁ : ℝ := weightedEnergy Ω c₁ p up
  let E₂ : ℝ := weightedEnergy Ω c₂ q uq
  let Kv : ℝ := K_q_W hΩ m ρ p q hq_top v
  have hlhs : nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam v v =
      (p.toReal * E₁ + q.toReal * E₂) - (lam * q.toReal) * Kv :=
    happ.trans (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (congrArg (p.toReal * ·) hpart1) (congrArg (q.toReal * ·) hpart2))
      (congrArg ((lam * q.toReal) * ·) hpart3))
  have hKv : lam * Kv = E₁ + E₂ := by linarith only [hcon]
  calc nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam v v
      = (p.toReal * E₁ + q.toReal * E₂) - q.toReal * (lam * Kv) := by
          rw [hlhs]; ring
    _ = (p.toReal * E₁ + q.toReal * E₂) - q.toReal * (E₁ + E₂) := by rw [hKv]
    _ = (p.toReal - q.toReal) * E₁ := by ring

/-- The Nehari infimum `m_\lambda := \inf_{w \in \mathcal{N}_\lambda} J_\lambda(w)`
(Eq. (38), `Manuscript.tex:591`). -/
@[nolint defsWithUnderscore]
def nehariInf {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) : ℝ :=
  sInf (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam ''
    NehariSet hΩ c₁ c₂ m ρ p q hq_top lam)

/-- Definitional unfolding of `nehariInf`. -/
theorem nehariInf_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) :
    nehariInf hΩ c₁ c₂ m ρ p q hq_top lam =
      sInf (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam ''
        NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) := by rfl

end NehariManifold

/-! ### 2. Nehari Nonemptiness and Boundedness of Minimizing Sequences (Lemma 12) -/

section SupercriticalNehariBoundedness

/-- Lemma 12 (i) (`Manuscript.tex:587`): when `p < q` and `\lambda > \Lambda_q`, the Nehari
manifold `\mathcal{N}_\lambda` is nonempty. -/
theorem nehariSet_nonempty_of_gt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {lam : ℝ} (hlam : Lambda_q hΩ c₂ m ρ p q hq_top < lam) :
    (NehariSet hΩ c₁ c₂ m ρ p q hq_top lam).Nonempty := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  obtain ⟨hlam_q_pos, hlam_q_le⟩ :=
    lambda_q_le_Lambda_q hN hΩ hconn hc2 p q hp_top hq1 hq_top hc₂_mem hc₂_nn hc₂_pos
  have hlam_pos : 0 < lam := lt_trans (lt_of_lt_of_le hlam_q_pos hlam_q_le) hlam
  obtain ⟨u₀, _, hu₀_nZ⟩ := exists_mem_coneC_diff_zeroWeightSet hN hΩ hc2 p q hp_top hq1 hq_top
  have hu₀_K : 0 < K_q_W hΩ m ρ p q hq_top u₀ :=
    lt_of_le_of_ne (K_q_W_nonneg hΩ hc2 p q hq_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top u₀).mpr hu₀_nZ))
  obtain ⟨hLam_ne_top, _⟩ := Lambda_q_le_div_K_q_W hΩ hc₂_nn p q hq_top hu₀_K
  have hLam_enn_lt : Lambda_q_ennreal hΩ c₂ m ρ p q hq_top < ENNReal.ofReal lam := by
    rwa [← ENNReal.ofReal_toReal hLam_ne_top, ← Lambda_q_def,
      ENNReal.ofReal_lt_ofReal_iff hlam_pos]
  rw [Lambda_q_ennreal_def] at hLam_enn_lt
  have hset_ne : {r : ℝ≥0∞ | ∃ w : W1p volume Ω (max p q), w ≠ 0 ∧
      r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
        ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w)}.Nonempty :=
    ⟨_, ⟨u₀, fun h0 ↦ hu₀_K.ne' (h0 ▸ K_q_W_zero hΩ m ρ p q hq_top), rfl⟩⟩
  obtain ⟨r, ⟨v₀, hv₀_ne, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hset_ne hLam_enn_lt
  have hv₀_K : 0 < K_q_W hΩ m ρ p q hq_top v₀ := by
    rcases lt_or_eq_of_le (K_q_W_nonneg hΩ hc2 p q hq_top v₀) with hlt | heq0
    · exact hlt
    · have hwq : toW1q hΩ p q v₀ ≠ 0 :=
        fun h0 ↦ hv₀_ne (injective_toW1q hΩ p q (h0.trans (map_zero _).symm))
      have hE2 := weightedEnergy_pos_of_ne_zero hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos hwq
      rw [← heq0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hE2)]
        at hr_lt
      exact absurd hr_lt (not_lt_of_ge le_top)
  have hlt_real : weightedEnergy Ω c₂ q (toW1q hΩ p q v₀) < lam * K_q_W hΩ m ρ p q hq_top v₀ := by
    let E₂_0 : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q v₀)
    let K_0 : ℝ := K_q_W hΩ m ρ p q hq_top v₀
    have hK_0_pos : 0 < K_0 := hv₀_K
    have hr_lt' : ENNReal.ofReal E₂_0 / ENNReal.ofReal K_0 < ENNReal.ofReal lam := hr_lt
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hK_0_pos))
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hlam_pos.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos hlam_pos hK_0_pos)] at hr_lt'
    exact hr_lt'
  have hv₀_p : toW1p hΩ p q v₀ ≠ 0 :=
    fun h0 ↦ hv₀_ne (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
  have hE1_pos := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hv₀_p
  let E₁ : ℝ := weightedEnergy Ω c₁ p (toW1p hΩ p q v₀)
  let E₂ : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q v₀)
  let K : ℝ := K_q_W hΩ m ρ p q hq_top v₀
  have hdiff_pos : 0 < lam * K - E₂ := sub_pos.mpr hlt_real
  have hqp_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hpq_real
  let τ : ℝ := (E₁ / (lam * K - E₂)) ^ (1 / (q.toReal - p.toReal))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (div_pos hE1_pos hdiff_pos) _
  refine ⟨τ • v₀, (mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam (τ • v₀)).mpr
    ⟨smul_ne_zero hτ_pos.ne' hv₀_ne, ?_⟩⟩
  have hsm1 : weightedEnergy Ω c₁ p (toW1p hΩ p q (τ • v₀)) = τ ^ p.toReal * E₁ := by
    have h1 := weightedEnergy_smul Ω c₁ p τ (toW1p hΩ p q v₀)
    rw [abs_of_pos hτ_pos] at h1
    exact (congrArg (weightedEnergy Ω c₁ p) ((toW1p hΩ p q).map_smul τ v₀)).trans h1
  have hsm2 : weightedEnergy Ω c₂ q (toW1q hΩ p q (τ • v₀)) = τ ^ q.toReal * E₂ := by
    have h1 := weightedEnergy_smul Ω c₂ q τ (toW1q hΩ p q v₀)
    rw [abs_of_pos hτ_pos] at h1
    exact (congrArg (weightedEnergy Ω c₂ q) ((toW1q hΩ p q).map_smul τ v₀)).trans h1
  have hsmK : K_q_W hΩ m ρ p q hq_top (τ • v₀) = τ ^ q.toReal * K := by
    have h1 := K_q_W_smul hΩ m ρ p q hq_top τ v₀
    rwa [abs_of_pos hτ_pos] at h1
  have hlhs_con : nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam (τ • v₀) =
      (τ ^ p.toReal * E₁ + τ ^ q.toReal * E₂) - lam * (τ ^ q.toReal * K) :=
    (nehariConstraint_def hΩ c₁ c₂ m ρ p q hq_top lam (τ • v₀)).trans
      (congrArg₂ (· - ·) (congrArg₂ (· + ·) hsm1 hsm2) (congrArg (lam * ·) hsmK))
  rw [hlhs_con]
  have hτ_pow : τ ^ (q.toReal - p.toReal) = E₁ / (lam * K - E₂) := by
    dsimp only [τ]
    rw [← Real.rpow_mul (div_nonneg hE1_pos.le hdiff_pos.le),
      one_div_mul_cancel hqp_pos.ne', Real.rpow_one]
  have hτ_q : τ ^ q.toReal = τ ^ p.toReal * τ ^ (q.toReal - p.toReal) := by
    rw [← Real.rpow_add hτ_pos]; congr 1; ring
  rw [hτ_q, hτ_pow]
  field_simp [hdiff_pos.ne']
  ring

private lemma tendsto_rpow_zero {f : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k ^ θ) atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ θ) 0 :=
    Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)
  have hlim := hcont.tendsto.comp hf
  rwa [Real.zero_rpow hθ.ne'] at hlim

private lemma lp_eq_zero_of_tendsto_of_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (hpq : p < q)
    (hμ : μ univ < ⊤)
    {y : Lp ℝ q μ} {a : ℕ → Lp ℝ q μ} {b : ℕ → Lp ℝ p μ}
    (ha_lim : Tendsto a atTop (𝓝 y))
    (hb_lim : Tendsto (fun j ↦ ‖b j‖) atTop (𝓝 0))
    (hae : ∀ j, (b j : α → ℝ) =ᵐ[μ] (a j : α → ℝ)) :
    y = 0 := by
  apply Lp.ext
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hexp_nn : 0 ≤ 1 / p.toReal - 1 / q.toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hpq_real.le)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let C_μ : ℝ := (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal
  have h_enorm_le : ∀ j : ℕ,
      (eLpNorm (y : α → ℝ) p μ).toReal ≤ C_μ * ‖y - a j‖ + ‖b j‖ := fun j ↦ by
    have htri : eLpNorm (y : α → ℝ) p μ ≤
        eLpNorm ((y : α → ℝ) - (b j : α → ℝ)) p μ + eLpNorm (b j : α → ℝ) p μ := by
      have hsum := eLpNorm_add_le (f := (y : α → ℝ) - (b j : α → ℝ)) (g := (b j : α → ℝ))
        (μ := μ) (Fact.out : 1 ≤ p)
      rwa [sub_add_cancel] at hsum
    have hae_diff : ((y : α → ℝ) - (b j : α → ℝ)) =ᵐ[μ] ((y - a j : Lp ℝ q μ) : α → ℝ) := by
      filter_upwards [Lp.coeFn_sub y (a j), hae j] with x hxsub hxj
      dsimp only [Pi.sub_apply]
      rw [hxsub, Pi.sub_apply, hxj]
    have h1 : eLpNorm ((y : α → ℝ) - (b j : α → ℝ)) p μ ≤
        eLpNorm ((y - a j : Lp ℝ q μ) : α → ℝ) q μ * μ univ ^ (1 / p.toReal - 1 / q.toReal) := by
      rw [eLpNorm_congr_ae hae_diff]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (Lp.aestronglyMeasurable (y - a j))
    have hfin1 : eLpNorm ((y - a j : Lp ℝ q μ) : α → ℝ) q μ *
        μ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (ENNReal.rpow_ne_top_of_nonneg hexp_nn hμ.ne)
    have hfin2 : eLpNorm (b j : α → ℝ) p μ ≠ ⊤ := Lp.eLpNorm_ne_top _
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      (htri.trans (add_le_add_left h1 _))
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def,
      mul_comm] at htoReal
    exact htoReal
  have hrhs0 : Tendsto (fun j ↦ C_μ * ‖y - a j‖ + ‖b j‖) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun j ↦ ‖y - a j‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := y)).sub ha_lim).norm
    simpa using (hsub0.const_mul C_μ).add hb_lim
  have heq0 : (eLpNorm (y : α → ℝ) p μ).toReal = 0 :=
    le_antisymm (ge_of_tendsto' hrhs0 h_enorm_le) ENNReal.toReal_nonneg
  have hfin_y : eLpNorm (y : α → ℝ) p μ ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top y) (ENNReal.rpow_ne_top_of_nonneg hexp_nn hμ.ne))
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (Lp.aestronglyMeasurable y))
  have hae0 : (y : α → ℝ) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff hp0).mp ((ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right hfin_y)
  exact hae0.trans (Lp.coeFn_zero ℝ q μ).symm

private lemma tendsto_K_q_W_zero_of_tendsto_zero {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {w : ℕ → W1p volume Ω (max p q)}
    (hval : Tendsto (fun j ↦ W1p.valueL (toW1q hΩ p q (w j))) atTop (𝓝 0))
    (htr : Tendsto (fun j ↦ traceLq hΩ p q hq_top (w j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ K_q_W hΩ m ρ p q hq_top (w j)) atTop (𝓝 0) := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm_mem, hρ_mem, _, _, _⟩
  have hcont1 := (contDiff_weightedLpPower_real hq1 hq_top hm_mem).continuous
  have hcont2 := (contDiff_weightedLpPower_real hq1 hq_top hρ_mem).continuous
  have hv0 : W1p.valueL (toW1q hΩ p q 0) = 0 := by rw [map_zero, map_zero]
  have ht0 : traceLq hΩ p q hq_top 0 = 0 := map_zero _
  have hlim1 : Tendsto (fun j ↦ weightedLpPower m q (W1p.valueL (toW1q hΩ p q (w j)))) atTop
      (𝓝 (weightedLpPower m q (W1p.valueL (toW1q hΩ p q 0)))) :=
    (hcont1.tendsto _).comp (hv0.symm ▸ hval)
  have hlim2 : Tendsto (fun j ↦ weightedLpPower ρ q (traceLq hΩ p q hq_top (w j))) atTop
      (𝓝 (weightedLpPower ρ q (traceLq hΩ p q hq_top 0))) :=
    (hcont2.tendsto _).comp (ht0.symm ▸ htr)
  have hlim_all := (hlim1.add hlim2).const_mul q.toReal
  have htgt0 : q.toReal * (weightedLpPower m q (W1p.valueL (toW1q hΩ p q 0)) +
      weightedLpPower ρ q (traceLq hΩ p q hq_top 0)) = 0 :=
    (kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top 0).symm.trans (K_q_W_zero hΩ m ρ p q hq_top)
  rw [htgt0] at hlim_all
  exact hlim_all.congr fun j ↦ (kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top (w j)).symm

private lemma exists_subseq_K_q_W_tendsto_zero {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {v : ℕ → W1p volume Ω (max p q)} (hv_bdd : IsBounded (range v))
    (hv_p_lim : Tendsto (fun k ↦ ‖toW1p hΩ p q (v k)‖) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ K_q_W hΩ m ρ p q hq_top (v (ψ j))) atTop (𝓝 0) := by
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have htr_comp : IsCompactOperator (traceLq hΩ p q hq_top) := by
    have htr_eq : (traceLq hΩ p q hq_top : W1p volume Ω (max p q) → _) =
        (euclideanFrontierTraceLp hΩ hq_top).comp (toW1q hΩ p q) :=
      funext fun w ↦ traceLq_def hΩ p q hq_top w
    rw [htr_eq]
    exact (isCompactOperator_euclideanFrontierTraceLp hΩ hq1 hq_top).comp_clm (toW1q hΩ p q)
  obtain ⟨y_val, _, ψ₁, hψ₁_mono, hψ₁_lim⟩ :=
    ((isCompactOperator_valueLq_W hΩ p q).isCompact_closure_image_of_bounded
      hv_bdd).tendsto_subseq fun n ↦
        subset_closure (mem_image_of_mem
          ((W1p.valueL (mu := volume) (Omega := Ω) (p := q)).comp (toW1q hΩ p q))
          (mem_range_self n))
  have hv_ψ₁_bdd : IsBounded (range fun j ↦ v (ψ₁ j)) :=
    hv_bdd.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self (ψ₁ j))
  obtain ⟨y_tr, _, ψ₂, hψ₂_mono, hψ₂_lim⟩ :=
    (htr_comp.isCompact_closure_image_of_bounded hv_ψ₁_bdd).tendsto_subseq fun j ↦
      subset_closure (mem_image_of_mem (traceLq hΩ p q hq_top) (mem_range_self j))
  have hψ_mono : StrictMono (fun j ↦ ψ₁ (ψ₂ j)) := hψ₁_mono.comp hψ₂_mono
  have hval_lim : Tendsto
      (fun j ↦ W1p.valueL (toW1q hΩ p q (v (ψ₁ (ψ₂ j))))) atTop (𝓝 y_val) :=
    hψ₁_lim.comp (StrictMono.tendsto_atTop hψ₂_mono)
  have htr_lim : Tendsto
      (fun j ↦ traceLq hΩ p q hq_top (v (ψ₁ (ψ₂ j)))) atTop (𝓝 y_tr) := hψ₂_lim
  have hv_ψ_p0 : Tendsto (fun j ↦ ‖toW1p hΩ p q (v (ψ₁ (ψ₂ j)))‖) atTop (𝓝 0) :=
    hv_p_lim.comp (StrictMono.tendsto_atTop hψ_mono)
  have hy_val_zero : y_val = 0 := by
    have hmeas_lt : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hΩ_bdd.measure_lt_top
    have hb_val0 : Tendsto
        (fun j ↦ ‖W1p.value (toW1p hΩ p q (v (ψ₁ (ψ₂ j))))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ W1p.norm_value_le (toW1p hΩ p q (v (ψ₁ (ψ₂ j))))) hv_ψ_p0
    refine lp_eq_zero_of_tendsto_of_ae_eq hp1 hp_top hq_top hpq hmeas_lt hval_lim hb_val0 fun j ↦ ?_
    have hval_eq : W1p.valueL (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))) =
        W1p.value (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))) := W1p.valueL_apply _
    exact (value_toW1p_ae hΩ p q (v (ψ₁ (ψ₂ j)))).trans
      ((value_toW1q_ae hΩ p q (v (ψ₁ (ψ₂ j)))).symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ q _ ↦ (f : _ → ℝ)) hval_eq.symm)))
  have hy_tr_zero : y_tr = 0 := by
    have hσ_lt : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ < ⊤ := by
      have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
      rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
      rwa [euclideanSurfaceMeasure_univ]
    have hb_tr0 : Tendsto
        (fun j ↦ ‖euclideanFrontierTraceLp hΩ hp_top (toW1p hΩ p q (v (ψ₁ (ψ₂ j))))‖)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ (euclideanFrontierTraceLp hΩ hp_top).le_opNorm _)
        (by simpa only [mul_zero] using
          hv_ψ_p0.const_mul ‖euclideanFrontierTraceLp hΩ hp_top‖)
    refine lp_eq_zero_of_tendsto_of_ae_eq hp1 hp_top hq_top hpq hσ_lt htr_lim hb_tr0 fun j ↦ ?_
    have htp_eq : toW1p hΩ p q (v (ψ₁ (ψ₂ j))) =
        w1pToW1pOfLe hΩ_bdd hpq.le (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))) := by
      apply W1p.ext_value; apply Lp.ext
      filter_upwards [value_toW1p_ae hΩ p q (v (ψ₁ (ψ₂ j))),
        value_w1pToW1pOfLe_ae hΩ_bdd hpq.le (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))),
        value_toW1q_ae hΩ p q (v (ψ₁ (ψ₂ j)))] with x h1 h2 h3
      exact h1.trans (h2.trans h3).symm
    have h1 := congrArg (euclideanFrontierTraceLp hΩ hp_top) htp_eq
    exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ p _ ↦
      (f : EuclideanSpace ℝ (Fin N) → ℝ)) h1)).trans
      ((frontierTraceLp_w1pToW1pOfLe_ae hΩ hp_top hq_top hpq.le
        (toW1q hΩ p q (v (ψ₁ (ψ₂ j))))).trans
        (Filter.EventuallyEq.of_eq
          (congrArg (fun f : Lp ℝ q _ ↦ (f : EuclideanSpace ℝ (Fin N) → ℝ))
            (traceLq_def hΩ p q hq_top (v (ψ₁ (ψ₂ j)))).symm)))
  refine ⟨fun j ↦ ψ₁ (ψ₂ j), hψ_mono,
    tendsto_K_q_W_zero_of_tendsto_zero hΩ hc2 hq1 hq_top
      (hy_val_zero ▸ hval_lim) (hy_tr_zero ▸ htr_lim)⟩

private lemma exists_norm_le_mul_toW1q {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hpq : p < q) :
    ∃ M_inv : ℝ, 0 < M_inv ∧
      ∀ w : W1p volume Ω (max p q), ‖w‖ ≤ M_inv * ‖toW1q hΩ p q w‖ := by
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hmax_le_q : max p q ≤ q := by rw [max_eq_right hpq.le]
  let invW : W1p volume Ω q →L[ℝ] W1p volume Ω (max p q) := w1pToW1pOfLe hΩ_bdd hmax_le_q
  refine ⟨‖invW‖ + 1, by positivity, fun w ↦ ?_⟩
  have hinvW : invW (toW1q hΩ p q w) = w := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [value_w1pToW1pOfLe_ae hΩ_bdd hmax_le_q (toW1q hΩ p q w),
      value_toW1q_ae hΩ p q w] with x hx1 hx2
    exact hx1.trans hx2
  calc ‖w‖ = ‖invW (toW1q hΩ p q w)‖ := by rw [hinvW]
    _ ≤ ‖invW‖ * ‖toW1q hΩ p q w‖ := invW.le_opNorm _
    _ ≤ (‖invW‖ + 1) * ‖toW1q hΩ p q w‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

private lemma tendsto_const_mul_zero {α : Type*} {l : Filter α} (c : ℝ) {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ c * f x) l (𝓝 0) := by
  simpa only [mul_zero] using hf.const_mul c

private lemma nehari_rescaled_norm_rpow_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₁_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x)
    (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq_top : q ≠ ⊤)
    {α_q : ℝ} (hα_q_pos : 0 < α_q)
    (hα_q_le : ∀ w : W1p volume Ω q, α_q * ‖w‖ ^ q.toReal ≤ weightedEnergy Ω c₂ q w)
    (lam : ℝ) {w : W1p volume Ω (max p q)}
    (hw : w ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) :
    ‖toW1q hΩ p q ((‖w‖)⁻¹ • w)‖ ^ q.toReal ≤
      (max lam 0 / α_q) * K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) := by
  have hcon : weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
      weightedEnergy Ω c₂ q (toW1q hΩ p q w) -
      lam * K_q_W hΩ m ρ p q hq_top w = 0 :=
    (nehariConstraint_def hΩ c₁ c₂ m ρ p q hq_top lam w).symm.trans
      ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam w).mp hw).2
  have hE1_nn : 0 ≤ weightedEnergy Ω c₁ p (toW1p hΩ p q w) :=
    weightedEnergy_nonneg hc₁_nn (toW1p hΩ p q w)
  have hK_nn : 0 ≤ K_q_W hΩ m ρ p q hq_top w :=
    K_q_W_nonneg hΩ hc2 p q hq_top w
  have hmul : lam * K_q_W hΩ m ρ p q hq_top w ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top w :=
    mul_le_mul_of_nonneg_right (le_max_left lam 0) hK_nn
  have hE2_u_le : weightedEnergy Ω c₂ q (toW1q hΩ p q w) ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top w := by
    linarith only [hcon, hE1_nn, hmul]
  have hr_nn : 0 ≤ (‖w‖)⁻¹ := inv_nonneg.mpr (norm_nonneg w)
  have habs_r : |(‖w‖)⁻¹| = (‖w‖)⁻¹ := abs_of_nonneg hr_nn
  have hscale : weightedEnergy Ω c₂ q (toW1q hΩ p q ((‖w‖)⁻¹ • w)) =
      (‖w‖)⁻¹ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) := by
    have h1 := weightedEnergy_smul Ω c₂ q (‖w‖)⁻¹ (toW1q hΩ p q w)
    have h2 : |(‖w‖)⁻¹| ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) =
        (‖w‖)⁻¹ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) :=
      congrArg (fun x : ℝ ↦ x ^ q.toReal * _) habs_r
    exact (congrArg (weightedEnergy Ω c₂ q) ((toW1q hΩ p q).map_smul (‖w‖)⁻¹ w)).trans
      (h1.trans h2)
  have hscaleK : K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) =
      (‖w‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w := by
    have h1 := K_q_W_smul hΩ m ρ p q hq_top (‖w‖)⁻¹ w
    have h2 : |(‖w‖)⁻¹| ^ q.toReal * K_q_W hΩ m ρ p q hq_top w =
        (‖w‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w :=
      congrArg (fun x : ℝ ↦ x ^ q.toReal * _) habs_r
    exact h1.trans h2
  have hm1 : (‖w‖)⁻¹ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) ≤
      (‖w‖)⁻¹ ^ q.toReal * (max lam 0 * K_q_W hΩ m ρ p q hq_top w) :=
    mul_le_mul_of_nonneg_left hE2_u_le (Real.rpow_nonneg hr_nn _)
  have hm2 : (‖w‖)⁻¹ ^ q.toReal * (max lam 0 * K_q_W hΩ m ρ p q hq_top w) =
      max lam 0 * ((‖w‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w) := by ring
  have hE2_v_le : weightedEnergy Ω c₂ q (toW1q hΩ p q ((‖w‖)⁻¹ • w)) ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) :=
    (hscale.trans_le (hm1.trans_eq hm2)).trans_eq (congrArg (max lam 0 * ·) hscaleK.symm)
  have h1 : α_q * ‖toW1q hΩ p q ((‖w‖)⁻¹ • w)‖ ^ q.toReal ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) :=
    (hα_q_le (toW1q hΩ p q ((‖w‖)⁻¹ • w))).trans hE2_v_le
  exact ((le_div_iff₀' hα_q_pos).mpr h1).trans_eq
    (div_mul_eq_mul_div (max lam 0) α_q _).symm

/-- Lemma 12 (ii) (`Manuscript.tex:588`): when `p < q` and `\lambda > \Lambda_q`, every minimizing
sequence for `J_\lambda` on `\mathcal{N}_\lambda` is norm-bounded in `W`. -/
theorem bddAbove_norm_of_minimizingSeq_nehariSet {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    (lam : ℝ) {u : ℕ → W1p volume Ω (max p q)}
    (hu_mem : ∀ n, u n ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam)
    (hu_min : Tendsto (fun n ↦ rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u n))
      atTop (𝓝 (nehariInf hΩ c₁ c₂ m ρ p q hq_top lam))) :
    IsBounded (range u) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hqp_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hpq_real
  obtain ⟨α_p, hα_p_pos, hα_p_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos
  obtain ⟨α_q, hα_q_pos, hα_q_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos
  obtain ⟨M_inv, hM_inv_pos, hnorm_le_inv⟩ := exists_norm_le_mul_toW1q hΩ hpq
  by_contra hnot_bdd
  rw [isBounded_iff_forall_norm_le] at hnot_bdd
  push Not at hnot_bdd
  have hex_idx : ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) + 1 < ‖u n‖ := fun k ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hnot_bdd ((k : ℝ) + 1)
    exact ⟨n, hn⟩
  choose φ hφ_norm using hex_idx
  have hφ_gt1 : ∀ k : ℕ, 1 < ‖u (φ k)‖ := fun k ↦ by
    have := hφ_norm k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hφ_tendsto_top : Tendsto (fun k ↦ ‖u (φ k)‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hφ_norm k).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨v, hv_def⟩ : ∃ v : ℕ → W1p volume Ω (max p q),
      ∀ k, v k = (‖u (φ k)‖)⁻¹ • u (φ k) := ⟨fun k ↦ (‖u (φ k)‖)⁻¹ • u (φ k), fun _ ↦ rfl⟩
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
    rw [hv_def k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (zero_lt_one.trans (hφ_gt1 k)).ne']
  have hv_bdd : IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (hv_norm k).le⟩
  obtain ⟨M, hM_pos, hE1_le⟩ :
      ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) ≤ M := by
    obtain ⟨M₀, hM₀⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hu_min)
    have hc_qp_pos : 0 < (q.toReal - p.toReal) / (p.toReal * q.toReal) :=
      div_pos hqp_pos (mul_pos hp_pos hq_pos)
    refine ⟨(max M₀ 0 + 1) / ((q.toReal - p.toReal) / (p.toReal * q.toReal)),
      by positivity, fun k ↦ ?_⟩
    have hJ_eq := rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top
      (hu_mem (φ k))
    have hJ_le : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u (φ k)) ≤ max M₀ 0 + 1 := by
      have h1 := le_abs_self (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u (φ k)))
      have h2 := hM₀ _ (mem_range_self (φ k))
      rw [Real.norm_eq_abs] at h2
      linarith [le_max_left M₀ 0]
    rw [hJ_eq] at hJ_le
    exact (le_div_iff₀' hc_qp_pos).mpr (by linarith)
  have hE1_v_lim : Tendsto (fun k ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (v k))) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ,
        weightedEnergy Ω c₁ p (toW1p hΩ p q (v k)) ≤ M * (‖u (φ k)‖)⁻¹ ^ p.toReal := fun k ↦ by
      have hr_nn : 0 ≤ (‖u (φ k)‖)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      have hsm : weightedEnergy Ω c₁ p (toW1p hΩ p q (v k)) =
          (‖u (φ k)‖)⁻¹ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) := by
        have h1 := weightedEnergy_smul Ω c₁ p (‖u (φ k)‖)⁻¹ (toW1p hΩ p q (u (φ k)))
        rw [abs_of_nonneg hr_nn] at h1
        exact (congrArg (weightedEnergy Ω c₁ p)
          (by rw [hv_def k, (toW1p hΩ p q).map_smul])).trans h1
      rw [hsm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hE1_le k) (Real.rpow_nonneg hr_nn _)
    exact squeeze_zero (fun k ↦ weightedEnergy_nonneg hc₁_nn _) hle
      (tendsto_const_mul_zero M
        (tendsto_rpow_zero hp_pos (tendsto_inv_atTop_zero.comp hφ_tendsto_top)))
  have hv_p_lim : Tendsto (fun k ↦ ‖toW1p hΩ p q (v k)‖) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, ‖toW1p hΩ p q (v k)‖ ≤
        ((1 / α_p) * weightedEnergy Ω c₁ p (toW1p hΩ p q (v k))) ^ (1 / p.toReal) := fun k ↦ by
      have h1 : ‖toW1p hΩ p q (v k)‖ ^ p.toReal ≤
          (1 / α_p) * weightedEnergy Ω c₁ p (toW1p hΩ p q (v k)) := by
        rw [one_div_mul_eq_div, le_div_iff₀' hα_p_pos]
        exact hα_p_le _
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
        (one_div_pos.mpr hp_pos).le
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
      (tendsto_rpow_zero (one_div_pos.mpr hp_pos)
        (tendsto_const_mul_zero (1 / α_p) hE1_v_lim))
  obtain ⟨ψ, _, hK_lim0⟩ :=
    exists_subseq_K_q_W_tendsto_zero hΩ hc2 hp1 hp_top hq1 hq_top hpq hv_bdd hv_p_lim
  have hq_norm_lim : Tendsto (fun j ↦ ‖toW1q hΩ p q (v (ψ j))‖ ^ q.toReal) atTop (𝓝 0) := by
    have hle : ∀ j : ℕ, ‖toW1q hΩ p q (v (ψ j))‖ ^ q.toReal ≤
        (max lam 0 / α_q) * K_q_W hΩ m ρ p q hq_top (v (ψ j)) := fun j ↦ by
      rw [hv_def (ψ j)]
      exact nehari_rescaled_norm_rpow_le hΩ hc₁_nn hc2 hq_top hα_q_pos hα_q_le lam
        (hu_mem (φ (ψ j)))
    exact squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
      (tendsto_const_mul_zero (max lam 0 / α_q) hK_lim0)
  have h1_le : ∀ j : ℕ, (1 / M_inv) ^ q.toReal ≤ ‖toW1q hΩ p q (v (ψ j))‖ ^ q.toReal := fun j ↦ by
    have h2 : 1 ≤ M_inv * ‖toW1q hΩ p q (v (ψ j))‖ :=
      (hv_norm (ψ j)).symm.trans_le (hnorm_le_inv (v (ψ j)))
    have hle_q : 1 / M_inv ≤ ‖toW1q hΩ p q (v (ψ j))‖ :=
      (div_le_iff₀' hM_inv_pos).mpr h2
    exact Real.rpow_le_rpow (one_div_pos.mpr hM_inv_pos).le hle_q hq_pos.le
  have hlim_ge : (1 / M_inv) ^ q.toReal ≤ 0 :=
    ge_of_tendsto' hq_norm_lim h1_le
  have hpos_rpow : 0 < (1 / M_inv) ^ q.toReal :=
    Real.rpow_pos_of_pos (one_div_pos.mpr hM_inv_pos) q.toReal
  linarith only [hlim_ge, hpos_rpow]

end SupercriticalNehariBoundedness

end Papers.arxiv_2507_08229
