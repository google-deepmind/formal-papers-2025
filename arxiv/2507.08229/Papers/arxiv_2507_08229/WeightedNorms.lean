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

public import PaperLib.Analysis.Variational.NemytskiiDifferentiability
public import Papers.arxiv_2507_08229.Preliminaries

import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Sobolev Norms, Weak Formulations, and Spectral Weight $K_q$ (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes the weighted $W^{1,\theta}(\Omega)$
energies `‖·‖_{c_i, \theta}` and norm equivalence (`[BLMG, Lemma 1]`), the $(p,q)$-Laplacian
pairing `B(u, \varphi)`, weak solution and eigenvalue predicates, and the spectral weight
functional `K_q`.

## Main declarations

* **Weighted energies and norm equivalence (`[BLMG, Lemma 1]`)**:
  `weightedEnergy`, `weightedNorm`, `norm_gradient_rpow_eq_integral`, `weightedEnergy_nonneg`,
  `weightedEnergy_smul`, `weightedNorm_nonneg`, `weightedNorm_rpow`,
  `exists_weightedEnergy_le_mul_norm_rpow`, `exists_pos_mul_norm_rpow_le_weightedEnergy`,
  `weightedEnergy_pos_of_ne_zero`.
* **Weak formulation, eigenvalue predicate, and spectral weight $K_q$**:
  `weakFormB`, `weakFormB_self`, `IsWeakSolution`, `IsEigenvalue`, `K_q`, `K_q_W`, `K_q_W_eq`,
  `K_q_nonneg`, `K_q_W_nonneg`, `K_q_smul`, `K_q_W_smul`,
  `exists_K_q_le_mul_norm_rpow`, `exists_K_q_W_le_mul_norm_rpow`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Definition 1 (`Manuscript.tex:132–138`): `weakFormB`, `IsWeakSolution`.
* Definition 2 / Eq. (3) (`Manuscript.tex:140–146`): `IsEigenvalue`.
* Weight functional Eq. (8) (`Manuscript.tex:175–177`): `K_q`, `K_q_W`.
* Weighted norm equivalence (`[BLMG, Lemma 1]`, `Manuscript.tex:260–265`) and trace bound
  Eq. (29) (`Manuscript.tex:495–499`): `exists_weightedEnergy_le_mul_norm_rpow`,
  `exists_pos_mul_norm_rpow_le_weightedEnergy`, `exists_K_q_le_mul_norm_rpow`,
  `exists_K_q_W_le_mul_norm_rpow`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

private lemma value_zero_ae {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] :
    (W1p.value (0 : W1p volume Ω θ) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 := by
  rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ θ _

private lemma frontierTrace_zero_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) :
    (euclideanFrontierTraceLp hΩ hθ_top (0 : W1p volume Ω θ) :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 := by
  rw [map_zero]; exact Lp.coeFn_zero ℝ θ _

private lemma integral_bdd_mul_abs_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : α → ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤)
    (hc : MemLp c ⊤ μ) (u : Lp ℝ q μ) :
    ∫ x, c x * |u x| ^ q.toReal ∂μ ≤ (eLpNorm c ⊤ μ).toReal * ‖u‖ ^ q.toReal := by
  let M : ℝ := (eLpNorm c ⊤ μ).toReal
  have hu_int : Integrable (fun x ↦ |u x| ^ q.toReal) μ := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp u).integrable_norm_rpow hq0 hq_top
  have hcu_int : Integrable (fun x ↦ c x * |u x| ^ q.toReal) μ :=
    hu_int.bdd_mul hc.aestronglyMeasurable
      ((memLp_top_ae_abs_le hc).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  calc ∫ x, c x * |u x| ^ q.toReal ∂μ
      ≤ ∫ x, M * |u x| ^ q.toReal ∂μ := by
        refine integral_mono_ae hcu_int (hu_int.const_mul M) ?_
        filter_upwards [memLp_top_ae_abs_le hc] with x hx
        exact mul_le_mul_of_nonneg_right ((le_abs_self (c x)).trans hx)
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = M * ‖u‖ ^ q.toReal := by
        rw [integral_const_mul, ← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top u]; rfl

/-! ### 1. Weighted Energies `‖·‖_{c_i,θ}` and Norm Equivalence -/

section WeightedEnergies

/-- The weighted `θ`-energy `‖u‖_{c,θ}^θ = ∫_Ω |∇u|^θ + ∫_Ω c(x) |u|^θ` on `W^{1,θ}(Ω)`. -/
@[nolint defsWithUnderscore]
def weightedEnergy {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (u : W1p volume Ω θ) : ℝ :=
  ‖W1p.gradient u‖ ^ θ.toReal +
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value u x| ^ θ.toReal

/-- Definitional unfolding of `weightedEnergy`. -/
theorem weightedEnergy_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (u : W1p volume Ω θ) :
    weightedEnergy Ω c θ u =
      ‖W1p.gradient u‖ ^ θ.toReal +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          c x * |W1p.value u x| ^ θ.toReal := by rfl

/-- The weighted Sobolev norm `‖u‖_{c,θ} = (weightedEnergy Ω c θ u) ^ (1 / θ)`. -/
@[nolint defsWithUnderscore]
def weightedNorm {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (u : W1p volume Ω θ) : ℝ :=
  weightedEnergy Ω c θ u ^ (1 / θ.toReal)

/-- Definitional unfolding of `weightedNorm`. -/
theorem weightedNorm_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (u : W1p volume Ω θ) :
    weightedNorm Ω c θ u = weightedEnergy Ω c θ u ^ (1 / θ.toReal) := by rfl

/-- Integral representation of `‖W1p.gradient u‖ ^ θ.toReal` for `1 ≤ θ < ∞`. -/
theorem norm_gradient_rpow_eq_integral {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {θ : ℝ≥0∞} [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) (u : W1p volume Ω θ) :
    ‖W1p.gradient u‖ ^ θ.toReal =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖W1p.gradient u x‖ ^ θ.toReal :=
  (Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans_le Fact.out).ne' hθ_top
    (W1p.gradient u)).symm

/-- Nonnegativity of `weightedEnergy` when `c ≥ 0` a.e. on `Ω`. -/
theorem weightedEnergy_nonneg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c : EuclideanSpace ℝ (Fin N) → ℝ} {θ : ℝ≥0∞} [Fact (1 ≤ θ)]
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (u : W1p volume Ω θ) :
    0 ≤ weightedEnergy Ω c θ u := by
  have hgrad : 0 ≤ ‖W1p.gradient u‖ ^ θ.toReal := Real.rpow_nonneg (norm_nonneg _) _
  have hval : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c x * |W1p.value u x| ^ θ.toReal :=
    integral_nonneg_of_ae (hc.mono fun x hx ↦
      mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
  exact add_nonneg hgrad hval

/-- `weightedEnergy` vanishes at `0` for finite `θ`. -/
@[simp]
theorem weightedEnergy_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) {θ : ℝ≥0∞} [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤) :
    weightedEnergy Ω c θ 0 = 0 := by
  have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hθ_top
  have h0 : W1p.gradient (0 : W1p volume Ω θ) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  have hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c x * |W1p.value (0 : W1p volume Ω θ) x| ^ θ.toReal = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [value_zero_ae Ω θ] with x hx
    change c x * |(W1p.value (0 : W1p volume Ω θ) : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ θ.toReal = 0
    rw [hx]
    simp [Real.zero_rpow hθ_pos.ne']
  rw [weightedEnergy_def, h0, norm_zero, Real.zero_rpow hθ_pos.ne', hint, add_zero]

/-- Evenness `weightedEnergy Ω c θ (-u) = weightedEnergy Ω c θ u`. -/
@[simp]
theorem weightedEnergy_neg {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (u : W1p volume Ω θ) :
    weightedEnergy Ω c θ (-u) = weightedEnergy Ω c θ u := by
  rw [weightedEnergy_def, weightedEnergy_def, W1p.gradient_neg, norm_neg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_neg_ae u] with x hx
  rw [hx, Pi.neg_apply, abs_neg]

/-- Positive homogeneity
`weightedEnergy Ω c θ (t • u) = |t| ^ θ.toReal * weightedEnergy Ω c θ u`. -/
theorem weightedEnergy_smul {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (t : ℝ) (u : W1p volume Ω θ) :
    weightedEnergy Ω c θ (t • u) = |t| ^ θ.toReal * weightedEnergy Ω c θ u := by
  have hgrad : W1p.gradient (t • u) = t • W1p.gradient u := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  have h1 : ‖W1p.gradient (t • u)‖ ^ θ.toReal =
      |t| ^ θ.toReal * ‖W1p.gradient u‖ ^ θ.toReal := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg t) (norm_nonneg _)]
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c x * |W1p.value (t • u) x| ^ θ.toReal =
      |t| ^ θ.toReal * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c x * |W1p.value u x| ^ θ.toReal := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae t u] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
    ring
  rw [weightedEnergy_def, weightedEnergy_def, h1, h2, mul_add]

/-- Nonnegativity of `weightedNorm` when `c ≥ 0` a.e. on `Ω`. -/
theorem weightedNorm_nonneg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (u : W1p volume Ω θ) :
    0 ≤ weightedNorm Ω c θ u :=
  Real.rpow_nonneg (weightedEnergy_nonneg hc u) _

/-- Power identity `(weightedNorm Ω c θ u) ^ θ.toReal = weightedEnergy Ω c θ u` when
`c ≥ 0` a.e. and `1 ≤ θ < ∞`. -/
theorem weightedNorm_rpow {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c : EuclideanSpace ℝ (Fin N) → ℝ} {θ : ℝ≥0∞} [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (u : W1p volume Ω θ) :
    weightedNorm Ω c θ u ^ θ.toReal = weightedEnergy Ω c θ u := by
  have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hθ_top
  rw [weightedNorm_def, ← Real.rpow_mul (weightedEnergy_nonneg hc u),
    one_div_mul_cancel hθ_pos.ne', Real.rpow_one]

/-- Upper bound `weightedEnergy Ω c θ u ≤ C * ‖u‖ ^ θ.toReal` for `c ∈ L^∞(Ω)`. -/
theorem exists_weightedEnergy_le_mul_norm_rpow {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ} {θ : ℝ≥0∞} [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω θ, weightedEnergy Ω c θ u ≤ C * ‖u‖ ^ θ.toReal := by
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ⟨1 + ((eLpNorm c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal + 1),
    by positivity, fun u ↦ ?_⟩
  have hgrad : ‖W1p.gradient u‖ ^ θ.toReal ≤ ‖u‖ ^ θ.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_gradient_le u) ENNReal.toReal_nonneg
  have hval : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value u x| ^ θ.toReal ≤
      ((eLpNorm c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal + 1) *
        ‖u‖ ^ θ.toReal := by
    refine (integral_bdd_mul_abs_rpow_le hθ0 hθ_top hc (W1p.value u)).trans ?_
    have hp1 : ‖W1p.value u‖ ^ θ.toReal ≤ ‖u‖ ^ θ.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_value_le u) ENNReal.toReal_nonneg
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hp1
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  rw [weightedEnergy_def]
  linarith

private noncomputable def posRootWeight {N : ℕ}
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) : EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ (max (c x) 0) ^ (1 / θ.toReal)

private lemma posRootWeight_aestronglyMeasurable {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable (posRootWeight c θ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable hc.aestronglyMeasurable

private lemma posRootWeight_ae_abs_le {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |posRootWeight c θ x| ≤
        (eLpNorm c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal ^
          (1 / θ.toReal) :=
  (memLp_top_ae_abs_le hc).mono fun x hx ↦ by
    have hnn : 0 ≤ max (c x) 0 := le_max_right _ _
    dsimp only [posRootWeight]
    rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
    exact Real.rpow_le_rpow hnn (max_le ((le_abs_self _).trans hx) ENNReal.toReal_nonneg)
      (by positivity)

private lemma memLp_posRootWeight_mul {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (v : Lp ℝ θ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    MemLp (fun x ↦ posRootWeight c θ x * v x) θ
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let K : ℝ := (eLpNorm c ⊤ μ).toReal ^ (1 / θ.toReal)
  ((Lp.memLp v).norm.const_mul K).mono'
    ((posRootWeight_aestronglyMeasurable Ω c θ hc).mul (Lp.aestronglyMeasurable v))
    ((posRootWeight_ae_abs_le Ω c θ hc).mono fun x hx ↦ by
      have hK : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
      change ‖posRootWeight c θ x * v x‖ ≤ K * ‖v x‖
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))

private def weightedLpMulL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    Lp ℝ θ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp ℝ θ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let K : ℝ := (eLpNorm c ⊤ μ).toReal ^ (1 / θ.toReal)
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_posRootWeight_mul Ω c θ hc v).toLp _
      map_add' := fun v₁ v₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_posRootWeight_mul Ω c θ hc (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_posRootWeight_mul Ω c θ hc v₁).toLp _)
            ((memLp_posRootWeight_mul Ω c θ hc v₂).toLp _),
          (memLp_posRootWeight_mul Ω c θ hc v₁).coeFn_toLp,
          (memLp_posRootWeight_mul Ω c θ hc v₂).coeFn_toLp,
          Lp.coeFn_add v₁ v₂] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun t v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_posRootWeight_mul Ω c θ hc (t • v)).coeFn_toLp,
          Lp.coeFn_smul t ((memLp_posRootWeight_mul Ω c θ hc v).toLp _),
          (memLp_posRootWeight_mul Ω c θ hc v).coeFn_toLp,
          Lp.coeFn_smul t v] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    K
    fun v ↦ by
      change ‖(memLp_posRootWeight_mul Ω c θ hc v).toLp _‖ ≤ K * ‖v‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hK : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
      have heq : eLpNorm (fun x ↦ posRootWeight c θ x * v x) θ μ ≤
          ENNReal.ofReal K * eLpNorm v θ μ := by
        have hb : ∀ᵐ x ∂μ,
            ‖posRootWeight c θ x * v x‖ₑ ≤ ‖(K • (v : EuclideanSpace ℝ (Fin N) → ℝ)) x‖ₑ :=
          (posRootWeight_ae_abs_le Ω c θ hc).mono fun x hx ↦ by
            rw [Pi.smul_apply, smul_eq_mul, ← ofReal_norm (posRootWeight c θ x * v x),
              ← ofReal_norm (K * v x)]
            exact ENNReal.ofReal_le_ofReal (by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
              exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        refine (eLpNorm_mono_eNorm_ae
          ((posRootWeight_aestronglyMeasurable Ω c θ hc).mul (Lp.aestronglyMeasurable v))
          hb).trans ?_
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hK]
      calc (eLpNorm (fun x ↦ posRootWeight c θ x * v x) θ μ).toReal
          ≤ (ENNReal.ofReal K * eLpNorm v θ μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top v)) heq
        _ = K * (eLpNorm v θ μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK]

private def weightedValueMulL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    W1p volume Ω θ →L[ℝ] Lp ℝ θ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (weightedLpMulL Ω c θ hc).comp W1p.valueL

private lemma weightedValueMulL_ae_eq {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)]
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (u : W1p volume Ω θ) :
    (weightedValueMulL Ω c θ hc u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ posRootWeight c θ x * W1p.value u x := by
  dsimp only [weightedValueMulL, ContinuousLinearMap.comp_apply,
    weightedLpMulL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [W1p.valueL_apply]
  exact (memLp_posRootWeight_mul Ω c θ hc (W1p.value u)).coeFn_toLp

private lemma norm_weightedValueMulL_rpow {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (u : W1p volume Ω θ) :
    ‖weightedValueMulL Ω c θ hc u‖ ^ θ.toReal =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value u x| ^ θ.toReal := by
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos hθ0 hθ_top
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hθ0 hθ_top]
  refine integral_congr_ae ?_
  filter_upwards [weightedValueMulL_ae_eq Ω c θ hc u, hc_nn] with x hx hcx
  rw [Real.norm_eq_abs, hx, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), posRootWeight,
    abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
    ← Real.rpow_mul (le_max_right _ _), one_div_mul_cancel hθ_pos.ne', Real.rpow_one,
    max_eq_left hcx]

/-- Lower bound `c₀ * ‖u‖ ^ θ.toReal ≤ weightedEnergy Ω c θ u` (`[BLMG, Lemma 1]`) on a
preconnected bounded Lipschitz domain `Ω` when `c ∈ L^∞(Ω)`, `c ≥ 0` a.e., and `∫_Ω c > 0`. -/
theorem exists_pos_mul_norm_rpow_le_weightedEnergy {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c : EuclideanSpace ℝ (Fin N) → ℝ} {θ : ℝ≥0∞} [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (hc_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u : W1p volume Ω θ, c₀ * ‖u‖ ^ θ.toReal ≤ weightedEnergy Ω c θ u := by
  have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hθ_top
  let T := weightedValueMulL Ω c θ hc
  obtain ⟨c₁, hc₁, hpeetre⟩ := exists_pos_mul_norm_w1p_le_of_ker hΩ T fun u hgrad hTu ↦ by
    obtain ⟨a, ha⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
    have h0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c x * |W1p.value u x| ^ θ.toReal = 0 := by
      rw [← norm_weightedValueMulL_rpow Ω c θ hθ_top hc hc_nn u, hTu, norm_zero,
        Real.zero_rpow hθ_pos.ne']
    have ha_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |a| ^ θ.toReal = 0 := by
      refine (integral_congr_ae ?_).symm.trans h0
      filter_upwards [ha] with x hx
      rw [hx]
    rw [integral_mul_const, mul_eq_zero] at ha_int
    rcases ha_int with hc0 | ha0
    · exact absurd hc0 hc_pos.ne'
    · have ha_zero : a = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) _).ne' ha0
      apply Lp.ext
      filter_upwards [ha, Lp.coeFn_zero ℝ θ _] with x hx1 hx2
      rw [hx1, ha_zero, hx2, Pi.zero_apply]
  refine ⟨c₁ ^ θ.toReal / 2 ^ θ.toReal, by positivity, fun u ↦ ?_⟩
  have h1 := Real.rpow_le_rpow (mul_nonneg hc₁.le (norm_nonneg _)) (hpeetre u) hθ_pos.le
  rw [Real.mul_rpow hc₁.le (norm_nonneg _)] at h1
  have h2 : (‖W1p.gradient u‖ + ‖T u‖) ^ θ.toReal ≤
      2 ^ θ.toReal * (‖W1p.gradient u‖ ^ θ.toReal + ‖T u‖ ^ θ.toReal) := by
    let M := max ‖W1p.gradient u‖ ‖T u‖
    have hle1 : ‖W1p.gradient u‖ + ‖T u‖ ≤ 2 * M := by
      linarith [le_max_left ‖W1p.gradient u‖ ‖T u‖, le_max_right ‖W1p.gradient u‖ ‖T u‖]
    have hpow := Real.rpow_le_rpow (by positivity) hle1 hθ_pos.le
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))] at hpow
    have hM : M ^ θ.toReal ≤ ‖W1p.gradient u‖ ^ θ.toReal + ‖T u‖ ^ θ.toReal := by
      rcases max_cases ‖W1p.gradient u‖ ‖T u‖ with ⟨hm, -⟩ | ⟨hm, -⟩
      · dsimp [M]; rw [hm]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
      · dsimp [M]; rw [hm]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    exact hpow.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  have hcomb : c₁ ^ θ.toReal * ‖u‖ ^ θ.toReal ≤ 2 ^ θ.toReal * weightedEnergy Ω c θ u := by
    rw [weightedEnergy_def, ← norm_weightedValueMulL_rpow Ω c θ hθ_top hc hc_nn u]
    exact h1.trans h2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Strict positivity of `weightedEnergy Ω c θ u` for every nonzero `u ∈ W^{1,θ}(Ω)`. -/
theorem weightedEnergy_pos_of_ne_zero {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c : EuclideanSpace ℝ (Fin N) → ℝ} {θ : ℝ≥0∞} [Fact (1 ≤ θ)] (hθ_top : θ ≠ ⊤)
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (hc_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x)
    {u : W1p volume Ω θ} (hu : u ≠ 0) :
    0 < weightedEnergy Ω c θ u := by
  obtain ⟨c₀, hc₀, hle⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hθ_top hc hc_nn hc_pos
  have hnorm : 0 < c₀ * ‖u‖ ^ θ.toReal :=
    mul_pos hc₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _)
  exact hnorm.trans_le (hle u)

end WeightedEnergies

/-! ### 2. Weak Formulations, Eigenvalue Predicate, and Spectral Weight $K_q$ -/

section WeakFormAndSpectralWeight

/-- The `(p,q)`-Laplacian weighted pairing `B(u, φ)` from Eq. (59) (`Manuscript.tex:777`). -/
@[nolint defsWithUnderscore]
def weakFormB {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (u φ : W1p volume Ω (max p q)) : ℝ :=
  pLaplacePairing (toW1p hΩ p q u) (toW1p hΩ p q φ) +
    pLaplacePairing (toW1q hΩ p q u) (toW1q hΩ p q φ) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₁ x * (|W1p.value u x| ^ (p.toReal - 2) * W1p.value u x) * W1p.value φ x) +
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₂ x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value φ x

/-- Definitional unfolding of `weakFormB`. -/
theorem weakFormB_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (u φ : W1p volume Ω (max p q)) :
    weakFormB hΩ c₁ c₂ p q u φ =
      pLaplacePairing (toW1p hΩ p q u) (toW1p hΩ p q φ) +
        pLaplacePairing (toW1q hΩ p q u) (toW1q hΩ p q φ) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          c₁ x * (|W1p.value u x| ^ (p.toReal - 2) * W1p.value u x) * W1p.value φ x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          c₂ x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value φ x := by rfl

private lemma abs_rpow_sub_two_mul_self (t r : ℝ) (hr : 1 < r) :
    (|t| ^ (r - 2) * t) * t = |t| ^ r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [(zero_lt_one.trans hr).ne']
  · rw [mul_assoc, ← sq t, ← sq_abs t, ← Real.rpow_natCast |t| 2,
      ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1; ring

/-- Diagonal evaluation `weakFormB hΩ c₁ c₂ p q u u` equals the sum of the `(c₁, p)` and
`(c₂, q)` weighted energies. -/
theorem weakFormB_self {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    weakFormB hΩ c₁ c₂ p q u u =
      weightedEnergy Ω c₁ p (toW1p hΩ p q u) + weightedEnergy Ω c₂ q (toW1q hΩ p q u) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  have hc₁_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₁ x * (|W1p.value u x| ^ (p.toReal - 2) * W1p.value u x) * W1p.value u x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c₁ x * |W1p.value (toW1p hΩ p q u) x| ^ p.toReal := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1p_ae hΩ p q u] with x hx
    rw [← hx, mul_assoc, abs_rpow_sub_two_mul_self _ _ hp_gt]
  have hc₂_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₂ x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value u x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c₂ x * |W1p.value (toW1q hΩ p q u) x| ^ q.toReal := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1q_ae hΩ p q u] with x hx
    rw [← hx, mul_assoc, abs_rpow_sub_two_mul_self _ _ hq_gt]
  calc weakFormB hΩ c₁ c₂ p q u u
      = pLaplacePairing (toW1p hΩ p q u) (toW1p hΩ p q u) +
          pLaplacePairing (toW1q hΩ p q u) (toW1q hΩ p q u) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c₁ x * (|W1p.value u x| ^ (p.toReal - 2) * W1p.value u x) * W1p.value u x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c₂ x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value u x := rfl
    _ = ‖W1p.gradient (toW1p hΩ p q u)‖ ^ p.toReal +
          ‖W1p.gradient (toW1q hΩ p q u)‖ ^ q.toReal +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c₁ x * |W1p.value (toW1p hΩ p q u) x| ^ p.toReal) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c₂ x * |W1p.value (toW1q hΩ p q u) x| ^ q.toReal :=
        congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·)
              (pLaplacePairing_self hp1 hp_top (toW1p hΩ p q u))
              (pLaplacePairing_self hq1 hq_top (toW1q hΩ p q u)))
            hc₁_eq)
          hc₂_eq
    _ = weightedEnergy Ω c₁ p (toW1p hΩ p q u) + weightedEnergy Ω c₂ q (toW1q hΩ p q u) :=
        (add_assoc _ _ _).trans (add_add_add_comm _ _ _ _)

/-- Weak solution predicate (Definition 1, `Manuscript.tex:132`) for the nonlinear boundary value
problem `(1)` in `W = W^{1,max p q}(Ω)`. -/
@[nolint defsWithUnderscore]
def IsWeakSolution {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) : Prop :=
  ∀ φ : W1p volume Ω (max p q),
    weakFormB hΩ c₁ c₂ p q u φ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x (W1p.value u x) * W1p.value φ x) +
        ∫ x, g x (traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top φ x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))

/-- Definitional unfolding of `IsWeakSolution`. -/
theorem isWeakSolution_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    IsWeakSolution hΩ c₁ c₂ f g p q hq_top u ↔
      ∀ φ : W1p volume Ω (max p q),
        weakFormB hΩ c₁ c₂ p q u φ =
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x (W1p.value u x) * W1p.value φ x) +
            ∫ x, g x (traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top φ x
              ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

/-- Characterization of `IsWeakSolution`. -/
@[simp, grind =]
theorem isWeakSolution_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    IsWeakSolution hΩ c₁ c₂ f g p q hq_top u ↔
      ∀ φ : W1p volume Ω (max p q),
        weakFormB hΩ c₁ c₂ p q u φ =
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x (W1p.value u x) * W1p.value φ x) +
            ∫ x, g x (traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top φ x
              ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

/-- Eigenvalue predicate (Definition 2, Eq. (3), `Manuscript.tex:140–145`) for problem `(2)`. -/
@[nolint defsWithUnderscore]
def IsEigenvalue {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq_top : q ≠ ⊤) (lam : ℝ) : Prop :=
  ∃ u : W1p volume Ω (max p q), u ≠ 0 ∧
    ∀ w : W1p volume Ω (max p q),
      weakFormB hΩ c₁ c₂ p q u w =
        lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x) +
          ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
              traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top w x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Definitional unfolding of `IsEigenvalue`. -/
theorem isEigenvalue_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq_top : q ≠ ⊤) (lam : ℝ) :
    IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam ↔
      ∃ u : W1p volume Ω (max p q), u ≠ 0 ∧
        ∀ w : W1p volume Ω (max p q),
          weakFormB hΩ c₁ c₂ p q u w =
            lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
                m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x) +
              ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
                  traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top w x
                ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by rfl

/-- Characterization of `IsEigenvalue`. -/
@[simp, grind =]
theorem isEigenvalue_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq_top : q ≠ ⊤) (lam : ℝ) :
    IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam ↔
      ∃ u : W1p volume Ω (max p q), u ≠ 0 ∧
        ∀ w : W1p volume Ω (max p q),
          weakFormB hΩ c₁ c₂ p q u w =
            lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
                m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x) +
              ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
                  traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top w x
                ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by rfl

/-- The spectral weight functional `K_q(w) = ∫_Ω m |w|^q + ∫_{∂Ω} ρ |w|^q` on `W^{1,q}(Ω)`
from Eq. (8) (`Manuscript.tex:175`). -/
@[nolint defsWithUnderscore]
def K_q {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (w : W1p volume Ω q) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value w x| ^ q.toReal) +
    ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top w x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))

/-- Definitional unfolding of `K_q`. -/
theorem K_q_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (w : W1p volume Ω q) :
    K_q hΩ m ρ q hq_top w =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value w x| ^ q.toReal) +
        ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top w x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

/-- `K_q` lifted to the ambient space `W = W^{1,max p q}(Ω)`. -/
@[nolint defsWithUnderscore]
def K_q_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) : ℝ :=
  K_q hΩ m ρ q hq_top (toW1q hΩ p q u)

/-- Definitional unfolding of `K_q_W`. -/
theorem K_q_W_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    K_q_W hΩ m ρ p q hq_top u = K_q hΩ m ρ q hq_top (toW1q hΩ p q u) := by rfl

/-- Explicit integral formula for `K_q_W` on `W`. -/
theorem K_q_W_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    K_q_W hΩ m ρ p q hq_top u =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value u x| ^ q.toReal) +
        ∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [K_q_W_def, K_q_def, traceLq_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [value_toW1q_ae hΩ p q u] with x hx
  rw [hx]

/-- Nonnegativity of `K_q` under `(C2)`. -/
theorem K_q_nonneg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (w : W1p volume Ω q) :
    0 ≤ K_q hΩ m ρ q hq_top w := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨_, _, hm_nn, hρ_nn, _⟩
  rw [K_q_def]
  exact add_nonneg
    (integral_nonneg_of_ae (hm_nn.mono fun _ hx ↦
      mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _)))
    (integral_nonneg_of_ae (hρ_nn.mono fun _ hx ↦
      mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _)))

/-- Nonnegativity of `K_q_W` under `(C2)`. -/
theorem K_q_W_nonneg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    0 ≤ K_q_W hΩ m ρ p q hq_top u :=
  K_q_nonneg hΩ hc2 q hq_top _

/-- `K_q` vanishes at `0`. -/
@[simp]
theorem K_q_zero {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    K_q hΩ m ρ q hq_top 0 = 0 := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * |W1p.value (0 : W1p volume Ω q) x| ^ q.toReal = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [value_zero_ae Ω q] with x hx
    change m x * |(W1p.value (0 : W1p volume Ω q) : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ q.toReal = 0
    rw [hx]
    simp [Real.zero_rpow hq_pos.ne']
  have h2 : ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top (0 : W1p volume Ω q) x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [frontierTrace_zero_ae hΩ q hq_top] with x hx
    change ρ x * |(euclideanFrontierTraceLp hΩ hq_top (0 : W1p volume Ω q) :
      EuclideanSpace ℝ (Fin N) → ℝ) x| ^ q.toReal = 0
    rw [hx]
    simp [Real.zero_rpow hq_pos.ne']
  rw [K_q_def, h1, h2, add_zero]

/-- `K_q_W` vanishes at `0`. -/
@[simp]
theorem K_q_W_zero {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    K_q_W hΩ m ρ p q hq_top 0 = 0 := by
  rw [K_q_W_def, map_zero, K_q_zero]

/-- Homogeneity `K_q ... (t • w) = |t| ^ q.toReal * K_q ... w`. -/
theorem K_q_smul {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (t : ℝ) (w : W1p volume Ω q) :
    K_q hΩ m ρ q hq_top (t • w) = |t| ^ q.toReal * K_q hΩ m ρ q hq_top w := by
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * |W1p.value (t • w) x| ^ q.toReal =
      |t| ^ q.toReal * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * |W1p.value w x| ^ q.toReal := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae t w] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
    ring
  have htr : (euclideanFrontierTraceLp hΩ hq_top (t • w) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ t * euclideanFrontierTraceLp hΩ hq_top w x := by
    rw [map_smul]
    exact (Lp.coeFn_smul t (euclideanFrontierTraceLp hΩ hq_top w)).mono fun x hx ↦ by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have h2 : ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top (t • w) x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      |t| ^ q.toReal * ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top w x| ^ q.toReal
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [htr] with x hx
    rw [hx, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
    ring
  rw [K_q_def, K_q_def, h1, h2, mul_add]

/-- Homogeneity `K_q_W ... (t • u) = |t| ^ q.toReal * K_q_W ... u`. -/
theorem K_q_W_smul {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) (t : ℝ)
    (u : W1p volume Ω (max p q)) :
    K_q_W hΩ m ρ p q hq_top (t • u) = |t| ^ q.toReal * K_q_W hΩ m ρ p q hq_top u := by
  rw [K_q_W_def, K_q_W_def, map_smul, K_q_smul]

/-- Trace-norm domination `K_q w ≤ C₁ * ‖w‖ ^ q.toReal` (Eq. (29), `Manuscript.tex:496`). -/
theorem exists_K_q_le_mul_norm_rpow {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w : W1p volume Ω q, K_q hΩ m ρ q hq_top w ≤ C₁ * ‖w‖ ^ q.toReal := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm_mem, hρ_mem, _, _, _⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let M₁ : ℝ := (eLpNorm m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal
  let M₂ : ℝ := (eLpNorm ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal
  let C_tr : ℝ := ‖euclideanFrontierTraceLp hΩ hq_top‖
  refine ⟨M₁ + M₂ * C_tr ^ q.toReal + 1, by positivity, fun w ↦ ?_⟩
  have h1 := integral_bdd_mul_abs_rpow_le hq0 hq_top hm_mem (W1p.value w)
  have h1' : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value w x| ^ q.toReal ≤
      M₁ * ‖w‖ ^ q.toReal :=
    h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_value_le w) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
  have h2 := integral_bdd_mul_abs_rpow_le hq0 hq_top hρ_mem (euclideanFrontierTraceLp hΩ hq_top w)
  have htr : ‖euclideanFrontierTraceLp hΩ hq_top w‖ ^ q.toReal ≤
      C_tr ^ q.toReal * ‖w‖ ^ q.toReal := by
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg w)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((euclideanFrontierTraceLp hΩ hq_top).le_opNorm w)
      ENNReal.toReal_nonneg
  have h2' : ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top w x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) ≤
      M₂ * C_tr ^ q.toReal * ‖w‖ ^ q.toReal := by
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left htr ENNReal.toReal_nonneg
  rw [K_q_def]
  have hnn : 0 ≤ ‖w‖ ^ q.toReal := Real.rpow_nonneg (norm_nonneg w) _
  linarith

/-- Ambient `W^{1,max p q}(Ω)` bound `K_q_W u ≤ C₁ * ‖u‖ ^ q.toReal` (Eq. (29),
`Manuscript.tex:496`). -/
theorem exists_K_q_W_le_mul_norm_rpow {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : W1p volume Ω (max p q),
      K_q_W hΩ m ρ p q hq_top u ≤ C₁ * ‖u‖ ^ q.toReal := by
  obtain ⟨C, hC, hK⟩ := exists_K_q_le_mul_norm_rpow hΩ hc2 q hq_top
  refine ⟨C * (‖toW1q hΩ p q‖ + 1) ^ q.toReal, by positivity, fun u ↦ ?_⟩
  have hle : ‖toW1q hΩ p q u‖ ^ q.toReal ≤ (‖toW1q hΩ p q‖ + 1) ^ q.toReal * ‖u‖ ^ q.toReal := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg u)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u)))
      ENNReal.toReal_nonneg
  exact (hK (toW1q hΩ p q u)).trans ((mul_le_mul_of_nonneg_left hle hC.le).trans_eq (by ring))

end WeakFormAndSpectralWeight

end Papers.arxiv_2507_08229
