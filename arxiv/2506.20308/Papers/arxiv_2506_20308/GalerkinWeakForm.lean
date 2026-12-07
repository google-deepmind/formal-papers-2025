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

public import Papers.arxiv_2506_20308.Assumptions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Galerkin Weak Form, Disjoint Mini-Batches, and Neural Architectures (`arXiv:2506.20308v2`)

This module formalizes Sections 3.1–3.3 of `arXiv:2506.20308v2` under standard Lean axioms:
Galerkin weak-form spaces, joint-PDF factorization, and Fubini equivalence (`§3.1`), disjoint
mini-batch independence and unbiasedness (`§3.2`), and terminal-enforcing plus multiscale test
neural architectures (`§3.3`).

## Main declarations

- `IsSmoothBoundedTest`, `IsTerminalCandidate`, `galerkinLoss`, `indepFun_hasPDF_prod`,
  `joint_pdf_ae_eq_mul`, `galerkin_slice_expectation_eq`, `galerkinLoss_eq_weak_form`:
  Galerkin weak-form test/candidate spaces and joint-PDF Fubini equivalence (`§3.1`).
- `miniBatchGalerkinVec`, `miniBatchGalerkinVec_indepFun`, `miniBatchGalerkinVec_inner_unbiased`,
  `miniBatchGalerkinVec_fullTime_unbiased`: disjoint mini-batch estimators (`§3.2`).
- `terminalEnforcedApprox`, `terminalEnforcedApprox_timeGrid_of_lt`,
  `terminalEnforcedApprox_at_terminal`, `momentFunctional_terminalEnforcedApprox_eq_zero`,
  `multiscaleScaleLayer`, `multiscaleTestNet`, `multiscaleTestNet_isSmoothBoundedTest`:
  terminal-enforcing approximators and multiscale sinusoidal test networks (`§3.3`).

## Source correspondence

- Section 3.1–3.3: `(eq_weakform)`–`(eq_defrhonet)`
  (`manuscript_r1.tex:694-856`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius ENNReal NNReal

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

/-! ### Section 3.1: Galerkin Weak Formulation and Joint PDF Equivalence -/

section GalerkinWeakForm

/-- Smooth bounded vector test space `\mathcal{T}` on `[0, T] × ℝ^d` (Eq. (41)). -/
structure IsSmoothBoundedTest {d r : ℕ} (T : ℝ) (ρ : ℝ → Euc d → Euc r) : Prop where
  /-- Joint `C^\infty` smoothness of `\rho` on `ℝ × ℝ^d`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ρ)
  /-- Uniform Euclidean norm bound on `[0, T] × ℝ^d`. -/
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : Euc d, ‖ρ t x‖ ≤ B

/-- Candidate space `\mathcal{V}` of `C^{2,4}` functions with `\hat{v}(T, ·) = g`
(Eq. (45)). -/
structure IsTerminalCandidate {d : ℕ} (T : ℝ) (g : Euc d → ℝ) (vHat : ℝ → Euc d → ℝ) : Prop where
  /-- Parabolic `C^{2,4}` regularity on `[0, T] × ℝ^d`. -/
  reg : IsC24On T vHat
  /-- Exact terminal value `\hat{v}(T, x) = g(x)`. -/
  terminal_eq : ∀ x : Euc d, vHat T x = g x

/-- Continuous Galerkin weak-form vector functional `L(\hat{v}, \rho)` (Eq. (44)). -/
noncomputable def galerkinLoss {Ω : Type*} [MeasurableSpace Ω] {d q r : ℕ} (P : Measure Ω)
    (X : ℝ → Ω → Euc d) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (T h : ℝ)
    (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) : Euc r :=
  ∫ t in Set.Icc 0 (T - h), ∫ ω, rdmResidual μ σ f h vHat t (X t ω) (ξ ω) • ρ t (X t ω) ∂P

theorem galerkinLoss_def {Ω : Type*} [MeasurableSpace Ω] {d q r : ℕ} (P : Measure Ω)
    (X : ℝ → Ω → Euc d) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (T h : ℝ)
    (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) :
    galerkinLoss P X ξ μ σ f T h vHat ρ =
      ∫ t in Set.Icc 0 (T - h), ∫ ω, rdmResidual μ σ f h vHat t (X t ω) (ξ ω) • ρ t (X t ω) ∂P := by
  rfl

/-- Independent Euclidean vectors `X_t` and `ξ` with marginal PDFs admit a joint PDF. -/
theorem indepFun_hasPDF_prod {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} {P : Measure Ω}
    [IsFiniteMeasure P] {X_t : Ω → Euc d} {ξ : Ω → Euc q}
    (hPDF_X : HasPDF X_t P volume) (hPDF_ξ : HasPDF ξ P volume) (hIndep : IndepFun X_t ξ P) :
    HasPDF (fun ω ↦ (X_t ω, ξ ω)) P volume := by
  have hX : AEMeasurable X_t P := @HasPDF.aemeasurable _ _ _ _ X_t P volume hPDF_X
  have hξ : AEMeasurable ξ P := @HasPDF.aemeasurable _ _ _ _ ξ P volume hPDF_ξ
  have hprod : (P.map X_t).prod (P.map ξ) = (volume : Measure (Euc d × Euc q)).withDensity
      fun p ↦ MeasureTheory.pdf X_t P volume p.1 * MeasureTheory.pdf ξ P volume p.2 := by
    change (P.map X_t).prod (P.map ξ) = (volume.prod volume).withDensity _
    exact Measure.prod_eq fun s u hs hu ↦ by
      rw [withDensity_apply _ (hs.prod hu), ← Measure.prod_restrict,
        lintegral_prod_mul (measurable_pdf X_t P volume).aemeasurable
          (measurable_pdf ξ P volume).aemeasurable,
        @map_eq_setLIntegral_pdf _ _ _ _ X_t P volume hPDF_X s hs,
        @map_eq_setLIntegral_pdf _ _ _ _ ξ P volume hPDF_ξ u hu]
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX hξ).mp hIndep
  exact hasPDF_of_map_eq_withDensity (hX.prodMk hξ) _
    (((measurable_pdf X_t P volume).comp measurable_fst).mul
      ((measurable_pdf ξ P volume).comp measurable_snd)).aemeasurable (hmap.trans hprod)

/-- Joint PDF factorization `P_{(X_t, \xi)}(x, z) = P_{X_t}(x) P_\xi(z)` a.e.
(Eq. (42)). -/
theorem joint_pdf_ae_eq_mul {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} {P : Measure Ω}
    [IsFiniteMeasure P] {X_t : Ω → Euc d} {ξ : Ω → Euc q}
    (hPDF_X : HasPDF X_t P volume) (hPDF_ξ : HasPDF ξ P volume) (hIndep : IndepFun X_t ξ P) :
    MeasureTheory.pdf (fun ω ↦ (X_t ω, ξ ω)) P volume =ᵐ[volume]
      fun p ↦ MeasureTheory.pdf X_t P volume p.1 * MeasureTheory.pdf ξ P volume p.2 := by
  have hPDF_prod : HasPDF (fun ω ↦ (X_t ω, ξ ω)) P (volume.prod volume) :=
    indepFun_hasPDF_prod hPDF_X hPDF_ξ hIndep
  exact (MeasureTheory.pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf
    (X := X_t) (Y := ξ) (μ := volume) (ν := volume)).mp hIndep

/-- Spatial-noise Fubini identity for a fixed time `t` (Eq. (43)). -/
theorem galerkin_slice_expectation_eq {Ω : Type*} [MeasurableSpace Ω] {d q r : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X_t : Ω → Euc d} {ξ : Ω → Euc q}
    (hPDF_X : HasPDF X_t P volume) (hPDF_ξ : HasPDF ξ P volume) (hIndep : IndepFun X_t ξ P)
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ)
    (v : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) (t : ℝ)
    (hR : Measurable fun p : Euc d × Euc q ↦ rdmResidual μ σ f h v t p.1 p.2)
    (hρ : Measurable (ρ t))
    (hInt : Integrable (fun ω ↦ rdmResidual μ σ f h v t (X_t ω) (ξ ω) • ρ t (X_t ω)) P) :
    ∫ x : Euc d, (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) •
        (MeasureTheory.pdf X_t P volume x).toReal • ρ t x =
      ∫ ω, rdmResidual μ σ f h v t (X_t ω) (ξ ω) • ρ t (X_t ω) ∂P := by
  have hX : AEMeasurable X_t P := @HasPDF.aemeasurable _ _ _ _ X_t P volume hPDF_X
  have hξ : AEMeasurable ξ P := @HasPDF.aemeasurable _ _ _ _ ξ P volume hPDF_ξ
  let Φ : Euc d × Euc q → Euc r := fun p ↦ rdmResidual μ σ f h v t p.1 p.2 • ρ t p.1
  have hΦm : Measurable Φ := hR.smul (hρ.comp measurable_fst)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX hξ).mp hIndep
  have hInt_prod : Integrable Φ ((P.map X_t).prod (P.map ξ)) := by
    rw [← hmap]; exact (integrable_map_measure hΦm.aestronglyMeasurable (hX.prodMk hξ)).mpr hInt
  have hinner : ∀ x, ∫ z, Φ (x, z) ∂(P.map ξ) =
      (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) • ρ t x := fun x ↦ by
    have hmx : Measurable fun z : Euc q ↦ Φ (x, z) :=
      hΦm.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hξ hmx.aestronglyMeasurable]
    exact integral_smul_const (fun ω ↦ rdmResidual μ σ f h v t x (ξ ω)) (ρ t x)
  have hg_meas : StronglyMeasurable fun x ↦ (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) • ρ t x := by
    have h1 : StronglyMeasurable fun x ↦ ∫ z, rdmResidual μ σ f h v t x z ∂(P.map ξ) :=
      hR.stronglyMeasurable.integral_prod_right'
    have hpt : ∀ x, ∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P =
        ∫ z, rdmResidual μ σ f h v t x z ∂(P.map ξ) := fun x ↦ by
      have hmx : Measurable fun z : Euc q ↦ rdmResidual μ σ f h v t x z :=
        hR.comp (measurable_const.prodMk measurable_id)
      exact (integral_map hξ hmx.aestronglyMeasurable).symm
    simp_rw [hpt]; exact h1.smul hρ.stronglyMeasurable
  calc ∫ x, (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) •
          (MeasureTheory.pdf X_t P volume x).toReal • ρ t x
      = ∫ x, (MeasureTheory.pdf X_t P volume x).toReal •
          ((∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) • ρ t x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ smul_comm _ _ _)
    _ = ∫ ω, (∫ ω', rdmResidual μ σ f h v t (X_t ω) (ξ ω') ∂P) • ρ t (X_t ω) ∂P :=
        MeasureTheory.pdf.integral_pdf_smul hg_meas.aestronglyMeasurable
    _ = ∫ x, (∫ z, Φ (x, z) ∂(P.map ξ)) ∂(P.map X_t) := by
        rw [← integral_map hX hg_meas.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hinner x).symm)
    _ = ∫ p, Φ p ∂((P.map X_t).prod (P.map ξ)) := (integral_prod Φ hInt_prod).symm
    _ = ∫ p, Φ p ∂(P.map (fun ω ↦ (X_t ω, ξ ω))) := by rw [hmap]
    _ = ∫ ω, rdmResidual μ σ f h v t (X_t ω) (ξ ω) • ρ t (X_t ω) ∂P :=
        integral_map (hX.prodMk hξ) hΦm.aestronglyMeasurable

/-- Time-integrated Galerkin weak formulation equivalence (Eq. (43),
Eq. (44)). -/
theorem galerkinLoss_eq_weak_form {Ω : Type*} [MeasurableSpace Ω] {d q r : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → Euc d} {ξ : Ω → Euc q}
    (hPDF_ξ : HasPDF ξ P volume) {T h : ℝ}
    (hPDF_X : ∀ t ∈ Set.Icc 0 (T - h), HasPDF (X t) P volume)
    (hIndep : ∀ t ∈ Set.Icc 0 (T - h), IndepFun (X t) ξ P)
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ)
    (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (hR : ∀ t ∈ Set.Icc 0 (T - h),
      Measurable fun p : Euc d × Euc q ↦ rdmResidual μ σ f h vHat t p.1 p.2)
    (hρ : ∀ t ∈ Set.Icc 0 (T - h), Measurable (ρ t))
    (hInt : ∀ t ∈ Set.Icc 0 (T - h),
      Integrable (fun ω ↦ rdmResidual μ σ f h vHat t (X t ω) (ξ ω) • ρ t (X t ω)) P) :
    (∫ t in Set.Icc 0 (T - h), ∫ x : Euc d,
        (∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P) •
          (MeasureTheory.pdf (X t) P volume x).toReal • ρ t x) =
      galerkinLoss P X ξ μ σ f T h vHat ρ := by
  rw [galerkinLoss_def]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  exact galerkin_slice_expectation_eq (hPDF_X t ht) hPDF_ξ (hIndep t ht) μ σ f h vHat ρ t
    (hR t ht) (hρ t ht) (hInt t ht)

end GalerkinWeakForm

/-! ### Sections 3.2 & 3.3: Disjoint Mini-Batch Estimation and Network Architectures -/

section MiniBatchAndNetworks

private noncomputable def batchVecSum {Ω : Type*} {d q r M : ℕ}
    (XPath : Fin M → ℕ → Ω → Euc d) (ξPath : Fin M → ℕ → Ω → Euc q) (T : ℝ)
    (Ψ : ℕ → Euc d → Euc q → Euc r) (A : Finset (ℕ × Fin M)) (ω : Ω) : Euc r :=
  (T / (A.card : ℝ)) • ∑ p ∈ A, Ψ p.1 (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω)

private lemma measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {d q : ℕ}
    {A : α → Mat d q} {z : α → Euc q}
    (hA : ∀ i j, Measurable fun a ↦ A a i j) (hz : Measurable z) :
    Measurable fun a ↦ (A a).toEuclideanLin (z a) := by
  let ed := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  let eq := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin q ↦ ℝ
  have he : (fun a ↦ (A a).toEuclideanLin (z a)) =
      fun a ↦ ed fun i : Fin d ↦ ∑ j : Fin q, A a i j * (eq (z a)) j := by
    funext a
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).injective (funext fun i ↦ by
      simp [ed, eq])
  rw [he]
  exact ed.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (hA i j).mul ((measurable_pi_apply j).comp (eq.continuous.measurable.comp hz)))

private lemma batchVecSum_indepFun {Ω : Type*} [MeasurableSpace Ω] {d q r M : ℕ} {P : Measure Ω}
    {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q} {T : ℝ}
    {Ψ : ℕ → Euc d → Euc q → Euc r} (hMX : ∀ m n, Measurable (XPath m n))
    (hMξ : ∀ m n, Measurable (ξPath m n)) (hΨ : ∀ n, Measurable (Function.uncurry (Ψ n)))
    (hIndep : iIndepFun (fun m ω (n : ℕ) ↦ (XPath m n ω, ξPath m n ω)) P)
    {N₁ N₂ : Finset ℕ} {M₁ M₂ : Finset (Fin M)} (hDisj : Disjoint M₁ M₂) :
    IndepFun (batchVecSum XPath ξPath T Ψ (N₁ ×ˢ M₁))
      (batchVecSum XPath ξPath T Ψ (N₂ ×ˢ M₂)) P := by
  let traj : Fin M → Ω → (ℕ → Euc d × Euc q) := fun m ω n ↦ (XPath m n ω, ξPath m n ω)
  have hSub := hIndep.indepFun_finset M₁ M₂ hDisj
    (fun m ↦ measurable_pi_iff.mpr fun n ↦ (hMX m n).prodMk (hMξ m n))
  let G : ∀ (N₀ : Finset ℕ) (M₀ : Finset (Fin M)), (M₀ → ℕ → Euc d × Euc q) → Euc r :=
    fun N₀ M₀ γ ↦ (T / ((N₀ ×ˢ M₀).card : ℝ)) • ∑ n ∈ N₀, ∑ m : M₀, Ψ n (γ m n).1 (γ m n).2
  have hGm : ∀ N₀ M₀, Measurable (G N₀ M₀) := fun N₀ M₀ ↦ by
    have hsum : Measurable fun γ : M₀ → ℕ → Euc d × Euc q ↦
        ∑ n ∈ N₀, ∑ m : M₀, Ψ n (γ m n).1 (γ m n).2 :=
      Finset.measurable_sum N₀ fun n _ ↦ Finset.measurable_sum Finset.univ fun m _ ↦
        (hΨ n).comp ((measurable_pi_apply n).comp (measurable_pi_apply m))
    exact (ContinuousLinearMap.lsmul ℝ ℝ (E := Euc r)
      (T / ((N₀ ×ˢ M₀).card : ℝ))).continuous.measurable.comp hsum
  have hEq : ∀ N₀ (M₀ : Finset (Fin M)),
      batchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀) = fun ω ↦ G N₀ M₀ (fun m : M₀ ↦ traj m.1 ω) := by
    intro N₀ M₀; funext ω
    simp only [batchVecSum, G, traj, Finset.sum_product]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦
      (Finset.sum_coe_sort M₀ (fun m ↦ Ψ n (XPath m n ω) (ξPath m n ω))).symm
  rw [hEq N₁ M₁, hEq N₂ M₂]
  exact hSub.comp (hGm N₁ M₁) (hGm N₂ M₂)

private lemma batchVecSum_expectation {Ω : Type*} [MeasurableSpace Ω] {d q r M : ℕ} {P : Measure Ω}
    {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q}
    {XRef : ℕ → Ω → Euc d} {ξRef : Ω → Euc q} (T : ℝ) {N : ℕ} {Ψ : ℕ → Euc d → Euc q → Euc r}
    (hΨ : ∀ n, Measurable (Function.uncurry (Ψ n)))
    (hId : ∀ m, ∀ n ∈ Finset.range N,
      IdentDistrib (fun ω ↦ (XPath m n ω, ξPath m n ω)) (fun ω ↦ (XRef n ω, ξRef ω)) P P)
    (hInt : ∀ n ∈ Finset.range N, Integrable (fun ω ↦ Ψ n (XRef n ω) (ξRef ω)) P)
    {N₀ : Finset ℕ} {M₀ : Finset (Fin M)} (hN₀ : N₀ ⊆ Finset.range N) (hM₀ : M₀.Nonempty) :
    Integrable (batchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀)) P ∧
      ∫ ω, batchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀) ω ∂P =
        (T / (N₀.card : ℝ)) • ∑ n ∈ N₀, ∫ ω, Ψ n (XRef n ω) (ξRef ω) ∂P := by
  have hTermInt : ∀ p ∈ N₀ ×ˢ M₀,
      Integrable (fun ω ↦ Ψ p.1 (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω)) P := fun p hp ↦
    ((hId p.2 p.1 (hN₀ (Finset.mem_product.mp hp).1)).comp (hΨ p.1)).integrable_iff.mpr
      (hInt p.1 (hN₀ (Finset.mem_product.mp hp).1))
  have hSumInt := integrable_finsetSum (N₀ ×ˢ M₀) hTermInt
  have hBatchInt : Integrable (batchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀)) P :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Euc r)
      (T / ((N₀ ×ˢ M₀).card : ℝ))).integrable_comp hSumInt
  refine ⟨hBatchInt, ?_⟩
  change ∫ ω, (T / ((N₀ ×ˢ M₀).card : ℝ)) •
    (∑ p ∈ N₀ ×ˢ M₀, Ψ p.1 (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω)) ∂P = _
  rw [integral_smul, integral_finsetSum (N₀ ×ˢ M₀) hTermInt, Finset.sum_product]
  have hEach : ∀ n ∈ N₀, ∑ m ∈ M₀, ∫ ω, Ψ n (XPath m n ω) (ξPath m n ω) ∂P =
      (M₀.card : ℝ) • ∫ ω, Ψ n (XRef n ω) (ξRef ω) ∂P := fun n hn ↦ by
    have hIntEq : ∀ m ∈ M₀, ∫ ω, Ψ n (XPath m n ω) (ξPath m n ω) ∂P =
        ∫ ω, Ψ n (XRef n ω) (ξRef ω) ∂P := fun m _ ↦ by
      simpa [Function.comp_def] using ((hId m n (hN₀ hn)).comp (hΨ n)).integral_eq
    rw [Finset.sum_congr rfl hIntEq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Finset.sum_congr rfl hEach, ← Finset.smul_sum, smul_smul, Finset.card_product]
  have hMne : (M₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₀.card_pos.ne'
  congr 1; push_cast; field_simp [hMne]

/-- Mini-batch Galerkin vector estimator `L(\hat{v}, \rho; \mathbb{A})` (Eq. (48)). -/
noncomputable def miniBatchGalerkinVec {Ω : Type*} {d q r M : ℕ}
    (XPath : Fin M → ℕ → Ω → Euc d) (ξPath : Fin M → ℕ → Ω → Euc q)
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ)
    (T : ℝ) (N : ℕ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (A : Finset (ℕ × Fin M)) (ω : Ω) : Euc r :=
  (T / (A.card : ℝ)) • ∑ p ∈ A,
    rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N p.1) (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω) •
      ρ (timeGrid T N p.1) (XPath p.2 p.1 ω)

theorem miniBatchGalerkinVec_def {Ω : Type*} {d q r M : ℕ}
    (XPath : Fin M → ℕ → Ω → Euc d) (ξPath : Fin M → ℕ → Ω → Euc q)
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ)
    (T : ℝ) (N : ℕ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (A : Finset (ℕ × Fin M)) (ω : Ω) :
    miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ A ω = (T / (A.card : ℝ)) • ∑ p ∈ A,
      rdmResidual μ σ f (T / (N : ℝ)) vHat
        (timeGrid T N p.1) (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω) •
        ρ (timeGrid T N p.1) (XPath p.2 p.1 ω) := by rfl

private lemma measurable_rdmResidual_smul {d q r : ℕ} {μ : ℝ → Euc d → ℝ → Euc d}
    {σ : ℝ → Euc d → ℝ → Mat d q} {f : ℝ → Euc d → ℝ → ℝ} {vHat : ℝ → Euc d → ℝ}
    {ρ : ℝ → Euc d → Euc r} (hμ : ∀ t, Measurable (Function.uncurry (μ t)))
    (hσ : ∀ t i j, Measurable fun p : Euc d × ℝ ↦ σ t p.1 p.2 i j)
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hv : ∀ t, Measurable (vHat t)) (hρ : ∀ t, Measurable (ρ t)) (h t : ℝ) :
    Measurable (Function.uncurry fun x z ↦ rdmResidual μ σ f h vHat t x z • ρ t x) := by
  have hpair : Measurable fun p : Euc d × Euc q ↦ (p.1, vHat t p.1) :=
    measurable_fst.prodMk ((hv t).comp measurable_fst)
  have hshift : Measurable fun p : Euc d × Euc q ↦
      p.1 + (h • μ t p.1 (vHat t p.1) +
        (σ t p.1 (vHat t p.1)).toEuclideanLin (Real.sqrt h • p.2)) :=
    measurable_fst.add (((hμ t).comp hpair |>.const_smul h).add
      (measurable_toEuclideanLin_apply (fun i j ↦ (hσ t i j).comp hpair)
        (measurable_snd.const_smul (Real.sqrt h))))
  have hres_eq : (fun p : Euc d × Euc q ↦ rdmResidual μ σ f h vHat t p.1 p.2) = fun p ↦
      (vHat (t + h) (p.1 + (h • μ t p.1 (vHat t p.1) +
        (σ t p.1 (vHat t p.1)).toEuclideanLin (Real.sqrt h • p.2))) - vHat t p.1) / h -
        f t p.1 (vHat t p.1) := by ext p; simp
  have hres : Measurable fun p : Euc d × Euc q ↦ rdmResidual μ σ f h vHat t p.1 p.2 := by
    rw [hres_eq]
    exact ((((hv (t + h)).comp hshift).sub ((hv t).comp measurable_fst)).div_const h).sub
      ((hf t).comp hpair)
  exact hres.smul ((hρ t).comp measurable_fst)

section DisjointGalerkin
variable {Ω : Type*} [MeasurableSpace Ω] {d q r M : ℕ} {P : Measure Ω}
  {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q}
  {XRef : ℕ → Ω → Euc d} {ξRef : Ω → Euc q}
  {μ : ℝ → Euc d → ℝ → Euc d} {σ : ℝ → Euc d → ℝ → Mat d q}
  {f : ℝ → Euc d → ℝ → ℝ} {T : ℝ} {N : ℕ} {vHat : ℝ → Euc d → ℝ} {ρ : ℝ → Euc d → Euc r}

/-- Independence of `miniBatchGalerkinVec` on disjoint path index sets `M₁ ∩ M₂ = ∅`. -/
theorem miniBatchGalerkinVec_indepFun
    (hMX : ∀ m n, Measurable (XPath m n)) (hMξ : ∀ m n, Measurable (ξPath m n))
    (hμ : ∀ t, Measurable (Function.uncurry (μ t)))
    (hσ : ∀ t i j, Measurable fun p : Euc d × ℝ ↦ σ t p.1 p.2 i j)
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hv : ∀ t, Measurable (vHat t)) (hρ : ∀ t, Measurable (ρ t))
    (hIndep : iIndepFun (fun m ω (n : ℕ) ↦ (XPath m n ω, ξPath m n ω)) P)
    {N₁ N₂ : Finset ℕ} {M₁ M₂ : Finset (Fin M)} (hDisj : Disjoint M₁ M₂) :
    IndepFun (miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (N₁ ×ˢ M₁))
      (miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (N₂ ×ˢ M₂)) P :=
  batchVecSum_indepFun hMX hMξ
    (fun n ↦ measurable_rdmResidual_smul hμ hσ hf hv hρ (T / (N : ℝ)) (timeGrid T N n))
    hIndep hDisj

/-- Disjoint mini-batch inner-product factorization (Eq. (47),
Eq. (49)). -/
theorem miniBatchGalerkinVec_inner_unbiased
    (hMX : ∀ m n, Measurable (XPath m n)) (hMξ : ∀ m n, Measurable (ξPath m n))
    (hμ : ∀ t, Measurable (Function.uncurry (μ t)))
    (hσ : ∀ t i j, Measurable fun p : Euc d × ℝ ↦ σ t p.1 p.2 i j)
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hv : ∀ t, Measurable (vHat t)) (hρ : ∀ t, Measurable (ρ t))
    (hIndep : iIndepFun (fun m ω (n : ℕ) ↦ (XPath m n ω, ξPath m n ω)) P)
    (hId : ∀ m, ∀ n ∈ Finset.range N,
      IdentDistrib (fun ω ↦ (XPath m n ω, ξPath m n ω)) (fun ω ↦ (XRef n ω, ξRef ω)) P P)
    (hInt : ∀ n ∈ Finset.range N, Integrable (fun ω ↦
      rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
        ρ (timeGrid T N n) (XRef n ω)) P)
    {N₁ N₂ : Finset ℕ} {M₁ M₂ : Finset (Fin M)}
    (hN₁ : N₁ ⊆ Finset.range N) (hN₂ : N₂ ⊆ Finset.range N)
    (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (hDisj : Disjoint M₁ M₂) :
    ∫ ω, inner ℝ (miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (N₁ ×ˢ M₁) ω)
        (miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (N₂ ×ˢ M₂) ω) ∂P =
      inner ℝ (∫ ω, miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (N₁ ×ˢ M₁) ω ∂P)
        (∫ ω, miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (N₂ ×ˢ M₂) ω ∂P) := by
  have hΨ := fun n ↦ measurable_rdmResidual_smul hμ hσ hf hv hρ (T / (N : ℝ)) (timeGrid T N n)
  exact (miniBatchGalerkinVec_indepFun hMX hMξ hμ hσ hf hv hρ hIndep hDisj).integral_bilin
    (batchVecSum_expectation T hΨ hId hInt hN₁ hM₁).1
    (batchVecSum_expectation T hΨ hId hInt hN₂ hM₂).1 (innerSL ℝ)

/-- Exact unbiasedness for the squared norm of the discrete Galerkin loss (`N₁ = N₂ = range N`). -/
theorem miniBatchGalerkinVec_fullTime_unbiased
    (hMX : ∀ m n, Measurable (XPath m n)) (hMξ : ∀ m n, Measurable (ξPath m n))
    (hμ : ∀ t, Measurable (Function.uncurry (μ t)))
    (hσ : ∀ t i j, Measurable fun p : Euc d × ℝ ↦ σ t p.1 p.2 i j)
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hv : ∀ t, Measurable (vHat t)) (hρ : ∀ t, Measurable (ρ t))
    (hIndep : iIndepFun (fun m ω (n : ℕ) ↦ (XPath m n ω, ξPath m n ω)) P)
    (hId : ∀ m, ∀ n ∈ Finset.range N,
      IdentDistrib (fun ω ↦ (XPath m n ω, ξPath m n ω)) (fun ω ↦ (XRef n ω, ξRef ω)) P P)
    (hInt : ∀ n ∈ Finset.range N, Integrable (fun ω ↦
      rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
        ρ (timeGrid T N n) (XRef n ω)) P)
    {M₁ M₂ : Finset (Fin M)} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (hDisj : Disjoint M₁ M₂) :
    ∫ ω, inner ℝ (miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (Finset.range N ×ˢ M₁) ω)
        (miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (Finset.range N ×ˢ M₂) ω) ∂P =
      ‖(T / (N : ℝ)) • ∑ n ∈ Finset.range N, ∫ ω,
        rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
          ρ (timeGrid T N n) (XRef n ω) ∂P‖ ^ 2 := by
  have hΨ := fun n ↦ measurable_rdmResidual_smul hμ hσ hf hv hρ (T / (N : ℝ)) (timeGrid T N n)
  rw [miniBatchGalerkinVec_inner_unbiased hMX hMξ hμ hσ hf hv hρ hIndep hId hInt
    Finset.Subset.rfl Finset.Subset.rfl hM₁ hM₂ hDisj]
  have hE₁ : ∫ ω, miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (Finset.range N ×ˢ M₁) ω ∂P =
      (T / ((Finset.range N).card : ℝ)) • ∑ n ∈ Finset.range N, ∫ ω,
        rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
          ρ (timeGrid T N n) (XRef n ω) ∂P :=
    (batchVecSum_expectation T hΨ hId hInt Finset.Subset.rfl hM₁).2
  have hE₂ : ∫ ω, miniBatchGalerkinVec XPath ξPath μ σ f T N vHat ρ (Finset.range N ×ˢ M₂) ω ∂P =
      (T / ((Finset.range N).card : ℝ)) • ∑ n ∈ Finset.range N, ∫ ω,
        rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
          ρ (timeGrid T N n) (XRef n ω) ∂P :=
    (batchVecSum_expectation T hΨ hId hInt Finset.Subset.rfl hM₂).2
  rw [hE₁, hE₂, Finset.card_range, real_inner_self_eq_norm_sq]

end DisjointGalerkin

/-- Terminal-enforcing approximator `v_\theta(t, x)` from Eq. (50). -/
noncomputable def terminalEnforcedApprox {d : ℕ} (T : ℝ) (N : ℕ)
    (φ : ℝ → Euc d → ℝ) (g : Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  if t ≤ timeGrid T N (N - 1) then φ t x else g x

@[simp, grind =]
theorem terminalEnforcedApprox_apply {d : ℕ} (T : ℝ) (N : ℕ)
    (φ : ℝ → Euc d → ℝ) (g : Euc d → ℝ) (t : ℝ) (x : Euc d) :
    terminalEnforcedApprox T N φ g t x =
      if t ≤ timeGrid T N (N - 1) then φ t x else g x := by rfl

/-- On interior grid times `n < N` (`0 ≤ T`), `terminalEnforcedApprox` agrees with `φ`. -/
theorem terminalEnforcedApprox_timeGrid_of_lt {d : ℕ} {T : ℝ} {N n : ℕ} (hT : 0 ≤ T) (hn : n < N)
    (φ : ℝ → Euc d → ℝ) (g : Euc d → ℝ) (x : Euc d) :
    terminalEnforcedApprox T N φ g (timeGrid T N n) x = φ (timeGrid T N n) x := by
  have hgrid : timeGrid T N n ≤ timeGrid T N (N - 1) := by
    rw [timeGrid_apply, timeGrid_apply]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hn))
      (div_nonneg hT (Nat.cast_nonneg N))
  rw [terminalEnforcedApprox_apply, ite_eq_left_iff.mpr fun h ↦ absurd hgrid h]

/-- Exact terminal condition `v_\theta(T, x) = g(x)` for `0 < T` and `0 < N` (Eq. (50)). -/
theorem terminalEnforcedApprox_at_terminal {d : ℕ} {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (φ : ℝ → Euc d → ℝ) (g : Euc d → ℝ) (x : Euc d) :
    terminalEnforcedApprox T N φ g T x = g x := by
  have hlt : timeGrid T N (N - 1) < T := by
    rw [timeGrid_apply]
    calc ((N - 1 : ℕ) : ℝ) * (T / (N : ℝ))
        < (N : ℝ) * (T / (N : ℝ)) := mul_lt_mul_of_pos_right
          (Nat.cast_lt.mpr (Nat.sub_lt hN zero_lt_one)) (div_pos hT (Nat.cast_pos.mpr hN))
      _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
  rw [terminalEnforcedApprox_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

/-- Vanishing terminal error moment `\mathbb{M}_N^2[v - v_\theta] = 0` when `v(T, ·) = g`. -/
theorem momentFunctional_terminalEnforcedApprox_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Euc d) {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (φ v : ℝ → Euc d → ℝ) (g : Euc d → ℝ) (hv : ∀ x : Euc d, v T x = g x) :
    momentFunctional P X T N N 2 (fun t x ↦ v t x - terminalEnforcedApprox T N φ g t x) = 0 := by
  rw [momentFunctional_def, timeGrid_self T hN.ne']
  simp_rw [hv, terminalEnforcedApprox_at_terminal hT hN, sub_self]
  simp

/-- Multiscale scaling layer `\Lambda(y)_i = (1 + i c) y_i` from Eq. (52). -/
noncomputable def multiscaleScaleLayer {r : ℕ} (c : ℝ) (y : Euc r) : Euc r :=
  WithLp.toLp 2 fun i : Fin r ↦ (1 + (i : ℝ) * c) * y i

@[simp, grind =]
theorem multiscaleScaleLayer_apply {r : ℕ} (c : ℝ) (y : Euc r) (i : Fin r) :
    multiscaleScaleLayer c y i = (1 + (i : ℝ) * c) * y i := by rfl

/-- Multiscale sinusoidal test network `\rho_\eta(t, x) = \sin(\Lambda(W_1 t + W_2 x + b))`
from Eq. (51). -/
noncomputable def multiscaleTestNet {d r : ℕ} (W₁ : Euc r) (W₂ : Mat r d) (b : Euc r) (c : ℝ)
    (t : ℝ) (x : Euc d) : Euc r :=
  let z := multiscaleScaleLayer c (t • W₁ + W₂.toEuclideanLin x + b)
  WithLp.toLp 2 fun i : Fin r ↦ Real.sin (z i)

@[simp, grind =]
theorem multiscaleTestNet_apply {d r : ℕ} (W₁ : Euc r) (W₂ : Mat r d) (b : Euc r) (c : ℝ)
    (t : ℝ) (x : Euc d) (i : Fin r) :
    multiscaleTestNet W₁ W₂ b c t x i =
      Real.sin ((1 + (i : ℝ) * c) * (t * W₁ i + (∑ j : Fin d, W₂ i j * x j) + b i)) := by
  simp [multiscaleTestNet]

/-- Every `multiscaleTestNet` satisfies `IsSmoothBoundedTest`. -/
theorem multiscaleTestNet_isSmoothBoundedTest {d r : ℕ} (T : ℝ) (W₁ : Euc r) (W₂ : Mat r d)
    (b : Euc r) (c : ℝ) : IsSmoothBoundedTest T (multiscaleTestNet W₁ W₂ b c) := by
  refine ⟨?_, ⟨Real.sqrt (r : ℝ), Real.sqrt_nonneg _, fun t _ x ↦ ?_⟩⟩
  · let er := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin r ↦ ℝ).symm
    let ed := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ
    have heq : Function.uncurry (multiscaleTestNet W₁ W₂ b c) = fun p : ℝ × Euc d ↦ er fun i ↦
        Real.sin ((1 + (i : ℝ) * c) *
          (p.1 * W₁ i + (∑ j : Fin d, W₂ i j * (ed p.2) j) + b i)) := by
      funext p
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin r ↦ ℝ).injective (funext fun i ↦ by
        simp [Function.uncurry, er, ed])
    rw [heq]
    refine er.contDiff.comp (contDiff_pi.mpr fun i ↦ Real.contDiff_sin.comp ?_)
    refine contDiff_const.mul (((contDiff_fst.mul contDiff_const).add ?_).add contDiff_const)
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).fun_comp (ed.contDiff.fun_comp contDiff_snd))
  · rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hcoord : ∀ i : Fin r, (multiscaleTestNet W₁ W₂ b c t x i) ^ 2 ≤ 1 := fun i ↦ by
      rw [multiscaleTestNet_apply]
      obtain ⟨h1, h2⟩ := abs_le.mp (Real.abs_sin_le_one
        ((1 + (i : ℝ) * c) * (t * W₁ i + (∑ j : Fin d, W₂ i j * x j) + b i)))
      nlinarith
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin r, ‖(multiscaleTestNet W₁ W₂ b c t x).ofLp i‖ ^ 2
        ≤ ∑ _ : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]; exact hcoord i
      _ = (r : ℝ) := by simp

end MiniBatchAndNetworks

end Papers.arxiv_2506_20308
