module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.SchwingerKernel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Full Schwinger-Gamma-Simplex-Gaussian Integral Representation

Formalizes Section 2.6 (`feynsamp.tex:339-382`, Eq. (31)) by combining the reduced Schwinger
kernel identities from `SchwingerKernel` with Fubini and `gammaMeasure` / `stdGaussian`
decomposition under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».feynmanIntegralENNReal_eq_lintegral_Ioi_simplex_gaussian`,
  `Papers.«arxiv-2504.09613».feynmanIntegralENNReal_eq_gamma_simplex_gaussian`,
  `Papers.«arxiv-2504.09613».feynmanIntegral_eq_gamma_simplex_gaussian`.

## Source correspondence

- Section 2.6 (`feynsamp.tex:339-382`, Eq. (31)): full `ℝ≥0∞` and Bochner `ℝ` integral
  representations of `I_{G,f}` over `gammaMeasure ω₀ 1`, `openSimplex (|E| - 1)`, and
  `stdGaussian`.

## Implementation notes

- Erratum 2 (`feynsamp.tex:332`, `arXiv:2504.09613v2`) is formalized and refuted in
  `Papers/arxiv-2504.09613/LoopCholesky.lean` (`exists_literalSourceCholeskyResidual_ne_one`).
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

/-! ### Full Integral Representation Theorem -/

section FullIntegralRepresentation

private lemma feynmanIntegralENNReal_eq_reducedKernel
    (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D))
    (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e)
    (hV : ∀ y ∈ openSimplex (Fintype.card E - 1), 0 < schurPolyV M p m (simplexParam hE y))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p m ν f =
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
          Real.exp (-lam)) *
        ∫⁻ y in openSimplex (Fintype.card E - 1), schwingerReducedKernel hE M p m ν f lam y := by
  rw [feynmanIntegralENNReal_eq_k_simplex hE M p m ν hD hν hf]
  have hΦ_ytk : Measurable (Function.uncurry fun (q : (Fin (Fintype.card E - 1) → ℝ) × ℝ)
      (k : ι → EuclideanSpace ℝ (Fin D)) ↦ schwingerSimplexKernel hE M p m ν f k q.2 q.1) := by
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (q : (Fin (Fintype.card E - 1) → ℝ) × ℝ)
        (k : ι → EuclideanSpace ℝ (Fin D)) ↦ schwingerSimplexKernel hE M p m ν f k q.2 q.1) =
      fun r : ((Fin (Fintype.card E - 1) → ℝ) × ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
        schwingerSimplexKernel hE M p m ν f r.2 r.1.2 r.1.1)]
    exact measurable_schwingerSimplexKernel_comp hE M p m ν hf measurable_snd
      (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
  have hmeas_y0 : Measurable fun y : Fin (Fintype.card E - 1) → ℝ ↦
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
        schwingerSimplexKernel hE M p m ν f k t y := by
    refine Measurable.lintegral_prod_right (ν := volume.restrict (Set.Ioi 0))
      (f := fun y t ↦ ∫⁻ k, schwingerSimplexKernel hE M p m ν f k t y) ?_
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (y : Fin (Fintype.card E - 1) → ℝ) (t : ℝ) ↦
        ∫⁻ k : ι → EuclideanSpace ℝ (Fin D), schwingerSimplexKernel hE M p m ν f k t y) =
      fun q ↦ ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
        schwingerSimplexKernel hE M p m ν f k q.2 q.1)]
    exact Measurable.lintegral_prod_right (ν := (volume : Measure (ι → EuclideanSpace ℝ (Fin D))))
      (f := fun (q : (Fin (Fintype.card E - 1) → ℝ) × ℝ) k ↦
        schwingerSimplexKernel hE M p m ν f k q.2 q.1) hΦ_ytk
  rw [← lintegral_const_mul _ hmeas_y0, setLIntegral_congr_fun (measurableSet_openSimplex _)
    fun y hy ↦ schwinger_y_lam_step hE M p m ν hν hf hy (hV y hy)]
  have hswap_meas : Measurable (Function.uncurry fun (y : Fin (Fintype.card E - 1) → ℝ)
      (lam : ℝ) ↦ ENNReal.ofReal (lam ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
        Real.exp (-lam)) * schwingerReducedKernel hE M p m ν f lam y) := by
    have h2 := (measurable_schwingerReducedKernel hE M p m ν hf).comp measurable_swap
    rw [(funext fun _ ↦ rfl : (Function.uncurry (schwingerReducedKernel hE M p m ν f) ∘
        Prod.swap) = fun r : (Fin (Fintype.card E - 1) → ℝ) × ℝ ↦
          schwingerReducedKernel hE M p m ν f r.2 r.1)] at h2
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (y : Fin (Fintype.card E - 1) → ℝ)
        (lam : ℝ) ↦ ENNReal.ofReal (lam ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
          Real.exp (-lam)) * schwingerReducedKernel hE M p m ν f lam y) =
        fun r ↦ ENNReal.ofReal (r.2 ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
          Real.exp (-r.2)) * schwingerReducedKernel hE M p m ν f r.2 r.1)]
    exact (by fun_prop : Measurable fun r : (Fin (Fintype.card E - 1) → ℝ) × ℝ ↦
      ENNReal.ofReal (r.2 ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
        Real.exp (-r.2))).mul h2
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦
    lintegral_const_mul _ (measurable_schwingerReducedKernel_y hE M p m ν hf lam)

/-- Canonical `ℝ≥0∞` integral representation (`feynsamp.tex:342`) in raw `Set.Ioi 0` form using
`simplexParam` and `choleskyOrOne`. -/
theorem feynmanIntegralENNReal_eq_lintegral_Ioi_simplex_gaussian
    (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι] [LinearOrder ι]
    (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e)
    (hL : ∀ y ∈ openSimplex (Fintype.card E - 1),
      (schwingerLaplacian M (simplexParam hE y)).PosDef)
    (hV : ∀ y ∈ openSimplex (Fintype.card E - 1), 0 < schurPolyV M p m (simplexParam hE y))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p m ν f =
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
          Real.exp (-lam)) *
        ∫⁻ y in openSimplex (Fintype.card E - 1),
          ENNReal.ofReal ((∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
            ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
              schurPolyV M p m (simplexParam hE y) ^
                ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2))) *
          ∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
            ENNReal.ofReal ((2 * Real.pi) ^ (-((D * Fintype.card ι : ℝ) / 2)) *
              Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) *
              f (loopMomentumFromGaussian M p m (simplexParam hE y)
                (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) lam q) := by
  rw [feynmanIntegralENNReal_eq_reducedKernel D hE M p m ν hD hν hV hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
    congrArg _ (setLIntegral_congr_fun (measurableSet_openSimplex _) fun y hy ↦
      schwingerReducedKernel_eq_gaussian hE M p m ν
        (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) hy (hL y hy)
        (choleskyOrOne_mul_transpose_of_posDef (hL y hy)).symm (hV y hy) hν hf (mem_Ioi.mp hlam))

private lemma feynmanIntegralENNReal_eq_gamma_reducedKernel
    (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D))
    (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e)
    (hω₀ : 0 < (∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)
    (hV : ∀ y ∈ openSimplex (Fintype.card E - 1), 0 < schurPolyV M p m (simplexParam hE y))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p m ν f =
      ENNReal.ofReal (Real.Gamma ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)) *
        ∫⁻ lam, (∫⁻ y in openSimplex (Fintype.card E - 1),
          schwingerReducedKernel hE M p m ν f lam y)
          ∂(gammaMeasure ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) 1) := by
  let ω₀ : ℝ := (∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2
  have hkern_meas : Measurable fun lam : ℝ ↦
      ∫⁻ y in openSimplex (Fintype.card E - 1), schwingerReducedKernel hE M p m ν f lam y :=
    Measurable.lintegral_prod_right (ν := volume.restrict (openSimplex _))
      (measurable_schwingerReducedKernel hE M p m ν hf)
  have hm : Measurable fun lam : ℝ ↦
      ENNReal.ofReal ((Real.Gamma ω₀)⁻¹ * lam ^ (ω₀ - 1) * Real.exp (-lam)) *
        ∫⁻ y in openSimplex (Fintype.card E - 1), schwingerReducedKernel hE M p m ν f lam y :=
    (by fun_prop : Measurable fun lam : ℝ ↦
      ENNReal.ofReal ((Real.Gamma ω₀)⁻¹ * lam ^ (ω₀ - 1) * Real.exp (-lam))).mul hkern_meas
  rw [feynmanIntegralENNReal_eq_reducedKernel D hE M p m ν hD hν hV hf,
    lintegral_gammaMeasure_one_eq hkern_meas, ← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hω₀).le,
    ← mul_assoc (Real.Gamma ω₀), ← mul_assoc (Real.Gamma ω₀),
    mul_inv_cancel₀ (Real.Gamma_pos_of_pos hω₀).ne', one_mul]

/-- Canonical `ℝ≥0∞` integral representation (`feynsamp.tex:341-347, 357-382`) in terms of
`gammaMeasure` and `stdGaussian`. -/
theorem feynmanIntegralENNReal_eq_gamma_simplex_gaussian
    (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι] [LinearOrder ι]
    (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e)
    (hω₀ : 0 < (∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)
    (hL : ∀ y ∈ openSimplex (Fintype.card E - 1),
      (schwingerLaplacian M (simplexParam hE y)).PosDef)
    (hV : ∀ y ∈ openSimplex (Fintype.card E - 1), 0 < schurPolyV M p m (simplexParam hE y))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p m ν f =
      ENNReal.ofReal (Real.Gamma ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)) *
        ∫⁻ lam, (∫⁻ y in openSimplex (Fintype.card E - 1),
          ENNReal.ofReal ((∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
            ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
              schurPolyV M p m (simplexParam hE y) ^
                ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2))) *
          ∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
            f (loopMomentumFromGaussian M p m (simplexParam hE y)
              (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) lam q)
              ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
          ∂(gammaMeasure ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) 1) := by
  rw [feynmanIntegralENNReal_eq_gamma_reducedKernel D hE M p m ν hD hν hω₀ hV hf]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure _ 1] with lam hlam
  refine setLIntegral_congr_fun (measurableSet_openSimplex _) fun y hy ↦ ?_
  rw [schwingerReducedKernel_eq_stdGaussian hE M p m ν hy (hL y hy) (hV y hy) hν hf hlam,
    simplexWeight_def]
  simp_rw [simplexLoopMom_def]

private lemma feynmanIntegral_eq_gamma_simplex_gaussian_of_nonneg
    (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι] [LinearOrder ι]
    (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e)
    (hω₀ : 0 < (∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)
    (hL : ∀ y ∈ openSimplex (Fintype.card E - 1),
      (schwingerLaplacian M (simplexParam hE y)).PosDef)
    (hV : ∀ y ∈ openSimplex (Fintype.card E - 1), 0 < schurPolyV M p m (simplexParam hE y))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ k, 0 ≤ f k)
    (hf_int : Integrable (fun k ↦ f k * feynmanIntegrand M p m ν k)
      (Measure.pi fun _ ↦ volume)) :
    feynmanIntegral D M p m ν f =
      Real.Gamma ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) *
        ∫ lam, (∫ y in openSimplex (Fintype.card E - 1), simplexWeight hE M p m ν y *
          ∫ q : ι → EuclideanSpace ℝ (Fin D), f (simplexLoopMom hE M p m y lam q)
            ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
          ∂(gammaMeasure ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) 1) ∧
    Integrable (fun lam ↦ ∫ y in openSimplex (Fintype.card E - 1),
      simplexWeight hE M p m ν y * ∫ q : ι → EuclideanSpace ℝ (Fin D),
        f (simplexLoopMom hE M p m y lam q)
          ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
      (gammaMeasure ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) 1) ∧
    ∀ᵐ lam ∂(gammaMeasure ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) 1),
      IntegrableOn (fun y ↦ simplexWeight hE M p m ν y *
        ∫ q : ι → EuclideanSpace ℝ (Fin D), f (simplexLoopMom hE M p m y lam q)
          ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
        (openSimplex (Fintype.card E - 1)) ∧
      ∀ᵐ y ∂(volume.restrict (openSimplex (Fintype.card E - 1))),
        Integrable (fun q : ι → EuclideanSpace ℝ (Fin D) ↦ f (simplexLoopMom hE M p m y lam q))
          (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  let ω₀ : ℝ := (∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2; let μγ := gammaMeasure ω₀ 1
  let μG : Measure (ι → EuclideanSpace ℝ (Fin D)) :=
    Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))
  let F : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (f k)
  let K₂ := schwingerReducedKernel hE M p m ν F
  let K₁ : ℝ → ℝ≥0∞ := fun lam ↦ ∫⁻ y in openSimplex (Fintype.card E - 1), K₂ lam y
  have hF_meas : Measurable F := hf_meas.ennreal_ofReal
  have hK₂_meas := measurable_schwingerReducedKernel_y hE M p m ν hF_meas
  have hK₁_meas : Measurable K₁ := Measurable.lintegral_prod_right
    (ν := volume.restrict (openSimplex _)) (measurable_schwingerReducedKernel hE M p m ν hF_meas)
  have hENN_eq : ENNReal.ofReal (feynmanIntegral D M p m ν f) =
      ENNReal.ofReal (Real.Gamma ω₀) * ∫⁻ lam, K₁ lam ∂μγ := by
    rw [feynmanIntegral_def, ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _),
      ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall
        fun k ↦ mul_nonneg (hf_nn k) (feynmanIntegrand_nonneg M p m ν k)),
      show (∫⁻ a, ENNReal.ofReal (f a * feynmanIntegrand M p m ν a) ∂Measure.pi fun _ ↦ volume) =
        ∫⁻ k, F k * ENNReal.ofReal (feynmanIntegrand M p m ν k) ∂Measure.pi fun _ ↦ volume
        from lintegral_congr_ae (Filter.Eventually.of_forall fun k ↦ ENNReal.ofReal_mul (hf_nn k)),
      ← feynmanIntegralENNReal_def D M p m ν F,
      feynmanIntegralENNReal_eq_gamma_reducedKernel D hE M p m ν hD hν hω₀ hV hF_meas]
  have hK₁_ne_top : ∫⁻ lam, K₁ lam ∂μγ ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hω₀)).ne'] at hENN_eq
    exact ENNReal.ofReal_ne_top hENN_eq
  have hK₁_int := integrable_toReal_of_lintegral_ne_top hK₁_meas.aemeasurable hK₁_ne_top
  have hK₁_lt := ae_lt_top hK₁_meas hK₁_ne_top
  have hlam_good : ∀ᵐ lam ∂μγ, (K₁ lam).toReal = (∫ y in openSimplex (Fintype.card E - 1),
        simplexWeight hE M p m ν y * ∫ q, f (simplexLoopMom hE M p m y lam q) ∂μG) ∧
      IntegrableOn (fun y ↦ simplexWeight hE M p m ν y *
        ∫ q, f (simplexLoopMom hE M p m y lam q) ∂μG) (openSimplex (Fintype.card E - 1)) ∧
      ∀ᵐ y ∂(volume.restrict (openSimplex (Fintype.card E - 1))),
        Integrable (fun q ↦ f (simplexLoopMom hE M p m y lam q)) μG := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ω₀ 1, hK₁_lt] with lam hlam hlam_lt
    have hK₂_int := integrable_toReal_of_lintegral_ne_top (hK₂_meas lam).aemeasurable hlam_lt.ne
    have hK₂_lt := ae_lt_top (hK₂_meas lam) hlam_lt.ne
    have hy_good : ∀ᵐ y ∂(volume.restrict (openSimplex (Fintype.card E - 1))),
        (K₂ lam y).toReal = simplexWeight hE M p m ν y *
          ∫ q, f (simplexLoopMom hE M p m y lam q) ∂μG ∧
        Integrable (fun q ↦ f (simplexLoopMom hE M p m y lam q)) μG := by
      filter_upwards [hK₂_lt, ae_restrict_mem (measurableSet_openSimplex _)] with y hy_lt hy
      have hcont : Continuous (simplexLoopMom hE M p m y lam) := by
        rw [simplexLoopMom_def]; exact continuous_iff_continuousAt.mpr fun q ↦
          (hasFDerivAt_loopMomentumFromGaussian M p m _ _ lam q).continuousAt
      have hK₂_eq : K₂ lam y = ENNReal.ofReal (simplexWeight hE M p m ν y) *
          ∫⁻ q, F (simplexLoopMom hE M p m y lam q) ∂μG :=
        schwingerReducedKernel_eq_stdGaussian hE M p m ν hy (hL y hy) (hV y hy) hν hF_meas hlam
      have hw_pos : 0 < simplexWeight hE M p m ν y := by
        rw [simplexWeight_def]
        exact div_pos (Finset.prod_pos fun e _ ↦ div_pos (Real.rpow_pos_of_pos
          (simplexParam_pos_of_mem hE hy e) _) (Real.Gamma_pos_of_pos (hν e)))
          (mul_pos (Real.rpow_pos_of_pos (hL y hy).det_pos _)
            (Real.rpow_pos_of_pos (hV y hy) _))
      have hq_ne_top : ∫⁻ q, F (simplexLoopMom hE M p m y lam q) ∂μG ≠ ⊤ := fun htop ↦ by
        have hlt : K₂ lam y < ⊤ := hy_lt
        rw [hK₂_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw_pos).ne'] at hlt
        exact lt_irrefl _ hlt
      have hq_int : Integrable (fun q ↦ f (simplexLoopMom hE M p m y lam q)) μG :=
        (lintegral_ofReal_ne_top_iff_integrable
          (hf_meas.comp hcont.measurable).stronglyMeasurable.aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ hf_nn _)).mp hq_ne_top
      refine ⟨?_, hq_int⟩
      rw [hK₂_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_pos.le,
        ← ofReal_integral_eq_lintegral_ofReal hq_int (Filter.Eventually.of_forall fun _ ↦ hf_nn _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hf_nn _)]
    have hy_eq := hy_good.mono fun _ h ↦ h.1
    refine ⟨?_, hK₂_int.congr hy_eq, hy_good.mono fun _ h ↦ h.2⟩
    dsimp only [K₁]; rw [← integral_toReal (hK₂_meas lam).aemeasurable hK₂_lt]
    exact integral_congr_ae hy_eq
  have hlam_eq := hlam_good.mono fun _ h ↦ h.1
  refine ⟨?_, hK₁_int.congr hlam_eq, hlam_good.mono fun _ h ↦ h.2⟩
  rw [← ENNReal.toReal_ofReal (feynmanIntegral_nonneg D M p m ν hf_nn), hENN_eq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos hω₀).le,
    ← integral_toReal hK₁_meas.aemeasurable hK₁_lt, integral_congr_ae hlam_eq]

/-- Canonical Bochner `ℝ` integral representation (`feynsamp.tex:341-347, 357-382`) in terms of
`gammaMeasure` and `stdGaussian`. -/
theorem feynmanIntegral_eq_gamma_simplex_gaussian
    (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι] [LinearOrder ι]
    (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e)
    (hω₀ : 0 < (∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)
    (hL : ∀ y ∈ openSimplex (Fintype.card E - 1),
      (schwingerLaplacian M (simplexParam hE y)).PosDef)
    (hV : ∀ y ∈ openSimplex (Fintype.card E - 1), 0 < schurPolyV M p m (simplexParam hE y))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun k ↦ f k * feynmanIntegrand M p m ν k)
      (Measure.pi fun _ ↦ volume)) :
    feynmanIntegral D M p m ν f =
      Real.Gamma ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) *
        ∫ lam, (∫ y in openSimplex (Fintype.card E - 1),
          ((∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
            ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
              schurPolyV M p m (simplexParam hE y) ^
                ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2))) *
          ∫ q : ι → EuclideanSpace ℝ (Fin D),
            f (loopMomentumFromGaussian M p m (simplexParam hE y)
              (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) lam q)
              ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
          ∂(gammaMeasure ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) 1) := by
  let fPos : (ι → EuclideanSpace ℝ (Fin D)) → ℝ := fun k ↦ max (f k) 0
  let fNeg : (ι → EuclideanSpace ℝ (Fin D)) → ℝ := fun k ↦ max (-f k) 0
  have hf_decomp : ∀ k, fPos k - fNeg k = f k := fun k ↦ by
    rcases le_total (f k) 0 with hk | hk
    · rw [show fPos k = 0 from max_eq_right hk,
        show fNeg k = -f k from max_eq_left (neg_nonneg.mpr hk), zero_sub, neg_neg]
    · rw [show fPos k = f k from max_eq_left hk,
        show fNeg k = 0 from max_eq_right (neg_nonpos.mpr hk), sub_zero]
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hfPos_int : Integrable (fun k ↦ fPos k * feynmanIntegrand M p m ν k)
      (Measure.pi fun _ ↦ volume) := hf_int.pos_part.congr (Filter.Eventually.of_forall fun k ↦ by
    dsimp only [fPos]
    rw [max_mul_of_nonneg (f k) 0 (feynmanIntegrand_nonneg M p m ν k), zero_mul])
  have hfNeg_int : Integrable (fun k ↦ fNeg k * feynmanIntegrand M p m ν k)
      (Measure.pi fun _ ↦ volume) := hf_int.neg_part.congr (Filter.Eventually.of_forall fun k ↦ by
    dsimp only [fNeg]
    rw [max_mul_of_nonneg (-f k) 0 (feynmanIntegrand_nonneg M p m ν k), zero_mul, neg_mul])
  obtain ⟨hEqP, hIntP, hAEP⟩ := feynmanIntegral_eq_gamma_simplex_gaussian_of_nonneg D hE M p m ν
    hD hν hω₀ hL hV hfPos_meas (fun _ ↦ le_max_right _ _) hfPos_int
  obtain ⟨hEqN, hIntN, hAEN⟩ := feynmanIntegral_eq_gamma_simplex_gaussian_of_nonneg D hE M p m ν
    hD hν hω₀ hL hV hfNeg_meas (fun _ ↦ le_max_right _ _) hfNeg_int
  simp_rw [← simplexWeight_def, ← simplexLoopMom_def]
  rw [show feynmanIntegral D M p m ν f =
      feynmanIntegral D M p m ν fPos - feynmanIntegral D M p m ν fNeg by
    rw [feynmanIntegral_def, feynmanIntegral_def, feynmanIntegral_def, ← mul_sub,
      ← integral_sub hfPos_int hfNeg_int]; congr 2; ext k; rw [← sub_mul, hf_decomp k],
    hEqP, hEqN, ← mul_sub, ← integral_sub hIntP hIntN]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hAEP, hAEN] with lam ⟨hIntPy, hAEPq⟩ ⟨hIntNy, hAENq⟩
  rw [← integral_sub hIntPy hIntNy]; refine integral_congr_ae ?_
  filter_upwards [hAEPq, hAENq] with y hIntPq hIntNq
  rw [← mul_sub, ← integral_sub hIntPq hIntNq]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ hf_decomp _)

end FullIntegralRepresentation

end Papers.arxiv_2504_09613
