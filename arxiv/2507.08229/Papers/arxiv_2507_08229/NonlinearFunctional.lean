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

public import Papers.arxiv_2507_08229.SpectrumSupercritical

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Euler–Lagrange Functional and Critical-Point Equivalence (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes the nonlinear energy functional setup of
Section 4 of `arXiv:2507.08229v1`:
* Primitives `primitiveF` ($F(x,u) = \int_0^u f(x,s)\,ds$) and `primitiveG`
  ($G(x,u) = \int_0^u g(x,s)\,ds$), with continuity on $\overline{\Omega} \times \mathbb{R}$,
  pointwise derivatives, and Nemytskii Sobolev integrability under `(C3)`–`(C5)`.
* Strict subcritical witness exponents `exists_strict_subcritical_interior_exp` and
  `exists_strict_subcritical_boundary_exp` lifting `(C4)` and `(C5)` to strict power exponents
  $m_1, m_2 > 1$.
* The nonlinear Euler–Lagrange energy functional `nonlinearFunctional` (Eq. (57),
  `Manuscript.tex:770`) on $W = W^{1,\max\{p,q\}}(\Omega)$ and its bundled Fréchet derivative
  `nonlinearFunctionalFDeriv` (Eq. (58), `Manuscript.tex:774`).
* `hasFDerivAt_nonlinearFunctional`, `contDiff_nonlinearFunctional`, and the critical-point
  characterization `isWeakSolution_iff_fderiv_eq_zero` (Definition 1, `Manuscript.tex:132`).

## Main declarations

* `primitiveF`, `primitiveF_def`, `primitiveG`, `primitiveG_def`.
* `exists_strict_subcritical_interior_exp`, `exists_strict_subcritical_boundary_exp`.
* `hasDerivAt_primitiveF_of_condC3`, `hasDerivAt_primitiveG_of_condC3`,
  `continuous_primitiveF_on_closure`, `continuous_primitiveG_on_closure`,
  `integrable_primitiveF_value`, `integrable_primitiveG_traceLq`.
* `nonlinearFunctional`, `nonlinearFunctional_def`, `nonlinearFunctionalFDeriv`,
  `nonlinearFunctionalFDeriv_apply`.
* `hasFDerivAt_nonlinearFunctional`, `contDiff_nonlinearFunctional`,
  `isWeakSolution_iff_fderiv_eq_zero`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`), lines 132–138 and 769–788
(Definition 1 and Eqs. (57)–(58)).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2507_08229

/-! ### 1. Primitives `F, G`, Subcritical Witness Exponents, and `C^1` Regularity -/

section NonlinearFunctional

/-- Interior primitive `F(x, u) = \int_0^u f(x, s)\,ds` (Theorem 2, `Manuscript.tex:201`). -/
@[nolint defsWithUnderscore]
def primitiveF {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, f x s

/-- Definitional unfolding of `primitiveF`. -/
theorem primitiveF_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) :
    primitiveF f x u = ∫ s in (0 : ℝ)..u, f x s := by rfl

/-- Zero value of `primitiveF` at `u = 0`. -/
@[simp]
theorem primitiveF_zero {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    primitiveF f x 0 = 0 := by
  rw [primitiveF_def, intervalIntegral.integral_same]

/-- Boundary primitive `G(x, u) = \int_0^u g(x, s)\,ds` (Theorem 2, `Manuscript.tex:201`). -/
@[nolint defsWithUnderscore]
def primitiveG {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, g x s

/-- Definitional unfolding of `primitiveG`. -/
theorem primitiveG_def {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) :
    primitiveG g x u = ∫ s in (0 : ℝ)..u, g x s := by rfl

/-- Zero value of `primitiveG` at `u = 0`. -/
@[simp]
theorem primitiveG_zero {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    primitiveG g x 0 = 0 := by
  rw [primitiveG_def, intervalIntegral.integral_same]

private lemma hasDerivAt_primitive_of_continuous {h : ℝ → ℝ} (hh : Continuous h) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, h s) (h u) u := by
  have hint : IntervalIntegrable h volume 0 u := hh.intervalIntegrable 0 u
  have hmeas : StronglyMeasurableAtFilter h (𝓝 u) volume := hh.stronglyMeasurableAtFilter _ _
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hh.continuousAt

/-- Pointwise derivative `d/du F(x, u) = f(x, u)` for `x ∈ closure Ω` under `(C3)`. -/
theorem hasDerivAt_primitiveF_of_condC3 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc3 : CondC3 Ω f g) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) (u : ℝ) :
    HasDerivAt (primitiveF f x) (f x u) u :=
  hasDerivAt_primitive_of_continuous
    ((condC3_iff Ω f g).mp hc3 |>.1.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hx, mem_univ t⟩) u

/-- Pointwise derivative `d/du G(x, u) = g(x, u)` for `x ∈ closure Ω` under `(C3)`. -/
theorem hasDerivAt_primitiveG_of_condC3 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc3 : CondC3 Ω f g) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) (u : ℝ) :
    HasDerivAt (primitiveG g x) (g x u) u :=
  hasDerivAt_primitive_of_continuous
    ((condC3_iff Ω f g).mp hc3 |>.2.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hx, mem_univ t⟩) u

/-- Joint continuity of `F(x, u)` on `closure Ω × ℝ` under `(C3)`. -/
theorem continuous_primitiveF_on_closure {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc3 : CondC3 Ω f g) :
    ContinuousOn (Function.uncurry (primitiveF f))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) := by
  have hf_cont := (condC3_iff Ω f g).mp hc3 |>.1
  have h1 : Function.uncurry (primitiveF f) =
      fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ p.2 * ∫ y in (0 : ℝ)..1, f p.1 (p.2 * y) := by
    ext ⟨x, t⟩
    dsimp only [Function.uncurry_apply_pair]
    rw [primitiveF_def]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h := intervalIntegral.integral_comp_mul_left (f x) ht (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at h
      calc ∫ s in (0 : ℝ)..t, f x s
          = t * (t⁻¹ * ∫ s in (0 : ℝ)..t, f x s) := by
            rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
        _ = t * ∫ y in (0 : ℝ)..1, f x (t * y) := by rw [h]
  rw [h1]
  refine continuousOn_snd.mul ?_
  have hparam : Continuous (fun p : closure (Ω : Set (EuclideanSpace ℝ (Fin N))) × ℝ ↦
      ∫ y in (0 : ℝ)..1, f p.1.1 (p.2 * y)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : closure (Ω : Set (EuclideanSpace ℝ (Fin N))) × ℝ) (y : ℝ) ↦
        f p.1.1 (p.2 * y)) ?_ 0 1
    exact hf_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst.fst).prodMk
        (continuous_fst.snd.mul continuous_snd))
      fun q ↦ ⟨q.1.1.2, mem_univ _⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hcomp : (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ (univ : Set ℝ)).domRestrict
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ∫ y in (0 : ℝ)..1, f p.1 (p.2 * y)) =
      (fun q : closure (Ω : Set (EuclideanSpace ℝ (Fin N))) × ℝ ↦
        ∫ y in (0 : ℝ)..1, f q.1.1 (q.2 * y)) ∘
      fun p : (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ (univ : Set ℝ)) ↦
        (⟨p.1.1, p.2.1⟩, p.1.2) := by
    ext ⟨⟨_, _⟩, _, _⟩; rfl
  rw [hcomp]
  exact hparam.comp ((continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd)

/-- Joint continuity of `G(x, u)` on `closure Ω × ℝ` under `(C3)`. -/
theorem continuous_primitiveG_on_closure {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc3 : CondC3 Ω f g) :
    ContinuousOn (Function.uncurry (primitiveG g))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) := by
  rcases (condC3_iff Ω f g).mp hc3 with ⟨hf, hg⟩
  exact continuous_primitiveF_on_closure ((condC3_iff Ω g f).mpr ⟨hg, hf⟩)

/-- Existence of a strict subcritical interior target exponent `m₁ > 1` with `s₁ ≤ m₁.toReal - 1`
from `SubcriticalInteriorExponent N r s₁`. -/
theorem exists_strict_subcritical_interior_exp {N : ℕ} {r : ℝ≥0∞} {s₁ : ℝ}
    (hN : 2 ≤ N) (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (hs₁ : SubcriticalInteriorExponent N r s₁) :
    ∃ m₁ : ℝ≥0∞, 1 < m₁ ∧ m₁ ≠ ⊤ ∧ s₁ ≤ m₁.toReal - 1 ∧
      r⁻¹ < m₁⁻¹ + (N : ℝ≥0∞)⁻¹ := by
  rcases (subcriticalInteriorExponent_iff N r s₁).mp hs₁ with ⟨hs₁_nn, hs₁_lt⟩
  have hr_gt : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr1
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_gt
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rcases lt_or_ge r.toReal N with hrN | hNr
  · have hcrit_gt : 0 < r.toReal * N / (N - r.toReal) - 1 := by
      have hsub_pos : 0 < (N : ℝ) - r.toReal := sub_pos.mpr hrN
      have h1 : (N : ℝ) - r.toReal < r.toReal * N := by nlinarith
      exact sub_pos.mpr ((one_lt_div hsub_pos).mpr h1)
    let u₁ : ℝ := (s₁ + (r.toReal * N / (N - r.toReal) - 1)) / 2
    have hu₁_pos : 0 < u₁ := by dsimp only [u₁]; linarith [hs₁_lt hrN]
    have hu₁_ge : s₁ ≤ u₁ := by dsimp only [u₁]; linarith [hs₁_lt hrN]
    have hu₁_sub : SubcriticalInteriorExponent N r u₁ := by
      rw [subcriticalInteriorExponent_iff]
      refine ⟨hu₁_pos.le, fun _ ↦ ?_⟩
      dsimp only [u₁]; linarith [hs₁_lt hrN]
    refine ⟨ENNReal.ofReal (u₁ + 1), ?_, ENNReal.ofReal_ne_top, ?_,
      ennreal_subcritical_of_interior hN hr1 hr_top hu₁_sub⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    · rw [ENNReal.toReal_ofReal (by linarith)]
      linarith
  · have hu₁_sub : SubcriticalInteriorExponent N r (s₁ + 1) := by
      rw [subcriticalInteriorExponent_iff]
      exact ⟨by linarith, fun hlt ↦ absurd hlt (not_lt.mpr hNr)⟩
    refine ⟨ENNReal.ofReal ((s₁ + 1) + 1), ?_, ENNReal.ofReal_ne_top, ?_,
      ennreal_subcritical_of_interior hN hr1 hr_top hu₁_sub⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    · rw [ENNReal.toReal_ofReal (by linarith)]
      linarith

/-- Existence of a strict subcritical boundary target exponent `m₂ > 1` with `s₂ ≤ m₂.toReal - 1`
from `SubcriticalBoundaryExponent N r s₂`. -/
theorem exists_strict_subcritical_boundary_exp {N : ℕ} {r : ℝ≥0∞} {s₂ : ℝ}
    (hN : 2 ≤ N) (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (hs₂ : SubcriticalBoundaryExponent N r s₂) :
    ∃ m₂ : ℝ≥0∞, 1 < m₂ ∧ m₂ ≠ ⊤ ∧ s₂ ≤ m₂.toReal - 1 ∧
      (N : ℝ≥0∞) * r⁻¹ < ((N - 1 : ℕ) : ℝ≥0∞) * m₂⁻¹ + 1 := by
  rcases (subcriticalBoundaryExponent_iff N r s₂).mp hs₂ with ⟨hs₂_nn, hs₂_lt⟩
  have hr_gt : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr1
  have hN1_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    exact_mod_cast this
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases lt_or_ge r.toReal N with hrN | hNr
  · have hcrit_gt : 0 < r.toReal * (N - 1 : ℕ) / (N - r.toReal) - 1 := by
      have hsub_pos : 0 < (N : ℝ) - r.toReal := sub_pos.mpr hrN
      have h1 : (N : ℝ) - r.toReal < r.toReal * (N - 1 : ℕ) := by
        rw [hcast]
        have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith
      exact sub_pos.mpr ((one_lt_div hsub_pos).mpr h1)
    let u₂ : ℝ := (s₂ + (r.toReal * (N - 1 : ℕ) / (N - r.toReal) - 1)) / 2
    have hu₂_pos : 0 < u₂ := by dsimp only [u₂]; linarith [hs₂_lt hrN]
    have hu₂_ge : s₂ ≤ u₂ := by dsimp only [u₂]; linarith [hs₂_lt hrN]
    have hu₂_sub : SubcriticalBoundaryExponent N r u₂ := by
      rw [subcriticalBoundaryExponent_iff]
      refine ⟨hu₂_pos.le, fun _ ↦ ?_⟩
      dsimp only [u₂]; linarith [hs₂_lt hrN]
    refine ⟨ENNReal.ofReal (u₂ + 1), ?_, ENNReal.ofReal_ne_top, ?_,
      ennreal_subcritical_of_boundary hN hr1 hr_top hu₂_sub⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    · rw [ENNReal.toReal_ofReal (by linarith)]
      linarith
  · have hu₂_sub : SubcriticalBoundaryExponent N r (s₂ + 1) := by
      rw [subcriticalBoundaryExponent_iff]
      exact ⟨by linarith, fun hlt ↦ absurd hlt (not_lt.mpr hNr)⟩
    refine ⟨ENNReal.ofReal ((s₂ + 1) + 1), ?_, ENNReal.ofReal_ne_top, ?_,
      ennreal_subcritical_of_boundary hN hr1 hr_top hu₂_sub⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    · rw [ENNReal.toReal_ofReal (by linarith)]
      linarith

/-- Integrability of `x ↦ F(x, u(x))` on `Ω` for `u ∈ W^{1,max p q}(Ω)` under `(C3)` and `(C4)`. -/
theorem integrable_primitiveF_value {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ : ℝ} (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f)
    (u : W1p volume Ω (max p q)) :
    Integrable (fun x ↦ primitiveF f x (W1p.value u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rcases condC4_iff Ω (max p q) a₁ a₂ s₁ f |>.mp hc4 with ⟨_, ha₂_pos, hs₁, hf_bd⟩
  have hf_c := (condC3_iff Ω f g).mp hc3 |>.1
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  have hs₁_nn : 0 ≤ s₁ := (subcriticalInteriorExponent_iff N (max p q) s₁).mp hs₁ |>.1
  have hF_deriv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, HasDerivAt (primitiveF f x) (f x s) s :=
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx s ↦
      hasDerivAt_primitiveF_of_condC3 hc3 (subset_closure hx) s
  have hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun s ↦
    (hf_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨subset_closure hx, mem_univ s⟩).aestronglyMeasurable Ω.isOpen.measurableSet
  have hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      Continuous (f x) :=
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
      hf_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨subset_closure hx, mem_univ s⟩
  have hF0 : Integrable (fun x ↦ primitiveF f x 0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    simp only [primitiveF_zero]; exact integrable_zero _ _ _
  obtain ⟨m₁, hm₁_gt, hm₁_top, hexp_ge, hsub₁⟩ :=
    exists_strict_subcritical_interior_exp hN hmax1 hmax_top hs₁
  let _ : Fact (1 ≤ m₁) := ⟨hm₁_gt.le⟩
  have hbd_m1 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, |f x s| ≤ (a₁ + a₂) + a₂ * |s| ^ (m₁.toReal - 1) :=
    hf_bd.mono fun x hx s ↦ by
      have h1 := hx s
      rcases le_total |s| 1 with hs_le1 | hs_ge1
      · have hpow_le : |s| ^ s₁ ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs_le1 hs₁_nn
        nlinarith [Real.rpow_nonneg (abs_nonneg s) (m₁.toReal - 1)]
      · have hpow_le : |s| ^ s₁ ≤ |s| ^ (m₁.toReal - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_ge
        nlinarith
  exact (integrable_nemytskii_primitive hm₁_gt hm₁_top hF_deriv hf_meas hf_cont hF0
    (memLp_const (a₁ + a₂)) ha₂_pos.le hbd_m1
    (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁ u)).congr
    ((euclideanSubcriticalValueL_ae_eq hΩ hmax_top hm₁_top hsub₁ u).mono fun x hx ↦ by
      dsimp only; rw [hx])

/-- Integrability of `x ↦ G(x, u(x))` on `∂Ω` for `u ∈ W^{1,max p q}(Ω)` under `(C3)` and `(C5)`. -/
theorem integrable_primitiveG_traceLq {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {b₁ b₂ s₂ : ℝ} (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    (u : W1p volume Ω (max p q)) :
    Integrable (fun x ↦ primitiveG g x (traceLq hΩ p q hq_top u x))
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rcases condC5_iff Ω (max p q) b₁ b₂ s₂ g |>.mp hc5 with ⟨_, hb₂_pos, hs₂, _⟩
  have hg_c := (condC3_iff Ω f g).mp hc3 |>.2
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ⟨?_⟩
    have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
    rwa [euclideanSurfaceMeasure_univ]
  have hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  have hs₂_nn : 0 ≤ s₂ := (subcriticalBoundaryExponent_iff N (max p q) s₂).mp hs₂ |>.1
  have hg_bd := ae_abs_g_le_surface_of_condC3_condC5 hc3 hc5
  have hG_deriv : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, HasDerivAt (primitiveG g x) (g x s) s := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx s ↦
      hasDerivAt_primitiveG_of_condC3 hc3 (frontier_subset_closure hx) s
  have hg_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ g x s)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun s ↦ by
    rw [euclideanSurfaceMeasure_def]
    exact (hg_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨frontier_subset_closure hx, mem_univ s⟩).aestronglyMeasurable
      isClosed_frontier.measurableSet
  have hg_cont : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      Continuous (g x) := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦
      hg_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨frontier_subset_closure hx, mem_univ s⟩
  have hG0 : Integrable (fun x ↦ primitiveG g x 0)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    simp only [primitiveG_zero]; exact integrable_zero _ _ _
  obtain ⟨m₂, hm₂_gt, hm₂_top, hexp_ge, hsub₂⟩ :=
    exists_strict_subcritical_boundary_exp hN hmax1 hmax_top hs₂
  let _ : Fact (1 ≤ m₂) := ⟨hm₂_gt.le⟩
  have hbd_m2 : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, |g x s| ≤ (b₁ + b₂) + b₂ * |s| ^ (m₂.toReal - 1) :=
    hg_bd.mono fun x hx s ↦ by
      have h1 := hx s
      rcases le_total |s| 1 with hs_le1 | hs_ge1
      · have hpow_le : |s| ^ s₂ ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs_le1 hs₂_nn
        nlinarith [Real.rpow_nonneg (abs_nonneg s) (m₂.toReal - 1)]
      · have hpow_le : |s| ^ s₂ ≤ |s| ^ (m₂.toReal - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_ge
        nlinarith
  have hae_tr := (euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp hΩ hmax1 hmax_top
    hm₂_top hsub₂ u).trans (traceLq_ae_eq_frontierTraceLp hΩ hp_top hq_top u).symm
  exact (integrable_nemytskii_primitive hm₂_gt hm₂_top hG_deriv hg_meas hg_cont hG0
    (memLp_const (b₁ + b₂)) hb₂_pos.le hbd_m2
    (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂ u)).congr
    (hae_tr.mono fun x hx ↦ by dsimp only; rw [hx])

/-- The nonlinear Euler–Lagrange energy functional
`J(u) = \frac{1}{p}\|u\|_{c_1,p}^p + \frac{1}{q}\|u\|_{c_2,q}^q
  - \int_\Omega F(x,u) - \int_{\partial\Omega} G(x,u)`
from Eq. (57) (`Manuscript.tex:770`). -/
@[nolint defsWithUnderscore]
def nonlinearFunctional {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) : ℝ :=
  (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
    (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) -
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value u x)) -
    ∫ x, primitiveG g x (traceLq hΩ p q hq_top u x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))

/-- Definitional unfolding of `nonlinearFunctional`. -/
theorem nonlinearFunctional_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    nonlinearFunctional hΩ c₁ c₂ f g p q hq_top u =
      (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value u x)) -
        ∫ x, primitiveG g x (traceLq hΩ p q hq_top u x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

private structure InteriorNemytskiiSpec {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ max p q)] where
  fderivMap : W1p volume Ω (max p q) → W1p volume Ω (max p q) →L[ℝ] ℝ
  contDiff_int : ContDiff ℝ 1 (fun u : W1p volume Ω (max p q) ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value u x))
  hasFDerivAt_int : ∀ u, HasFDerivAt (fun v : W1p volume Ω (max p q) ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value v x))
    (fderivMap u) u
  fderivMap_apply : ∀ u φ, fderivMap u φ =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x (W1p.value u x) * W1p.value φ x

private noncomputable def interiorNemytskiiData {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ : ℝ} (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) :
    InteriorNemytskiiSpec Ω f p q :=
  let ha₂_pos := (condC4_iff Ω (max p q) a₁ a₂ s₁ f).mp hc4 |>.2.1
  let hs₁ := (condC4_iff Ω (max p q) a₁ a₂ s₁ f).mp hc4 |>.2.2.1
  let hf_bd := (condC4_iff Ω (max p q) a₁ a₂ s₁ f).mp hc4 |>.2.2.2
  let hf_c := (condC3_iff Ω f g).mp hc3 |>.1
  let hs₁_nn : 0 ≤ s₁ := (subcriticalInteriorExponent_iff N (max p q) s₁).mp hs₁ |>.1
  let hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  let hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  let hex := exists_strict_subcritical_interior_exp hN hmax1 hmax_top hs₁
  let m₁ : ℝ≥0∞ := hex.choose
  let hm₁_gt : 1 < m₁ := hex.choose_spec.1
  let hm₁_top : m₁ ≠ ⊤ := hex.choose_spec.2.1
  let hexp_ge : s₁ ≤ m₁.toReal - 1 := hex.choose_spec.2.2.1
  let hsub₁ : (max p q)⁻¹ < m₁⁻¹ + (N : ℝ≥0∞)⁻¹ := hex.choose_spec.2.2.2
  let _ : Fact (1 ≤ m₁) := ⟨hm₁_gt.le⟩
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  let hF_deriv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, HasDerivAt (primitiveF f x) (f x s) s :=
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx s ↦
      hasDerivAt_primitiveF_of_condC3 hc3 (subset_closure hx) s
  let hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun s ↦
    (hf_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨subset_closure hx, mem_univ s⟩).aestronglyMeasurable Ω.isOpen.measurableSet
  let hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      Continuous (f x) :=
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
      hf_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨subset_closure hx, mem_univ s⟩
  let hF0 : Integrable (fun x ↦ primitiveF f x 0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    simp only [primitiveF_zero]; exact integrable_zero _ _ _
  let hbd_m₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, |f x s| ≤ (a₁ + a₂) + a₂ * |s| ^ (m₁.toReal - 1) :=
    hf_bd.mono fun x hx s ↦ by
      have h1 := hx s
      rcases le_total |s| 1 with hs_le1 | hs_ge1
      · have hpow_le : |s| ^ s₁ ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs_le1 hs₁_nn
        nlinarith [Real.rpow_nonneg (abs_nonneg s) (m₁.toReal - 1)]
      · have hpow_le : |s| ^ s₁ ≤ |s| ^ (m₁.toReal - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_ge
        nlinarith
  let hcongr : (fun u : W1p volume Ω (max p q) ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value u x)) =
      fun u ↦ integralNemytskii (primitiveF f)
        (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁ u) := funext fun u ↦ by
    rw [integralNemytskii_def]
    refine integral_congr_ae ?_
    filter_upwards [euclideanSubcriticalValueL_ae_eq hΩ hmax_top hm₁_top hsub₁ u] with x hx
    rw [hx]
  { fderivMap := fun u ↦
      (integralNemytskiiFDeriv hm₁_gt hm₁_top f hf_meas hf_cont
        (memLp_const (a₁ + a₂)) ha₂_pos.le hbd_m₁
        (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁ u)).comp
        (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁)
    contDiff_int := by
      rw [hcongr]
      exact (contDiff_integralNemytskii hm₁_gt hm₁_top hF_deriv hf_meas hf_cont
        hF0 (memLp_const (a₁ + a₂)) ha₂_pos.le hbd_m₁).comp
        (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁).contDiff
    hasFDerivAt_int := fun u ↦ by
      rw [hcongr]
      exact (hasFDerivAt_integralNemytskii hm₁_gt hm₁_top hF_deriv hf_meas hf_cont
        hF0 (memLp_const (a₁ + a₂)) ha₂_pos.le hbd_m₁
        (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁ u)).comp u
        (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁).hasFDerivAt
    fderivMap_apply := fun u φ ↦ by
      rw [ContinuousLinearMap.comp_apply, integralNemytskiiFDeriv_apply]
      refine integral_congr_ae ?_
      filter_upwards [euclideanSubcriticalValueL_ae_eq hΩ hmax_top hm₁_top hsub₁ u,
        euclideanSubcriticalValueL_ae_eq hΩ hmax_top hm₁_top hsub₁ φ] with x hu hφ
      rw [hu, hφ] }

private structure BoundaryNemytskiiSpec {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) where
  fderivMap : W1p volume Ω (max p q) → W1p volume Ω (max p q) →L[ℝ] ℝ
  contDiff_bdry : ContDiff ℝ 1 (fun u : W1p volume Ω (max p q) ↦
    ∫ x, primitiveG g x (traceLq hΩ p q hq_top u x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))
  hasFDerivAt_bdry : ∀ u, HasFDerivAt (fun v : W1p volume Ω (max p q) ↦
    ∫ x, primitiveG g x (traceLq hΩ p q hq_top v x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (fderivMap u) u
  fderivMap_apply : ∀ u φ, fderivMap u φ =
    ∫ x, g x (traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top φ x
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))

private noncomputable def boundaryNemytskiiData {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {b₁ b₂ s₂ : ℝ} (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g) :
    BoundaryNemytskiiSpec hΩ g p q hq_top :=
  let hb₂_pos := (condC5_iff Ω (max p q) b₁ b₂ s₂ g).mp hc5 |>.2.1
  let hs₂ := (condC5_iff Ω (max p q) b₁ b₂ s₂ g).mp hc5 |>.2.2.1
  let hg_c := (condC3_iff Ω f g).mp hc3 |>.2
  let hs₂_nn : 0 ≤ s₂ := (subcriticalBoundaryExponent_iff N (max p q) s₂).mp hs₂ |>.1
  let hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  let hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  let hex := exists_strict_subcritical_boundary_exp hN hmax1 hmax_top hs₂
  let m₂ : ℝ≥0∞ := hex.choose
  let hm₂_gt : 1 < m₂ := hex.choose_spec.1
  let hm₂_top : m₂ ≠ ⊤ := hex.choose_spec.2.1
  let hexp_ge : s₂ ≤ m₂.toReal - 1 := hex.choose_spec.2.2.1
  let hsub₂ : (N : ℝ≥0∞) * (max p q)⁻¹ < ((N - 1 : ℕ) : ℝ≥0∞) * m₂⁻¹ + 1 :=
    hex.choose_spec.2.2.2
  let _ : Fact (1 ≤ m₂) := ⟨hm₂_gt.le⟩
  let _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ⟨?_⟩
    have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
    rwa [euclideanSurfaceMeasure_univ]
  let hg_bd_surf := ae_abs_g_le_surface_of_condC3_condC5 hc3 hc5
  let hG_deriv : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, HasDerivAt (primitiveG g x) (g x s) s := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx s ↦
      hasDerivAt_primitiveG_of_condC3 hc3 (frontier_subset_closure hx) s
  let hg_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ g x s)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun s ↦ by
    rw [euclideanSurfaceMeasure_def]
    exact (hg_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨frontier_subset_closure hx, mem_univ s⟩).aestronglyMeasurable
      isClosed_frontier.measurableSet
  let hg_cont : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      Continuous (g x) := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦
      hg_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨frontier_subset_closure hx, mem_univ s⟩
  let hG0 : Integrable (fun x ↦ primitiveG g x 0)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    simp only [primitiveG_zero]; exact integrable_zero _ _ _
  let hbd_m₂ : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, |g x s| ≤ (b₁ + b₂) + b₂ * |s| ^ (m₂.toReal - 1) :=
    hg_bd_surf.mono fun x hx s ↦ by
      have h1 := hx s
      rcases le_total |s| 1 with hs_le1 | hs_ge1
      · have hpow_le : |s| ^ s₂ ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs_le1 hs₂_nn
        nlinarith [Real.rpow_nonneg (abs_nonneg s) (m₂.toReal - 1)]
      · have hpow_le : |s| ^ s₂ ≤ |s| ^ (m₂.toReal - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_ge
        nlinarith
  let hae_eq : ∀ u : W1p volume Ω (max p q),
      euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂ u =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        traceLq hΩ p q hq_top u := fun u ↦
    (euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp hΩ hmax1 hmax_top hm₂_top hsub₂
      u).trans (traceLq_ae_eq_frontierTraceLp hΩ hp_top hq_top u).symm
  let hcongr : (fun u : W1p volume Ω (max p q) ↦
      ∫ x, primitiveG g x (traceLq hΩ p q hq_top u x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) =
      fun u ↦ integralNemytskii (primitiveG g)
        (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂ u) := funext fun u ↦ by
    rw [integralNemytskii_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_eq u] with x hx
    rw [hx]
  { fderivMap := fun u ↦
      (integralNemytskiiFDeriv hm₂_gt hm₂_top g hg_meas hg_cont
        (memLp_const (b₁ + b₂)) hb₂_pos.le hbd_m₂
        (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂ u)).comp
        (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂)
    contDiff_bdry := by
      rw [hcongr]
      exact (contDiff_integralNemytskii hm₂_gt hm₂_top hG_deriv hg_meas hg_cont
        hG0 (memLp_const (b₁ + b₂)) hb₂_pos.le hbd_m₂).comp
        (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂).contDiff
    hasFDerivAt_bdry := fun u ↦ by
      rw [hcongr]
      exact (hasFDerivAt_integralNemytskii hm₂_gt hm₂_top hG_deriv hg_meas hg_cont
        hG0 (memLp_const (b₁ + b₂)) hb₂_pos.le hbd_m₂
        (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂ u)).comp u
        (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂).hasFDerivAt
    fderivMap_apply := fun u φ ↦ by
      rw [ContinuousLinearMap.comp_apply, integralNemytskiiFDeriv_apply]
      refine integral_congr_ae ?_
      filter_upwards [hae_eq u, hae_eq φ] with x hu hφ
      rw [hu, hφ] }

/-- Bundled Fréchet derivative `J'(u) \in W^*` (Eq. (58), `Manuscript.tex:774`)
of `nonlinearFunctional`. -/
@[nolint defsWithUnderscore]
def nonlinearFunctionalFDeriv {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    (u : W1p volume Ω (max p q)) : W1p volume Ω (max p q) →L[ℝ] ℝ :=
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  (((pLaplacePairingL hp1 hp_top (toW1p hΩ p q u) +
      ((weightedLpPowerFDeriv hp1 hp_top hc₁.aestronglyMeasurable
        (memLp_top_ae_abs_le hc₁) (W1p.valueL (toW1p hΩ p q u))).comp W1p.valueL)).comp
      (toW1p hΩ p q)) +
    ((pLaplacePairingL hq1 hq_top (toW1q hΩ p q u) +
      ((weightedLpPowerFDeriv hq1 hq_top hc₂.aestronglyMeasurable
        (memLp_top_ae_abs_le hc₂) (W1p.valueL (toW1q hΩ p q u))).comp W1p.valueL)).comp
      (toW1q hΩ p q))) -
    ((interiorNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc4).fderivMap u +
      (boundaryNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc5).fderivMap u)

/-- Evaluation formula `\langle J'(u), \varphi \rangle = B(u, \varphi)
  - \int_\Omega f(x,u)\varphi - \int_{\partial\Omega} g(x,u)\varphi`
(Eq. (58), `Manuscript.tex:774`). -/
theorem nonlinearFunctionalFDeriv_apply {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    (u φ : W1p volume Ω (max p q)) :
    nonlinearFunctionalFDeriv hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 u φ =
      weakFormB hΩ c₁ c₂ p q u φ -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x (W1p.value u x) * W1p.value φ x) -
        ∫ x, g x (traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top φ x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  simp only [nonlinearFunctionalFDeriv, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    pLaplacePairingL_apply, weightedLpPowerFDeriv_apply, W1p.valueL_apply,
    (interiorNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc4).fderivMap_apply,
    (boundaryNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc5).fderivMap_apply, weakFormB_def]
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₁ x * (|W1p.value (toW1p hΩ p q u) x| ^ (p.toReal - 2) *
        W1p.value (toW1p hΩ p q u) x) * W1p.value (toW1p hΩ p q φ) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c₁ x * (|W1p.value u x| ^ (p.toReal - 2) * W1p.value u x) * W1p.value φ x := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1p_ae hΩ p q u, value_toW1p_ae hΩ p q φ] with x hu hφ
    rw [hu, hφ]
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₂ x * (|W1p.value (toW1q hΩ p q u) x| ^ (q.toReal - 2) *
        W1p.value (toW1q hΩ p q u) x) * W1p.value (toW1q hΩ p q φ) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c₂ x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value φ x := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1q_ae hΩ p q u, value_toW1q_ae hΩ p q φ] with x hu hφ
    rw [hu, hφ]
  linarith [h1, h2]

/-- Fréchet differentiability of `nonlinearFunctional`. -/
theorem hasFDerivAt_nonlinearFunctional {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    (u : W1p volume Ω (max p q)) :
    HasFDerivAt (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top)
      (nonlinearFunctionalFDeriv hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 u) u := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hd1 := ((hasFDerivAt_weightedEnergy_w1p Ω hc₁ hp1 hp_top (toW1p hΩ p q u)).comp
    u (toW1p hΩ p q).hasFDerivAt).const_mul (1 / p.toReal)
  have hd2 := ((hasFDerivAt_weightedEnergy_w1p Ω hc₂ hq1 hq_top (toW1q hΩ p q u)).comp
    u (toW1q hΩ p q).hasFDerivAt).const_mul (1 / q.toReal)
  have hdF := (interiorNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc4).hasFDerivAt_int u
  have hdG := (boundaryNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc5).hasFDerivAt_bdry u
  refine ((hd1.add hd2).sub (hdF.add hdG)).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ by
      rw [nonlinearFunctional_def]
      dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
      ring)
    |>.congr_fderiv ?_
  ext φ
  simp only [nonlinearFunctionalFDeriv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  let A₁ : ℝ := pLaplacePairingL hp1 hp_top (toW1p hΩ p q u) (toW1p hΩ p q φ) +
    weightedLpPowerFDeriv hp1 hp_top hc₁.aestronglyMeasurable (memLp_top_ae_abs_le hc₁)
      (W1p.valueL (toW1p hΩ p q u)) (W1p.valueL (toW1p hΩ p q φ))
  let A₂ : ℝ := pLaplacePairingL hq1 hq_top (toW1q hΩ p q u) (toW1q hΩ p q φ) +
    weightedLpPowerFDeriv hq1 hq_top hc₂.aestronglyMeasurable (memLp_top_ae_abs_le hc₂)
      (W1p.valueL (toW1q hΩ p q u)) (W1p.valueL (toW1q hΩ p q φ))
  let F' : ℝ := (interiorNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc4).fderivMap u φ
  let G' : ℝ := (boundaryNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc5).fderivMap u φ
  change (1 / p.toReal) * (p.toReal * A₁) + (1 / q.toReal) * (q.toReal * A₂) - (F' + G') =
    (A₁ + A₂) - (F' + G')
  field_simp [hp_pos.ne', hq_pos.ne']

/-- `C^1` Fréchet regularity of `nonlinearFunctional`. -/
theorem contDiff_nonlinearFunctional {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g) :
    ContDiff ℝ 1 (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) := by
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have heq_fun : nonlinearFunctional hΩ c₁ c₂ f g p q hq_top =
      fun v : W1p volume Ω (max p q) ↦
        (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q v) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q v) -
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value v x)) +
          ∫ x, primitiveG g x (traceLq hΩ p q hq_top v x)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    funext fun v ↦ by rw [nonlinearFunctional_def]; ring
  rw [heq_fun]
  have hc_d1 := ((contDiff_weightedEnergy_w1p Ω hc₁ hp1 hp_top).comp
    (toW1p hΩ p q).contDiff).const_smul (1 / p.toReal)
  have hc_d2 := ((contDiff_weightedEnergy_w1p Ω hc₂ hq1 hq_top).comp
    (toW1q hΩ p q).contDiff).const_smul (1 / q.toReal)
  have hc_F := (interiorNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc4).contDiff_int
  have hc_G := (boundaryNemytskiiData hN hΩ hc3 hp1 hp_top hq_top hc5).contDiff_bdry
  exact (hc_d1.add hc_d2).sub (hc_F.add hc_G)

/-- Critical points of `nonlinearFunctional` coincide with weak solutions of `(1)`
(Definition 1, `Manuscript.tex:132`). -/
theorem isWeakSolution_iff_fderiv_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    (u : W1p volume Ω (max p q)) :
    IsWeakSolution hΩ c₁ c₂ f g p q hq_top u ↔
      fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) u = 0 := by
  refine ⟨fun hsol ↦ ?_, fun hf0 ↦ ?_⟩
  · have hweak := (isWeakSolution_def hΩ c₁ c₂ f g p q hq_top u).mp hsol
    rw [(hasFDerivAt_nonlinearFunctional hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 u).fderiv]
    ext φ
    rw [nonlinearFunctionalFDeriv_apply hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 u φ,
      zero_apply, hweak φ]
    ring
  · refine (isWeakSolution_def hΩ c₁ c₂ f g p q hq_top u).mpr fun φ ↦ ?_
    have h0 := congrArg (fun L : W1p volume Ω (max p q) →L[ℝ] ℝ ↦ L φ) hf0
    have hf :=
      (hasFDerivAt_nonlinearFunctional hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 u).fderiv
    have h1 := nonlinearFunctionalFDeriv_apply hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 u φ
    rw [hf, zero_apply] at h0
    linarith only [h0, h1]

end NonlinearFunctional

end Papers.arxiv_2507_08229
