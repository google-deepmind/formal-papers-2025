module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14172.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weight Function Properties, Poissonian Averages, and Log-Ratio Density Asymptotics

This module formalizes Section 2 (Eqs. 1–4) and Section 3 (Eqs. 11–15) of
`average-ratio.tex` (`arXiv:2508.14172v2`):

* Algebraic properties of $q = \ln(1 + r)$ (`weightedSpacingRatio_eq_log_add_sub_log`,
  `weightedSpacingRatio_scale_invariant`, `weightedSpacingRatio_pos`, Eqs. 1–2).
* Derivation of `expectedWeightedRatioFromSpacingDensities P₁ P₄` from the joint two-spacing
  density $P_{12}(s_1, s_2)$ and its reduction via $s = 2u$
  (`expectedWeightedRatio_of_jointSpacingDensity`, `expectedWeightedRatioFromSpacingDensities_eq`,
  Eqs. 3–4).
* Unit normalizations of the Erlang spacing densities $P_{P,n}(s)$, Poissonian ratio density
  $P_P(r)$, Poissonian log-ratio density $P_P(q)$, and Wigner surmise-inspired log-ratio density
  $P_{W,\beta}(q)$ (`erlangSpacingDensity_integral_eq_one`, `poissonRatioDensity_integral_eq_one`,
  `poissonLogRatioDensity_integral_eq_one`, `wignerLogRatioDensity_integral_eq_one`, Eqs. 11,
  14–15).
* Exact Poissonian average $\langle q \rangle_P = 1$ via both spacing and ratio densities
  (`expectedWeightedRatio_poisson_spacing`, `expectedWeightedRatio_poisson_ratio`, Eqs. 12–13).
* Change of variables $r = e^q - 1$ (`wignerLogRatioDensity_change_of_variables`,
  `poissonLogRatioDensity_change_of_variables`) and small-$q$ / large-$q$ asymptotic scalings of
  $P_{W,\beta}(q)$ (`wignerLogRatioDensity_asymptotics_zero`,
  `wignerLogRatioDensity_asymptotics_atTop`, Eq. 14).
-/

public section

namespace Papers.arxiv_2508_14172

open Filter MeasureTheory Set Topology

/-! ### Weight Function Properties and Orthogonal Spacing Representation -/

/-- Logarithmic decomposition $q = \ln(s_1 + s_2) - \ln(s_1)$ of the weighted ratio of two
positive consecutive level spacings. -/
theorem weightedSpacingRatio_eq_log_add_sub_log {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    weightedSpacingRatio s₁ s₂ = Real.log (s₁ + s₂) - Real.log s₁ := by
  rw [weightedSpacingRatio_apply, one_add_div hs₁.ne',
    Real.log_div (add_pos hs₁ hs₂).ne' hs₁.ne']

/-- Scale invariance of the logarithmically weighted spacing ratio under simultaneous nonzero
rescaling $(s_1, s_2) \mapsto (\lambda s_1, \lambda s_2)$. -/
theorem weightedSpacingRatio_scale_invariant {s₁ s₂ lam : ℝ} (hlam : lam ≠ 0) :
    weightedSpacingRatio (lam * s₁) (lam * s₂) = weightedSpacingRatio s₁ s₂ := by
  simp [weightedSpacingRatio_apply, mul_div_mul_left _ _ hlam]

/-- Strict positivity $q > 0$ of the logarithmically weighted spacing ratio for positive
consecutive spacings $s_1, s_2 > 0$. -/
theorem weightedSpacingRatio_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    0 < weightedSpacingRatio s₁ s₂ := by
  rw [weightedSpacingRatio_apply]
  exact Real.log_pos (lt_add_of_pos_right 1 (div_pos hs₂ hs₁))

private def shearAddEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private lemma shearAddEquiv_symm_apply (p : ℝ × ℝ) :
    shearAddEquiv.symm p = (p.1, p.2 - p.1) := rfl

private lemma measurePreserving_shearAddEquiv_symm :
    MeasurePreserving shearAddEquiv.symm (volume.prod volume) (volume.prod volume) := by
  have h := measurePreserving_prod_neg_add (volume : Measure ℝ) (volume : Measure ℝ)
  convert h using 1
  ext p <;> simp [shearAddEquiv_symm_apply, sub_eq_neg_add]

private lemma integral_joint_log_fst {P₁₂ : ℝ × ℝ → ℝ} {P₁ : ℝ → ℝ}
    (h_int_fst : IntegrableOn (fun p : ℝ × ℝ ↦ Real.log p.1 * P₁₂ p) (Ioi 0 ×ˢ Ioi 0))
    (h_marginal : ∀ {s₁ : ℝ}, 0 < s₁ → ∫ s₂ in Ioi (0 : ℝ), P₁₂ (s₁, s₂) = P₁ s₁) :
    IntegrableOn (fun s ↦ P₁ s * Real.log s) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Real.log p.1 * P₁₂ p =
        ∫ s in Ioi (0 : ℝ), P₁ s * Real.log s := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.log p.1 * P₁₂ p)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have h_eq : EqOn (fun s₁ ↦ ∫ s₂ in Ioi (0 : ℝ), Real.log s₁ * P₁₂ (s₁, s₂))
      (fun s₁ ↦ P₁ s₁ * Real.log s₁) (Ioi 0) := fun s₁ hs₁ ↦ by
    dsimp only
    rw [integral_const_mul, h_marginal hs₁, mul_comm]
  refine ⟨IntegrableOn.congr_fun hprod.integral_prod_left h_eq measurableSet_Ioi, ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod]
  exact setIntegral_congr_fun measurableSet_Ioi h_eq

private lemma integral_joint_log_add {P₁₂ : ℝ × ℝ → ℝ} {P₄ : ℝ → ℝ}
    (h_int_sum : IntegrableOn (fun p : ℝ × ℝ ↦ Real.log (p.1 + p.2) * P₁₂ p) (Ioi 0 ×ˢ Ioi 0))
    (h_sum_density : ∀ {s : ℝ}, 0 < s →
      ∫ s₁ in Ioo (0 : ℝ) s, P₁₂ (s₁, s - s₁) = (1 / 2 : ℝ) * P₄ (s / 2)) :
    IntegrableOn (fun s ↦ (1 / 2 : ℝ) * P₄ (s / 2) * Real.log s) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Real.log (p.1 + p.2) * P₁₂ p =
        ∫ s in Ioi (0 : ℝ), (1 / 2 : ℝ) * P₄ (s / 2) * Real.log s := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  let g : ℝ × ℝ → ℝ := S.indicator (fun p ↦ Real.log (p.1 + p.2) * P₁₂ p)
  have hg : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact h_int_sum.integrable_indicator hS
  have hg_comp : Integrable (g ∘ shearAddEquiv.symm) (volume.prod volume) :=
    (measurePreserving_shearAddEquiv_symm.integrable_comp_emb
      shearAddEquiv.symm.measurableEmbedding).mpr hg
  have hmem_iff : ∀ s₁ s : ℝ, shearAddEquiv.symm (s₁, s) ∈ S ↔ s ∈ Ioi 0 ∧ s₁ ∈ Ioo 0 s := by
    intro s₁ s
    simp only [S, shearAddEquiv_symm_apply, mem_prod, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1, by linarith⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have h_inner : ∀ s : ℝ, ∫ s₁, g (shearAddEquiv.symm (s₁, s)) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ (1 / 2 : ℝ) * P₄ (t / 2) * Real.log t) s := by
    intro s
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]
      have h_pt : (fun s₁ ↦ g (shearAddEquiv.symm (s₁, s))) =
          (Ioo (0 : ℝ) s).indicator (fun s₁ ↦ Real.log s * P₁₂ (s₁, s - s₁)) := by
        ext s₁
        by_cases hs₁ : s₁ ∈ Ioo (0 : ℝ) s
        · rw [indicator_of_mem hs₁]
          dsimp only [g]
          rw [indicator_of_mem ((hmem_iff s₁ s).mpr ⟨hs, hs₁⟩),
            shearAddEquiv_symm_apply, add_sub_cancel]
        · rw [indicator_of_notMem hs₁]
          dsimp only [g]
          rw [indicator_of_notMem (fun hm ↦ hs₁ ((hmem_iff s₁ s).mp hm).2)]
      rw [h_pt, integral_indicator measurableSet_Ioo, integral_const_mul, h_sum_density hs]
      ring
    · rw [indicator_of_notMem hs]
      have h_zero : (fun s₁ ↦ g (shearAddEquiv.symm (s₁, s))) = 0 := by
        ext s₁
        dsimp only [g]
        rw [indicator_of_notMem (fun hm ↦ hs ((hmem_iff s₁ s).mp hm).1)]
        rfl
      rw [h_zero]
      simp
  have h_int_rhs : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * P₄ (s / 2) * Real.log s) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    exact hg_comp.integral_prod_right.congr (Eventually.of_forall h_inner)
  refine ⟨h_int_rhs, ?_⟩
  calc
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Real.log (p.1 + p.2) * P₁₂ p
      = ∫ p, g p ∂(volume.prod volume) := by
          rw [← Measure.volume_eq_prod, integral_indicator hS]
    _ = ∫ z, g (shearAddEquiv.symm z) ∂(volume.prod volume) :=
          (measurePreserving_shearAddEquiv_symm.integral_comp' g).symm
    _ = ∫ s, ∫ s₁, g (shearAddEquiv.symm (s₁, s)) :=
          integral_prod_symm (g ∘ shearAddEquiv.symm) hg_comp
    _ = ∫ s in Ioi (0 : ℝ), (1 / 2 : ℝ) * P₄ (s / 2) * Real.log s := by
          rw [← integral_indicator measurableSet_Ioi]
          exact integral_congr_ae (Eventually.of_forall h_inner)

/-- Derivation of the orthogonal spacing-density representation
$\langle q \rangle = \int_0^\infty (\frac{1}{2} P_4(s/2) - P_1(s)) \ln(s)\,ds$ from the joint
spacing expectation $\iint_{(0,\infty)^2} \ln(1 + s_2/s_1)\,P_{12}(s_1, s_2)\,ds_1\,ds_2$
when $P_{12}$ has first marginal $P_1(s_1)$ and sum density $\frac{1}{2} P_4(s/2)$. -/
theorem expectedWeightedRatio_of_jointSpacingDensity
    {P₁₂ : ℝ × ℝ → ℝ} {P₁ P₄ : ℝ → ℝ}
    (h_int_sum : IntegrableOn (fun p : ℝ × ℝ ↦ Real.log (p.1 + p.2) * P₁₂ p)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (h_int_fst : IntegrableOn (fun p : ℝ × ℝ ↦ Real.log p.1 * P₁₂ p)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (h_marginal : ∀ {s₁ : ℝ}, 0 < s₁ →
      ∫ s₂ in Set.Ioi (0 : ℝ), P₁₂ (s₁, s₂) = P₁ s₁)
    (h_sum_density : ∀ {s : ℝ}, 0 < s →
      ∫ s₁ in Set.Ioo (0 : ℝ) s, P₁₂ (s₁, s - s₁) = (1 / 2 : ℝ) * P₄ (s / 2)) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), weightedSpacingRatio p.1 p.2 * P₁₂ p =
      expectedWeightedRatioFromSpacingDensities P₁ P₄ := by
  obtain ⟨h_rhs_add, h_eq_add⟩ := integral_joint_log_add h_int_sum h_sum_density
  obtain ⟨h_rhs_fst, h_eq_fst⟩ := integral_joint_log_fst h_int_fst h_marginal
  have h_ae : EqOn (fun p : ℝ × ℝ ↦ weightedSpacingRatio p.1 p.2 * P₁₂ p)
      (fun p : ℝ × ℝ ↦ Real.log (p.1 + p.2) * P₁₂ p - Real.log p.1 * P₁₂ p)
      (Ioi 0 ×ˢ Ioi 0) := fun p hp ↦ by
    dsimp only
    rw [weightedSpacingRatio_eq_log_add_sub_log hp.1 hp.2, sub_mul]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) h_ae,
    integral_sub h_int_sum h_int_fst, h_eq_add, h_eq_fst,
    expectedWeightedRatioFromSpacingDensities_def]
  have h_sub : (fun s ↦ ((1 / 2 : ℝ) * P₄ (s / 2) - P₁ s) * Real.log s) =
      (fun s ↦ (1 / 2 : ℝ) * P₄ (s / 2) * Real.log s - P₁ s * Real.log s) := by
    ext s; ring
  rw [h_sub, integral_sub h_rhs_add h_rhs_fst]

private lemma image_two_mul_Ioi_zero : (fun u : ℝ ↦ 2 * u) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext s
  simp only [mem_image, mem_Ioi]
  refine ⟨?_, fun hs ↦ ⟨s / 2, half_pos hs, mul_div_cancel₀ s two_ne_zero⟩⟩
  rintro ⟨u, hu, rfl⟩
  positivity

private lemma hasDerivWithinAt_two_mul_Ioi (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ ↦ 2 * x) 2 (Ioi 0) u := by
  simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).hasDerivWithinAt

private lemma integral_two_mul_subst (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g (s / 2) = ∫ u in Ioi (0 : ℝ), 2 * g u := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    hasDerivWithinAt_two_mul_Ioi (fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h)
      (fun s ↦ g (s / 2))
  rw [image_two_mul_Ioi_zero] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_)
  simp [smul_eq_mul, mul_div_cancel_left₀ u two_ne_zero]

private lemma integrableOn_two_mul_subst {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun s ↦ g (s / 2)) (Ioi 0) := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    hasDerivWithinAt_two_mul_Ioi (fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h)
    (fun s ↦ g (s / 2))).mpr
  rw [image_two_mul_Ioi_zero] at h
  refine h (IntegrableOn.congr_fun (hg.const_mul 2) (fun u _ ↦ ?_) measurableSet_Ioi)
  simp [smul_eq_mul, mul_div_cancel_left₀ u two_ne_zero]

/-- Evaluation of $\int_0^\infty (\frac{1}{2} P_4(s/2) - P_1(s)) \ln(s)\,ds$ via the change of
variables $s = 2u$ when $P_4$ has unit mass on $(0, \infty)$. -/
theorem expectedWeightedRatioFromSpacingDensities_eq {P₁ P₄ : ℝ → ℝ}
    (hP₄_int : IntegrableOn P₄ (Set.Ioi 0))
    (hP₄_mass : ∫ u in Set.Ioi (0 : ℝ), P₄ u = 1)
    (hP₄_log : IntegrableOn (fun u ↦ P₄ u * Real.log u) (Set.Ioi 0))
    (hP₁_log : IntegrableOn (fun s ↦ P₁ s * Real.log s) (Set.Ioi 0)) :
    expectedWeightedRatioFromSpacingDensities P₁ P₄ =
      Real.log 2 + (∫ u in Set.Ioi (0 : ℝ), P₄ u * Real.log u) -
        (∫ s in Set.Ioi (0 : ℝ), P₁ s * Real.log s) := by
  rw [expectedWeightedRatioFromSpacingDensities_def]
  have h_ae : EqOn (fun u ↦ P₄ u * Real.log (2 * u))
      (fun u ↦ P₄ u * Real.log 2 + P₄ u * Real.log u) (Ioi 0) := fun u hu ↦ by
    dsimp only; rw [Real.log_mul two_ne_zero hu.out.ne', mul_add]
  have h_prod : IntegrableOn (fun u ↦ P₄ u * Real.log (2 * u)) (Ioi 0) :=
    IntegrableOn.congr_fun ((hP₄_int.mul_const (Real.log 2)).add hP₄_log)
      (fun u hu ↦ (h_ae hu).symm) measurableSet_Ioi
  have h_half_int : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (P₄ (s / 2) * Real.log s)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_two_mul_subst h_prod).const_mul (1 / 2 : ℝ))
      (fun s _ ↦ by rw [mul_div_cancel₀ s two_ne_zero]) measurableSet_Ioi
  have h_eq : (fun s ↦ ((1 / 2 : ℝ) * P₄ (s / 2) - P₁ s) * Real.log s) =
      (fun s ↦ (1 / 2 : ℝ) * (P₄ (s / 2) * Real.log s) - P₁ s * Real.log s) := by ext s; ring
  rw [h_eq, integral_sub h_half_int hP₁_log, integral_const_mul]
  have h_subst : ∫ s in Ioi (0 : ℝ), P₄ (s / 2) * Real.log s =
      2 * ∫ u in Ioi (0 : ℝ), P₄ u * Real.log (2 * u) := by
    have h2 : ∫ s in Ioi (0 : ℝ), P₄ (s / 2) * Real.log (2 * (s / 2)) =
        ∫ s in Ioi (0 : ℝ), P₄ (s / 2) * Real.log s :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [mul_div_cancel₀ s two_ne_zero]
    rw [← h2, integral_two_mul_subst (fun u ↦ P₄ u * Real.log (2 * u)), ← integral_const_mul]
  rw [h_subst, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul,
    setIntegral_congr_fun measurableSet_Ioi h_ae,
    integral_add (hP₄_int.mul_const (Real.log 2)) hP₄_log,
    integral_mul_const, hP₄_mass, one_mul]

/-! ### Poissonian Densities and Exact Averages -/

/-- Unit normalization $\int_0^\infty P_{P,n}(s)\,ds = 1$ of the Erlang spacing density for every
$n \in \mathbb{N}$. -/
theorem erlangSpacingDensity_integral_eq_one (n : ℕ) :
    ∫ s in Set.Ioi (0 : ℝ), erlangSpacingDensity n s = 1 := by
  set k : ℕ := n - 1
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h_gamma := Real.Gamma_eq_integral hpos
  rw [Real.Gamma_nat_eq_factorial k] at h_gamma
  have h_int : ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (Nat.factorial k : ℝ) := by
    have h_congr : EqOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (((k : ℝ) + 1) - 1))
        (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Ioi 0) := fun x _ ↦ by
      dsimp only
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    rw [← setIntegral_congr_fun measurableSet_Ioi h_congr, ← h_gamma]
  have h_fact_ne : (Nat.factorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    ∫ s in Ioi (0 : ℝ), erlangSpacingDensity n s
      = ∫ s in Ioi (0 : ℝ), (s ^ k * Real.exp (-s)) / (Nat.factorial k : ℝ) := rfl
    _ = (∫ s in Ioi (0 : ℝ), s ^ k * Real.exp (-s)) / (Nat.factorial k : ℝ) :=
        integral_div _ _
    _ = (Nat.factorial k : ℝ) / (Nat.factorial k : ℝ) := by rw [h_int]
    _ = 1 := div_self h_fact_ne

private noncomputable def poissonSpacingPrimitive (s : ℝ) : ℝ :=
  if s = 0 then 0 else -s * Real.exp (-s) * Real.log s

private lemma tendsto_poissonSpacingPrimitive_zero :
    Tendsto poissonSpacingPrimitive (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ -Real.exp (-s) * (Real.log s * s))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ -Real.exp (-s)) := by fun_prop
    have he0 : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) (nhdsWithin 0 (Ioi 0)) (𝓝 (-Real.exp (-0))) :=
      hc.continuousWithinAt
    have he : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) (nhdsWithin 0 (Ioi 0)) (𝓝 (-1)) := by
      simpa using he0
    have hl := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simp only [Real.rpow_one] at hl
    simpa using he.mul hl
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
  have hs0 : s ≠ 0 := ne_of_gt hs
  simp only [poissonSpacingPrimitive, hs0, ↓reduceIte]
  ring

private lemma tendsto_poissonSpacingPrimitive_atTop :
    Tendsto poissonSpacingPrimitive atTop (𝓝 0) := by
  have h_dom : Tendsto (fun s : ℝ ↦ Real.exp (-s) * s ^ (2 : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.Gamma_integrand_isLittleO (2 : ℝ)).tendsto_div_nhds_zero
    have he : Tendsto (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
    have hprod := h0.mul he
    rw [mul_zero] at hprod
    refine hprod.congr' ((eventually_gt_atTop 0).mono fun s _ ↦ ?_)
    dsimp only
    rw [div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_dom)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs0 : s ≠ 0 := by linarith
  have hs_pos : 0 < s := by linarith
  have hlog_nonneg : 0 ≤ Real.log s := Real.log_nonneg hs
  have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  simp only [poissonSpacingPrimitive, hs0, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos hs_pos, abs_of_pos (Real.exp_pos _), abs_of_nonneg hlog_nonneg]
  calc
    s * Real.exp (-s) * Real.log s
      ≤ s * Real.exp (-s) * s := by gcongr
    _ = Real.exp (-s) * s ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        ring

private lemma hasDerivAt_poissonSpacingPrimitive {s : ℝ} (hs : 0 < s) :
    HasDerivAt poissonSpacingPrimitive
      ((s - 1) * Real.exp (-s) * Real.log s - Real.exp (-s)) s := by
  have h_eq : poissonSpacingPrimitive =ᶠ[𝓝 s] fun t ↦ -t * Real.exp (-t) * Real.log t := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp [poissonSpacingPrimitive, ne_of_gt ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  convert (((hasDerivAt_id s).neg.mul (hasDerivAt_id s).neg.exp).mul
    (Real.hasDerivAt_log hs.ne')) using 1
  · ext t; simp
  · simp only [Pi.mul_apply, Pi.neg_apply, id_eq]; field_simp [hs.ne']; ring

private lemma integrableOn_poissonSpacingIntegrand :
    IntegrableOn (fun s : ℝ ↦ (s - 1) * Real.exp (-s) * Real.log s - Real.exp (-s)) (Ioi 0) := by
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent zero_lt_one
  suffices hmain : IntegrableOn (fun s : ℝ ↦ (s - 1) * Real.exp (-s) * Real.log s) (Ioi 0) from
    hmain.sub hexp
  have h_meas : AEStronglyMeasurable
      (fun s : ℝ ↦ (s - 1) * Real.exp (-s) * Real.log s) volume :=
    ((by fun_prop : Continuous fun s : ℝ ↦ (s - 1) * Real.exp (-s)).measurable.mul
      Real.measurable_log).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have h_log_int : IntegrableOn Real.log (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (by simp)
    refine h_log_int.norm.mono' h_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have h1 : |s - 1| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |s - 1| * Real.exp (-s) * |Real.log s|
        ≤ 1 * 1 * |Real.log s| := by gcongr
      _ = |Real.log s| := by ring
  · have h_dom : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ ((3 : ℝ) - 1)) (Ioi 1) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3)).mono_set
        (Ioi_subset_Ioi zero_le_one)
    refine h_dom.mono' h_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : 1 < s := hs
    have hs_pos : 0 < s := by linarith
    have hlog_nonneg : 0 ≤ Real.log s := Real.log_nonneg hs1.le
    have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s - 1),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hlog_nonneg]
    calc
      (s - 1) * Real.exp (-s) * Real.log s
        ≤ s * Real.exp (-s) * s := by gcongr; linarith
      _ = Real.exp (-s) * s ^ ((3 : ℝ) - 1) := by
          rw [show (3 : ℝ) - 1 = (2 : ℝ) by norm_num, Real.rpow_two]
          ring

/-- Exact average weighted ratio $\langle q \rangle_P = 1$ for Poissonian level statistics
computed from the Erlang spacing densities $P_{P,2}(s)$ and $P_{P,1}(s)$. -/
theorem expectedWeightedRatio_poisson_spacing :
    ∫ s in Set.Ioi (0 : ℝ),
      (erlangSpacingDensity 2 s - erlangSpacingDensity 1 s) * Real.log s = 1 := by
  have h0 : poissonSpacingPrimitive 0 = 0 := by simp [poissonSpacingPrimitive]
  have hcont : ContinuousWithinAt poissonSpacingPrimitive (Ici 0) 0 := by
    rw [ContinuousWithinAt, insert_Ioi.symm, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ 0, ?_⟩
    simpa [h0] using tendsto_poissonSpacingPrimitive_zero
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun s hs ↦ hasDerivAt_poissonSpacingPrimitive hs)
    integrableOn_poissonSpacingIntegrand tendsto_poissonSpacingPrimitive_atTop
  rw [h0, sub_self] at hftc
  have hexp : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
    simpa [erlangSpacingDensity_def] using erlangSpacingDensity_integral_eq_one 1
  have hdiff : ∫ s in Ioi (0 : ℝ), (s - 1) * Real.exp (-s) * Real.log s =
      (∫ s in Ioi (0 : ℝ), ((s - 1) * Real.exp (-s) * Real.log s - Real.exp (-s))) +
        ∫ s in Ioi (0 : ℝ), Real.exp (-s) := by
    have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) := by
      simpa using Real.GammaIntegral_convergent zero_lt_one
    rw [← integral_add integrableOn_poissonSpacingIntegrand hexp_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    ring
  have h_integrand :
      EqOn (fun s ↦ (erlangSpacingDensity 2 s - erlangSpacingDensity 1 s) * Real.log s)
        (fun s ↦ (s - 1) * Real.exp (-s) * Real.log s) (Ioi 0) := fun s _ ↦ by
    simp only [erlangSpacingDensity_def, Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, pow_zero, one_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_integrand, hdiff, hftc, hexp, zero_add]

private noncomputable def poissonRatioPrimitive (r : ℝ) : ℝ :=
  -(1 + Real.log (1 + r)) / (1 + r)

private lemma hasDerivAt_poissonRatioPrimitive {r : ℝ} (hr : 0 < r) :
    HasDerivAt poissonRatioPrimitive (Real.log (1 + r) * (1 / (1 + r) ^ 2)) r := by
  have h1r : 0 < 1 + r := by linarith
  have h_log : HasDerivAt (fun x : ℝ ↦ 1 + Real.log (1 + x)) (1 / (1 + r)) r := by
    have := ((hasDerivAt_id r).const_add (1 : ℝ)).log h1r.ne'
    simpa using this.const_add (1 : ℝ)
  have h_den : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  have h_quot := h_log.neg.div h_den h1r.ne'
  convert h_quot using 1
  · ext x
    simp [poissonRatioPrimitive]
  · simp only [Pi.neg_apply]
    field_simp [h1r.ne']
    ring

private lemma tendsto_poissonRatioPrimitive_atTop :
    Tendsto poissonRatioPrimitive atTop (𝓝 0) := by
  have h_shift : Tendsto (fun r : ℝ ↦ 1 + r) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
  have h_log_div : Tendsto (fun r : ℝ ↦ Real.log (1 + r) / (1 + r)) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simp only [Real.rpow_one] at h0
    exact h0.comp h_shift
  have h_inv : Tendsto (fun r : ℝ ↦ (1 + r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h_shift
  have h_sum := (h_inv.add h_log_div).neg
  rw [add_zero, neg_zero] at h_sum
  refine h_sum.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
  have h1r : 1 + r ≠ 0 := by linarith
  simp only [poissonRatioPrimitive]
  field_simp [h1r]

/-- Exact average weighted ratio $\langle q \rangle_P = 1$ for Poissonian level statistics
computed from the ratio density $P_P(r) = (1 + r)^{-2}$. -/
theorem expectedWeightedRatio_poisson_ratio :
    expectedWeightedRatioFromRatioDensity poissonRatioDensity = 1 := by
  rw [expectedWeightedRatioFromRatioDensity_def]
  have hcont : ContinuousWithinAt poissonRatioPrimitive (Ici 0) 0 := by
    have hc : ContinuousAt poissonRatioPrimitive 0 := by
      unfold poissonRatioPrimitive
      fun_prop (disch := norm_num)
    exact hc.continuousWithinAt
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun r hr ↦ hasDerivAt_poissonRatioPrimitive hr)
    (fun r hr ↦ by
      have hr0 : 0 < r := hr
      have h1r : 1 ≤ 1 + r := by linarith
      exact mul_nonneg (Real.log_nonneg h1r) (by positivity))
    tendsto_poissonRatioPrimitive_atTop
  have h0 : poissonRatioPrimitive 0 = -1 := by
    simp [poissonRatioPrimitive]
  have h_eq : EqOn (fun r ↦ Real.log (1 + r) * poissonRatioDensity r)
      (fun r ↦ Real.log (1 + r) * (1 / (1 + r) ^ 2)) (Ioi 0) := fun r _ ↦ by
    dsimp only
    rw [poissonRatioDensity_def]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, hftc, h0]
  norm_num

/-- Unit normalization $\int_0^\infty P_P(r)\,dr = 1$ of the Poissonian ratio density
$P_P(r) = (1 + r)^{-2}$ on $(0, \infty)$. -/
theorem poissonRatioDensity_integral_eq_one :
    ∫ r in Set.Ioi (0 : ℝ), poissonRatioDensity r = 1 := by
  have hcont : ContinuousWithinAt (fun r : ℝ ↦ -(1 / (1 + r))) (Ici 0) 0 :=
    (by fun_prop (disch :=
      norm_num) : ContinuousAt (fun r : ℝ ↦ -(1 / (1 + r))) 0).continuousWithinAt
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(1 / (1 + x))) (1 / (1 + r) ^ 2) r := fun r hr ↦ by
    have h1r : (1 + r : ℝ) ≠ 0 := by linarith [show 0 < r from hr]
    convert (((hasDerivAt_id r).const_add (1 : ℝ)).inv h1r).neg using 1
    · ext x; simp [one_div]
    · simp only [id_eq]; field_simp [h1r]
  have hlim : Tendsto (fun r : ℝ ↦ -(1 / (1 + r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (1 + r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa [one_div] using h1.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun r _ ↦ by positivity) hlim
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r _ ↦ poissonRatioDensity_def r), hftc]
  norm_num

/-! ### Change of Variables and Asymptotic Scalings for $q = \ln(1 + r)$ -/

private lemma image_exp_sub_one_Ioi_zero :
    (fun q : ℝ ↦ Real.exp q - 1) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext r
  simp only [mem_image, mem_Ioi]
  refine ⟨?_, fun hr ↦ ⟨Real.log (1 + r), Real.log_pos (by linarith), ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    linarith [Real.one_lt_exp_iff.mpr hq]
  · rw [Real.exp_log (by linarith)]
    ring

private lemma integral_exp_sub_one_subst (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), g r = ∫ q in Ioi (0 : ℝ), Real.exp q * g (Real.exp q - 1) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    (fun q _ ↦ ((Real.hasDerivAt_exp q).sub_const (1 : ℝ)).hasDerivWithinAt)
    (fun q₁ _ q₂ _ hq ↦ Real.exp_injective (sub_left_inj.mp hq)) g
  rw [image_exp_sub_one_Ioi_zero] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_)
  simp [abs_of_pos (Real.exp_pos q), smul_eq_mul]

/-- Change of variables $r = e^q - 1$ relating expectations against the Wigner surmise-inspired
ratio density $P_{W,\beta}(r)$ to expectations against $P_{W,\beta}(q)$. -/
theorem wignerLogRatioDensity_change_of_variables (β Z : ℝ) (f : ℝ → ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), f r * wignerRatioDensity β Z r =
      ∫ q in Set.Ioi (0 : ℝ), f (Real.exp q - 1) * wignerLogRatioDensity β Z q := by
  rw [integral_exp_sub_one_subst]
  refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
  rw [wignerLogRatioDensity_def]
  ring

/-- Unit normalization $\int_0^\infty P_{W,\beta}(q)\,dq = 1$ of the Wigner surmise-inspired
log-ratio density on $(0, \infty)$ whenever $\int_0^\infty P_{W,\beta}(r)\,dr = 1$. -/
theorem wignerLogRatioDensity_integral_eq_one {β Z : ℝ}
    (hnorm : ∫ r in Set.Ioi (0 : ℝ), wignerRatioDensity β Z r = 1) :
    ∫ q in Set.Ioi (0 : ℝ), wignerLogRatioDensity β Z q = 1 := by
  simpa [hnorm] using (wignerLogRatioDensity_change_of_variables β Z (fun _ ↦ 1)).symm

/-- Change of variables $r = e^q - 1$ relating expectations against the Poissonian ratio density
$P_P(r) = (1 + r)^{-2}$ to expectations against $P_P(q) = e^{-q}$. -/
theorem poissonLogRatioDensity_change_of_variables (f : ℝ → ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), f r * poissonRatioDensity r =
      ∫ q in Set.Ioi (0 : ℝ), f (Real.exp q - 1) * poissonLogRatioDensity q := by
  rw [integral_exp_sub_one_subst]
  refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
  rw [poissonRatioDensity_def, poissonLogRatioDensity_def,
    show 1 + (Real.exp q - 1) = Real.exp q by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero q]

/-- Unit normalization $\int_0^\infty P_P(q)\,dq = 1$ of the Poissonian log-ratio density
$P_P(q) = e^{-q}$ on $(0, \infty)$. -/
theorem poissonLogRatioDensity_integral_eq_one :
    ∫ q in Set.Ioi (0 : ℝ), poissonLogRatioDensity q = 1 := by
  simpa [poissonRatioDensity_integral_eq_one] using
    (poissonLogRatioDensity_change_of_variables (fun _ ↦ 1)).symm

/-- Small-$q$ asymptotic scaling $P_{W,\beta}(q) \sim Z^{-1} q^\beta$ as $q \to 0^+$. -/
theorem wignerLogRatioDensity_asymptotics_zero {β Z : ℝ} (hZ : Z ≠ 0) :
    Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (wignerLogRatioDensity β Z) (fun q ↦ (1 / Z) * q ^ β) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h_slope : Tendsto (fun q : ℝ ↦ (Real.exp q - 1) / q) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have h0 := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [Real.exp_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at h0
    exact h0.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx.out)
  have h_exp_one : Tendsto Real.exp (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h_r_zero : Tendsto (fun q : ℝ ↦ Real.exp q - 1) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using h_exp_one.sub_const (1 : ℝ)
  have h_factor1 : Tendsto (fun q : ℝ ↦ ((Real.exp q - 1) / q) ^ β)
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    simpa using (h_slope.rpow_const (Or.inl zero_ne_one.symm))
  have h_factor2 : Tendsto (fun q : ℝ ↦ (1 + (Real.exp q - 1)) ^ β)
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have h1 : Tendsto (fun q : ℝ ↦ 1 + (Real.exp q - 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      simpa using h_r_zero.const_add (1 : ℝ)
    simpa using (h1.rpow_const (Or.inl zero_ne_one.symm))
  have h_factor3 :
      Tendsto (fun q : ℝ ↦ (1 + (Real.exp q - 1) + (Real.exp q - 1) ^ 2) ^ (1 + (3 / 2 : ℝ) * β))
        (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have h2 : Tendsto (fun q : ℝ ↦ 1 + (Real.exp q - 1) + (Real.exp q - 1) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      simpa using ((h_r_zero.const_add (1 : ℝ)).add (h_r_zero.pow 2))
    simpa using (h2.rpow_const (Or.inl zero_ne_one.symm))
  have h_prod := ((h_exp_one.mul h_factor1).mul h_factor2).div h_factor3 one_ne_zero
  simp only [mul_one, div_one] at h_prod
  refine h_prod.congr' (eventually_mem_nhdsWithin.mono fun q hq ↦ ?_)
  have hq_pos : 0 < q := hq
  have hr_pos : 0 < Real.exp q - 1 := by linarith [Real.one_lt_exp_iff.mpr hq_pos]
  have h1r_pos : 0 < 1 + (Real.exp q - 1) := by linarith
  simp only [Pi.div_apply, wignerLogRatioDensity_def, wignerRatioDensity_def]
  have h_rr2 : (Real.exp q - 1) + (Real.exp q - 1) ^ 2 =
      (Real.exp q - 1) * (1 + (Real.exp q - 1)) := by ring
  rw [h_rr2, Real.mul_rpow hr_pos.le h1r_pos.le, Real.div_rpow hr_pos.le hq_pos.le]
  field_simp [hZ, (Real.rpow_pos_of_pos hq_pos β).ne']

/-- Large-$q$ asymptotic scaling $P_{W,\beta}(q) \sim Z^{-1} e^{-(1 + \beta) q}$ as
$q \to \infty$. -/
theorem wignerLogRatioDensity_asymptotics_atTop {β Z : ℝ} (hZ : Z ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (wignerLogRatioDensity β Z) (fun q ↦ (1 / Z) * Real.exp (-(1 + β) * q)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h_neg1 : Tendsto (fun q : ℝ ↦ Real.exp (-q)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h_neg2 : Tendsto (fun q : ℝ ↦ Real.exp (-2 * q)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have h_num : Tendsto (fun q : ℝ ↦ (1 - Real.exp (-q)) ^ β) atTop (𝓝 1) := by
    have h1 : Tendsto (fun q : ℝ ↦ 1 - Real.exp (-q)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h_neg1
    simpa using (h1.rpow_const (Or.inl zero_ne_one.symm))
  have h_den :
      Tendsto (fun q : ℝ ↦ (1 - Real.exp (-q) + Real.exp (-2 * q)) ^ (1 + (3 / 2 : ℝ) * β))
        atTop (𝓝 1) := by
    have h2 : Tendsto (fun q : ℝ ↦ 1 - Real.exp (-q) + Real.exp (-2 * q)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.sub h_neg1).add h_neg2)
    simpa using (h2.rpow_const (Or.inl zero_ne_one.symm))
  have h_quot := h_num.div h_den one_ne_zero
  simp only [div_one] at h_quot
  refine h_quot.congr' ((eventually_gt_atTop 0).mono fun q hq ↦ ?_)
  have h1m_pos : 0 < 1 - Real.exp (-q) := by
    have : Real.exp (-q) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hpoly_pos : 0 < 1 - Real.exp (-q) + Real.exp (-2 * q) := by
    linarith [Real.exp_pos (-2 * q)]
  have h2q : Real.exp (2 * q) = Real.exp q * Real.exp q := by rw [two_mul, Real.exp_add]
  have h_inv1 : Real.exp q * Real.exp (-q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_inv2 : Real.exp (2 * q) * Real.exp (-2 * q) = 1 := by
    rw [← Real.exp_add, show 2 * q + -2 * q = 0 by ring, Real.exp_zero]
  simp only [Pi.div_apply, wignerLogRatioDensity_def, wignerRatioDensity_def]
  have h_num_eq : (Real.exp q - 1) + (Real.exp q - 1) ^ 2 =
      Real.exp (2 * q) * (1 - Real.exp (-q)) := by
    rw [h2q]; linear_combination (Real.exp q) * h_inv1
  have h_den_eq : 1 + (Real.exp q - 1) + (Real.exp q - 1) ^ 2 =
      Real.exp (2 * q) * (1 - Real.exp (-q) + Real.exp (-2 * q)) := by
    rw [h2q] at h_inv2 ⊢; linear_combination (Real.exp q) * h_inv1 - h_inv2
  rw [h_num_eq, h_den_eq, Real.mul_rpow (Real.exp_pos _).le h1m_pos.le,
    Real.mul_rpow (Real.exp_pos _).le hpoly_pos.le, ← Real.exp_mul, ← Real.exp_mul]
  have h_exp_cancel :
      Real.exp q * Real.exp (2 * q * β) / Real.exp (2 * q * (1 + (3 / 2 : ℝ) * β)) =
        Real.exp (-(1 + β) * q) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have h_rearr :
      Real.exp q * ((1 / Z) * (Real.exp (2 * q * β) * (1 - Real.exp (-q)) ^ β /
        (Real.exp (2 * q * (1 + (3 / 2 : ℝ) * β)) *
          (1 - Real.exp (-q) + Real.exp (-2 * q)) ^ (1 + (3 / 2 : ℝ) * β)))) /
        ((1 / Z) * Real.exp (-(1 + β) * q)) =
      (Real.exp q * Real.exp (2 * q * β) / Real.exp (2 * q * (1 + (3 / 2 : ℝ) * β))) /
        Real.exp (-(1 + β) * q) *
        ((1 - Real.exp (-q)) ^ β /
          (1 - Real.exp (-q) + Real.exp (-2 * q)) ^ (1 + (3 / 2 : ℝ) * β)) := by
    field_simp [hZ, Real.exp_ne_zero]
  rw [h_rearr, h_exp_cancel, div_self (Real.exp_ne_zero _), one_mul]

end Papers.arxiv_2508_14172
