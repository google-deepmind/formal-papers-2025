module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v2,
   https://arxiv.org/abs/2505.08252v2, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08252.HilbertLangevinRegularized

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# Literal Bochner Caputo Well-Posedness and Sturm–Liouville Non-Vacuity for the Hilbert-Space
# Fractional Langevin Cauchy Problem

Formalizes Definition 1.1 (`\label{defsol}`), Problem (1.1) (`\label{eq2.1}`), and Theorem 1.2
(`\label{theorem1}`) in the literal Bochner Caputo derivative setting on a complex Hilbert space
$H$ equipped with an unbounded positive self-adjoint operator $A : D(A) \to H$ having a complete
orthonormal eigenbasis $\{v_k\}_{k \in \mathbb{N}}$ with positive eigenvalues $\lambda_k > 0$:
$$D_t^\beta(D_t^\alpha u(t)) + D_t^\beta(A u(t)) = f(t), \quad 0 < t \le T, \qquad
  u(+0) = \varphi, \quad D_t^\alpha u(+0) = \psi.$$

## Main declarations

* `Papers.«arxiv-2505.08252».IsStrictHilbertLangevinSol`: literal Definition 1.1
  (`\label{defsol}`) and Problem (1.1) (`\label{eq2.1}`) solution predicate in terms of
  `AbsolutelyContinuousOnInterval` and Bochner `MeasureTheory.caputoDeriv`.
* `Papers.«arxiv-2505.08252».IsStrictHilbertLangevinSol.tendsto_right_zero`,
  `Papers.«arxiv-2505.08252».IsStrictHilbertLangevinSol.tendsto_caputoDeriv_right_zero`:
  right-hand limit initial conditions $u(+0) = \varphi$ and $D_t^\alpha u(+0) = \psi$.
* `Papers.«arxiv-2505.08252».IsStrictHilbertLangevinSol.toRegularized`: every literal Bochner
  Caputo solution is a regularized Caputo solution `IsRegularizedHilbertLangevinSol`.
* `Papers.«arxiv-2505.08252».eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol`: unconditional
  uniqueness in Theorem 1.2 (`\label{theorem1}`) for literal Bochner Caputo solutions.
* `Papers.«arxiv-2505.08252».hilbertLangevinSol_isStrictHilbertLangevinSol_zero`: literal Bochner
  Caputo existence in Theorem 1.2 (`\label{theorem1}`) for homogeneous forcing $f = 0$ and
  $\varphi, \psi \in D(A)$.
* `Papers.«arxiv-2505.08252».sturmLiouvilleOp`,
  `Papers.«arxiv-2505.08252».sturmLiouville_wellPosed_witness`: concrete infinite-dimensional
  unbounded positive self-adjoint Sturm–Liouville operator on $\ell^2(\mathbb{N}; \mathbb{C})$ with
  eigenvalues $\lambda_k = (k + 1)^2$, witnessing joint non-vacuity of all hypotheses of
  Theorem 1.2.

## Source correspondence

* `main.tex`: Section 1 (`\label{eq2.1}`, `\label{defsol}`,
  `\label{theorem1}`, `\label{sol1}`) and Section 3 (uniqueness and existence of solutions).
-/

@[expose] public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval _root_.LinearPMap NNReal _root_.Real lp

/-! ### Literal Definition 1.1 (`\label{defsol}`) and Problem (1.1) (`\label{eq2.1}`) -/

section StrictDefinition

/-- **Literal Bochner Caputo solution predicate** (`\label{defsol}`, `\label{eq2.1}`):
$u \in AC([0, T]; H)$ with $u(+0) = \varphi$, $u(t) \in D(A)$ on $[0, T]$, $A u \in AC([0, T]; H)$,
$g(t) := \text{if } t = 0 \text{ then } \psi \text{ else } D_t^\alpha u(t)$ in $AC([0, T]; H)$,
$D_t^\beta(A u), D_t^\beta(D_t^\alpha u) \in C((0, T]; H)$, and
$D_t^\beta(D_t^\alpha u(t)) + D_t^\beta(A u(t)) = f(t)$ for $0 < t \le T$. -/
def IsStrictHilbertLangevinSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (α β T : ℝ) (φ ψ : H) (f u : ℝ → H) : Prop :=
  let g : ℝ → H := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 u t
  AbsolutelyContinuousOnInterval u 0 T ∧ u 0 = φ ∧
    (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) t) ∧
    AbsolutelyContinuousOnInterval g 0 T ∧
    (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t) ∧
    ∃ hu_dom : ∀ t ∈ Icc 0 T, u t ∈ A.domain,
      let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0
      AbsolutelyContinuousOnInterval Au 0 T ∧
        (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv Au) t) ∧
        ContinuousOn (caputoDeriv β 0 Au) (Ioc 0 T) ∧
        ContinuousOn (caputoDeriv β 0 g) (Ioc 0 T) ∧
        ∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t + caputoDeriv β 0 Au t = f t

/-- Right-hand initial limit $u(+0) = \varphi$ (`\label{eq2.1}`) for any
`IsStrictHilbertLangevinSol` when $T > 0$. -/
theorem IsStrictHilbertLangevinSol.tendsto_right_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {α β T : ℝ} (hT : 0 < T)
    {φ ψ : H} {f u : ℝ → H} (hu : IsStrictHilbertLangevinSol A α β T φ ψ f u) :
    Tendsto u (𝓝[>] 0) (𝓝 φ) := by
  obtain ⟨hu_ac, hu0, _⟩ := hu
  have hu_cont : ContinuousOn u (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hu_ac.continuousOn
  rw [← hu0]
  exact (hu_cont.continuousWithinAt ⟨le_rfl, hT.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
      ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩))

/-- Right-hand initial limit $D_t^\alpha u(+0) = \psi$ (`\label{eq2.1}`) for any
`IsStrictHilbertLangevinSol` when $T > 0$. -/
theorem IsStrictHilbertLangevinSol.tendsto_caputoDeriv_right_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H}
    {α β T : ℝ} (hT : 0 < T) {φ ψ : H} {f u : ℝ → H}
    (hu : IsStrictHilbertLangevinSol A α β T φ ψ f u) :
    Tendsto (caputoDeriv α 0 u) (𝓝[>] 0) (𝓝 ψ) := by
  let g : ℝ → H := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 u t
  obtain ⟨_, _, _, hg_ac, _⟩ := hu
  change AbsolutelyContinuousOnInterval g 0 T at hg_ac
  have hg_cont : ContinuousOn g (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hg_ac.continuousOn
  have hg0 : g 0 = ψ := by simp [g]
  have htend : Tendsto g (𝓝[>] 0) (𝓝 ψ) := by
    rw [← hg0]
    exact (hg_cont.continuousWithinAt ⟨le_rfl, hT.le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [g, ht.ne']

private lemma riemannLiouvilleIntegral_one_eq_intervalIntegral_hilbert {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral 1 0 g t = ∫ s in (0 : ℝ)..t, g s := by
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_riemannLiouvilleIntegral_one_hilbert {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral 1 0 g) (g t) t := by
  let gext : ℝ → E := fun s ↦ g (max 0 (min T s))
  have hgext : Continuous gext := hg.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le (ht.1.trans ht.2).le (min_le_left _ _)⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 t)
    hgext.aestronglyMeasurable.stronglyMeasurableAtFilter hgext.continuousAt
  rw [show gext t = g t by (simp [gext, min_eq_right ht.2.le, max_eq_right ht.1.le])] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [riemannLiouvilleIntegral_one_eq_intervalIntegral_hilbert hs.1.le]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hs.1.le] at hu
  have huT : u ≤ T := le_trans hu.2 hs.2.le
  dsimp only [gext]
  rw [min_eq_right huT, max_eq_right hu.1]

private lemma setIntegral_Ioo_indicator_lt_right_hilbert {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t s : ℝ} (hs : s ∈ Ioo 0 t) (F : ℝ × ℝ → E) :
    (∫ u in Ioo 0 t, ({p : ℝ × ℝ | p.2 < p.1}.indicator F) (s, u)) =
      ∫ u in Ioo 0 s, F (s, u) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1; ext u
  by_cases hu : u ∈ Ioo 0 t <;> by_cases hus : u < s
  · rw [indicator_of_mem hu, indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_mem (show u ∈ Ioo 0 s from ⟨hu.1, hus⟩)]
  · rw [indicator_of_mem hu,
      indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_notMem (show u ∉ Ioo 0 s from fun h ↦ hus h.2)]
  · rw [indicator_of_notMem hu,
      indicator_of_notMem (show u ∉ Ioo 0 s from fun h ↦ hu ⟨h.1, h.2.trans hs.2⟩)]
  · rw [indicator_of_notMem hu,
      indicator_of_notMem (show u ∉ Ioo 0 s from fun h ↦ hus h.2)]

private lemma setIntegral_Ioo_indicator_lt_left_hilbert {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t u : ℝ} (hu : u ∈ Ioo 0 t) (F : ℝ × ℝ → E) :
    (∫ s in Ioo 0 t, ({p : ℝ × ℝ | p.2 < p.1}.indicator F) (s, u)) =
      ∫ s in Ioo u t, F (s, u) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : s ∈ Ioo 0 t <;> by_cases hus : u < s
  · rw [indicator_of_mem hs, indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_mem (show s ∈ Ioo u t from ⟨hus, hs.2⟩)]
  · rw [indicator_of_mem hs,
      indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_notMem (show s ∉ Ioo u t from fun h ↦ hus h.1)]
  · rw [indicator_of_notMem hs,
      indicator_of_notMem (show s ∉ Ioo u t from fun h ↦ hs ⟨hu.1.trans h.1, h.2⟩)]
  · rw [indicator_of_notMem hs,
      indicator_of_notMem (show s ∉ Ioo u t from fun h ↦ hus h.1)]

private lemma integrable_triangle_kernel_Ioo_hilbert {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ t : ℝ} (hσ : 0 < σ) (g : ℝ → E)
    (hg_int : IntegrableOn g (Ioo 0 t)) :
    Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
      ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • g p.2)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → E := fun p ↦ ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • g p.2
  have hmeas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
    (((((measurable_fst.sub measurable_snd).pow_const _).div_const _).aestronglyMeasurable).smul
      hg_int.1.comp_snd).indicator hS
  rw [integrable_prod_iff' hmeas]
  have hslice_u : ∀ u ∈ Ioo 0 t, IntegrableOn (fun s ↦ G (s, u)) (Ioo u t) := fun u hu ↦ by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (s - u) ^ (σ - 1)) volume u t := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - u)
        (r := σ - 1) (by linarith)).comp_sub_right u)
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).1 h1).div_const
      (Real.Gamma σ)).smul_const (g u)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
      exact hslice_u u hu)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hus : u < s
    · simp [S, G, hus, hs.2]
    · simp [S, hus]
  · have hdom : IntegrableOn (fun u ↦ (t ^ σ / Real.Gamma (σ + 1)) * ‖g u‖) (Ioo 0 t) :=
      hg_int.norm.const_mul _
    refine hdom.mono' hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsub_u : (∫ s in Ioo 0 t, ‖S.indicator G (s, u)‖) = ∫ s in Ioo u t, ‖G (s, u)‖ := by
      simpa only [norm_indicator_eq_indicator_norm] using
        setIntegral_Ioo_indicator_lt_left_hilbert hu (fun p ↦ ‖G p‖)
    rw [hsub_u]
    have hcomp : ∫ s in Ioo u t, ‖G (s, u)‖ =
        ((t - u) ^ σ / Real.Gamma (σ + 1)) * ‖g u‖ := by
      simp_rw [G, norm_smul, Real.norm_eq_abs, integral_mul_const]
      congr 1
      have hpos : ∫ s in Ioo u t, |(s - u) ^ (σ - 1) / Real.Gamma σ| =
          ∫ s in Ioo u t, (s - u) ^ (σ - 1) / Real.Gamma σ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _) hG.le)
      rw [hpos, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
          (fun r : ℝ ↦ r ^ (σ - 1)) u, sub_self, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
      field_simp [hσ.ne', hG.ne']
    rw [hcomp]
    have hG1 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
    gcongr
    · linarith [hu.2]
    · linarith [hu.1]

private lemma integrable_triangle_kernel_left_Ioo_hilbert {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ t : ℝ} (hσ : 0 < σ) (_ht : 0 < t) {g : ℝ → E}
    (hg_int : IntegrableOn g (Ioo 0 t)) :
    Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
      ((t - p.1) ^ (σ - 1) / Real.Gamma σ) • g p.2)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  have hG1 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → E := fun p ↦ ((t - p.1) ^ (σ - 1) / Real.Gamma σ) • g p.2
  have hmeas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
    (((((measurable_const.sub measurable_fst).pow_const _).div_const _).aestronglyMeasurable).smul
      hg_int.1.comp_snd).indicator hS
  rw [integrable_prod_iff' hmeas]
  have hslice_u : ∀ u ∈ Ioo 0 t, IntegrableOn (fun s ↦ G (s, u)) (Ioo u t) := fun u hu ↦ by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (σ - 1)) volume u t := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - u)
        (r := σ - 1) (by linarith)).comp_sub_left t).symm
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).1 h1).div_const
      (Real.Gamma σ)).smul_const (g u)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
      exact hslice_u u hu)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hus : u < s
    · simp [S, G, hus, hs.2]
    · simp [S, hus]
  · have hdom : IntegrableOn (fun u ↦ (t ^ σ / Real.Gamma (σ + 1)) * ‖g u‖) (Ioo 0 t) :=
      hg_int.norm.const_mul _
    refine hdom.mono' hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsub_u : (∫ s in Ioo 0 t, ‖S.indicator G (s, u)‖) = ∫ s in Ioo u t, ‖G (s, u)‖ := by
      simpa only [norm_indicator_eq_indicator_norm] using
        setIntegral_Ioo_indicator_lt_left_hilbert hu (fun p ↦ ‖G p‖)
    rw [hsub_u]
    have hcomp : ∫ s in Ioo u t, ‖G (s, u)‖ =
        ((t - u) ^ σ / Real.Gamma (σ + 1)) * ‖g u‖ := by
      simp_rw [G, norm_smul, Real.norm_eq_abs, integral_mul_const]
      congr 1
      have hpos : ∫ s in Ioo u t, |(t - s) ^ (σ - 1) / Real.Gamma σ| =
          ∫ s in Ioo u t, (t - s) ^ (σ - 1) / Real.Gamma σ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
      rw [hpos, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
          (fun r : ℝ ↦ r ^ (σ - 1)) t, sub_self, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
      field_simp [hσ.ne', hG.ne']
    rw [hcomp]
    gcongr
    · linarith [hu.2]
    · linarith [hu.1]

private lemma integrableOn_riemannLiouvilleIntegral_hilbert {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 T) :
    IntegrableOn (riemannLiouvilleIntegral σ 0 g) (Ioo 0 T) := by
  rcases hT.eq_or_lt with rfl | _
  · simp
  have hg_int : IntegrableOn g (Ioo 0 T) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1 hg
  have hprod := (integrable_triangle_kernel_Ioo_hilbert hσ g hg_int).integral_prod_left
  refine hprod.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [riemannLiouvilleIntegral_def]
  exact setIntegral_Ioo_indicator_lt_right_hilbert hs
    (fun p ↦ ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • g p.2)

private lemma riemannLiouvilleIntegral_of_deriv_eq_hilbert {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) {h : ℝ → E}
    (hh_int : IntervalIntegrable (deriv h) volume 0 T)
    (hh_ftc : ∀ s ∈ Icc 0 T, ∫ u in (0 : ℝ)..s, deriv h u = h s - h 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral σ 0 (fun s ↦ h s - h 0) t =
      ∫ s in (0 : ℝ)..t, riemannLiouvilleIntegral σ 0 (deriv h) s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  have hdu_int : IntegrableOn (deriv h) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1 hh_int).mono_set
      (Ioo_subset_Ioo_right ht.2)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let G₁ : ℝ × ℝ → E := fun p ↦ ((t - p.1) ^ (σ - 1) / Real.Gamma σ) • deriv h p.2
  let G₂ : ℝ × ℝ → E := fun p ↦ ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • deriv h p.2
  have hprod₁ := integrable_triangle_kernel_left_Ioo_hilbert hσ ht_pos hdu_int
  have hprod₂ := integrable_triangle_kernel_Ioo_hilbert hσ (deriv h) hdu_int
  have hlhs : riemannLiouvilleIntegral σ 0 (fun s ↦ h s - h 0) t =
      ∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₁ (s, u) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← hh_ftc s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hs)),
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo, ← integral_smul,
      setIntegral_Ioo_indicator_lt_right_hilbert hs G₁]
  have hrhs : (∫ s in (0 : ℝ)..t, riemannLiouvilleIntegral σ 0 (deriv h) s) =
      ∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₂ (s, u) := by
    rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [riemannLiouvilleIntegral_def, setIntegral_Ioo_indicator_lt_right_hilbert hs G₂]
  have heq₁ : (∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₁ (s, u)) =
      ∫ u in Ioo 0 t, ((t - u) ^ σ / Real.Gamma (σ + 1)) • deriv h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [setIntegral_Ioo_indicator_lt_left_hilbert hu G₁]; dsimp only [G₁]
    rw [integral_smul_const]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
        (fun r : ℝ ↦ r ^ (σ - 1)) t, sub_self, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
    field_simp [hσ.ne', hG.ne']
  have heq₂ : (∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₂ (s, u)) =
      ∫ u in Ioo 0 t, ((t - u) ^ σ / Real.Gamma (σ + 1)) • deriv h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [setIntegral_Ioo_indicator_lt_left_hilbert hu G₂]; dsimp only [G₂]
    rw [integral_smul_const]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
        (fun r : ℝ ↦ r ^ (σ - 1)) u, sub_self, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
    field_simp [hσ.ne', hG.ne']
  rw [hlhs, hrhs]
  have hfub₁ : (∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₁ (s, u)) =
      ∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₁ (s, u) := integral_integral_swap hprod₁
  have hfub₂ : (∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₂ (s, u)) =
      ∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₂ (s, u) := integral_integral_swap hprod₂
  rw [hfub₁, hfub₂, heq₁, heq₂]

/-- Every literal Bochner Caputo solution `IsStrictHilbertLangevinSol` is a regularized Caputo
solution `IsRegularizedHilbertLangevinSol`. -/
theorem IsStrictHilbertLangevinSol.toRegularized {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : HilbertBasis ι ℂ H)
    {A : H →ₗ.[ℂ] H} {α β T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) {φ ψ : H} {f u : ℝ → H}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hu : IsStrictHilbertLangevinSol A α β T φ ψ f u) :
    IsRegularizedHilbertLangevinSol A α β T φ ψ f u := by
  let g : ℝ → H := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 u t
  obtain ⟨hu_ac, hu0, _, hg_ac, _, hu_dom, hAu_ac, hAu_RL, _, _, heq⟩ := hu
  let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0
  change AbsolutelyContinuousOnInterval g 0 T at hg_ac
  change AbsolutelyContinuousOnInterval Au 0 T at hAu_ac
  change ∀ s ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv Au) s at hAu_RL
  change ∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t + caputoDeriv β 0 Au t = f t at heq
  have hu_ftc := MeasureTheory.hilbert_ae_differentiableAt_of_ac hT.le hu_ac v
  have hg_ftc := MeasureTheory.hilbert_ae_differentiableAt_of_ac hT.le hg_ac v
  have hAu_ftc := MeasureTheory.hilbert_ae_differentiableAt_of_ac hT.le hAu_ac v
  have hu_cont : ContinuousOn u (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hu_ac.continuousOn
  have hg_cont : ContinuousOn g (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hg_ac.continuousOn
  have hAu_cont : ContinuousOn Au (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using hAu_ac.continuousOn
  have hφ_dom : φ ∈ A.domain := hu0 ▸ hu_dom 0 ⟨le_rfl, hT.le⟩
  have hAu0 : Au 0 = A ⟨φ, hφ_dom⟩ := by
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    dsimp only [Au]; rw [dite_eq_left h0T]; congr 1; ext; exact hu0
  have hAu_sub_RL : ∀ s ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0
      (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0) s :=
    fun s hs ↦ by
      have hcongr :
          EqOn (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0)
            (fun r ↦ Au r - A ⟨φ, hφ_dom⟩) (Icc 0 s) := fun r hr ↦ by
        have hrT : r ∈ Icc 0 T := Icc_subset_Icc_right hs.2 hr
        dsimp only [Au]; rw [dite_eq_left hrT, dite_eq_left hrT]
      exact (ContinuousOn.congr ((hAu_cont.sub continuousOn_const).mono
        (Icc_subset_Icc_right hs.2)) hcongr).riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
  refine isRegularizedHilbertLangevinSol_iff.2 ⟨hu_cont, hu0, hφ_dom, hu_dom,
    hAu_cont.mono Ioc_subset_Icc_self, hAu_sub_RL, ⟨g, hg_cont, by simp [g], ?_, ?_⟩⟩
  · intro t ht
    have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - φ) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral 1 0 g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hrl := riemannLiouvilleIntegral_of_deriv_eq_hilbert (sub_pos.mpr hα.2) hT.le
        hu_ftc.2.1 hu_ftc.2.2 (Ioo_subset_Icc_self hs)
      rw [hu0] at hrl
      rw [hrl, riemannLiouvilleIntegral_one_eq_intervalIntegral_hilbert hs.1.le]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le hs.1.le] at hr
      rw [← caputoDeriv_def]
      simp [g, hr.1.ne']
    exact (hasDerivAt_riemannLiouvilleIntegral_one_hilbert hg_cont ht).congr_of_eventuallyEq hev
  · intro t ht
    have hev : (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ) s +
          riemannLiouvilleIntegral (1 - β) 0
            (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0) s)
          =ᶠ[𝓝 t] riemannLiouvilleIntegral 1 0 f := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h1 := riemannLiouvilleIntegral_of_deriv_eq_hilbert (sub_pos.mpr hβ.2) hT.le
        hg_ftc.2.1 hg_ftc.2.2 (Ioo_subset_Icc_self hs)
      have h2 := riemannLiouvilleIntegral_of_deriv_eq_hilbert (sub_pos.mpr hβ.2) hT.le
        hAu_ftc.2.1 hAu_ftc.2.2 (Ioo_subset_Icc_self hs)
      rw [show g 0 = ψ by (simp [g])] at h1
      rw [hAu0] at h2
      have hcongr2 : riemannLiouvilleIntegral (1 - β) 0
          (fun r ↦ if hr : r ∈ Icc 0 T then A ⟨u r, hu_dom r hr⟩ - A ⟨φ, hφ_dom⟩ else 0) s =
          riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ Au r - A ⟨φ, hφ_dom⟩) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦ by
          have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2.le⟩
          dsimp only [Au]; rw [dite_eq_left hrT, dite_eq_left hrT]
      have hg_rl_int : IntervalIntegrable (riemannLiouvilleIntegral (1 - β) 0 (deriv g))
          volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).2
          ((integrableOn_riemannLiouvilleIntegral_hilbert (sub_pos.mpr hβ.2) hT.le
            hg_ftc.2.1).mono_set (Ioo_subset_Ioo_right hs.2.le))
      have hAu_rl_int : IntervalIntegrable (riemannLiouvilleIntegral (1 - β) 0 (deriv Au))
          volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).2
          ((integrableOn_riemannLiouvilleIntegral_hilbert (sub_pos.mpr hβ.2) hT.le
            hAu_ftc.2.1).mono_set (Ioo_subset_Ioo_right hs.2.le))
      rw [hcongr2, h1, h2, ← intervalIntegral.integral_add hg_rl_int hAu_rl_int,
        riemannLiouvilleIntegral_one_eq_intervalIntegral_hilbert hs.1.le]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le hs.1.le] at hr
      rw [← caputoDeriv_def, ← caputoDeriv_def]
      exact heq r ⟨hr.1, hr.2.trans hs.2.le⟩
    exact (hasDerivAt_riemannLiouvilleIntegral_one_hilbert hf_cont ht).congr_of_eventuallyEq hev

end StrictDefinition

/-! ### Uniqueness and Homogeneous Existence for Theorem 1.2 (`\label{theorem1}`) -/

section StrictWellPosedness

/-- **Uniqueness for literal Bochner Caputo Hilbert-space Langevin solutions**
(`\label{theorem1}`): any `IsStrictHilbertLangevinSol` equals `hilbertLangevinSol v lam α β φ ψ f`
on `[0, T]`. -/
theorem eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T)
    {φ ψ : H} {f u : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hu : IsStrictHilbertLangevinSol A α β T φ ψ f u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = hilbertLangevinSol v lam α β φ ψ f t :=
  eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol hA v hv hlam hα hβ hT hf_cont
    (hu.toRegularized v hα hβ hT hf_cont) ht

private lemma summable_inner_norm_sq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ι ℂ H) (x : H) :
    Summable fun k : ι ↦ ‖⟪v k, x⟫_ℂ‖ ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (v.repr x).2
  refine h.congr fun k ↦ ?_
  simp [← v.repr_apply_apply]

private lemma hasDerivAt_mittagLeffler_one_neg_rpow {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Complex.mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ)))
      (-(lam : ℂ) * ((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
  have hd := Complex.hasDerivAt_ofReal_rpow_mul_mittagLeffler hα 1 (-(lam : ℂ)) ht
  have hev : (fun s : ℝ ↦ Complex.mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((s ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((1 : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.ofReal_mul, neg_mul]
  have hd' := hd.congr_of_eventuallyEq hev
  convert hd' using 1
  have hshift := Complex.mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα)
    0 (-((lam * t ^ α : ℝ) : ℂ))
  rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at hshift
  have hpow : ((t ^ (α - 1) : ℝ) : ℂ) = ((t ^ (-1 : ℝ) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, show α - 1 = -1 + α by ring, Real.rpow_add ht]
  rw [show (1 : ℝ) - 2 = -1 by ring, show (1 : ℝ) - 1 = 0 by ring, Complex.ofReal_zero]
  simp only [Complex.ofReal_mul, neg_mul] at hshift ⊢
  rw [← hshift, hpow]
  ring

private lemma hasDerivAt_rpow_mul_mittagLeffler_alpha_add_one {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ)))
      (((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
  have hd := Complex.hasDerivAt_ofReal_rpow_mul_mittagLeffler hα (α + 1) (-(lam : ℂ)) ht
  have hev : (fun s : ℝ ↦ ((s ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((s ^ ((α + 1) - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    simp only [add_sub_cancel_right, Complex.ofReal_mul, neg_mul]
  have hd' := hd.congr_of_eventuallyEq hev
  convert hd' using 1
  rw [show α + 1 - 2 = α - 1 by ring, show α + 1 - 1 = α by ring]
  push_cast; ring

private lemma intervalIntegral_eq_sub_of_continuousOn_deriv_hilbert {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F q : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hF_cont : ContinuousOn F (Icc 0 T)) (hq_int : IntervalIntegrable q volume 0 T)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt F (q t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, q s = F t - F 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT, uIcc_of_le ht_pos.le]; exact Icc_subset_Icc_right ht.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
    (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hq_int.mono_set hsub) ?_ ?_
  · exact (hF_cont.continuousWithinAt ⟨le_rfl, hT⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Iio t, isOpen_Iio, ht_pos, fun _ hx ↦ ⟨hx.2.le, hx.1.le.trans ht.2⟩⟩))
  · exact (hF_cont.continuousWithinAt ht).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Ioi 0, isOpen_Ioi, ht_pos, fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans ht.2⟩⟩))

private lemma riemannLiouvilleIntegral_complex_const_mul (σ a : ℝ) (c : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleIntegral σ a (fun s ↦ c * g s) t = c * riemannLiouvilleIntegral σ a g t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul]; ring

private lemma integrableOn_rpow_sub_mul_rpow_Ioo {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ a * s ^ b) (Ioo 0 t) := by
  have hbeta := Complex.betaIntegral_convergent (u := ((b + 1 : ℝ) : ℂ))
    (v := ((a + 1 : ℝ) : ℂ)) (by simpa using (by linarith : 0 < b + 1))
    (by simpa using (by linarith : 0 < a + 1))
  have hbeta_real : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ a * u ^ b) (Ioo 0 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hbeta.norm).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [norm_mul, show ((b + 1 : ℝ) : ℂ) - 1 = (b : ℂ) by push_cast; ring,
      show ((a + 1 : ℝ) : ℂ) - 1 = (a : ℂ) by push_cast; ring,
      show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_cpow_eq_rpow_re_of_pos hu1,
      Complex.ofReal_re, Complex.ofReal_re, mul_comm]
  have hmap : IntegrableOn (fun u : ℝ ↦ t ^ (a + b + 1) * ((1 - u) ^ a * u ^ b)) (Ioo 0 1) :=
    hbeta_real.const_mul _
  have hdiff : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ ↦ t * u) t (Ioo 0 1) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul t).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ t * u) (Ioo 0 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hsub := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (g := fun s : ℝ ↦ (t - s) ^ a * s ^ b) measurableSet_Ioo hdiff hinj).2
  have himg_eq : (fun u : ℝ ↦ t * u) '' Ioo (0 : ℝ) 1 = Ioo 0 t := by
    ext s; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨mul_pos ht hu0, by nlinarith⟩
    · rintro ⟨hs0, hst⟩
      exact ⟨s / t, ⟨div_pos hs0 ht, (div_lt_one ht).2 hst⟩, mul_div_cancel₀ s ht.ne'⟩
  rw [himg_eq] at hsub
  refine hsub (hmap.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo)
  have hts : t - t * u = t * (1 - u) := by ring
  have hpow : (t - t * u) ^ a * (t * u) ^ b = t ^ (a + b) * ((1 - u) ^ a * u ^ b) := by
    rw [hts, Real.mul_rpow ht.le (sub_nonneg.mpr hu.2.le), Real.mul_rpow ht.le hu.1.le,
      Real.rpow_add ht]
    ring
  rw [smul_eq_mul, abs_of_pos ht, hpow, Real.rpow_add ht, Real.rpow_one]; ring

private lemma scalarHomog_ac_and_deriv {α β lam T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hT : 0 < T) (hlam : 0 ≤ lam) (φ ψ : ℂ) :
    let y : ℝ → ℂ := Complex.scalarLangevinSol α β lam φ ψ 0
    let g : ℝ → ℂ := Complex.scalarLangevinAlphaDeriv α β lam ψ 0
    let qy : ℝ → ℂ := fun t ↦ ψ * ((t ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ))
    let qg : ℝ → ℂ := fun t ↦ -(lam : ℂ) * qy t
    AbsolutelyContinuousOnInterval y 0 T ∧ (∀ᵐ t, t ∈ Ioo 0 T → deriv y t = qy t) ∧
      AbsolutelyContinuousOnInterval g 0 T ∧ (∀ᵐ t, t ∈ Ioo 0 T → deriv g t = qg t) ∧
      (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = g t) ∧
      (∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t + (lam : ℂ) * caputoDeriv β 0 y t = 0) := by
  intro y g qy qg
  let M : ℝ := mlNegConst hα α
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 T := by
    simpa using intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := α - 1)
      (by linarith [hα.1])
  have hqy_cont : ContinuousOn qy (Ioi 0) := by
    refine (continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
      (continuousOn_id.rpow_const fun x (hx : x ∈ Ioi 0) ↦ Or.inl hx.ne'))).mul
      ((Complex.differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp_continuousOn
        ((Complex.ofRealCLM.continuous.comp_continuousOn (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.1.le))).neg))
  have hqy_int : IntervalIntegrable qy volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1
      (hpow_int.norm.const_mul (‖ψ‖ * M))).mono'
      (hqy_cont.aestronglyMeasurable measurableSet_Ioi |>.mono_set Ioo_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [qy]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc ‖ψ‖ * t ^ (α - 1) * ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖
        ≤ ‖ψ‖ * t ^ (α - 1) * M :=
          mul_le_mul_of_nonneg_left (norm_mittagLeffler_neg_mul_rpow_le hα α hlam ht.1.le)
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.1.le _))
      _ = ‖ψ‖ * M * t ^ (α - 1) := by ring
  have hqg_int : IntervalIntegrable qg volume 0 T := hqy_int.const_mul (-(lam : ℂ))
  have hy_hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (qy t) t := fun t ht ↦ by
    have h1 := (hasDerivAt_mittagLeffler_one_neg_rpow hα.1 lam ht.1).const_mul φ
    have h2 := (hasDerivAt_rpow_mul_mittagLeffler_alpha_add_one hα.1 lam ht.1).const_mul
      (ψ + (lam : ℂ) * φ)
    have hsum := (h1.add h2).add_const (0 : ℂ)
    have hy_eq_fn : (fun s : ℝ ↦
          ((fun r ↦ φ * Complex.mittagLeffler (α : ℂ) 1 (-((lam * r ^ α : ℝ) : ℂ))) +
            fun r ↦ (ψ + (lam : ℂ) * φ) * (((r ^ α : ℝ) : ℂ) *
              Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ)))) s +
            0) = y := by
      ext s; simp only [Pi.add_apply, y, Complex.scalarLangevinSol_def, Pi.zero_apply,
        Complex.real_smul, mul_zero, intervalIntegral.integral_zero, add_zero]; ring
    rw [hy_eq_fn] at hsum
    convert hsum using 1; dsimp only [qy]; ring
  have hg_hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (qg t) t := fun t ht ↦ by
    have h1 := (hasDerivAt_mittagLeffler_one_neg_rpow hα.1 lam ht.1).const_mul ψ
    have hg_eq_fn : (fun s : ℝ ↦
        ψ * Complex.mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) = g := by
      ext s; simp [g, Complex.scalarLangevinAlphaDeriv_def]
    rw [hg_eq_fn] at h1
    convert h1 using 1; dsimp only [qg, qy]; ring
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    Complex.continuousOn_scalarLangevinSol hα.1 hβ.1 hT.le φ ψ continuousOn_const
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hpow : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le
    have hml1 : Continuous (fun t : ℝ ↦
        Complex.mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ))) :=
      (Complex.differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp
        ((Complex.ofRealCLM.continuous.comp (continuous_const.mul hpow)).neg)
    have hg_eq_fn : g = fun s : ℝ ↦
        ψ * Complex.mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ)) := by
      ext s; simp [g, Complex.scalarLangevinAlphaDeriv_def]
    rw [hg_eq_fn]; exact (continuous_const.mul hml1).continuousOn
  have hy_ftc : ∀ s ∈ Icc 0 T, ∫ r in (0 : ℝ)..s, qy r = y s - y 0 := fun s hs ↦
    intervalIntegral_eq_sub_of_continuousOn_deriv_hilbert hT.le hy_cont hqy_int hy_hasDeriv hs
  have hg_ftc : ∀ s ∈ Icc 0 T, ∫ r in (0 : ℝ)..s, qg r = g s - g 0 := fun s hs ↦
    intervalIntegral_eq_sub_of_continuousOn_deriv_hilbert hT.le hg_cont hqg_int hg_hasDeriv hs
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
        (m := fun r ↦ ‖qy r‖ₑ) (by rw [uIoc_of_le hT.le]; exact hqy_int.1.2.ne) fun s hs r hr ↦ ?_
    rw [uIcc_of_le hT.le] at hs hr
    wlog hsr : s ≤ r generalizing s r
    · rw [edist_comm, uIoc_comm]; exact this r hr s hs (le_of_not_ge hsr)
    have hsub : uIcc 0 r ⊆ uIcc 0 T := by
      rw [uIcc_of_le hT.le, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have hsub2 : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hT.le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hdiff : y r - y s = ∫ τ in s..r, qy τ := by
      have h1 := hy_ftc r hr; have h2 := hy_ftc s hs
      rw [show y r - y s = (y r - y 0) - (y s - y 0) by ring, ← h1, ← h2]
      exact intervalIntegral.integral_interval_sub_left (hqy_int.mono_set hsub)
        (hqy_int.mono_set hsub2)
    rw [edist_comm, eDist_eq_eNorm_sub, hdiff, uIoc_of_le hsr, intervalIntegral.integral_of_le hsr]
    exact eNorm_integral_le_lintegral_eNorm qy
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
        (m := fun r ↦ ‖qg r‖ₑ) (by rw [uIoc_of_le hT.le]; exact hqg_int.1.2.ne) fun s hs r hr ↦ ?_
    rw [uIcc_of_le hT.le] at hs hr
    wlog hsr : s ≤ r generalizing s r
    · rw [edist_comm, uIoc_comm]; exact this r hr s hs (le_of_not_ge hsr)
    have hsub : uIcc 0 r ⊆ uIcc 0 T := by
      rw [uIcc_of_le hT.le, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have hsub2 : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hT.le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hdiff : g r - g s = ∫ τ in s..r, qg τ := by
      have h1 := hg_ftc r hr; have h2 := hg_ftc s hs
      rw [show g r - g s = (g r - g 0) - (g s - g 0) by ring, ← h1, ← h2]
      exact intervalIntegral.integral_interval_sub_left (hqg_int.mono_set hsub)
        (hqg_int.mono_set hsub2)
    rw [edist_comm, eDist_eq_eNorm_sub, hdiff, uIoc_of_le hsr, intervalIntegral.integral_of_le hsr]
    exact eNorm_integral_le_lintegral_eNorm qg
  have hcap_y_α : ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = g t := fun t ht ↦ by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦
        (hy_hasDeriv s ⟨hs.1, hs.2.trans_le ht.2⟩).deriv,
      show qy = fun s : ℝ ↦ ψ * (((s ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (α : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) from
        funext fun s ↦ by dsimp only [qy]; simp [neg_mul]; ring,
      riemannLiouvilleIntegral_complex_const_mul,
      MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler
        (sub_pos.mpr hα.2) hα.1 hα.1 (-(lam : ℂ)) ht.1]
    simp [g, Complex.scalarLangevinAlphaDeriv_def, Real.rpow_zero, neg_mul]
  have hcap_y_β : ∀ t ∈ Ioc 0 T, caputoDeriv β 0 y t =
      ψ * ((t ^ (α - β) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) :=
    fun t ht ↦ by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦
          (hy_hasDeriv s ⟨hs.1, hs.2.trans_le ht.2⟩).deriv,
        show qy = fun s : ℝ ↦ ψ * (((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) from
          funext fun s ↦ by dsimp only [qy]; simp [neg_mul]; ring,
        riemannLiouvilleIntegral_complex_const_mul,
        MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler
          (sub_pos.mpr hβ.2) hα.1 hα.1 (-(lam : ℂ)) ht.1,
        show α + (1 - β) - 1 = α - β by ring, show α + (1 - β) = α - β + 1 by ring, neg_mul]
      push_cast; ring
  have hcap_g_β : ∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t =
      -(lam : ℂ) * (ψ * ((t ^ (α - β) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) :=
    fun t ht ↦ by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦
          (hg_hasDeriv s ⟨hs.1, hs.2.trans_le ht.2⟩).deriv,
        show qg = fun s : ℝ ↦ (-(lam : ℂ) * ψ) * (((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) from
          funext fun s ↦ by dsimp only [qg, qy]; simp [neg_mul]; ring,
        riemannLiouvilleIntegral_complex_const_mul,
        MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler
          (sub_pos.mpr hβ.2) hα.1 hα.1 (-(lam : ℂ)) ht.1,
        show α + (1 - β) - 1 = α - β by ring, show α + (1 - β) = α - β + 1 by ring, neg_mul]
      push_cast; ring
  refine ⟨hy_ac, Eventually.of_forall fun t ht ↦ (hy_hasDeriv t ht).deriv, hg_ac,
    Eventually.of_forall fun t ht ↦ (hg_hasDeriv t ht).deriv, hcap_y_α, fun t ht ↦ ?_⟩
  rw [hcap_g_β t ht, hcap_y_β t ht]
  ring

/-- **Literal Bochner Caputo existence in Theorem 1.2 (`\label{theorem1}`)** for homogeneous
forcing $f = 0$ and $\varphi, \psi \in D(A)$: `hilbertLangevinSol v lam α β φ ψ 0` satisfies
`IsStrictHilbertLangevinSol A α β T φ ψ 0`. -/
theorem hilbertLangevinSol_isStrictHilbertLangevinSol_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T)
    (φ ψ : A.domain) :
    IsStrictHilbertLangevinSol A α β T φ ψ 0 (hilbertLangevinSol v lam α β φ ψ 0) := by
  let u := hilbertLangevinSol v lam α β φ ψ 0
  let g := hilbertLangevinAlphaDeriv v lam α β ψ 0
  let yk : ℕ → ℝ → ℂ :=
    fun k ↦ Complex.scalarLangevinSol α β (lam k) ⟪v k, (φ : H)⟫_ℂ ⟪v k, (ψ : H)⟫_ℂ 0
  let gk : ℕ → ℝ → ℂ :=
    fun k ↦ Complex.scalarLangevinAlphaDeriv α β (lam k) ⟪v k, (ψ : H)⟫_ℂ 0
  let lyk : ℕ → ℝ → ℂ := fun k t ↦ (lam k : ℂ) * yk k t
  have hsc := fun k ↦ scalarHomog_ac_and_deriv (lam := lam k) hα hβ hT (hlam k)
    ⟪v k, (φ : H)⟫_ℂ ⟪v k, (ψ : H)⟫_ℂ
  have hψ_dom_sum : Summable fun k : ℕ ↦ (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
    (LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv ψ).1 ψ.2
  have hφ_dom_sum : Summable fun k : ℕ ↦ (lam k) ^ 2 * ‖⟪v k, (φ : H)⟫_ℂ‖ ^ 2 :=
    (LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv φ).1 φ.2
  let M : ℝ := mlNegConst hα α
  have hM_pos : 0 < M := mlNegConst_pos hα α
  let Cψ : ℝ := Real.sqrt (∑' k : ℕ, ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2)
  let CAψ : ℝ := Real.sqrt (∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2)
  let Bu : ℝ → ℝ := fun s ↦ M * Cψ * s ^ (α - 1)
  let Bg : ℝ → ℝ := fun s ↦ M * CAψ * s ^ (α - 1)
  have hyk_term_le : ∀ {s : ℝ} (hs : 0 ≤ s) (k : ℕ),
      (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
        ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖) ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := by
    intro s hs k
    have hml : ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖ ≤ M :=
      norm_mittagLeffler_neg_mul_rpow_le hα α (hlam k) hs
    have h1 : ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
        ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖ ≤
        (M * s ^ (α - 1)) * ‖⟪v k, (ψ : H)⟫_ℂ‖ := by
      calc ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
            ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖
          ≤ ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) * M :=
            mul_le_mul_of_nonneg_left (a := ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1)) hml
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs _))
        _ = (M * s ^ (α - 1)) * ‖⟪v k, (ψ : H)⟫_ℂ‖ := by ring
    have h0 : 0 ≤ ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
        ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs _)) (norm_nonneg _)
    calc (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
            ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖) ^ 2
        ≤ ((M * s ^ (α - 1)) * ‖⟪v k, (ψ : H)⟫_ℂ‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (M * s ^ (α - 1)) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := by ring
  have hgk_term_le : ∀ {s : ℝ} (hs : 0 ≤ s) (k : ℕ),
      (lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
        ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖)) ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by
    intro s hs k
    have hml : ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖ ≤ M :=
      norm_mittagLeffler_neg_mul_rpow_le hα α (hlam k) hs
    have h1 : lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
        ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖) ≤
        (M * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by
      calc lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
            ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖)
          ≤ lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) * M) :=
            mul_le_mul_of_nonneg_left (a := lam k)
              (mul_le_mul_of_nonneg_left (a := ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1)) hml
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs _)))
              (hlam k)
        _ = (M * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by ring
    have h0 : 0 ≤ lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
        ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖) :=
      mul_nonneg (hlam k)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs _)) (norm_nonneg _))
    calc (lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
            ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖)) ^ 2
        ≤ ((M * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (M * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by ring
  have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 T := by
    simpa using intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := α - 1)
      (by linarith [hα.1])
  have hBu_int : IntegrableOn Bu (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hrpow_int.const_mul (M * Cψ))
  have hBg_int : IntegrableOn Bg (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hrpow_int.const_mul (M * CAψ))
  have hBu_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Real.sqrt (∑' k : ℕ, ‖deriv (yk k) s‖ ^ 2) ≤ Bu s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_all : ∀ᵐ s, ∀ k : ℕ, s ∈ Ioo 0 T → deriv (yk k) s =
        ⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ)) :=
      ae_all_iff.2 fun k ↦ (hsc k).2.1
    refine hae_all.mono fun s hs hs_mem ↦ ?_
    have hMs : 0 ≤ M * s ^ (α - 1) := mul_nonneg hM_pos.le (Real.rpow_nonneg hs_mem.1.le _)
    have hterm : ∀ k : ℕ, ‖deriv (yk k) s‖ ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := fun k ↦ by
      rw [hs k hs_mem, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs_mem.1.le _)]
      exact hyk_term_le hs_mem.1.le k
    have hsum_bd : ∑' k : ℕ, ‖deriv (yk k) s‖ ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := by
      have hdom := (summable_inner_norm_sq v (ψ : H)).mul_left ((M * s ^ (α - 1)) ^ 2)
      exact ((hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm).tsum_le_tsum hterm hdom).trans_eq
        tsum_mul_left
    calc Real.sqrt (∑' k : ℕ, ‖deriv (yk k) s‖ ^ 2)
        ≤ Real.sqrt ((M * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_bd
      _ = (M * s ^ (α - 1)) * Cψ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMs]
      _ = Bu s := by dsimp only [Bu]; ring
  have hBg_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Real.sqrt (∑' k : ℕ, ‖deriv (gk k) s‖ ^ 2) ≤ Bg s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_all : ∀ᵐ s, ∀ k : ℕ, s ∈ Ioo 0 T → deriv (gk k) s =
        -(lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))) :=
      ae_all_iff.2 fun k ↦ (hsc k).2.2.2.1
    refine hae_all.mono fun s hs hs_mem ↦ ?_
    have hMs : 0 ≤ M * s ^ (α - 1) := mul_nonneg hM_pos.le (Real.rpow_nonneg hs_mem.1.le _)
    have hterm : ∀ k : ℕ, ‖deriv (gk k) s‖ ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := fun k ↦ by
      rw [hs k hs_mem, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hlam k),
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs_mem.1.le _)]
      exact hgk_term_le hs_mem.1.le k
    have hsum_bd : ∑' k : ℕ, ‖deriv (gk k) s‖ ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := by
      have hdom := hψ_dom_sum.mul_left ((M * s ^ (α - 1)) ^ 2)
      exact ((hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm).tsum_le_tsum hterm hdom).trans_eq
        tsum_mul_left
    calc Real.sqrt (∑' k : ℕ, ‖deriv (gk k) s‖ ^ 2)
        ≤ Real.sqrt ((M * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_bd
      _ = (M * s ^ (α - 1)) * CAψ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMs]
      _ = Bg s := by dsimp only [Bg]; ring
  have hlyk_ac : ∀ k : ℕ, AbsolutelyContinuousOnInterval (lyk k) 0 T := fun k ↦ by
    have hlip : LipschitzWith ‖(lam k : ℂ)‖₊ (fun z : ℂ ↦ (lam k : ℂ) * z) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]
    exact hlip.comp_absolutelyContinuousOnInterval (hsc k).1
  have hlyk_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Summable (fun k : ℕ ↦ ‖deriv (lyk k) s‖ ^ 2) ∧
        Real.sqrt (∑' k : ℕ, ‖deriv (lyk k) s‖ ^ 2) ≤ Bg s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_all : ∀ᵐ s, ∀ k : ℕ, s ∈ Ioo 0 T → deriv (yk k) s =
        ⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ)) :=
      ae_all_iff.2 fun k ↦ (hsc k).2.1
    have hae_gk : ∀ᵐ s, ∀ k : ℕ, s ∈ Ioo 0 T → deriv (gk k) s =
        -(lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))) :=
      ae_all_iff.2 fun k ↦ (hsc k).2.2.2.1
    refine (hae_all.and hae_gk).mono fun s ⟨hs1, hs2⟩ hs_mem ↦ ?_
    have hMs : 0 ≤ M * s ^ (α - 1) := mul_nonneg hM_pos.le (Real.rpow_nonneg hs_mem.1.le _)
    have hnorm_eq : ∀ k : ℕ, ‖deriv (lyk k) s‖ ^ 2 = ‖deriv (gk k) s‖ ^ 2 := fun k ↦ by
      have hd : deriv (lyk k) s = (lam k : ℂ) * deriv (yk k) s := deriv_const_mul_field _
      simp only [hd, hs1 k hs_mem, hs2 k hs_mem, norm_mul, norm_neg]
    have hsum_gk : Summable fun k : ℕ ↦ ‖deriv (gk k) s‖ ^ 2 := by
      refine (hψ_dom_sum.mul_left ((M * s ^ (α - 1)) ^ 2)).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      rw [hs2 k hs_mem, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hlam k),
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs_mem.1.le _)]
      exact hgk_term_le hs_mem.1.le k
    refine ⟨hsum_gk.congr fun k ↦ (hnorm_eq k).symm, ?_⟩
    simp_rw [hnorm_eq]
    have hsum_bd : ∑' k : ℕ, ‖deriv (gk k) s‖ ^ 2 ≤
        (M * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := by
      have hdom := hψ_dom_sum.mul_left ((M * s ^ (α - 1)) ^ 2)
      refine (hsum_gk.tsum_le_tsum (fun k ↦ ?_) hdom).trans_eq tsum_mul_left
      rw [hs2 k hs_mem, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hlam k),
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs_mem.1.le _)]
      exact hgk_term_le hs_mem.1.le k
    calc Real.sqrt (∑' k : ℕ, ‖deriv (gk k) s‖ ^ 2)
        ≤ Real.sqrt ((M * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_bd
      _ = Bg s := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMs]; dsimp only [Bg]; ring
  have hsum_yk_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Summable fun k : ℕ ↦ ‖deriv (yk k) s‖ ^ 2 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_all : ∀ᵐ s, ∀ k : ℕ, s ∈ Ioo 0 T → deriv (yk k) s =
        ⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ)) :=
      ae_all_iff.2 fun k ↦ (hsc k).2.1
    refine hae_all.mono fun s hs hs_mem ↦ ?_
    refine ((summable_inner_norm_sq v (ψ : H)).mul_left ((M * s ^ (α - 1)) ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [hs k hs_mem, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs_mem.1.le _)]
    exact hyk_term_le hs_mem.1.le k
  have hsum_gk_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Summable fun k : ℕ ↦ ‖deriv (gk k) s‖ ^ 2 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_all : ∀ᵐ s, ∀ k : ℕ, s ∈ Ioo 0 T → deriv (gk k) s =
        -(lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))) :=
      ae_all_iff.2 fun k ↦ (hsc k).2.2.2.1
    refine hae_all.mono fun s hs hs_mem ↦ ?_
    refine (hψ_dom_sum.mul_left ((M * s ^ (α - 1)) ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [hs k hs_mem, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hlam k),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs_mem.1.le _)]
    exact hgk_term_le hs_mem.1.le k
  obtain ⟨hyk_l2, hu_ac, _, _⟩ :=
    MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis hT.le v
      (fun k ↦ (hsc k).1) (by simpa [yk, Complex.scalarLangevinSol_zero hα.1.ne'] using
        summable_inner_norm_sq v (φ : H)) hsum_yk_deriv hBu_int hBu_bd
  obtain ⟨_, hg_ac, _, _⟩ := MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis hT.le v
    (fun k ↦ (hsc k).2.2.1) (by simpa [gk, Complex.scalarLangevinAlphaDeriv_def,
      (Real.zero_rpow hα.1.ne')] using summable_inner_norm_sq v (ψ : H))
    hsum_gk_deriv hBg_int hBg_bd
  have hlyk_zero : Summable fun k : ℕ ↦ ‖lyk k 0‖ ^ 2 := by
    refine hφ_dom_sum.congr fun k ↦ ?_
    simp [lyk, yk, Complex.scalarLangevinSol_zero hα.1.ne', mul_pow, Real.norm_of_nonneg (hlam k)]
  obtain ⟨hlyk_l2, hAu_series_ac, _, _⟩ :=
    MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis hT.le v
      hlyk_ac hlyk_zero (hlyk_deriv.mono fun _ h ↦ h.1) hBg_int (hlyk_deriv.mono fun _ h ↦ h.2)
  have hu_eq_fn : (fun t : ℝ ↦ ∑' k : ℕ, yk k t • v k) = u := by
    ext t; simp [u, yk, hilbertLangevinSol_def, Complex.scalarLangevinSol_def]
  have hg_eq_fn : (fun t : ℝ ↦ ∑' k : ℕ, gk k t • v k) = g := by
    ext t; simp [g, gk, hilbertLangevinAlphaDeriv_def, Complex.scalarLangevinAlphaDeriv_def]
  rw [hu_eq_fn] at hu_ac
  rw [hg_eq_fn] at hg_ac
  have hu_dom : ∀ t ∈ Icc 0 T, u t ∈ A.domain := fun t ht ↦
    LinearPMap.mem_domain_of_tsum_hilbertBasis hA v hv (congrFun hu_eq_fn.symm t) (hyk_l2 t ht)
      (by simpa [lyk, norm_mul, mul_pow, Real.norm_of_nonneg (hlam _)] using hlyk_l2 t ht)
  let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0
  have hAu_eq_series : EqOn Au (fun t ↦ ∑' k : ℕ, lyk k t • v k) (Icc 0 T) := fun t ht ↦ by
    dsimp only [Au]
    rw [dite_eq_left ht, LinearPMap.apply_tsum_hilbertBasis hA v hv (congrFun hu_eq_fn.symm t)
      (hyk_l2 t ht)
      (by simpa [lyk, norm_mul, mul_pow, Real.norm_of_nonneg (hlam _)] using hlyk_l2 t ht)]
  have hAu_ac : AbsolutelyContinuousOnInterval Au 0 T :=
    hAu_series_ac.congr (by simpa [uIcc_of_le hT.le] using hAu_eq_series.symm)
  have hker_Bu : ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s ↦ |(t - s) ^ (-α) / Real.Gamma (1 - α)| * Bu s) (Ioo 0 t) :=
    fun t ht ↦ by
      have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
      have hbeta := (integrableOn_rpow_sub_mul_rpow_Ioo (a := -α) (b := α - 1)
        (by linarith [hα.2]) (by linarith [hα.1]) ht.1).const_mul (M * Cψ / Real.Gamma (1 - α))
      refine hbeta.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [Bu]
      rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG)]; ring
  have hker_Bg : ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s ↦ |(t - s) ^ (-β) / Real.Gamma (1 - β)| * Bg s) (Ioo 0 t) :=
    fun t ht ↦ by
      have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ.2)
      have hbeta := (integrableOn_rpow_sub_mul_rpow_Ioo (a := -β) (b := α - 1)
        (by linarith [hβ.2]) (by linarith [hα.1]) ht.1).const_mul (M * CAψ / Real.Gamma (1 - β))
      refine hbeta.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [Bg]
      rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG)]; ring
  have hcap_u : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) t ∧ caputoDeriv α 0 u t = g t := fun t ht ↦ by
    obtain ⟨hRL, hcap⟩ := MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound hT.le v
      (fun k ↦ (hsc k).1) (by simpa [yk, Complex.scalarLangevinSol_zero hα.1.ne'] using
        summable_inner_norm_sq v (φ : H)) hsum_yk_deriv hBu_int hBu_bd hα (Ioc_subset_Icc_self ht)
      (hker_Bu t ht)
    rw [hu_eq_fn] at hRL hcap
    rw [← hg_eq_fn]
    refine ⟨hRL, hcap.trans (tsum_congr fun k ↦ ?_)⟩
    congr 1
    exact (hsc k).2.2.2.2.1 t ht
  have hcap_g : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t ∧
        caputoDeriv β 0 g t = ∑' k : ℕ, caputoDeriv β 0 (gk k) t • v k := fun t ht ↦ by
    have h := MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound hT.le v (fun k ↦ (hsc k).2.2.1)
      (by simpa [gk, Complex.scalarLangevinAlphaDeriv_def, (Real.zero_rpow hα.1.ne')] using
        summable_inner_norm_sq v (ψ : H))
      hsum_gk_deriv hBg_int hBg_bd hβ (Ioc_subset_Icc_self ht) (hker_Bg t ht)
    rw [hg_eq_fn] at h
    exact h
  have hcap_Au : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv Au) t ∧
        caputoDeriv β 0 Au t = ∑' k : ℕ, (-(caputoDeriv β 0 (gk k) t)) • v k := fun t ht ↦ by
    obtain ⟨hRL_s, hcap_s⟩ := MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound hT.le v hlyk_ac
      hlyk_zero (hlyk_deriv.mono fun _ h ↦ h.1) hBg_int (hlyk_deriv.mono fun _ h ↦ h.2) hβ
      (Ioc_subset_Icc_self ht) (hker_Bg t ht)
    have hRL_Au : RiemannLiouvilleIntegrable (1 - β) 0 (deriv Au) t :=
      hRL_s.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hev_s : Au =ᶠ[𝓝 s] fun r ↦ ∑' k : ℕ, lyk k r • v k := by
          filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
          exact hAu_eq_series (Ioo_subset_Icc_self hr)
        dsimp only
        rw [hev_s.deriv_eq])
    refine ⟨hRL_Au, ?_⟩
    have hderiv_eq :
        caputoDeriv β 0 Au t = caputoDeriv β 0 (fun s ↦ ∑' k : ℕ, lyk k s • v k) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hev_s : Au =ᶠ[𝓝 s] fun r ↦ ∑' k : ℕ, lyk k r • v k := by
        filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
        exact hAu_eq_series (Ioo_subset_Icc_self hr)
      rw [hev_s.deriv_eq]
    rw [hderiv_eq, hcap_s]
    refine tsum_congr fun k ↦ ?_
    congr 1
    have hlyk_cap : caputoDeriv β 0 (lyk k) t = (lam k : ℂ) * caputoDeriv β 0 (yk k) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hd : deriv (lyk k) s = (lam k : ℂ) * deriv (yk k) s := deriv_const_mul_field _
      rw [hd, Complex.real_smul, Complex.real_smul]; ring
    rw [hlyk_cap]
    have hsum0 := (hsc k).2.2.2.2.2 t ht
    linear_combination hsum0
  have hsum_eq : ∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t + caputoDeriv β 0 Au t = 0 := fun t ht ↦ by
    rw [(hcap_g t ht).2, (hcap_Au t ht).2]
    simp_rw [neg_smul]
    rw [tsum_neg, add_neg_cancel]
  have hcap_Au_cont : ContinuousOn (caputoDeriv β 0 Au) (Ioc 0 T) := by
    intro t ht
    let δ₀ : ℝ := t / 2
    have hδ₀ : 0 < δ₀ := half_pos ht.1
    let M₁ : ℝ := mlNegConst hα (α - β + 1)
    let P₀ : ℝ := max (δ₀ ^ (α - β)) (T ^ (α - β))
    have hP₀_pos : 0 < P₀ := lt_max_of_lt_left (Real.rpow_pos_of_pos hδ₀ _)
    have hpow_le : ∀ s ∈ Icc δ₀ T, s ^ (α - β) ≤ P₀ := fun s hs ↦ by
      rcases le_or_gt α β with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos hδ₀ hs.1 (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (hδ₀.trans_le hs.1).le hs.2 (by linarith)).trans (le_max_right _ _)
    have hgk_val : ∀ (k : ℕ) {s : ℝ}, s ∈ Ioc 0 T →
        -(caputoDeriv β 0 (gk k) s) =
          (lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - β) : ℝ) : ℂ) *
            Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ)
              (-((lam k * s ^ α : ℝ) : ℂ))) := fun k {s} hs_ioc ↦ by
      have hrl := MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler
        (sub_pos.mpr hβ.2) hα.1 hα.1 (-(lam k : ℂ)) hs_ioc.1
      rw [riemannLiouvilleIntegral_def, show α + (1 - β) - 1 = α - β by ring,
        show α + (1 - β) = α - β + 1 by ring, neg_mul] at hrl
      have hint_eq :
          (∫ r in Ioo 0 s, ((s - r) ^ (1 - β - 1) / Real.Gamma (1 - β)) • deriv (gk k) r) =
          ∫ r in Ioo 0 s, ((s - r) ^ (1 - β - 1) / Real.Gamma (1 - β)) •
            (-(lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((r ^ (α - 1) : ℝ) : ℂ) *
              Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * r ^ α : ℝ) : ℂ)))) :=
        setIntegral_congr_ae measurableSet_Ioo
          ((hsc k).2.2.2.1.mono fun r hr hm ↦ by
            rw [hr ⟨hm.1, lt_of_lt_of_le hm.2 hs_ioc.2⟩])
      have hconst : (∫ r in Ioo 0 s, ((s - r) ^ (1 - β - 1) / Real.Gamma (1 - β)) •
            (-(lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((r ^ (α - 1) : ℝ) : ℂ) *
              Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * r ^ α : ℝ) : ℂ))))) =
          (-(lam k : ℂ) * ⟪v k, (ψ : H)⟫_ℂ) *
            ∫ r in Ioo 0 s, ((s - r) ^ (1 - β - 1) / Real.Gamma (1 - β)) •
              (((r ^ (α - 1) : ℝ) : ℂ) *
                Complex.mittagLeffler (α : ℂ) (α : ℂ) (-(lam k : ℂ) * ((r ^ α : ℝ) : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [Complex.real_smul, Complex.real_smul, neg_mul]; push_cast; ring
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def, hint_eq, hconst, hrl]
      push_cast; ring
    have hM₁_pos : 0 < M₁ := mlNegConst_pos hα (α - β + 1)
    have hterm_le : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc δ₀ T →
        ‖-(caputoDeriv β 0 (gk k) s)‖ ^ 2 ≤
          (M₁ * P₀) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := fun k {s} hs ↦ by
      have hs_ioc : s ∈ Ioc 0 T := ⟨hδ₀.trans_le hs.1, hs.2⟩
      rw [hgk_val k hs_ioc, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hlam k), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs_ioc.1.le _)]
      have h1 : lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - β) *
          ‖Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ)
            (-((lam k * s ^ α : ℝ) : ℂ))‖) ≤
          (M₁ * P₀) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by
        calc lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - β) *
              ‖Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ)
                (-((lam k * s ^ α : ℝ) : ℂ))‖)
            ≤ lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * P₀ * M₁) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left (hpow_le s hs) (norm_nonneg _))
                  (norm_mittagLeffler_neg_mul_rpow_le hα (α - β + 1) (hlam k) hs_ioc.1.le)
                  (norm_nonneg _) (mul_nonneg (norm_nonneg _) hP₀_pos.le))
                (hlam k)
          _ = (M₁ * P₀) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by ring
      calc (lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - β) *
              ‖Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ)
                (-((lam k * s ^ α : ℝ) : ℂ))‖)) ^ 2
          ≤ ((M₁ * P₀) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (hlam k)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs_ioc.1.le _))
                (norm_nonneg _))) h1 2
        _ = (M₁ * P₀) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by ring
    have hcont_Icc : ContinuousOn (fun s : ℝ ↦ ∑' k : ℕ, (-(caputoDeriv β 0 (gk k) s)) • v k)
        (Icc δ₀ T) := by
      refine HilbertBasis.continuousOn_tsum_of_tail_lt v (fun k ↦ ?_) (fun s hs ↦ ?_)
        (fun δ hδ ↦ ?_)
      · have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (α - β)) (Icc δ₀ T) :=
          continuousOn_id.rpow_const fun x (hx : x ∈ Icc δ₀ T) ↦
            Or.inl (lt_of_lt_of_le hδ₀ hx.1).ne'
        have hml : ContinuousOn (fun s : ℝ ↦
            Complex.mittagLeffler (α : ℂ) ((α - β + 1 : ℝ) : ℂ)
              (-((lam k * s ^ α : ℝ) : ℂ))) (Icc δ₀ T) :=
          (Complex.differentiable_mittagLeffler
            (by simpa using hα.1) _).continuous.comp_continuousOn
            ((Complex.ofRealCLM.continuous.comp_continuousOn (continuousOn_const.mul
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.1.le))).neg)
        refine ContinuousOn.congr ((continuousOn_const (c := (lam k : ℂ))).mul
          (((continuousOn_const (c := ⟪v k, (ψ : H)⟫_ℂ)).mul
            (Complex.ofRealCLM.continuous.comp_continuousOn hpow)).mul hml)) fun s hs ↦ ?_
        simp only [Pi.mul_apply, Function.comp_apply, Complex.ofRealCLM_apply]
        exact hgk_val k ⟨hδ₀.trans_le hs.1, hs.2⟩
      · exact (hψ_dom_sum.mul_left ((M₁ * P₀) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun k ↦ hterm_le k hs)
      · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_tail_zero hψ_dom_sum)
          (δ / ((M₁ * P₀) ^ 2 + 1)) (by positivity)
        refine ⟨N, fun s hs ↦ ?_⟩
        have hsum_s : Summable fun k : ℕ ↦ ‖-(caputoDeriv β 0 (gk (k + N)) s)‖ ^ 2 :=
          (((summable_nat_add_iff N).2 hψ_dom_sum).mul_left ((M₁ * P₀) ^ 2)).of_nonneg_of_le
            (fun _ ↦ sq_nonneg _) (fun k ↦ hterm_le (k + N) hs)
        have hdom_N := ((summable_nat_add_iff N).2 hψ_dom_sum).mul_left ((M₁ * P₀) ^ 2)
        have hN_le : ∑' k : ℕ, (lam (k + N)) ^ 2 * ‖⟪v (k + N), (ψ : H)⟫_ℂ‖ ^ 2 ≤
            δ / ((M₁ * P₀) ^ 2 + 1) := by
          have hdist := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hdist
          exact hdist.le
        calc ∑' k : ℕ, ‖-(caputoDeriv β 0 (gk (k + N)) s)‖ ^ 2
            ≤ ∑' k : ℕ, (M₁ * P₀) ^ 2 * ((lam (k + N)) ^ 2 * ‖⟪v (k + N), (ψ : H)⟫_ℂ‖ ^ 2) :=
              hsum_s.tsum_le_tsum (fun k ↦ hterm_le (k + N) hs) hdom_N
          _ = (M₁ * P₀) ^ 2 * ∑' k : ℕ, (lam (k + N)) ^ 2 * ‖⟪v (k + N), (ψ : H)⟫_ℂ‖ ^ 2 :=
              tsum_mul_left
          _ ≤ (M₁ * P₀) ^ 2 * (δ / ((M₁ * P₀) ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left hN_le (sq_nonneg _)
          _ < δ := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith
    have hwithin : ContinuousWithinAt
        (fun s : ℝ ↦ ∑' k : ℕ, (-(caputoDeriv β 0 (gk k) s)) • v k) (Ioc 0 T) t :=
      (hcont_Icc.continuousWithinAt ⟨(half_lt_self ht.1).le, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr
          ⟨Ioi δ₀, isOpen_Ioi, half_lt_self ht.1, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩)
    exact hwithin.congr (fun s hs ↦ (hcap_Au s hs).2) (hcap_Au t ht).2
  have hcap_g_cont : ContinuousOn (caputoDeriv β 0 g) (Ioc 0 T) :=
    hcap_Au_cont.neg.congr fun t ht ↦ eq_neg_of_add_eq_zero_left (hsum_eq t ht)
  let g_strict : ℝ → H := fun t ↦ if t = 0 then (ψ : H) else caputoDeriv α 0 u t
  have hg_strict_eq : EqOn g_strict g (Icc 0 T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hrepr : (ψ : H) = ∑' k : ℕ, ⟪v k, (ψ : H)⟫_ℂ • v k := by
        simpa [v.repr_apply_apply] using (v.hasSum_repr (ψ : H)).tsum_eq.symm
      simpa [g_strict, g, hilbertLangevinAlphaDeriv_def, Complex.scalarLangevinAlphaDeriv_def,
        Real.zero_rpow hα.1.ne', prabhakarIntegral_same] using hrepr
    · simp only [g_strict, ht_pos.ne', ↓reduceIte]
      exact (hcap_u t ⟨ht_pos, ht.2⟩).2
  have hg_strict_ac : AbsolutelyContinuousOnInterval g_strict 0 T :=
    hg_ac.congr (by simpa [uIcc_of_le hT.le] using hg_strict_eq.symm)
  have hg_strict_deriv : ∀ t ∈ Ioo 0 T, deriv g_strict t = deriv g t := fun t ht ↦ by
    have hev : g_strict =ᶠ[𝓝 t] g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hg_strict_eq (Ioo_subset_Icc_self hs)
    exact hev.deriv_eq
  refine ⟨hu_ac, hilbertLangevinSol_zero v lam hα.1.ne' β φ ψ 0,
    fun t ht ↦ (hcap_u t ht).1, hg_strict_ac,
    fun t ht ↦ (hcap_g t ht).1.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      dsimp only
      rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩]),
    hu_dom, hAu_ac, fun t ht ↦ (hcap_Au t ht).1, hcap_Au_cont,
    hcap_g_cont.congr fun t ht ↦ by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩],
    fun t ht ↦ ?_⟩
  have hcap_gs : caputoDeriv β 0 g_strict t = caputoDeriv β 0 g t := by
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩]
  rw [hcap_gs]
  exact hsum_eq t ht

end StrictWellPosedness

/-! ### Concrete Infinite-Dimensional Sturm–Liouville Non-Vacuity Instantiation -/

section SturmLiouvilleWitness

/-- Eigenvalue sequence $\lambda_k = (k + 1)^2$ of the Dirichlet Sturm–Liouville operator
$-\frac{\mathrm{d}^2}{\mathrm{d}x^2}$ on $(0, \pi)$ in spectral coordinates
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
def sturmLiouvilleEigenvalue (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2

theorem sturmLiouvilleEigenvalue_pos (k : ℕ) : 0 < sturmLiouvilleEigenvalue k := by
  dsimp only [sturmLiouvilleEigenvalue]; positivity

/-- Coordinate multiplication sequence $((k + 1)^2 x_k)_{k \in \mathbb{N}}$ of
`sturmLiouvilleOp`. -/
def sturmLiouvilleSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ :=
  fun k : ℕ ↦ (sturmLiouvilleEigenvalue k : ℂ) * x k

/-- Domain submodule $\{x \in \ell^2(\mathbb{N}; \mathbb{C}) :
\sum_{k=0}^\infty (k+1)^4 |x_k|^2 < \infty\}$ of the unbounded Sturm–Liouville operator on
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
def sturmLiouvilleDomain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {x : lp (fun _ : ℕ ↦ ℂ) 2 | Memℓp (sturmLiouvilleSeq x) 2}
  zero_mem' := by
    change Memℓp (sturmLiouvilleSeq 0) 2
    have h0 : sturmLiouvilleSeq 0 = (fun k : ℕ ↦ (0 : lp (fun _ : ℕ ↦ ℂ) 2) k) := by
      ext k; simp [sturmLiouvilleSeq]
    rw [h0]; exact (0 : lp (fun _ : ℕ ↦ ℂ) 2).2
  add_mem' {x y} hx hy := by
    change Memℓp (sturmLiouvilleSeq (x + y)) 2
    have hadd : sturmLiouvilleSeq (x + y) =
        fun k : ℕ ↦ sturmLiouvilleSeq x k + sturmLiouvilleSeq y k := by
      ext k; simp [sturmLiouvilleSeq, mul_add]
    rw [hadd]; exact hx.add hy
  smul_mem' c {x} hx := by
    change Memℓp (sturmLiouvilleSeq (c • x)) 2
    have hsmul : sturmLiouvilleSeq (c • x) = fun k : ℕ ↦ c * sturmLiouvilleSeq x k := by
      ext k; simp [sturmLiouvilleSeq]; ring
    rw [hsmul]; exact hx.const_smul c

/-- Unbounded positive self-adjoint Sturm–Liouville operator
$(A x)_k = (k + 1)^2 x_k$ on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def sturmLiouvilleOp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := sturmLiouvilleDomain
  toFun :=
    { toFun := fun x ↦ (⟨sturmLiouvilleSeq x.1, x.2⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ by
        change sturmLiouvilleSeq (x.1 + y.1) k = sturmLiouvilleSeq x.1 k + sturmLiouvilleSeq y.1 k
        simp [sturmLiouvilleSeq, mul_add])
      map_smul' := fun c x ↦ lp.ext (funext fun k ↦ by
        change sturmLiouvilleSeq (c • x.1) k = c * sturmLiouvilleSeq x.1 k
        simp [sturmLiouvilleSeq]; ring) }

theorem isFormalAdjoint_sturmLiouvilleOp : sturmLiouvilleOp.IsFormalAdjoint sturmLiouvilleOp := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change ⟪sturmLiouvilleSeq x.1 k, y.1 k⟫_ℂ = ⟪x.1 k, sturmLiouvilleSeq y.1 k⟫_ℂ
  simp only [sturmLiouvilleSeq, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Canonical Hilbert basis of $\ell^2(\mathbb{N}; \mathbb{C})$ diagonalizing
`sturmLiouvilleOp`. -/
def sturmLiouvilleBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

private lemma sturmLiouvilleBasis_apply (k : ℕ) :
    sturmLiouvilleBasis k = lp.single 2 k (1 : ℂ) := by
  rw [← sturmLiouvilleBasis.repr_symm_single]; rfl

theorem sturmLiouvilleBasis_eigenvector (k : ℕ) :
    ∃ hk : sturmLiouvilleBasis k ∈ sturmLiouvilleOp.domain,
      sturmLiouvilleOp ⟨sturmLiouvilleBasis k, hk⟩ =
        (sturmLiouvilleEigenvalue k : ℂ) • sturmLiouvilleBasis k := by
  have hk : sturmLiouvilleBasis k ∈ sturmLiouvilleOp.domain := by
    change Memℓp (sturmLiouvilleSeq (sturmLiouvilleBasis k)) 2
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
    rw [Finset.mem_singleton] at hj
    simp [sturmLiouvilleSeq, sturmLiouvilleBasis_apply, lp.single_apply, hj]
  refine ⟨hk, lp.ext (funext fun j ↦ ?_)⟩
  change sturmLiouvilleSeq (sturmLiouvilleBasis k) j =
    (sturmLiouvilleEigenvalue k : ℂ) * (sturmLiouvilleBasis k) j
  simp only [sturmLiouvilleSeq, sturmLiouvilleBasis_apply, lp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

theorem isSelfAdjoint_sturmLiouvilleOp : IsSelfAdjoint sturmLiouvilleOp := by
  have h_dense : Dense (sturmLiouvilleOp.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    refine mem_closure_of_tendsto (sturmLiouvilleBasis.hasSum_repr x).tendsto_sum_nat
      (Eventually.of_forall fun n ↦ ?_)
    change (∑ k ∈ Finset.range n,
      (sturmLiouvilleBasis.repr x) k • sturmLiouvilleBasis k) ∈ sturmLiouvilleOp.domain
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (sturmLiouvilleBasis_eigenvector k).1
  obtain ⟨h_dom_le, _⟩ := isFormalAdjoint_sturmLiouvilleOp.le_adjoint h_dense
  have hadj := sturmLiouvilleOp.adjoint_isFormalAdjoint h_dense
  have hcoord : ∀ (x : sturmLiouvilleOp.adjoint.domain) (k : ℕ),
      sturmLiouvilleSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) k =
        (sturmLiouvilleOp.adjoint x : lp (fun _ : ℕ ↦ ℂ) 2) k := by
    intro x k
    have hk := congrArg (starRingEnd ℂ)
      (hadj x ⟨sturmLiouvilleBasis k, (sturmLiouvilleBasis_eigenvector k).1⟩)
    rw [(sturmLiouvilleBasis_eigenvector k).2, inner_smul_right, map_mul, Complex.conj_ofReal,
      inner_conj_symm, inner_conj_symm] at hk
    have hbx : ⟪sturmLiouvilleBasis k, (x : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
        (x : lp (fun _ : ℕ ↦ ℂ) 2) k := by
      rw [← sturmLiouvilleBasis.repr_apply_apply]; rfl
    have hby : ⟪sturmLiouvilleBasis k, (sturmLiouvilleOp.adjoint x : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
        (sturmLiouvilleOp.adjoint x : lp (fun _ : ℕ ↦ ℂ) 2) k := by
      rw [← sturmLiouvilleBasis.repr_apply_apply]; rfl
    rw [hbx, hby] at hk
    exact hk.symm
  have h_dom_eq : sturmLiouvilleOp.adjoint.domain = sturmLiouvilleOp.domain := by
    refine le_antisymm (fun x hx ↦ ?_) h_dom_le
    change Memℓp (sturmLiouvilleSeq x) 2
    have heq : sturmLiouvilleSeq x =
        fun k ↦ (sturmLiouvilleOp.adjoint ⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℂ) 2) k :=
      funext (hcoord ⟨x, hx⟩)
    rw [heq]
    exact (sturmLiouvilleOp.adjoint ⟨x, hx⟩).2
  rw [isSelfAdjoint_iff]
  refine LinearPMap.ext h_dom_eq fun x hx _ ↦ lp.ext (funext fun k ↦ ?_)
  exact (hcoord ⟨x, hx⟩ k).symm

theorem isNonnegative_sturmLiouvilleOp : sturmLiouvilleOp.IsNonnegative := by
  intro x
  rw [lp.inner_eq_tsum]
  have hre_term : ∀ k : ℕ,
      (⟪(x : lp (fun _ : ℕ ↦ ℂ) 2) k,
        (sturmLiouvilleOp x : lp (fun _ : ℕ ↦ ℂ) 2) k⟫_ℂ).re =
        sturmLiouvilleEigenvalue k * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) k‖ ^ 2 := fun k ↦ by
    change (⟪(x : lp (fun _ : ℕ ↦ ℂ) 2) k, sturmLiouvilleSeq x.1 k⟫_ℂ).re =
      sturmLiouvilleEigenvalue k * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) k‖ ^ 2
    simp only [sturmLiouvilleSeq, RCLike.inner_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      ← Complex.normSq_eq_norm_sq]
    ring
  have hsum := lp.summable_inner (𝕜 := ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2)
    (sturmLiouvilleOp x : lp (fun _ : ℕ ↦ ℂ) 2)
  rw [RCLike.re_to_complex, Complex.re_tsum hsum, zero_mul]
  simp_rw [hre_term]
  exact tsum_nonneg fun k ↦ mul_nonneg (sturmLiouvilleEigenvalue_pos k).le (sq_nonneg _)

/-- **Joint non-vacuity witness for Theorem 1.2 (`\label{theorem1}`)**: on the infinite-dimensional
Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$ with the unbounded positive self-adjoint
Sturm–Liouville operator `sturmLiouvilleOp` ($\lambda_k = (k + 1)^2$), for $\alpha = 1/2$,
$\beta = 1/3$, $T = 1$, $\varphi = v_0 \in D(A)$, $\psi = v_1 \in D(A)$, and $f = 0$, the explicit
series solution `hilbertLangevinSol` satisfies both `IsStrictHilbertLangevinSol` and
`IsRegularizedHilbertLangevinSol` and is unique in both classes. -/
theorem sturmLiouville_wellPosed_witness :
    let φ : sturmLiouvilleOp.domain :=
      ⟨sturmLiouvilleBasis 0, (sturmLiouvilleBasis_eigenvector 0).1⟩
    let ψ : sturmLiouvilleOp.domain :=
      ⟨sturmLiouvilleBasis 1, (sturmLiouvilleBasis_eigenvector 1).1⟩
    let u := hilbertLangevinSol sturmLiouvilleBasis sturmLiouvilleEigenvalue (1 / 2) (1 / 3) φ ψ 0
    IsStrictHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ 0 u ∧
      IsRegularizedHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ 0 u ∧
      (∀ w, IsStrictHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ 0 w →
        ∀ t ∈ Icc (0 : ℝ) 1, w t = u t) := by
  intro φ ψ u
  have hα : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (1 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hstrict : IsStrictHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ 0 u :=
    hilbertLangevinSol_isStrictHilbertLangevinSol_zero isSelfAdjoint_sturmLiouvilleOp
      sturmLiouvilleBasis sturmLiouvilleBasis_eigenvector
      (fun k ↦ (sturmLiouvilleEigenvalue_pos k).le) hα hβ zero_lt_one φ ψ
  refine ⟨hstrict, hstrict.toRegularized sturmLiouvilleBasis hα hβ zero_lt_one continuousOn_const,
    fun w hw t ht ↦ ?_⟩
  exact eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol isSelfAdjoint_sturmLiouvilleOp
    sturmLiouvilleBasis sturmLiouvilleBasis_eigenvector
    (fun k ↦ (sturmLiouvilleEigenvalue_pos k).le) hα hβ zero_lt_one continuousOn_const hw ht

end SturmLiouvilleWitness

end

end Papers.arxiv_2505_08252
