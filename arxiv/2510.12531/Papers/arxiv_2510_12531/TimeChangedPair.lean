module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.Basic
public import Papers.arxiv_2510_12531.TimeChangedGeneral

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Shared Pair-Stencil and Subordination Helpers for Section 4

Provides path regularity for homogeneous/continuous-rate `unitPoissonTimeChange`, PMF and
finite-stencil bridge lemmas for paired 2D point processes `(N₁, N₂)` under both unkilled
(`a = 0`) and general (`a ≥ 0`) inverse Bernstein subordinators, and Caputo–Bernstein
regularity helpers for unkilled and killed unit-drift subordinators.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

lemma cumulativeRate_const {c t : ℝ} (ht : 0 ≤ t) :
    cumulativeRate (fun _ ↦ c) 0 t = c * t := by
  rw [cumulativeRate_def, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le ht, sub_zero, mul_comm]

lemma continuousWithinAt_Ici_of_isCadlag_nonneg {h : ℝ → ℝ}
    (hh : IsCadlag (fun x : ℝ≥0 ↦ h (x : ℝ))) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt h (Ici x) x := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ h (s : ℝ)) (Ici (Real.toNNReal x))
      (Real.toNNReal x) := by
    rw [← Ioi_union_left, continuousWithinAt_union]
    exact ⟨hh.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal x hx] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : x ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : x ≤ s) ↦ by
      simp [Real.coe_toNNReal s (hx.trans hs)])

lemma eventually_eq_right_unitPoissonTimeChange {lam : ℝ → ℝ}
    (hlam : ∀ r ≥ 0, 0 ≤ lam r) (hcont : ContinuousOn lam (Ici 0))
    (ω : Measure (ℝ × ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ s in 𝓝[Ici t] t, unitPoissonTimeChange lam s ω = unitPoissonTimeChange lam t ω := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hint : ∀ r ≥ 0, IntegrableOn lam (Ioc 0 r) :=
    fun r _ ↦ integrableOn_Ioc_of_continuousOn_Ici hcont r
  have hmono_cum := cumulativeRate_monoOn hlam hint
  let u : ℝ → ℝ := fun r ↦ cumulativeRate lam 0 r
  have hu_nn : ∀ r ≥ 0, 0 ≤ u r := fun r _ ↦ cumulativeRate_nonneg_of_nonnegOn hlam le_rfl r
  have hf_rc : ContinuousWithinAt (fun x ↦ unitPoissonProcess x ω) (Ici (u t)) (u t) := by
    rw [unitPoissonProcess_def]
    exact continuousWithinAt_Ici_of_isCadlag_nonneg (hsub.1.isCadlag ω) (hu_nn t ht)
  have hcomp_rc : Tendsto (fun s ↦ unitPoissonProcess (u s) ω) (𝓝[Ici t] t)
      (𝓝 (unitPoissonProcess (u t) ω)) :=
    hf_rc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuousOn_cumulativeRate hint).continuousWithinAt ht).mono (Ici_subset_Ici.mpr ht),
       eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ hmono_cum ht (ht.trans hs) hs⟩)
  have hle_k : (⌊unitPoissonProcess (u t) ω⌋₊ : ℝ) ≤ unitPoissonProcess (u t) ω := Nat.floor_le <|
    by rw [← hsub.1.zero_apply ω]; exact hsub.monotoneOn ω le_rfl (hu_nn t ht) (hu_nn t ht)
  filter_upwards [self_mem_nhdsWithin, hcomp_rc.eventually (Iio_mem_nhds (Nat.lt_floor_add_one _))]
    with s hts hs_lt
  have hmono_s := hsub.monotoneOn ω (hu_nn t ht) (hu_nn s (ht.trans hts))
    (hmono_cum ht (ht.trans hts) hts)
  rw [unitPoissonTimeChange_def, unitPoissonTimeChange_def]
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (hle_k.trans hmono_s))).mpr
    ⟨hle_k.trans hmono_s, hs_lt⟩

lemma measurable_uncurry_unitPoissonTimeChange {lam : ℝ → ℝ}
    (hlam : ∀ r ≥ 0, 0 ≤ lam r) (hcont : ContinuousOn lam (Ici 0)) :
    Measurable (fun p : ℝ × Measure (ℝ × ℝ) ↦ unitPoissonTimeChange lam (max p.1 0) p.2) :=
  measurable_uncurry_of_eventually_eq_right
    (fun _ ht ↦ (isNonhomogeneousPoissonProcess_unitPoissonTimeChange hlam
      fun r _ ↦ integrableOn_Ioc_of_continuousOn_Ici hcont r).measurable_eval ht)
    (fun ω _ ht ↦ eventually_eq_right_unitPoissonTimeChange hlam hcont ω ht)

lemma timeChanged_pair_pmf_eq {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (N₁ : ℝ → Ω → α) (N₂ : ℝ → Ω → β) (H : ℝ → Ω' → ℝ)
    (P : Measure Ω) (Q : Measure Ω') (τ : ℝ) (h : α) (k : β) :
    (P.prod Q).real {z | timeChangedProcess (fun r ω ↦ (N₁ r ω, N₂ r ω)) H τ z = (h, k)} =
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k} :=
  congrArg (P.prod Q).real (by ext z; simp [timeChangedProcess_def, Prod.ext_iff])

lemma bernsteinTimeChanged_pair_pmf_eq {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (a : ℝ) (N₁ : ℝ → Ω → α) (N₂ : ℝ → Ω → β) (H : ℝ → Ω' → ℝ)
    (ζ : Ω' → ℝ) (P : Measure Ω) (Q : Measure Ω') (τ : ℝ) (h : α) (k : β) :
    (P.prod Q).real {z | bernsteinTimeChangedProcess a
        (fun r ω ↦ (N₁ r ω, N₂ r ω)) H ζ τ z = (h, k)} =
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k} :=
  congrArg (P.prod Q).real (by ext z; simp [bernsteinTimeChangedProcess_def, Prod.ext_iff])

lemma driftOne_pair_pmf_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {N₁ : ℝ → Ω → α} {N₂ : ℝ → Ω → β}
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {τ : ℝ} (hτ : 0 ≤ τ) (h : α) (k : β) :
    (P.prod (expMeasure (1 : ℝ))).real {z | timeChangedProcess N₁ (fun s (_ : ℝ) ↦ s) τ z = h ∧
        timeChangedProcess N₂ (fun s (_ : ℝ) ↦ s) τ z = k} =
      P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [← timeChanged_pair_pmf_eq,
    timeChanged_pmf_eq_expectation (N := fun r ω ↦ (N₁ r ω, N₂ r ω)) hmN
      (fun r _ ↦ hasBernsteinSubordinatorLaw_driftOne_id.1.measurable_inverseSubordinator r)
      hτ (h, k)]
  simp_rw [inverseSubordinator_id hτ, integral_const, probReal_univ, one_smul]
  exact congrArg P.real (by ext ω; exact Prod.ext_iff)

lemma integral_halfStable_tail_eq (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioc 0 t, f s * (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
      ∫ s in Ioc 0 t, f s * bernsteinTail 0 (alphaStableBernsteinMeasure (1 / 2)) s :=
  setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [bernsteinTail_alphaStableBernsteinMeasure (by norm_num) (by norm_num) hs.1]

lemma integral_killedHalfStable_tail_eq (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioc 0 t, f s * (a + s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
      ∫ s in Ioc 0 t, f s * bernsteinTail a (alphaStableBernsteinMeasure (1 / 2)) s :=
  setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [bernsteinTail_def a,
      ← zero_add ((alphaStableBernsteinMeasure (1 / 2) (Ioi s.toNNReal)).toReal),
      ← bernsteinTail_def 0,
      bernsteinTail_alphaStableBernsteinMeasure (by norm_num) (by norm_num) hs.1]

lemma hasBernsteinSubordinatorLaw_killedDriftOne {a : ℝ} (ha : 0 < a) :
    HasBernsteinSubordinatorLaw (expMeasure a) (fun s (_ : ℝ) ↦ s) 1 0 := by
  have := isProbabilityMeasure_expMeasure ha
  have hν0 : TauCeti.IsBernsteinLevyMeasure (0 : Measure ℝ≥0) := by
    rw [TauCeti.isBernsteinLevyMeasure_iff]; exact ⟨by simp, integrable_zero_measure⟩
  refine ⟨⟨by simpa [smul_eq_mul] using isLevyProcess_mul_const (P := expMeasure a) (1 : ℝ),
    fun _ _ _ _ _ hst ↦ hst⟩, zero_le_one, hν0, fun r _ lam _ ↦ ?_⟩
  simp [TauCeti.bernsteinLevyKhintchineExponent_apply,
    TauCeti.bernsteinLevyJumpExponent_apply, mul_comm lam r]

lemma driftOne_caputo_reg_of_hasDerivAt_bound {u u' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ r > 0, HasDerivAt u (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_bdd : ∀ r > 0, |u' r| ≤ C) :
    (∀ r > 0, DifferentiableAt ℝ u r) ∧
    IntegrableOn (fun r ↦ Real.exp (-(1 * r)) * deriv u r) (Ioi 0) ∧
    ContinuousOn (bernsteinCaputoDeriv 0 1 0 u) (Ioi 0) := by
  have hu'_eq : ∀ r > 0, deriv u r = u' r := fun r hr ↦ (hderiv r hr).deriv
  have hm_cont : ContinuousOn (fun r : ℝ ↦ Real.exp (-(1 * r)) * u' r) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul hu'_cont
  refine ⟨fun r hr ↦ (hderiv r hr).differentiableAt,
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const C).mono'
      ((hm_cont.aestronglyMeasurable measurableSet_Ioi).congr (ae_restrict_of_forall_mem
        measurableSet_Ioi fun r (hr : 0 < r) ↦ by dsimp only; rw [hu'_eq r hr]))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, one_mul, hu'_eq r hr]
        exact mul_le_mul_of_nonneg_left (hu'_bdd r hr) (Real.exp_pos _).le),
    hu'_cont.congr fun r hr ↦ by rw [bernsteinCaputoDeriv_def, one_mul, hu'_eq r hr,
      setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by rw [bernsteinTail_zero_measure, mul_zero],
      add_zero]⟩

lemma killedDriftOne_caputo_reg {a : ℝ} (ha : 0 < a) {p p' : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Ici 0)) (hp_deriv : ∀ x > 0, HasDerivAt p (p' x) x)
    (hp'_cont : ContinuousOn p' (Ici 0)) :
    let u : ℝ → ℝ := fun τ ↦ ∫ z, p (killedInverseSubordinator (fun s _ ↦ s) id τ z)
      ∂(expMeasure a)
    let u' : ℝ → ℝ := fun r ↦ Real.exp (-(a * r)) * p' r
    (∀ r > 0, HasDerivAt u (u' r) r) ∧ ContinuousOn u' (Ioi 0) ∧
      (∀ T > 0, IntegrableOn u' (Ioc 0 T)) := by
  let u : ℝ → ℝ := fun τ ↦ ∫ z, p (killedInverseSubordinator (fun s _ ↦ s) id τ z)
    ∂(expMeasure a)
  let u' : ℝ → ℝ := fun r ↦ Real.exp (-(a * r)) * p' r
  let g : ℝ → ℝ := fun z ↦ a * Real.exp (-(a * z)) * p z
  let G : ℝ → ℝ := fun τ ↦ (∫ z in (0 : ℝ)..τ, g z) + Real.exp (-(a * τ)) * p τ
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.const_mul
      a).mul hp_cont
  have hu_eq : Set.EqOn u G (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    dsimp only [u]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi ha]
    have hcongr : ∫ z in Ioi 0, (a * Real.exp (-(a * z))) •
          p (killedInverseSubordinator (fun s _ ↦ s) id r z) =
        ∫ z in Ioi 0, if z ≤ r then g z else a * Real.exp (-(a * z)) * p r :=
      setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        rw [killedInverseSubordinator_apply, id_eq,
          show inverseSubordinator (fun s _ ↦ s) r z = r from inverseSubordinator_id hr z,
          smul_eq_mul]
        split_ifs with hzr
        · rw [min_eq_right hzr]
        · rw [min_eq_left (not_le.mp hzr).le]
    have hint_tail : IntegrableOn (fun z : ℝ ↦ a * Real.exp (-(a * z)) * p r) (Ioi r) :=
      (Integrable.congr ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) r).const_mul a)
        (Eventually.of_forall fun z ↦ by simp [neg_mul])).mul_const _
    have hint1 : IntegrableOn g (Ioc 0 r) :=
      (hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_full : IntegrableOn (fun z : ℝ ↦
        if z ≤ r then g z else a * Real.exp (-(a * z)) * p r) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi hr]
      exact IntegrableOn.union
        (hint1.congr_fun (fun z hz ↦ by simp [hz.2]) measurableSet_Ioc)
        (hint_tail.congr_fun (fun z hz ↦ by simp [not_le.mpr (mem_Ioi.mp hz)]) measurableSet_Ioi)
    rw [hcongr, ← Ioc_union_Ioi_eq_Ioi hr,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx : _ ∈ Ioc 0 r) (hy : _ ∈ Ioi r) ↦
          not_lt.mpr hx.2 hy) measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi hr))]
    have h1 : ∫ z in Ioc 0 r, (if z ≤ r then g z else a * Real.exp (-(a * z)) * p r) =
        ∫ z in (0 : ℝ)..r, g z := by
      rw [intervalIntegral.integral_of_le hr]
      exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by simp [hz.2]
    have h2 : ∫ z in Ioi r, (if z ≤ r then g z else a * Real.exp (-(a * z)) * p r) =
        Real.exp (-(a * r)) * p r := by
      rw [setIntegral_congr_fun measurableSet_Ioi
          (g := fun z ↦ a * Real.exp (-(a * z)) * p r) (fun z hz ↦ by
            simp [not_le.mpr (mem_Ioi.mp hz)]),
        integral_mul_const, integral_const_mul]
      have hI := integral_exp_mul_Ioi (a := -a) (by linarith) r
      simp only [neg_mul] at hI
      rw [hI]
      field_simp [ha.ne']
    rw [h1, h2]
  have hG_deriv : ∀ r > 0, HasDerivAt G (u' r) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun τ ↦ ∫ z in (0 : ℝ)..τ, g z) (g r) r := by
      have hint_Iic : IntervalIntegrable g volume 0 r :=
        (hg_cont.mono (by rw [uIcc_of_le hr.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume :=
        ⟨Ioi 0, Ioi_mem_nhds hr,
          (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      exact intervalIntegral.integral_hasDerivAt_right hint_Iic hsm
        (hg_cont.continuousAt (Ici_mem_nhds hr))
    have h2 : HasDerivAt (fun τ ↦ Real.exp (-(a * τ)) * p τ)
        (-a * Real.exp (-(a * r)) * p r + Real.exp (-(a * r)) * p' r) r := by
      have he : HasDerivAt (fun τ ↦ Real.exp (-(a * τ))) (-a * Real.exp (-(a * r))) r := by
        simpa only [neg_mul] using
          (((hasDerivAt_id' r).const_mul (-a)).exp).congr_deriv (by ring)
      exact (he.mul (hp_deriv r hr)).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by dsimp only [g, u']; ring)
  have hu'_cont_Ici : ContinuousOn u' (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul hp'_cont
  refine ⟨fun r hr ↦ (hG_deriv r hr).congr_of_eventuallyEq (hu_eq.eventuallyEq_of_mem
      (Ici_mem_nhds hr)), hu'_cont_Ici.mono Ioi_subset_Ici_self, fun T _ ↦
    (hu'_cont_Ici.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩

section PairStencil

variable {Ω Ω' α₁ α₂ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N₁ : ℝ → Ω → α₁} {N₂ : ℝ → Ω → α₂} {rhs : (ℝ → α₁ → α₂ → ℝ) → ℝ → α₁ → α₂ → ℝ}
  {S : Finset ι} {c : ι → α₁ × α₂ → ℝ} {shift : ι → α₁ × α₂ → α₁ × α₂} {q : α₁ × α₂ → ℝ}

private lemma ops_setup_pair
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x) :
    (∀ m, P.real {ω | (N₁ 0 ω, N₂ 0 ω) = m} = q m) ∧
    (∀ m, ContinuousOn (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m}) (Ici 0)) ∧
    (∀ m, HasDerivWithinAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) 0 m)
      (Ici 0) 0) ∧
    (∀ m, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) x m) x) := by
  have hpeq : ∀ x (m : α₁ × α₂),
      P.real {ω | (N₁ x ω, N₂ x ω) = m} = P.real {ω | N₁ x ω = m.1 ∧ N₂ x ω = m.2} :=
    fun x m ↦ congrArg P.real (by ext ω; exact Prod.ext_iff)
  have hd0' : ∀ m, HasDerivWithinAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) 0 m)
      (Ici 0) 0 := fun m ↦ by
    simp_rw [hpeq _ _]; exact (hd0 m.1 m.2).congr_deriv (hrhs_eq _ 0 m).symm
  have hd_pos' : ∀ m, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) x m) x :=
    fun m x hx ↦ by simp_rw [hpeq _ _]; exact (hd_pos m.1 m.2 x hx).congr_deriv (hrhs_eq _ x m).symm
  exact ⟨fun m ↦ (hpeq 0 m).trans (hp0 m.1 m.2), fun m x (hx : 0 ≤ x) ↦
    (eq_or_lt_of_le hx).elim (fun hx0 ↦ hx0 ▸ (hd0' m).continuousWithinAt)
      (fun hpos ↦ (hd_pos' m x hpos).continuousAt.continuousWithinAt), hd0', hd_pos'⟩

lemma volterra_pair_of_finiteStencil [MeasurableSpace Ω'] [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    [IsProbabilityMeasure P] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ b * (pf t h k - pf 0 h k) +
        ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t, rhs pf s h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have hm := volterra_timeChanged_pointProcess_of_finiteStencil (P := P) hH hne hmN
    S c shift q hp0' hp_cont hd0' hd_pos' (h, k) ht
  dsimp only at hm ⊢; simp_rw [timeChanged_pair_pmf_eq N₁ N₂ H P Q] at hm
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
  refine ⟨hm.1, ?_⟩; rw [hm.1]
  exact hm.2.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hrhs_eq pf s (h, k))

lemma volterra_pair_of_finiteStencil_general [MeasurableSpace Ω'] [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    [IsProbabilityMeasure P] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = q (h, k) ∧ b * (pf t h k - pf 0 h k) +
        ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail a ν s =
      ∫ s in Ioc 0 t, rhs pf s h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have hm := volterra_bernsteinTimeChanged_pointProcess_of_finiteStencil (P := P) ha hH hne hζ
    hind hmN S c shift q hp0' hp_cont hd0' hd_pos' (h, k) ht
  dsimp only at hm ⊢; simp_rw [bernsteinTimeChanged_pair_pmf_eq a N₁ N₂ H ζ P Q] at hm
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
      bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
  refine ⟨hm.1, ?_⟩; rw [hm.1]
  exact hm.2.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hrhs_eq pf s (h, k))

lemma bernsteinCaputoDeriv_pair_of_finiteStencil [MeasurableSpace Ω']
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSingletonClass α₁]
    [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have heq : (fun τ ↦ (P.prod Q).real {z |
        timeChangedProcess (fun r ω ↦ (N₁ r ω, N₂ r ω)) H τ z = (h, k)}) =
      fun τ ↦ (P.prod Q).real
        {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k} :=
    funext fun τ ↦ timeChanged_pair_pmf_eq N₁ N₂ H P Q τ h k
  have hm := bernsteinCaputoDeriv_timeChanged_pointProcess_of_finiteStencil (P := P) hH hne hs₀
    hmN S c shift q hp0' hp_cont hd0' hd_pos' (h, k) (heq ▸ hu_diff) (heq ▸ hu'_int)
    (heq ▸ hD_cont) ht
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
  dsimp only at hm ⊢; simp_rw [timeChanged_pair_pmf_eq N₁ N₂ H P Q] at hm
  exact ⟨hm.1, hm.2.trans (hrhs_eq pf t (h, k))⟩

lemma bernsteinCaputoDeriv_pair_of_finiteStencil_of_ac [MeasurableSpace Ω']
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSingletonClass α₁]
    [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have heq : (fun τ ↦ (P.prod Q).real {z |
        timeChangedProcess (fun r ω ↦ (N₁ r ω, N₂ r ω)) H τ z = (h, k)}) =
      fun τ ↦ (P.prod Q).real
        {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k} :=
    funext fun τ ↦ timeChanged_pair_pmf_eq N₁ N₂ H P Q τ h k
  have hm := bernsteinCaputoDeriv_timeChanged_pointProcess_of_finiteStencil_of_ac (P := P) hH hne
    hmN S c shift q hp0' hp_cont hd0' hd_pos' (h, k) (heq ▸ hu_deriv) hu'_cont hu'_int ht
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
  dsimp only at hm ⊢; simp_rw [timeChanged_pair_pmf_eq N₁ N₂ H P Q] at hm
  exact ⟨hm.1, hm.2.trans (hrhs_eq pf t (h, k))⟩

lemma bernsteinCaputoDeriv_pair_of_finiteStencil_general [MeasurableSpace Ω']
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSingletonClass α₁]
    [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have heq : (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a
        (fun r ω ↦ (N₁ r ω, N₂ r ω)) H ζ τ z = (h, k)}) =
      fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k} :=
    funext fun τ ↦ bernsteinTimeChanged_pair_pmf_eq a N₁ N₂ H ζ P Q τ h k
  have hm := bernsteinCaputoDeriv_bernsteinTimeChanged_pointProcess_of_finiteStencil (P := P) ha hH
    hne hs₀ hζ hind hmN S c shift q hp0' hp_cont hd0' hd_pos' (h, k)
    (heq ▸ hu_diff) (heq ▸ hu'_int) (heq ▸ hD_cont) ht
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
      bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
  dsimp only at hm ⊢; simp_rw [bernsteinTimeChanged_pair_pmf_eq a N₁ N₂ H ζ P Q] at hm
  exact ⟨hm.1, hm.2.trans (hrhs_eq pf t (h, k))⟩

lemma bernsteinCaputoDeriv_pair_of_finiteStencil_general_of_ac [MeasurableSpace Ω']
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSingletonClass α₁]
    [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have heq : (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a
        (fun r ω ↦ (N₁ r ω, N₂ r ω)) H ζ τ z = (h, k)}) =
      fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k} :=
    funext fun τ ↦ bernsteinTimeChanged_pair_pmf_eq a N₁ N₂ H ζ P Q τ h k
  have hm := bernsteinCaputoDeriv_bernsteinTimeChanged_pointProcess_of_finiteStencil_of_ac (P := P)
    ha hH hne hζ hind hmN S c shift q hp0' hp_cont hd0' hd_pos' (h, k)
    (heq ▸ hu_deriv) hu'_cont hu'_int ht
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
      bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
  dsimp only at hm ⊢; simp_rw [bernsteinTimeChanged_pair_pmf_eq a N₁ N₂ H ζ P Q] at hm
  exact ⟨hm.1, hm.2.trans (hrhs_eq pf t (h, k))⟩

lemma driftOne_caputo_pair_of_finiteStencil [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {t : ℝ} (ht : 0 < t) :
    let Q : Measure ℝ := expMeasure 1
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv 0 1 0 (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  have := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨_, hp_cont', _, hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  let p : ℝ → α₁ × α₂ → ℝ := fun τ m ↦ P.real {ω | (N₁ τ ω, N₂ τ ω) = m}
  have hEq : Set.EqOn (fun τ ↦ (P.prod (expMeasure 1)).real
      {z | timeChangedProcess N₁ (fun s _ ↦ s) τ z = h ∧
        timeChangedProcess N₂ (fun s _ ↦ s) τ z = k}) (fun τ ↦ p τ (h, k)) (Ici 0) :=
    fun τ hτ ↦ (driftOne_pair_pmf_eq hmN hτ h k).trans
      (congrArg P.real (by ext ω; simp [Prod.ext_iff]))
  obtain ⟨hu_diff, hu'_int, hD_cont⟩ := driftOne_caputo_reg_of_hasDerivAt_bound
    (u' := fun r ↦ finiteStencilOp S c shift p r (h, k))
    (fun r hr ↦
      (hd_pos' (h, k) r hr).congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    ((continuousOn_finiteStencilOp S c shift (h, k) fun j _ ↦ hp_cont' _).mono Ioi_subset_Ici_self)
    (fun r hr ↦ by
      simpa [mul_one] using abs_finiteStencilOp_le S c shift (u := p) (C := 1)
        (fun m x _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        (h, k) hr.le)
  exact bernsteinCaputoDeriv_pair_of_finiteStencil hasBernsteinSubordinatorLaw_driftOne_id
    (Or.inl one_pos) one_pos hmN hrhs_eq hp0 hd0 hd_pos h k hu_diff hu'_int hD_cont ht

lemma killedDriftOne_caputo_pair_of_finiteStencil [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    {a : ℝ} (ha : 0 < a)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {t : ℝ} (ht : 0 < t) :
    let Q : Measure ℝ := expMeasure a
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H id τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H id τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv a 1 0 (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  have := isProbabilityMeasure_expMeasure ha
  have hH : HasBernsteinSubordinatorLaw (expMeasure a) (fun s (_ : ℝ) ↦ s) 1 0 :=
    hasBernsteinSubordinatorLaw_killedDriftOne ha
  have hζ : HasLaw (id : ℝ → ℝ) (expMeasure a) (expMeasure a) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hind : ∀ τ ≥ 0, IndepFun (inverseSubordinator (fun s (_ : ℝ) ↦ s) τ) id (expMeasure a) :=
    fun τ hτ ↦ by
      rw [show inverseSubordinator (fun s (_ : ℝ) ↦ s) τ = fun _ ↦ τ from
        funext fun z ↦ inverseSubordinator_id hτ z]
      exact indepFun_const_left τ id
  obtain ⟨_, hp_cont', _, hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  let p : ℝ → α₁ × α₂ → ℝ := fun τ m ↦ P.real {ω | (N₁ τ ω, N₂ τ ω) = m}
  have hEq : Set.EqOn (fun τ ↦ (P.prod (expMeasure a)).real
      {z | bernsteinTimeChangedProcess a N₁ (fun s _ ↦ s) id τ z = h ∧
        bernsteinTimeChangedProcess a N₂ (fun s _ ↦ s) id τ z = k})
      (fun τ ↦ ∫ z, p (killedInverseSubordinator (fun s _ ↦ s) id τ z) (h, k)
        ∂(expMeasure a)) (Ici 0) := fun τ _ ↦ by
    dsimp only
    rw [← bernsteinTimeChanged_pair_pmf_eq a N₁ N₂ (fun s _ ↦ s) id P (expMeasure a) τ h k]
    simp_rw [bernsteinTimeChangedProcess_of_pos ha]
    exact killedTimeChanged_pmf_eq_expectation ha hH hζ hmN τ (h, k)
  obtain ⟨hu_deriv, hu'_cont, hu'_int⟩ := killedDriftOne_caputo_reg ha (p := fun x ↦ p x (h, k))
    (hp_cont' (h, k)) (fun x hx ↦ hd_pos' (h, k) x hx)
    (continuousOn_finiteStencilOp S c shift (h, k) fun j _ ↦ hp_cont' _)
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_general_of_ac ha.le hH (Or.inl one_pos)
    (Or.inr hζ) (Or.inr hind) hmN hrhs_eq hp0 hd0 hd_pos h k
    (fun r hr ↦ (hu_deriv r hr).congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    hu'_cont hu'_int ht

end PairStencil

end Papers.arxiv_2510_12531
