module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2511_11997.CanonicalEigenbasis
public import Papers.arxiv_2511_11997.SturmLiouvilleLifting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Order.Northcott.Enumeration
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# General Sturm–Liouville Spectral Theory for Non-Constant Diffusivity $p \in C^1([0, 1])$

This module establishes the full spectral theorem, $H^2(0, 1)$ elliptic regularity, Rayleigh
eigenvalue lower bounds, Pohozaev boundary-derivative bounds, and resolvent $\ell^2$ summability
for the general Neumann–Dirichlet Sturm–Liouville operator
$$\mathcal{A}u = -(p(x) u')', \qquad D_{H^2}(\mathcal{A}) = \{u \in H^2(0, 1) \mid u'(0) = 0,\,
u(1) = 0\}$$
with arbitrary diffusivity $p \in C^1([0, 1])$ satisfying $p(x) > 0$ on $[0, 1]$, corresponding to
Sections 2 and 3 of Paulo Henrique F. Biazetto, Mirko Fiacchini, Christophe Prieur, and Gustavo
Artur de Andrade, *Imitation Learning with Safety and $L^2$ Stability Certificates for Boundary
Control of Reaction–Diffusion PDEs* (`arXiv:2511.11997v1`), proved under standard Lean axioms.

## Main declarations

- **Energy space and variational form**: `neumannDirichletSubmodule`, `NeumannDirichletH1`,
  `energyEmbedding` ($J : V \hookrightarrow L^2(0, 1)$, compact with dense range), and
  `energyForm` ($B_p(u, v) = \int_0^1 p u' v'$, symmetric and coercive).
- **Spectral theorem & $H^2(0, 1)$ regularity**: `slEigenval` ($0 < \lambda_0 \le \lambda_1 \le
  \dots$), `slEigenfunH2` ($\Phi_n \in D_{H^2}(\mathcal{A})$, $\mathcal{A}\Phi_n =
  \lambda_n\Phi_n$), `slHilbertBasis`, `hasSum_slHilbertBasis`, `hasSum_sq_inner_slHilbertBasis`,
  and `hasSum_sturmLiouvilleOpH2_eigenbasis`.
- **Rayleigh, Pohozaev, and resolvent $\ell^2$ estimates**:
  `rayleigh_canonicalEigenval_le_slEigenval` ($p_{\min} \lambda_n^{(1)} \le \lambda_n$),
  `slBeta`, `exists_pohozaev_bound_slBeta_sq` ($\beta_n^2 \le C_p \lambda_n$), and
  `summable_slBeta_div_eigenval_sq`.
-/

public section

namespace Papers.arxiv_2511_11997

open MeasureTheory Set intervalIntegral Filter
open scoped Real Interval ENNReal

/-! ### Bounds on positive continuous diffusivities and elementary $L^2(0, 1)$ helpers -/

private lemma exists_pos_bounds_Icc {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) :
    ∃ pMin pMax : ℝ, 0 < pMin ∧ ∀ x ∈ Icc (0 : ℝ) 1, pMin ≤ p x ∧ p x ≤ pMax := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨xMin, hxMin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hp.continuous.continuousOn
  obtain ⟨xMax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hp.continuous.continuousOn
  exact ⟨p xMin, p xMax, hp_pos xMin hxMin, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

private lemma ae_Ioc_of_ae_unitInterval' {f g : ℝ → ℝ}
    (h : f =ᵐ[unitIntervalMeasure] g) : f =ᵐ[volume.restrict (Ioc 0 1)] g := by
  rw [unitIntervalMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact h

private lemma intervalIntegral_indicator_sq_le {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |∫ r in x..y, g r| ≤ Real.sqrt |y - x| * ‖g‖ := by
  have hsub : uIoc x y ⊆ Ioo (0 : ℝ) 1 ∪ {0, 1} := by
    intro r hr
    rcases le_total x y with hxy | hyx
    · rw [uIoc_of_le hxy] at hr
      rcases eq_or_lt_of_le (hr.2.trans hy.2) with rfl | hlt
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨lt_of_le_of_lt hx.1 hr.1, hlt⟩
    · rw [uIoc_of_ge hyx] at hr
      rcases eq_or_lt_of_le (hr.2.trans hx.2) with rfl | hlt
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨lt_of_le_of_lt hy.1 hr.1, hlt⟩
  let χ : ℝ → ℝ := (uIoc x y).indicator (fun _ ↦ (1 : ℝ))
  have hm_uIoc : MeasurableSet (uIoc x y) := measurableSet_uIoc
  have hχ_mem : MemLp χ 2 unitIntervalMeasure := by
    rw [unitIntervalMeasure_def,
      memLp_two_iff_integrable_sq (measurable_const.indicator hm_uIoc).aestronglyMeasurable]
    refine Integrable.mono' (integrableOn_const (C := 1) (by simp))
      ((measurable_const.indicator hm_uIoc).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with r
    by_cases hr : r ∈ uIoc x y <;> simp [hr]
  let χLp : L2UnitInterval := hχ_mem.toLp χ
  let gLp : L2UnitInterval := unitIntervalL2EquivIoo g
  have hχ_norm : ‖χLp‖ ≤ Real.sqrt |y - x| := by
    have hsq : ‖χLp‖ ^ 2 ≤ |y - x| := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_unitIntervalMeasure]
      have h1 : (∫ r in (0 : ℝ)..1, χ r * χ r) =
          ∫ _ in Ioc (0 : ℝ) 1 ∩ uIoc x y, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          show (fun r ↦ χ r * χ r) = (uIoc x y).indicator (fun _ ↦ (1 : ℝ)) from
            funext fun r ↦ by by_cases hr : r ∈ uIoc x y <;> simp [χ, hr],
          setIntegral_indicator hm_uIoc]
      have h2 : (∫ _ in Ioc (0 : ℝ) 1 ∩ uIoc x y, (1 : ℝ)) ≤ ∫ _ in uIoc x y, (1 : ℝ) :=
        setIntegral_mono_set (integrableOn_const (by simp))
          (ae_of_all _ fun _ ↦ zero_le_one) (Eventually.of_forall inter_subset_right)
      rw [h1]
      refine h2.trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_uIoc,
        ENNReal.toReal_ofReal (abs_nonneg _)]
    calc
      ‖χLp‖ = Real.sqrt (‖χLp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt |y - x| := Real.sqrt_le_sqrt hsq
  have hinner : @inner ℝ L2UnitInterval _ χLp gLp = ∫ r in uIoc x y, g r := by
    rw [inner_l2UnitInterval_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (∫ r in Ioc (0 : ℝ) 1, χLp r * gLp r) =
        ∫ r in Ioc (0 : ℝ) 1 ∩ uIoc x y, g r := by
      have hae12 : (fun r ↦ χLp r * gLp r) =ᵐ[volume.restrict (Ioc 0 1)]
          fun r ↦ (uIoc x y).indicator (g : ℝ → ℝ) r := by
        filter_upwards [ae_Ioc_of_ae_unitInterval' hχ_mem.coeFn_toLp,
          ae_Ioc_of_ae_unitInterval' (ae_eq_coeFn_unitIntervalL2EquivIoo g)] with r hr1 hr2
        rw [hr1, hr2]; by_cases hr : r ∈ uIoc x y <;> simp [χ, hr]
      rw [integral_congr_ae hae12, setIntegral_indicator hm_uIoc]
    have hae_set : (Ioc (0 : ℝ) 1 ∩ uIoc x y : Set ℝ) =ᵐ[volume] uIoc x y := by
      have hdiff : uIoc x y \ (Ioc (0 : ℝ) 1 ∩ uIoc x y) ⊆ ({0, 1} : Set ℝ) := by
        intro r ⟨hr, hrnot⟩
        rcases hsub hr with hI | h01
        · exact absurd ⟨Ioo_subset_Ioc_self hI, hr⟩ hrnot
        · exact h01
      have h01 : volume ({0, 1} : Set ℝ) = 0 :=
        Set.Finite.measure_zero (Set.finite_insert.mpr (Set.finite_singleton 1)) volume
      exact MeasureTheory.ae_eq_set.2
        ⟨by rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty],
          measure_mono_null hdiff h01⟩
    rw [hcongr, setIntegral_congr_set hae_set]
  have habs : |∫ r in x..y, g r| = |∫ r in uIoc x y, g r| := by
    rcases le_total x y with hxy | hyx
    · rw [intervalIntegral.integral_of_le hxy, uIoc_of_le hxy]
    · rw [intervalIntegral.integral_of_ge hyx, abs_neg, uIoc_of_ge hyx]
  rw [habs, ← hinner]
  calc
    |@inner ℝ L2UnitInterval _ χLp gLp| ≤ ‖χLp‖ * ‖gLp‖ := abs_real_inner_le_norm χLp gLp
    _ = ‖χLp‖ * ‖g‖ := by simp [gLp]
    _ ≤ Real.sqrt |y - x| * ‖g‖ := mul_le_mul_of_nonneg_right hχ_norm (norm_nonneg g)

/-! ### Energy Hilbert space, bilinear form, coercivity, compactness, and dense range -/

/-- Endpoint evaluation map $u \mapsto u(1)$ on $H^1(0, 1)$. -/
noncomputable def h1Val1L : IntervalH1 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨1, right_mem_Icc.2 zero_le_one⟩).comp h1ValRep

theorem h1Val1L_apply (u : IntervalH1) : h1Val1L u = h1Val1 u := by
  rw [h1Val1_def]; rfl

/-- Closed $H^1(0, 1)$ submodule of functions vanishing at the Dirichlet boundary $x = 1$. -/
noncomputable def neumannDirichletSubmodule : Submodule ℝ IntervalH1 :=
  LinearMap.ker h1Val1L.toLinearMap

theorem mem_neumannDirichletSubmodule_iff {u : IntervalH1} :
    u ∈ neumannDirichletSubmodule ↔ h1Val1 u = 0 := by
  simp [neumannDirichletSubmodule, LinearMap.mem_ker, h1Val1L_apply]

theorem isClosed_neumannDirichletSubmodule :
    IsClosed (neumannDirichletSubmodule : Set IntervalH1) :=
  isClosed_singleton.preimage h1Val1L.continuous

/-- Hilbert energy space $V = \{u \in H^1(0, 1) \mid u(1) = 0\}$. -/
abbrev NeumannDirichletH1 : Type := neumannDirichletSubmodule

noncomputable instance instCompleteSpaceNeumannDirichletH1 : CompleteSpace NeumannDirichletH1 :=
  isClosed_neumannDirichletSubmodule.completeSpace_coe

/-- Canonical continuous embedding $J : V \to L^2(0, 1)$ from the energy space into $L^2(0, 1)$. -/
noncomputable def energyEmbedding : NeumannDirichletH1 →L[ℝ] L2UnitInterval :=
  h1ToL2.comp neumannDirichletSubmodule.subtypeL

theorem energyEmbedding_apply (u : NeumannDirichletH1) :
    energyEmbedding u = h1ToL2 u.1 := by rfl

private noncomputable def cmToFun (f : C(Icc (0 : ℝ) 1, ℝ)) : ℝ → ℝ :=
  fun x ↦ f (projIcc (0 : ℝ) 1 zero_le_one x)

private lemma memLp_cmToFun (f : C(Icc (0 : ℝ) 1, ℝ)) :
    MemLp (cmToFun f) 2 unitIntervalMeasure :=
  memLp_unitIntervalMeasure_of_continuousOn
    ((f.continuous.comp continuous_projIcc).continuousOn)

/-- Bounded linear map sending $f \in C([0, 1], \mathbb{R})$ to its class in $L^2(0, 1)$. -/
noncomputable def continuousMapToL2 : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] L2UnitInterval :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_cmToFun f).toLp (cmToFun f)
      map_add' := fun f g ↦ by
        apply MeasureTheory.Lp.ext
        filter_upwards [(memLp_cmToFun (f + g)).coeFn_toLp, (memLp_cmToFun f).coeFn_toLp,
          (memLp_cmToFun g).coeFn_toLp, Lp.coeFn_add ((memLp_cmToFun f).toLp (cmToFun f))
            ((memLp_cmToFun g).toLp (cmToFun g))] with x hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg, cmToFun, cmToFun, cmToFun, ContinuousMap.add_apply]
      map_smul' := fun c f ↦ by
        apply MeasureTheory.Lp.ext
        dsimp only [RingHom.id_apply]
        filter_upwards [(memLp_cmToFun (c • f)).coeFn_toLp, (memLp_cmToFun f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cmToFun f).toLp (cmToFun f))] with x hcf hf hsm
        rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, cmToFun, cmToFun,
          ContinuousMap.smul_apply, smul_eq_mul] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(memLp_cmToFun f).toLp (cmToFun f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_unitIntervalMeasure]
        have hle : (∫ x in (0 : ℝ)..1, cmToFun f x * cmToFun f x) ≤ ∫ _ in (0 : ℝ)..1, ‖f‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ (by simp) fun x _ ↦ ?_
          · exact (((f.continuous.comp continuous_projIcc).mul
              (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 1)
          · have hfx := ContinuousMap.norm_coe_le_norm f (projIcc (0 : ℝ) 1 zero_le_one x)
            rw [Real.norm_eq_abs] at hfx
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
        simpa using hle
      have hle_norm := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle_norm

theorem h1ToL2_eq_continuousMapToL2_comp : h1ToL2 = continuousMapToL2.comp h1ValRep := by
  ext v : 1
  apply MeasureTheory.Lp.ext
  exact (h1ToL2_val_ae_eq_rep v).trans (memLp_cmToFun (h1ValRep v)).coeFn_toLp.symm

/-- Arzelà–Ascoli compactness of the continuous-representative embedding
$H^1(0, 1) \to C([0, 1], \mathbb{R})$. -/
theorem isCompactOperator_h1ValRep : IsCompactOperator h1ValRep := by
  change IsCompactOperator h1ValRep.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall h1ValRep.toLinearMap zero_lt_one]
  have heq : Equicontinuous (fun i : Metric.closedBall (0 : IntervalH1) 1 ↦ ⇑(h1ValRep i.1)) := by
    refine Metric.equicontinuous_of_continuity_modulus Real.sqrt
      (by simpa using Real.continuous_sqrt.tendsto 0) _ fun x y ⟨u, hu⟩ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hgrad_le : ‖TauCeti.W1p.gradient u‖ ≤ 1 := (TauCeti.W1p.norm_gradient_le u).trans hu
    have hdiff : h1ValRep u y - h1ValRep u x = ∫ r in x.1..y.1, TauCeti.W1p.gradient u r := by
      rw [h1ValRep_def]
      exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u x y).symm
    rw [Real.dist_eq, abs_sub_comm (h1ValRep u x), hdiff, Subtype.dist_eq, Real.dist_eq,
      abs_sub_comm x.1 y.1]
    calc
      |∫ r in x.1..y.1, TauCeti.W1p.gradient u r|
        ≤ Real.sqrt |y.1 - x.1| * ‖TauCeti.W1p.gradient u‖ :=
          intervalIntegral_indicator_sq_le x.2 y.2
      _ ≤ Real.sqrt |y.1 - x.1| * 1 := mul_le_mul_of_nonneg_left hgrad_le (Real.sqrt_nonneg _)
      _ = Real.sqrt |y.1 - x.1| := mul_one _
  have hpt : ∀ x : Icc (0 : ℝ) 1, ∃ Q : Set ℝ, IsCompact Q ∧
      ∀ i : Metric.closedBall (0 : IntervalH1) 1, h1ValRep i.1 x ∈ Q := fun x ↦ by
    refine ⟨Metric.closedBall 0 ‖h1ValRep‖, isCompact_closedBall 0 _, fun ⟨u, hu⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    exact (ContinuousMap.norm_coe_le_norm _ _).trans
      ((h1ValRep.le_opNorm u).trans (by nlinarith [norm_nonneg h1ValRep]))
  have hcomp := ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq hpt
  have himg : h1ValRep.toLinearMap '' Metric.closedBall 0 1 =
      Set.range (fun i : Metric.closedBall (0 : IntervalH1) 1 ↦ h1ValRep i.1) := by
    ext f; simp
  rwa [himg]

/-- Rellich–Kondrachov compact embedding $H^1(0, 1) \hookrightarrow L^2(0, 1)$. -/
theorem isCompactOperator_h1ToL2 : IsCompactOperator h1ToL2 := by
  obtain ⟨K, hKc, hKm⟩ := isCompactOperator_h1ValRep
  refine ⟨continuousMapToL2 '' K, hKc.image continuousMapToL2.continuous, ?_⟩
  rw [h1ToL2_eq_continuousMapToL2_comp]
  exact Filter.mem_of_superset hKm fun u hu ↦ ⟨h1ValRep u, hu, rfl⟩

/-- Compactness of the energy-space embedding $J : V \to L^2(0, 1)$. -/
theorem isCompactOperator_energyEmbedding : IsCompactOperator energyEmbedding := by
  obtain ⟨K, hKc, hKm⟩ := isCompactOperator_h1ToL2
  refine ⟨K, hKc, ?_⟩
  have hcont : ContinuousAt neumannDirichletSubmodule.subtypeL (0 : NeumannDirichletH1) :=
    neumannDirichletSubmodule.subtypeL.continuous.continuousAt
  rw [ContinuousAt, map_zero] at hcont
  exact hcont hKm

/-- Dense range of the energy-space embedding $J : V \to L^2(0, 1)$, proved using the canonical
eigenfunctions $\Phi_n \in V$. -/
theorem denseRange_energyEmbedding : DenseRange energyEmbedding := by
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro f
  have htop : (Submodule.span ℝ (Set.range canonicalEigenfunLp)).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_span_canonicalEigenfunLp_eq_bot
  have hf_mem : f ∈ (Submodule.span ℝ (Set.range canonicalEigenfunLp)).topologicalClosure := by
    rw [htop]; trivial
  have hsub : (Submodule.span ℝ (Set.range canonicalEigenfunLp) : Set L2UnitInterval) ⊆
      Set.range energyEmbedding := by
    have hlin : Set.range energyEmbedding =
        (LinearMap.range energyEmbedding.toLinearMap : Set L2UnitInterval) := rfl
    rw [hlin]
    intro y hy
    change y ∈ LinearMap.range energyEmbedding.toLinearMap
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (fun _ _ _ ↦ Submodule.smul_mem _ _) hy
    rintro _ ⟨n, rfl⟩
    let v : NeumannDirichletH1 := ⟨h2Lower (canonicalEigenfunH2 n), by
      rw [mem_neumannDirichletSubmodule_iff, h1Val1_h2Lower]
      exact (inSystemDomain_iff.mp (inSystemDomain_canonicalEigenfun n)).2⟩
    refine ⟨v, ?_⟩
    change h1ToL2 (h2Lower (canonicalEigenfunH2 n)) = canonicalEigenfunLp n
    rw [← h2ValLp_apply]
    exact h2ValLp_canonicalEigenfunH2 n
  exact closure_mono hsub hf_mem

private lemma memLp_continuousOn_mul {p f : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hf : MemLp f 2 unitIntervalMeasure) :
    MemLp (fun x ↦ p x * f x) 2 unitIntervalMeasure := by
  obtain ⟨xMax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.2 zero_le_one⟩ hp.abs
  have hle : ∀ᵐ x ∂unitIntervalMeasure,
      ‖p x * f x‖ ≤ ‖(|p xMax| • fun y ↦ ‖f y‖) x‖ := by
    rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    filter_upwards with x hx
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
      Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hmax hx) (abs_nonneg _)
  have hp_meas : AEStronglyMeasurable p unitIntervalMeasure := by
    rw [unitIntervalMeasure_def]
    exact hp.aestronglyMeasurable measurableSet_Icc
  exact (hf.norm.const_smul |p xMax|).mono (hp_meas.mul hf.aestronglyMeasurable) hle

private lemma intervalIntegrable_unitIntervalMeasure {f : ℝ → ℝ}
    (hf : Integrable f unitIntervalMeasure) : IntervalIntegrable f volume 0 1 := by
  rw [unitIntervalMeasure_def] at hf
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf

private lemma intervalIntegrable_mul_mul {p f g : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hf : MemLp f 2 unitIntervalMeasure) (hg : MemLp g 2 unitIntervalMeasure) :
    IntervalIntegrable (fun x ↦ p x * f x * g x) volume 0 1 :=
  intervalIntegrable_unitIntervalMeasure ((memLp_continuousOn_mul hp hf).integrable_mul hg)

private lemma abs_integral_mul_mul_le {p f g : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1))
    {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |p x| ≤ M)
    (hf : MemLp f 2 unitIntervalMeasure) (hg : MemLp g 2 unitIntervalMeasure) :
    |∫ x in (0 : ℝ)..1, p x * f x * g x| ≤ M * ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (left_mem_Icc.2 zero_le_one))
  have hpf := memLp_continuousOn_mul hp hf
  rw [← inner_toLp_unitIntervalMeasure hpf hg]
  have hpf_norm : ‖hpf.toLp (fun x ↦ p x * f x)‖ ≤ M * ‖hf.toLp f‖ := by
    have hsq : ‖hpf.toLp (fun x ↦ p x * f x)‖ ^ 2 ≤ (M * ‖hf.toLp f‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq (hpf.toLp _),
        inner_toLp_unitIntervalMeasure hpf hpf, ← real_inner_self_eq_norm_sq (hf.toLp f),
        inner_toLp_unitIntervalMeasure hf hf, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx ↦ ?_
      · exact intervalIntegrable_unitIntervalMeasure (hpf.integrable_mul hpf)
      · exact intervalIntegrable_unitIntervalMeasure ((hf.integrable_mul hf).const_mul (M ^ 2))
      · have hpx := hM x hx
        have hp2 : (p x) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hpx]
        nlinarith [sq_nonneg (f x)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg _))] at hsqrt
  calc
    |@inner ℝ L2UnitInterval _ (hpf.toLp _) (hg.toLp g)|
      ≤ ‖hpf.toLp (fun x ↦ p x * f x)‖ * ‖hg.toLp g‖ := abs_real_inner_le_norm _ _
    _ ≤ (M * ‖hf.toLp f‖) * ‖hg.toLp g‖ := mul_le_mul_of_nonneg_right hpf_norm (norm_nonneg _)

/-- $L^2(0, 1)$ class of the weak derivative of an $H^1(0, 1)$ function. -/
noncomputable def h1GradToL2 : IntervalH1 →L[ℝ] L2UnitInterval :=
  unitIntervalL2EquivIoo.toLinearIsometry.toContinuousLinearMap.comp
    (TauCeti.W1p.gradientL (E := ℝ) (mu := volume) (Omega := IntervalDomain01) (p := 2))

theorem norm_h1GradToL2_le (u : IntervalH1) : ‖h1GradToL2 u‖ ≤ ‖u‖ := by
  have heq : ‖h1GradToL2 u‖ = ‖TauCeti.W1p.gradient u‖ := by
    change ‖unitIntervalL2EquivIoo (TauCeti.W1p.gradientL u)‖ = _
    rw [LinearIsometryEquiv.norm_map, TauCeti.W1p.gradientL_apply]
  rw [heq]
  exact TauCeti.W1p.norm_gradient_le u

theorem ae_eq_h1GradToL2 (u : IntervalH1) :
    (h1GradToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] TauCeti.W1p.gradient u := by
  change (unitIntervalL2EquivIoo (TauCeti.W1p.gradientL u) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] _
  rw [TauCeti.W1p.gradientL_apply]
  exact ae_eq_coeFn_unitIntervalL2EquivIoo (TauCeti.W1p.gradient u)

private lemma memLp_gradient_unitInterval (u : IntervalH1) :
    MemLp (TauCeti.W1p.gradient u) 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_eq_Ioo]; exact Lp.memLp _

private lemma toLp_gradient_eq_h1GradToL2 (u : IntervalH1) :
    (memLp_gradient_unitInterval u).toLp (TauCeti.W1p.gradient u) = h1GradToL2 u := by
  apply MeasureTheory.Lp.ext
  exact (memLp_gradient_unitInterval u).coeFn_toLp.trans (ae_eq_h1GradToL2 u).symm

private lemma integral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma gradient_add_ae (u v : NeumannDirichletH1) :
    (TauCeti.W1p.gradient (u + v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ TauCeti.W1p.gradient u.1 x + TauCeti.W1p.gradient v.1 x := by
  change (TauCeti.W1p.gradient (u.1 + v.1) : ℝ → ℝ) =ᵐ[_] _
  rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _

private lemma gradient_smul_ae (c : ℝ) (u : NeumannDirichletH1) :
    (TauCeti.W1p.gradient (c • u).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ c * TauCeti.W1p.gradient u.1 x := by
  change (TauCeti.W1p.gradient (c • u.1) : ℝ → ℝ) =ᵐ[_] _
  rw [TauCeti.W1p.gradient_smul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u.1)] with x hx; simp [hx]

/-- Bounded symmetric energy bilinear form $B_p(u, v) = \int_0^1 p(x) u'(x) v'(x)\,dx$ on $V$. -/
noncomputable def energyForm (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p) :
    NeumannDirichletH1 →L[ℝ] NeumannDirichletH1 →L[ℝ] ℝ :=
  let pCM : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ p x.1, hp.continuous.continuousOn.domRestrict⟩
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ∫ x in (0 : ℝ)..1, p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x
          map_add' := fun v₁ v₂ ↦ by
            have hae_int :
                (fun x ↦ p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient (v₁ + v₂).1 x)
                  =ᵐ[volume.restrict (Ioo 0 1)]
                fun x ↦ p x * TauCeti.W1p.gradient u.1 x *
                  (TauCeti.W1p.gradient v₁.1 x + TauCeti.W1p.gradient v₂.1 x) :=
              (gradient_add_ae v₁ v₂).mono fun x hx ↦ by dsimp only; rw [hx]
            have h1 := intervalIntegrable_mul_mul hp.continuous.continuousOn
              (memLp_gradient_unitInterval u.1) (memLp_gradient_unitInterval v₁.1)
            have h2 := intervalIntegrable_mul_mul hp.continuous.continuousOn
              (memLp_gradient_unitInterval u.1) (memLp_gradient_unitInterval v₂.1)
            have hmul : (fun x ↦ p x * TauCeti.W1p.gradient u.1 x *
                (TauCeti.W1p.gradient v₁.1 x + TauCeti.W1p.gradient v₂.1 x)) =
                fun x ↦ (p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v₁.1 x) +
                  (p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v₂.1 x) := by
              ext x; ring
            rw [integral_congr_ae_Ioo hae_int, hmul, intervalIntegral.integral_add h1 h2]
          map_smul' := fun c v ↦ by
            have hae_int :
                (fun x ↦ p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient (c • v).1 x)
                  =ᵐ[volume.restrict (Ioo 0 1)]
                fun x ↦ c * (p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x) :=
              (gradient_smul_ae c v).mono fun x hx ↦ by dsimp only; rw [hx]; ring
            dsimp only [RingHom.id_apply]
            rw [integral_congr_ae_Ioo hae_int, intervalIntegral.integral_const_mul, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have hae_int :
            (fun x ↦ p x * TauCeti.W1p.gradient (u₁ + u₂).1 x * TauCeti.W1p.gradient v.1 x)
              =ᵐ[volume.restrict (Ioo 0 1)]
            fun x ↦ (p x * TauCeti.W1p.gradient u₁.1 x * TauCeti.W1p.gradient v.1 x) +
              (p x * TauCeti.W1p.gradient u₂.1 x * TauCeti.W1p.gradient v.1 x) :=
          (gradient_add_ae u₁ u₂).mono fun x hx ↦ by dsimp only; rw [hx]; ring
        have h1 := intervalIntegrable_mul_mul hp.continuous.continuousOn
          (memLp_gradient_unitInterval u₁.1) (memLp_gradient_unitInterval v.1)
        have h2 := intervalIntegrable_mul_mul hp.continuous.continuousOn
          (memLp_gradient_unitInterval u₂.1) (memLp_gradient_unitInterval v.1)
        change (∫ x in (0 : ℝ)..1,
            p x * TauCeti.W1p.gradient (u₁ + u₂).1 x * TauCeti.W1p.gradient v.1 x) =
          (∫ x in (0 : ℝ)..1, p x * TauCeti.W1p.gradient u₁.1 x * TauCeti.W1p.gradient v.1 x) +
            ∫ x in (0 : ℝ)..1, p x * TauCeti.W1p.gradient u₂.1 x * TauCeti.W1p.gradient v.1 x
        rw [integral_congr_ae_Ioo hae_int, intervalIntegral.integral_add h1 h2]
      map_smul' := fun c u ↦ by
        ext v
        have hae_int :
            (fun x ↦ p x * TauCeti.W1p.gradient (c • u).1 x * TauCeti.W1p.gradient v.1 x)
              =ᵐ[volume.restrict (Ioo 0 1)]
            fun x ↦ c * (p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x) :=
          (gradient_smul_ae c u).mono fun x hx ↦ by dsimp only; rw [hx]; ring
        change (∫ x in (0 : ℝ)..1,
            p x * TauCeti.W1p.gradient (c • u).1 x * TauCeti.W1p.gradient v.1 x) =
          c * ∫ x in (0 : ℝ)..1, p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x
        rw [integral_congr_ae_Ioo hae_int, intervalIntegral.integral_const_mul] }
    ‖pCM‖ fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hM : ∀ x ∈ Icc (0 : ℝ) 1, |p x| ≤ ‖pCM‖ := fun x hx ↦ by
        have hle := ContinuousMap.norm_coe_le_norm pCM ⟨x, hx⟩
        rw [Real.norm_eq_abs] at hle
        exact hle
      have hbd := abs_integral_mul_mul_le hp.continuous.continuousOn hM
        (memLp_gradient_unitInterval u.1) (memLp_gradient_unitInterval v.1)
      rw [toLp_gradient_eq_h1GradToL2, toLp_gradient_eq_h1GradToL2] at hbd
      have hu_le : ‖h1GradToL2 u.1‖ ≤ ‖u‖ := norm_h1GradToL2_le u.1
      have hv_le : ‖h1GradToL2 v.1‖ ≤ ‖v‖ := norm_h1GradToL2_le v.1
      have hM0 : 0 ≤ ‖pCM‖ := norm_nonneg _
      calc
        |∫ x in (0 : ℝ)..1, p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x|
          ≤ ‖pCM‖ * ‖h1GradToL2 u.1‖ * ‖h1GradToL2 v.1‖ := hbd
        _ ≤ ‖pCM‖ * ‖u‖ * ‖v‖ := by gcongr

theorem energyForm_apply (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p) (u v : NeumannDirichletH1) :
    energyForm p hp u v =
      ∫ x in (0 : ℝ)..1, p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x := by rfl

theorem energyForm_symm (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p) (u v : NeumannDirichletH1) :
    energyForm p hp u v = energyForm p hp v u := by
  simp only [energyForm_apply]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

theorem norm_energyEmbedding_le_norm_gradient (u : NeumannDirichletH1) :
    ‖energyEmbedding u‖ ≤ ‖TauCeti.W1p.gradient u.1‖ := by
  have hsq : ‖energyEmbedding u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    rw [energyEmbedding_apply, ← real_inner_self_eq_norm_sq, inner_l2UnitInterval_eq_integral]
    have hae : (fun x ↦ (h1ToL2 u.1 x) * (h1ToL2 u.1 x)) =ᵐ[volume.restrict (Ioc 0 1)]
        fun x ↦ (h1ValRep u.1 (projIcc 0 1 zero_le_one x)) ^ 2 := by
      filter_upwards [ae_Ioc_of_ae_unitInterval' (h1ToL2_val_ae_eq_rep u.1)] with x hx
      rw [hx, sq]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        (h1ValRep u.1 (projIcc 0 1 zero_le_one x)) ^ 2 ≤ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
      intro x hx
      have h1 : h1ValRep u.1 ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
        rw [← h1Val1_def]; exact mem_neumannDirichletSubmodule_iff.mp u.2
      have hdiff : h1ValRep u.1 (projIcc 0 1 zero_le_one x) - 0 =
          -(∫ r in x..1, TauCeti.W1p.gradient u.1 r) := by
        have hsub := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u.1
          ⟨x, hx⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
        rw [← h1ValRep_def] at hsub
        rw [projIcc_of_mem zero_le_one hx]; linarith [h1, hsub]
      have habs : |h1ValRep u.1 (projIcc 0 1 zero_le_one x)| ≤ ‖TauCeti.W1p.gradient u.1‖ := by
        rw [← sub_zero (h1ValRep u.1 _), hdiff, abs_neg]
        have hbd := intervalIntegral_indicator_sq_le hx (right_mem_Icc.2 zero_le_one)
          (g := TauCeti.W1p.gradient u.1)
        have hle1 : Real.sqrt |1 - x| ≤ 1 := by
          have : |1 - x| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
          calc Real.sqrt |1 - x| ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
          _ = 1 := Real.sqrt_one
        calc
          |∫ r in x..1, TauCeti.W1p.gradient u.1 r|
            ≤ Real.sqrt |1 - x| * ‖TauCeti.W1p.gradient u.1‖ := hbd
          _ ≤ 1 * ‖TauCeti.W1p.gradient u.1‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
          _ = ‖TauCeti.W1p.gradient u.1‖ := one_mul _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcont : Continuous (fun x ↦ (h1ValRep u.1 (projIcc 0 1 zero_le_one x)) ^ 2) :=
      ((h1ValRep u.1).continuous.comp continuous_projIcc).pow 2
    simpa using intervalIntegral.integral_mono_on zero_le_one
      (hcont.intervalIntegrable 0 1) (intervalIntegrable_const : IntervalIntegrable _ volume 0 1)
      hpt
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs

theorem isCoercive_energyForm {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) :
    IsCoercive (energyForm p hp) := by
  obtain ⟨pMin, _, hpMin_pos, hpMin_le⟩ := exists_pos_bounds_Icc hp hp_pos
  refine ⟨pMin / 2, half_pos hpMin_pos, fun u ↦ ?_⟩
  have hnorm_val : ‖TauCeti.W1p.value u.1‖ = ‖energyEmbedding u‖ := by
    rw [energyEmbedding_apply, h1ToL2_apply, LinearIsometryEquiv.norm_map]
  have hu_sq : ‖u‖ ^ 2 ≤ 2 * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    have h := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1
    have hsq : ‖TauCeti.W1p.value u.1‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
      rw [hnorm_val]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_energyEmbedding_le_norm_gradient u) 2
    change ‖u.1‖ ^ 2 ≤ _
    linarith
  have hquad : pMin * ‖TauCeti.W1p.gradient u.1‖ ^ 2 ≤ energyForm p hp u u := by
    rw [energyForm_apply]
    have hng : ‖TauCeti.W1p.gradient u.1‖ = ‖h1GradToL2 u.1‖ := by
      change _ = ‖unitIntervalL2EquivIoo (TauCeti.W1p.gradientL u.1)‖
      rw [LinearIsometryEquiv.norm_map, TauCeti.W1p.gradientL_apply]
    have hnorm_g : ‖TauCeti.W1p.gradient u.1‖ ^ 2 =
        ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u.1 x) ^ 2 := by
      rw [hng, ← toLp_gradient_eq_h1GradToL2 u.1, ← real_inner_self_eq_norm_sq,
        inner_toLp_unitIntervalMeasure]
      exact intervalIntegral.integral_congr fun x _ ↦ (sq _).symm
    rw [hnorm_g, ← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable (fun x ↦ pMin * (TauCeti.W1p.gradient u.1 x) ^ 2)
        volume 0 1 := by
      simpa only [mul_assoc, sq] using intervalIntegrable_mul_mul (continuousOn_const (c := pMin))
        (memLp_gradient_unitInterval u.1) (memLp_gradient_unitInterval u.1)
    have hint2 := intervalIntegrable_mul_mul hp.continuous.continuousOn
      (memLp_gradient_unitInterval u.1) (memLp_gradient_unitInterval u.1)
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun x hx ↦ ?_
    have hpx := (hpMin_le x hx).1
    nlinarith [sq_nonneg (TauCeti.W1p.gradient u.1 x)]
  nlinarith

/-! ### Elliptic $H^2(0, 1)$ regularity for variational eigenfunctions -/

theorem h2OfVariationalEigen {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) {u : NeumannDirichletH1} {κ : ℝ}
    (heig : ∀ v : NeumannDirichletH1,
      energyForm p hp u v = κ * @inner ℝ L2UnitInterval _ (energyEmbedding u) (energyEmbedding v)) :
    ∃ Φ : IntervalH2, InSystemDomain Φ ∧ h2ValLp Φ = energyEmbedding u ∧
      sturmLiouvilleOpH2 hp Φ = κ • h2ValLp Φ ∧
      ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Icc 0 1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2ValRep Φ x = φ x.1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2DerivRep Φ x = derivWithin φ (Icc 0 1) x.1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, p x * derivWithin φ (Icc 0 1) x =
          -κ * ∫ t in (0 : ℝ)..x, φ t) := by
  let repU : ℝ → ℝ := fun x ↦ h1ValRep u.1 (projIcc 0 1 zero_le_one x)
  have hrepU_cont : Continuous repU := (h1ValRep u.1).continuous.comp continuous_projIcc
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (-κ * repU t)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (-κ * repU x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.mul hrepU_cont).intervalIntegrable 0 x)
      ((continuous_const.mul hrepU_cont).stronglyMeasurableAtFilter _ _)
      (continuous_const.mul hrepU_cont).continuousAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
  have hF_mem : MemLp (fun x ↦ -κ * repU x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [← unitIntervalMeasure_eq_Ioo]
    exact memLp_unitIntervalMeasure_of_continuousOn (continuous_const.mul hrepU_cont).continuousOn
  obtain ⟨wF, hwF_rep, hwF_grad⟩ :=
    TauCeti.W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq zero_lt_one
      (left_mem_Icc.2 zero_le_one) 0 hF_mem
  have hF_ibp : ∀ v : NeumannDirichletH1,
      ∫ x in (0 : ℝ)..1, F x * TauCeti.W1p.gradient v.1 x =
        κ * @inner ℝ L2UnitInterval _ (energyEmbedding u) (energyEmbedding v) := by
    intro v
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
      zero_lt_one wF v.1
    have hlhs : (∫ x in (0 : ℝ)..1, F x * TauCeti.W1p.gradient v.1 x) =
        ∫ x in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one wF (projIcc 0 1 zero_le_one x) *
            TauCeti.W1p.gradient v.1 x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [projIcc_of_mem zero_le_one hx, hwF_rep ⟨x, hx⟩, zero_add]
    have hgrad_wF : (∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient wF x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one v.1 (projIcc 0 1 zero_le_one x)) =
        ∫ x in (0 : ℝ)..1, (-κ * repU x) * h1ValRep v.1 (projIcc 0 1 zero_le_one x) := by
      refine integral_congr_ae_Ioo ?_
      filter_upwards [hwF_grad] with x hx
      rw [hx, h1ValRep_def]
    have hwF0 : (TauCeti.W1p.intervalTraceL zero_lt_one wF).1 = 0 := by
      rw [TauCeti.W1p.intervalTraceL_apply, hwF_rep ⟨0, left_mem_Icc.2 zero_le_one⟩]; simp
    have hv1 : (TauCeti.W1p.intervalTraceL zero_lt_one v.1).2 = 0 := by
      rw [TauCeti.W1p.intervalTraceL_apply, ← h1ValRep_def, ← h1Val1_def]
      exact mem_neumannDirichletSubmodule_iff.mp v.2
    have hinner : κ * @inner ℝ L2UnitInterval _ (energyEmbedding u) (energyEmbedding v) =
        ∫ x in (0 : ℝ)..1, κ * repU x * h1ValRep v.1 (projIcc 0 1 zero_le_one x) := by
      rw [energyEmbedding_apply, energyEmbedding_apply, inner_l2UnitInterval_eq_integral,
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ?_
      filter_upwards [ae_Ioc_of_ae_unitInterval' (h1ToL2_val_ae_eq_rep u.1),
        ae_Ioc_of_ae_unitInterval' (h1ToL2_val_ae_eq_rep v.1)] with x hx1 hx2
      rw [hx1, hx2]; ring
    rw [hlhs, hibp, hwF0, hv1, mul_zero, zero_mul, sub_zero, zero_sub, hgrad_wF, hinner,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  let g : ℝ → ℝ := fun x ↦ p x * TauCeti.W1p.gradient u.1 x - F x
  have hg_mem_Icc : MemLp g 2 unitIntervalMeasure :=
    (memLp_continuousOn_mul hp.continuous.continuousOn (memLp_gradient_unitInterval u.1)).sub
      (memLp_unitIntervalMeasure_of_continuousOn hF_cont.continuousOn)
  have hg_mem_Ioo : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rwa [← unitIntervalMeasure_eq_Ioo]
  have hg_orth : ∀ v : NeumannDirichletH1,
      ∫ x in (0 : ℝ)..1, g x * TauCeti.W1p.gradient v.1 x = 0 := by
    intro v
    have h1 := intervalIntegrable_mul_mul hp.continuous.continuousOn
      (memLp_gradient_unitInterval u.1) (memLp_gradient_unitInterval v.1)
    have h2 : IntervalIntegrable (fun x ↦ F x * TauCeti.W1p.gradient v.1 x) volume 0 1 := by
      simpa using intervalIntegrable_mul_mul hF_cont.continuousOn
        (memLp_unitIntervalMeasure_of_continuousOn (continuousOn_const (c := (1 : ℝ))))
        (memLp_gradient_unitInterval v.1)
    have hsub : (fun x ↦ g x * TauCeti.W1p.gradient v.1 x) =
        fun x ↦ (p x * TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x) -
          (F x * TauCeti.W1p.gradient v.1 x) := by
      ext x; simp [g]; ring
    rw [hsub, intervalIntegral.integral_sub h1 h2, ← energyForm_apply p hp u v, heig v,
      hF_ibp v, sub_self]
  obtain ⟨v₀_raw, hv₀_rep, hv₀_grad⟩ :=
    TauCeti.W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq zero_lt_one
      (right_mem_Icc.2 zero_le_one) 0 hg_mem_Ioo
  let v₀ : NeumannDirichletH1 := ⟨v₀_raw, by
    rw [mem_neumannDirichletSubmodule_iff, h1Val1_def, h1ValRep_def,
      hv₀_rep ⟨1, right_mem_Icc.2 zero_le_one⟩]
    simp⟩
  have hsq0 : ∫ x in (0 : ℝ)..1, (g x) ^ 2 = 0 := by
    have h0 := hg_orth v₀
    have hae0 : (fun x ↦ g x * TauCeti.W1p.gradient v₀.1 x) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ (g x) ^ 2 := by
      filter_upwards [hv₀_grad] with x hx
      rw [show v₀.1 = v₀_raw from rfl, hx, sq]
    rwa [integral_congr_ae_Ioo hae0] at h0
  have hg_ae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hint_sq : IntegrableOn (fun x ↦ (g x) ^ 2) (Ioc (0 : ℝ) 1) volume := by
      have h : IntegrableOn (fun x ↦ g x * g x) (Icc (0 : ℝ) 1) volume := by
        rw [IntegrableOn, ← unitIntervalMeasure_def]
        exact hg_mem_Icc.integrable_mul hg_mem_Icc
      exact (h.mono_set Ioc_subset_Icc_self).congr_fun
        (fun _ _ ↦ (sq _).symm) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le zero_le_one] at hsq0
    have hzero := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hsq0
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hzero] with x hx
    exact sq_eq_zero_iff.mp hx
  let q : ℝ → ℝ := fun x ↦ F x / p x
  let q₀ : ℝ → ℝ := fun x ↦ q (projIcc (0 : ℝ) 1 zero_le_one x)
  have hq_cd : ContDiffOn ℝ 1 q (Icc 0 1) := by
    have hF_cd : ContDiffOn ℝ 1 F (Icc 0 1) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun x _ ↦ (hF_deriv x).differentiableAt.differentiableWithinAt, ?_⟩
      have hd : EqOn (derivWithin F (Icc 0 1)) (fun x ↦ -κ * repU x) (Icc 0 1) := fun x hx ↦
        (hF_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
      exact (continuous_const.mul hrepU_cont).continuousOn.congr hd
    exact hF_cd.div hp.contDiffOn fun x hx ↦ (hp_pos x hx).ne'
  have hq₀_cont : Continuous q₀ := hq_cd.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one x).2
  let c₀ : ℝ := h1ValRep u.1 ⟨0, left_mem_Icc.2 zero_le_one⟩
  let φ : ℝ → ℝ := fun x ↦ c₀ + ∫ t in (0 : ℝ)..x, q₀ t
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (q₀ x) x := fun x ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hq₀_cont.intervalIntegrable 0 x) (hq₀_cont.stronglyMeasurableAtFilter _ _)
      hq₀_cont.continuousAt
    simpa [φ] using hd.const_add c₀
  have hφ_derivWithin : EqOn (derivWithin φ (Icc 0 1)) q (Icc 0 1) := fun x hx ↦ by
    have hdw := (hφ_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hqx : q₀ x = q x := by simp [q₀, projIcc_of_mem zero_le_one hx]
    rwa [hqx] at hdw
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    exact ⟨fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hq_cd.congr hφ_derivWithin⟩
  let Φ : IntervalH2 := h2OfContDiffOn hφ_cd
  have hgrad_q : TauCeti.W1p.gradient u.1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] q := by
    filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    have hpx : p x ≠ 0 := (hp_pos x (Ioo_subset_Icc_self hxm)).ne'
    have hgx : p x * TauCeti.W1p.gradient u.1 x - F x = 0 := hx
    simp only [q]; field_simp [hpx]; linarith
  have hφ_eq_rep : ∀ x : Icc (0 : ℝ) 1, φ x.1 = h1ValRep u.1 x := by
    intro x
    have hint_eq : (∫ t in (0 : ℝ)..x.1, q₀ t) =
        ∫ t in (0 : ℝ)..x.1, TauCeti.W1p.gradient u.1 t := by
      have h1 : (∫ t in (0 : ℝ)..x.1, q₀ t) = ∫ t in (0 : ℝ)..x.1, q t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le x.2.1] at ht
        simp [q₀, projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans x.2.2⟩]
      rw [h1, intervalIntegral.integral_of_le x.2.1, intervalIntegral.integral_of_le x.2.1]
      refine integral_congr_ae ?_
      have hgrad_q' : TauCeti.W1p.gradient u.1 =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] q := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Filter.EventuallyEq.symm
        (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right x.2.2) le_rfl) hgrad_q')
    have hsub := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u.1
      ⟨0, left_mem_Icc.2 zero_le_one⟩ x
    rw [← h1ValRep_def] at hsub
    simp only [φ, hint_eq, hsub, c₀]; ring
  have hΦ_val : h2ValLp Φ = energyEmbedding u := by
    rw [h2ValLp_h2OfContDiffOn, energyEmbedding_apply]
    apply MeasureTheory.Lp.ext
    have h1 := (memLp_unitIntervalMeasure_of_continuousOn hφ_cd.continuousOn).coeFn_toLp
    have h2 := h1ToL2_val_ae_eq_rep u.1
    have h_icc : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Icc (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2, h_icc] with x hx1 hx2 hx
    rw [hx1, hx2, ← hφ_eq_rep (projIcc 0 1 zero_le_one x),
      congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
  have hΦ_dom : InSystemDomain Φ := by
    refine inSystemDomain_h2OfContDiffOn hφ_cd ?_ ?_
    · rw [hφ_derivWithin (left_mem_Icc.2 zero_le_one)]; simp [q, hF0]
    · rw [hφ_eq_rep ⟨1, right_mem_Icc.2 zero_le_one⟩, ← h1Val1_def]
      exact mem_neumannDirichletSubmodule_iff.mp u.2
  have hΦ_eig : sturmLiouvilleOpH2 hp Φ = κ • h2ValLp Φ := by
    rw [sturmLiouvilleOpH2_h2OfContDiffOn hp hφ_cd, h2ValLp_h2OfContDiffOn]
    apply MeasureTheory.Lp.ext
    have h1 := (memLp_sturmLiouvilleOp_contDiffOn_fun hp hφ_cd).coeFn_toLp
    have h2 := (memLp_unitIntervalMeasure_of_continuousOn hφ_cd.continuousOn).coeFn_toLp
    have hsm := Lp.coeFn_smul κ
      ((memLp_unitIntervalMeasure_of_continuousOn hφ_cd.continuousOn).toLp φ)
    have h_icc : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Icc (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2, hsm, h_icc] with x hx1 hx2 hxsm hx
    have h_eq : EqOn (fun y ↦ p y * derivWithin φ (Icc 0 1) y) F (Icc 0 1) := fun y hy ↦ by
      dsimp only; rw [hφ_derivWithin hy]; simp [q, mul_div_cancel₀ _ (hp_pos y hy).ne']
    have hdw_eq := derivWithin_congr h_eq (h_eq hx)
    have hderiv_mul : derivWithin (fun y ↦ p y * derivWithin φ (Icc 0 1) y) (Icc 0 1) x =
        deriv p x * derivWithin φ (Icc 0 1) x +
          p x * derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) x := by
      have hp_d : HasDerivWithinAt p (deriv p x) (Icc 0 1) x :=
        (hp.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
      have hdf_d : HasDerivWithinAt (derivWithin φ (Icc 0 1))
          (derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) x) (Icc 0 1) x :=
        (((hφ_cd.derivWithin (uniqueDiffOn_Icc zero_lt_one)
          (by norm_num)).differentiableOn one_ne_zero x hx)).hasDerivWithinAt
      exact (hp_d.mul hdf_d).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hF_dw : derivWithin F (Icc 0 1) x = -κ * φ x := by
      rw [(hF_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
      simp only [repU]
      rw [← hφ_eq_rep (projIcc 0 1 zero_le_one x),
        congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
    rw [hx1]
    rw [← hderiv_mul, hdw_eq, hF_dw, hxsm, Pi.smul_apply, smul_eq_mul, hx2, neg_mul, neg_neg]
  refine ⟨Φ, hΦ_dom, hΦ_val, hΦ_eig, φ, hφ_cd,
    fun x ↦ h2ValRep_h2OfContDiffOn hφ_cd x,
    fun x ↦ h2DerivRep_h2OfContDiffOn hφ_cd x, fun x hx ↦ ?_⟩
  rw [hφ_derivWithin hx]
  simp only [q, mul_div_cancel₀ _ (hp_pos x hx).ne', F, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx.1] at ht
  simp only [repU]
  rw [← hφ_eq_rep (projIcc 0 1 zero_le_one t),
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans hx.2⟩)]

/-! ### Spectral theorem, monotone enumeration, and $L^2 / H^2$ eigenfunction expansions -/

private lemma infinite_of_hilbertBasis_L2UnitInterval {s : Set L2UnitInterval}
    (b : HilbertBasis s ℝ L2UnitInterval) : Infinite s := by
  by_contra hfin
  have hfin_set : (Set.range b).Finite :=
    let _ : Finite s := not_infinite_iff_finite.mp hfin; Set.finite_range b
  let S := Submodule.span ℝ (Set.range b)
  have hfd_S : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hfin_set
  have hcl : S.topologicalClosure = S :=
    (Submodule.isClosed_of_finiteDimensional S).submodule_topologicalClosure_eq
  have htop : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    apply b.repr.injective
    rw [map_zero]
    ext i
    simp only [HilbertBasis.repr_apply_apply, ZeroMemClass.coe_zero]
    exact (Submodule.mem_orthogonal S x).mp hx (b i) (Submodule.subset_span ⟨i, rfl⟩)
  have hS_top : S = ⊤ := hcl.symm.trans htop
  have hfd_L2 : FiniteDimensional ℝ L2UnitInterval :=
    (LinearEquiv.ofTop S hS_top).finiteDimensional
  have hlin : LinearIndependent ℝ canonicalHilbertBasis :=
    canonicalHilbertBasis.orthonormal.linearIndependent
  have hnat : ∀ n : ℕ, n ≤ Module.finrank ℝ L2UnitInterval := fun n ↦ by
    have hsub := hlin.comp (fun i : Fin n ↦ i.val) Fin.val_injective
    simpa using hsub.fintype_card_le_finrank
  exact absurd (hnat (Module.finrank ℝ L2UnitInterval + 1)) (by omega)

private theorem exists_slSpectralSystem {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) :
    ∃ (lam : ℕ → ℝ) (Φ : ℕ → IntervalH2) (b : HilbertBasis ℕ ℝ L2UnitInterval),
      Monotone lam ∧ (∀ n, 0 < lam n) ∧ (∀ n, InSystemDomain (Φ n)) ∧
      (∀ n, h2ValLp (Φ n) = b n) ∧
      (∀ n, sturmLiouvilleOpH2 hp (Φ n) = lam n • h2ValLp (Φ n)) ∧
      (∀ n, ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Icc 0 1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2ValRep (Φ n) x = φ x.1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2DerivRep (Φ n) x = derivWithin φ (Icc 0 1) x.1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, p x * derivWithin φ (Icc 0 1) x =
          -lam n * ∫ t in (0 : ℝ)..x, φ t)) ∧
      (∀ n, ∃ u : NeumannDirichletH1, energyEmbedding u = b n ∧
        ∀ v, energyForm p hp u v =
          lam n * @inner ℝ L2UnitInterval _ (b n) (energyEmbedding v)) := by
  have hB := isCoercive_energyForm hp hp_pos
  obtain ⟨s, b₀, κ, u₀, hb₀, hκ, _, hJu, heq, _⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner isCompactOperator_energyEmbedding
      denseRange_energyEmbedding (energyForm_symm p hp)
  have : Infinite s := infinite_of_hilbertBasis_L2UnitInterval b₀
  classical
  have horth_s : Orthonormal ℝ ((↑) : s → L2UnitInterval) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [show (x : L2UnitInterval) = b₀ x from (congrFun hb₀ x).symm,
      show (y : L2UnitInterval) = b₀ y from (congrFun hb₀ y).symm]
    exact (orthonormal_iff_ite.mp b₀.orthonormal) x y
  have hfin : ∀ C : ℝ, {x : s | κ x ≤ C}.Finite := fun C ↦
    hB.finite_setOf_le_of_orthonormal isCompactOperator_energyEmbedding
      horth_s hκ hJu (fun x w ↦ heq x w) C
  obtain ⟨e, he_mono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le κ hfin
  have horth_b : Orthonormal ℝ (fun n : ℕ ↦ b₀ (e n)) := by
    rw [orthonormal_iff_ite]
    intro n m
    rw [(orthonormal_iff_ite.mp b₀.orthonormal) (e n) (e m)]
    simp [e.injective.eq_iff]
  have hsp_b : (Submodule.span ℝ (Set.range (fun n : ℕ ↦ b₀ (e n))))ᗮ = ⊥ := by
    rw [show Set.range (fun n : ℕ ↦ b₀ (e n)) = Set.range b₀ from by
      ext x
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩, fun ⟨s₀, hs₀⟩ ↦ ⟨e.symm s₀, by simpa using hs₀⟩⟩]
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply b₀.repr.injective
    rw [map_zero]
    ext i
    simp only [HilbertBasis.repr_apply_apply, ZeroMemClass.coe_zero]
    exact (Submodule.mem_orthogonal _ x).mp hx (b₀ i) (Submodule.subset_span ⟨i, rfl⟩)
  let b : HilbertBasis ℕ ℝ L2UnitInterval := HilbertBasis.mkOfOrthogonalEqBot horth_b hsp_b
  have hb_eq : ∀ n : ℕ, b n = b₀ (e n) :=
    fun n ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth_b hsp_b) n
  let lam : ℕ → ℝ := κ ∘ e
  have hreg : ∀ n : ℕ, ∃ Φ : IntervalH2, InSystemDomain Φ ∧
      h2ValLp Φ = energyEmbedding (u₀ (e n)) ∧
      sturmLiouvilleOpH2 hp Φ = lam n • h2ValLp Φ ∧
      ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Icc 0 1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2ValRep Φ x = φ x.1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2DerivRep Φ x = derivWithin φ (Icc 0 1) x.1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, p x * derivWithin φ (Icc 0 1) x =
          -lam n * ∫ t in (0 : ℝ)..x, φ t) := fun n ↦
    h2OfVariationalEigen hp hp_pos (heq (e n))
  refine ⟨lam, fun n ↦ (hreg n).choose, b, he_mono, fun n ↦ hκ (e n),
    fun n ↦ (hreg n).choose_spec.1, ?_, fun n ↦ (hreg n).choose_spec.2.2.1,
    fun n ↦ (hreg n).choose_spec.2.2.2, ?_⟩
  · intro n
    rw [hb_eq n, hb₀, ← hJu (e n)]
    exact (hreg n).choose_spec.2.1
  · intro n
    refine ⟨u₀ (e n), ?_, fun v ↦ ?_⟩
    · rw [hb_eq n, hb₀, hJu (e n)]
    · have := heq (e n) v
      rwa [hJu (e n), ← hb₀, ← hb_eq n] at this

/-- $0$-indexed nondecreasing Sturm–Liouville eigenvalues $\lambda_n(p) > 0$ for
$p \in C^1([0, 1])$, $p > 0$. -/
noncomputable def slEigenval {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) : ℝ :=
  (exists_slSpectralSystem hp hp_pos).choose n

/-- $0$-indexed Sobolev $H^2(0, 1)$ Sturm–Liouville eigenfunctions $\Phi_n \in D_{H^2}(\mathcal{A})$
for $p \in C^1([0, 1])$, $p > 0$. -/
noncomputable def slEigenfunH2 {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) : IntervalH2 :=
  (exists_slSpectralSystem hp hp_pos).choose_spec.choose n

/-- Complete orthonormal Hilbert basis of $L^2(0, 1)$ formed by the Sturm–Liouville eigenfunctions
for general $p \in C^1([0, 1])$, $p > 0$. -/
noncomputable def slHilbertBasis {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) : HilbertBasis ℕ ℝ L2UnitInterval :=
  (exists_slSpectralSystem hp hp_pos).choose_spec.choose_spec.choose

private lemma slSpec_prop {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) :
    Monotone (slEigenval hp hp_pos) ∧
      (∀ n, 0 < slEigenval hp hp_pos n) ∧
      (∀ n, InSystemDomain (slEigenfunH2 hp hp_pos n)) ∧
      (∀ n, h2ValLp (slEigenfunH2 hp hp_pos n) = slHilbertBasis hp hp_pos n) ∧
      (∀ n, sturmLiouvilleOpH2 hp (slEigenfunH2 hp hp_pos n) =
        slEigenval hp hp_pos n • h2ValLp (slEigenfunH2 hp hp_pos n)) ∧
      (∀ n, ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Icc 0 1) ∧
        (∀ x : Icc (0 : ℝ) 1, h2ValRep (slEigenfunH2 hp hp_pos n) x = φ x.1) ∧
        (∀ x : Icc (0 : ℝ) 1,
          h2DerivRep (slEigenfunH2 hp hp_pos n) x = derivWithin φ (Icc 0 1) x.1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, p x * derivWithin φ (Icc 0 1) x =
          -slEigenval hp hp_pos n * ∫ t in (0 : ℝ)..x, φ t)) ∧
      (∀ n, ∃ u : NeumannDirichletH1, energyEmbedding u = slHilbertBasis hp hp_pos n ∧
        ∀ v, energyForm p hp u v =
          slEigenval hp hp_pos n *
            @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) (energyEmbedding v)) :=
  (exists_slSpectralSystem hp hp_pos).choose_spec.choose_spec.choose_spec

theorem slEigenval_monotone {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) : Monotone (slEigenval hp hp_pos) :=
  (slSpec_prop hp hp_pos).1

theorem slEigenval_pos {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) : 0 < slEigenval hp hp_pos n :=
  (slSpec_prop hp hp_pos).2.1 n

theorem inSystemDomain_slEigenfunH2 {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) :
    InSystemDomain (slEigenfunH2 hp hp_pos n) :=
  (slSpec_prop hp hp_pos).2.2.1 n

theorem h2ValLp_slEigenfunH2 {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) :
    h2ValLp (slEigenfunH2 hp hp_pos n) = slHilbertBasis hp hp_pos n :=
  (slSpec_prop hp hp_pos).2.2.2.1 n

theorem sturmLiouvilleOpH2_slEigenfunH2 {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) :
    sturmLiouvilleOpH2 hp (slEigenfunH2 hp hp_pos n) =
      slEigenval hp hp_pos n • h2ValLp (slEigenfunH2 hp hp_pos n) :=
  (slSpec_prop hp hp_pos).2.2.2.2.1 n

private lemma hasDerivWithinAt_neg_mul_integral_Icc {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (lam : ℝ) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y ↦ -lam * ∫ t in (0 : ℝ)..y, φ t) (-lam * φ x) (Icc 0 1) x := by
  let φ₀ : ℝ → ℝ := fun t ↦ φ (projIcc 0 1 zero_le_one t)
  have hφ₀_cont : Continuous φ₀ := hφ.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc (0 : ℝ) 1 zero_le_one t).2
  let F₀ : ℝ → ℝ := fun y ↦ -lam * ∫ t in (0 : ℝ)..y, φ₀ t
  have hF₀_deriv : ∀ x : ℝ, HasDerivAt F₀ (-lam * φ₀ x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hφ₀_cont.intervalIntegrable 0 x)
      (hφ₀_cont.stronglyMeasurableAtFilter _ _) hφ₀_cont.continuousAt).const_mul (-lam)
  have hEq : EqOn F₀ (fun y ↦ -lam * ∫ t in (0 : ℝ)..y, φ t) (Icc 0 1) := fun y hy ↦ by
    dsimp only [F₀]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hy.1] at ht
    simp [φ₀, projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans hy.2⟩]
  intro x hx
  have h := ((hF₀_deriv x).hasDerivWithinAt (s := Icc 0 1)).congr hEq.symm (hEq hx).symm
  simpa only [φ₀, projIcc_of_mem zero_le_one hx, Subtype.coe_mk] using h

/-- Classical $C^2([0, 1])$ representative of `slEigenfunH2 hp hp_pos n` solving the pointwise
Sturm–Liouville eigenvalue equation on $[0, 1]$ with boundary conditions $\varphi'(0) = 0$ and
$\varphi(1) = 0$. -/
theorem exists_contDiffOn_slEigenfunH2 {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Icc 0 1) ∧
      (∀ x : Icc (0 : ℝ) 1, h2ValRep (slEigenfunH2 hp hp_pos n) x = φ x.1) ∧
      (∀ x : Icc (0 : ℝ) 1,
        h2DerivRep (slEigenfunH2 hp hp_pos n) x = derivWithin φ (Icc 0 1) x.1) ∧
      derivWithin φ (Icc 0 1) 0 = 0 ∧ φ 1 = 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun y ↦ p y * derivWithin φ (Icc 0 1) y) (Icc 0 1) x =
          -slEigenval hp hp_pos n * φ x := by
  obtain ⟨φ, hφ_cd, hφ_rep, hφ_drep, hφ_F⟩ := (slSpec_prop hp hp_pos).2.2.2.2.2.1 n
  refine ⟨φ, hφ_cd, hφ_rep, hφ_drep, ?_, ?_, fun x hx ↦ ?_⟩
  · have h := hφ_F 0 (left_mem_Icc.2 zero_le_one)
    rw [intervalIntegral.integral_same, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hp_pos 0 (left_mem_Icc.2 zero_le_one)).ne'
  · rw [← hφ_rep ⟨1, right_mem_Icc.2 zero_le_one⟩, ← h2Val1_def]
    exact (inSystemDomain_iff.mp (inSystemDomain_slEigenfunH2 hp hp_pos n)).2
  · have hdw := derivWithin_congr (s := Icc 0 1) (x := x) hφ_F (hφ_F x hx)
    have hF_d := hasDerivWithinAt_neg_mul_integral_Icc hφ_cd.continuousOn
      (slEigenval hp hp_pos n) x hx
    exact hdw.trans (hF_d.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx))

/-- Spectral expansion in $L^2(0, 1)$ with respect to the general Sturm–Liouville Hilbert basis:
every $f \in L^2(0, 1)$ satisfies
$f = \sum_{n=0}^\infty \langle \Phi_n, f \rangle_{L^2(0,1)} \Phi_n$. -/
theorem hasSum_slHilbertBasis {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (f : L2UnitInterval) :
    HasSum
      (fun n : ℕ ↦
        @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) f • slHilbertBasis hp hp_pos n)
      f := by
  have h := (slHilbertBasis hp hp_pos).hasSum_repr f
  have hfun :
      (fun n : ℕ ↦
        @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) f • slHilbertBasis hp hp_pos n) =
      fun n : ℕ ↦ (slHilbertBasis hp hp_pos).repr f n • slHilbertBasis hp hp_pos n := by
    ext n; rw [(slHilbertBasis hp hp_pos).repr_apply_apply]
  rwa [hfun]

/-- Parseval identity on $L^2(0, 1)$ for the general Sturm–Liouville Hilbert basis. -/
theorem hasSum_sq_inner_slHilbertBasis {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (f : L2UnitInterval) :
    HasSum (fun n : ℕ ↦ (@inner ℝ L2UnitInterval _ f (slHilbertBasis hp hp_pos n)) ^ 2)
      (‖f‖ ^ 2) := by
  have h := (slHilbertBasis hp hp_pos).hasSum_inner_mul_inner f f
  have hterm :
      (fun n : ℕ ↦ (@inner ℝ L2UnitInterval _ f (slHilbertBasis hp hp_pos n)) ^ 2) =
      fun n : ℕ ↦ @inner ℝ L2UnitInterval _ f (slHilbertBasis hp hp_pos n) *
        @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) f := by
    ext n; rw [real_inner_comm (slHilbertBasis hp hp_pos n) f, sq]
  rw [hterm, ← real_inner_self_eq_norm_sq]
  exact h

private lemma inner_sturmLiouvilleOpH2_slHilbertBasis {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) {u : IntervalH2} (hu : InSystemDomain u) (n : ℕ) :
    @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) (sturmLiouvilleOpH2 hp u) =
      slEigenval hp hp_pos n *
        @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) (h2ValLp u) := by
  rw [← h2ValLp_slEigenfunH2 hp hp_pos n]
  have hsym := sturmLiouvilleOpH2_inner_symm hp
    (inSystemDomain_iff_inSturmLiouvilleDomain.mp (inSystemDomain_slEigenfunH2 hp hp_pos n))
    (inSystemDomain_iff_inSturmLiouvilleDomain.mp hu)
  rw [← hsym, sturmLiouvilleOpH2_slEigenfunH2 hp hp_pos n, inner_smul_left]
  simp

/-- Spectral action identity for general $p \in C^1([0, 1])$, $p > 0$: for every
$u \in D_{H^2}(\mathcal{A})$,
$\mathcal{A}u = \sum_{n=0}^\infty \lambda_n \langle \Phi_n, u \rangle_{L^2(0,1)} \Phi_n$ in
$L^2(0, 1)$. -/
theorem hasSum_sturmLiouvilleOpH2_eigenbasis {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) {u : IntervalH2} (hu : InSystemDomain u) :
    HasSum
      (fun n : ℕ ↦
        (slEigenval hp hp_pos n *
          @inner ℝ L2UnitInterval _ (slHilbertBasis hp hp_pos n) (h2ValLp u)) •
          slHilbertBasis hp hp_pos n)
      (sturmLiouvilleOpH2 hp u) := by
  have hsum := hasSum_slHilbertBasis hp hp_pos (sturmLiouvilleOpH2 hp u)
  simpa only [inner_sturmLiouvilleOpH2_slHilbertBasis hp hp_pos hu] using hsum

/-! ### Rayleigh lower bound, Pohozaev boundary estimate, and resolvent $\ell^2$ summability -/

private lemma inner_h1Grad_canonicalDeriv (w : NeumannDirichletH1) (k : ℕ) :
    @inner ℝ L2UnitInterval _ (h1GradToL2 w.1)
        (h1GradToL2 (h2Lower (canonicalEigenfunH2 k))) =
      canonicalEigenval k * @inner ℝ L2UnitInterval _ (energyEmbedding w)
        (canonicalHilbertBasis k) := by
  rw [← toLp_gradient_eq_h1GradToL2 w.1, ← toLp_gradient_eq_h1GradToL2 _,
    inner_toLp_unitIntervalMeasure]
  have hcongr : (∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient w.1 x * TauCeti.W1p.gradient (h2Lower (canonicalEigenfunH2 k)) x) =
      ∫ x in (0 : ℝ)..1,
        (1 : ℝ) * h2DerivRep (canonicalEigenfunH2 k) (projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient w.1 x :=
    integral_congr_ae_Ioo ((h2DerivRep_ae_eq_gradient (canonicalEigenfunH2 k)).mono fun x hx ↦ by
      dsimp only; rw [← hx]; ring)
  have hibp := sturmLiouvilleOpH2_inner_eq (p := fun _ ↦ (1 : ℝ)) contDiff_const
    (canonicalEigenfunH2 k) w.1
  have hd0 : h2Deriv0 (canonicalEigenfunH2 k) = 0 :=
    (inSystemDomain_iff.mp (inSystemDomain_canonicalEigenfun k)).1
  have hv1 : h1Val1 w.1 = 0 := mem_neumannDirichletSubmodule_iff.mp w.2
  rw [hd0, hv1] at hibp
  simp only [mul_zero, zero_mul, sub_self, neg_zero, zero_add] at hibp
  rw [hcongr, ← hibp, sturmLiouvilleOpH2_one_canonicalEigenfun k, real_inner_smul_left]
  have h1 : h2ValLp (canonicalEigenfunH2 k) = canonicalHilbertBasis k := by
    rw [canonicalHilbertBasis_apply]; exact h2ValLp_canonicalEigenfunH2 k
  rw [h1, ← energyEmbedding_apply w, real_inner_comm (energyEmbedding w) (canonicalHilbertBasis k)]

private lemma orthonormal_canonicalDerivNormalized :
    Orthonormal ℝ (fun k : ℕ ↦
      (1 / Real.sqrt (canonicalEigenval k)) • h1GradToL2 (h2Lower (canonicalEigenfunH2 k))) := by
  rw [orthonormal_iff_ite]
  intro n m
  let vn : NeumannDirichletH1 := ⟨h2Lower (canonicalEigenfunH2 n), by
    rw [mem_neumannDirichletSubmodule_iff, h1Val1_h2Lower]
    exact (inSystemDomain_iff.mp (inSystemDomain_canonicalEigenfun n)).2⟩
  have hnorm : @inner ℝ L2UnitInterval _ (h1GradToL2 vn.1)
      (h1GradToL2 (h2Lower (canonicalEigenfunH2 m))) =
      canonicalEigenval m * @inner ℝ L2UnitInterval _ (canonicalHilbertBasis n)
        (canonicalHilbertBasis m) := by
    have hvn : energyEmbedding vn = canonicalHilbertBasis n := by
      rw [energyEmbedding_apply, ← h2ValLp_apply, canonicalHilbertBasis_apply]
      exact h2ValLp_canonicalEigenfunH2 n
    simpa [hvn] using inner_h1Grad_canonicalDeriv vn m
  rw [real_inner_smul_left, real_inner_smul_right, hnorm,
    (orthonormal_iff_ite.mp canonicalHilbertBasis.orthonormal) n m]
  split_ifs with hnm
  · subst hnm
    have hpos := canonicalEigenval_pos n
    rw [mul_one, one_div]
    field_simp [Real.sq_sqrt hpos.le, hpos.ne']
    rw [Real.sq_sqrt hpos.le]
  · simp

/-- Rayleigh variational lower bound: for any $p \in C^1([0, 1])$ with $0 < p_{\min} \le p$ on
$[0, 1]$, every $n$-th Sturm–Liouville eigenvalue satisfies
$p_{\min} \lambda_n^{(1)} \le \lambda_n(p)$. -/
theorem rayleigh_canonicalEigenval_le_slEigenval {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) {pMin : ℝ}
    (hpMin : ∀ x ∈ Icc (0 : ℝ) 1, pMin ≤ p x) (n : ℕ) :
    pMin * canonicalEigenval n ≤ slEigenval hp hp_pos n := by
  by_cases hpMin_nn : 0 ≤ pMin
  · have hvar := (slSpec_prop hp hp_pos).2.2.2.2.2.2
    choose u hu_emb hu_eig using hvar
    let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun c j ↦ @inner ℝ L2UnitInterval _
          (∑ i : Fin (n + 1), c i • slHilbertBasis hp hp_pos i.val)
          (canonicalHilbertBasis j.val)
        map_add' := fun c₁ c₂ ↦ by
          ext j; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_left]
        map_smul' := fun r c ↦ by
          ext j
          simp [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, real_inner_smul_left] }
    have hfinrank : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (Fin (n + 1) → ℝ) := by simp
    have hnotinj : ¬ Function.Injective L := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj; omega
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨c, hc_eq, hc_ne⟩ := hnotinj
    let w : NeumannDirichletH1 := ∑ i : Fin (n + 1), c i • u i.val
    have hw_emb : energyEmbedding w =
        ∑ i : Fin (n + 1), c i • slHilbertBasis hp hp_pos i.val := by
      simp [w, map_sum, map_smul, hu_emb]
    have horth_sl := orthonormal_iff_ite.mp (slHilbertBasis hp hp_pos).orthonormal
    have hw_norm : ‖energyEmbedding w‖ ^ 2 = ∑ i : Fin (n + 1), (c i) ^ 2 := by
      rw [hw_emb, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      have hterm : ∀ k : Fin (n + 1),
          @inner ℝ L2UnitInterval _ (c i • slHilbertBasis hp hp_pos i.val)
            (c k • slHilbertBasis hp hp_pos k.val) = if i = k then (c i) ^ 2 else 0 := fun k ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, horth_sl i.val k.val]
        by_cases hik : i = k
        · subst hik; simp [sq]
        · have hv : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          simp [hik, hv]
      simp [hterm]
    have hw_pos : 0 < ‖energyEmbedding w‖ ^ 2 := by
      rw [hw_norm]
      have hnz : ∃ i, c i ≠ 0 := by by_contra hall; push Not at hall; exact hc_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hnz
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (c i))
        ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
    have hB_upper : energyForm p hp w w ≤ slEigenval hp hp_pos n * ‖energyEmbedding w‖ ^ 2 := by
      have hsum_w : energyForm p hp w w =
          ∑ i : Fin (n + 1), slEigenval hp hp_pos i.val * (c i) ^ 2 := by
        have h1 : energyForm p hp w w =
            ∑ i : Fin (n + 1), c i * energyForm p hp (u i.val) w := by
          have hl : energyForm p hp w = ∑ i : Fin (n + 1), c i • energyForm p hp (u i.val) := by
            dsimp only [w]; rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
          rw [hl, sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlin : energyForm p hp (u i.val) w =
            ∑ k : Fin (n + 1), c k * energyForm p hp (u i.val) (u k.val) := by
          dsimp only [w]; rw [map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
        rw [hlin]
        have hterm : ∀ k : Fin (n + 1), energyForm p hp (u i.val) (u k.val) =
            if i = k then slEigenval hp hp_pos i.val else 0 := fun k ↦ by
          rw [hu_eig i.val (u k.val), hu_emb k.val, horth_sl]
          by_cases hik : i = k
          · subst hik; simp
          · have hv : i.val ≠ k.val := fun heq ↦ hik (Fin.ext heq)
            simp [hik, hv]
        simp [hterm]; ring
      rw [hsum_w, hw_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (slEigenval_monotone hp hp_pos (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
    have hB_lower_grad : pMin * ‖h1GradToL2 w.1‖ ^ 2 ≤ energyForm p hp w w := by
      rw [energyForm_apply]
      have hnorm_g : ‖h1GradToL2 w.1‖ ^ 2 =
          ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient w.1 x) ^ 2 := by
        rw [← toLp_gradient_eq_h1GradToL2 w.1, ← real_inner_self_eq_norm_sq,
          inner_toLp_unitIntervalMeasure]
        exact intervalIntegral.integral_congr fun x _ ↦ (sq _).symm
      rw [hnorm_g, ← intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun x ↦ pMin * (TauCeti.W1p.gradient w.1 x) ^ 2)
          volume 0 1 := by
        simpa [mul_assoc, sq] using intervalIntegrable_mul_mul (continuousOn_const (c := pMin))
          (memLp_gradient_unitInterval w.1) (memLp_gradient_unitInterval w.1)
      have hint2 := intervalIntegrable_mul_mul hp.continuous.continuousOn
        (memLp_gradient_unitInterval w.1) (memLp_gradient_unitInterval w.1)
      refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun x hx ↦ ?_
      have hpx := hpMin x hx
      nlinarith [sq_nonneg (TauCeti.W1p.gradient w.1 x)]
    have hgrad_lower : canonicalEigenval n * ‖energyEmbedding w‖ ^ 2 ≤ ‖h1GradToL2 w.1‖ ^ 2 := by
      have hbessel : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          canonicalEigenval k * (@inner ℝ L2UnitInterval _ (energyEmbedding w)
            (canonicalHilbertBasis k)) ^ 2 ≤ ‖h1GradToL2 w.1‖ ^ 2 := fun N ↦ by
        have hb := orthonormal_canonicalDerivNormalized.sum_inner_products_le
          (h1GradToL2 w.1) (s := Finset.range N)
        have hterm : ∑ k ∈ Finset.range N,
            ‖@inner ℝ L2UnitInterval _
              ((1 / Real.sqrt (canonicalEigenval k)) •
                h1GradToL2 (h2Lower (canonicalEigenfunH2 k)))
              (h1GradToL2 w.1)‖ ^ 2 =
            ∑ k ∈ Finset.range N, canonicalEigenval k *
              (@inner ℝ L2UnitInterval _ (energyEmbedding w) (canonicalHilbertBasis k)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, real_inner_smul_left,
            real_inner_comm (h1GradToL2 w.1) (h1GradToL2 _), inner_h1Grad_canonicalDeriv w k]
          have hpos := canonicalEigenval_pos k
          rw [mul_pow, one_div_pow, Real.sq_sqrt hpos.le, mul_pow]
          field_simp [hpos.ne']
        rwa [hterm] at hb
      have hzero : ∀ k < n, @inner ℝ L2UnitInterval _ (energyEmbedding w)
          (canonicalHilbertBasis k) = 0 := fun k hk ↦ by
        rw [hw_emb]; exact congrFun hc_eq ⟨k, hk⟩
      have hparseval := hasSum_sq_inner_canonicalHilbertBasis (energyEmbedding w)
      have hle_tail : ∀ N : ℕ, canonicalEigenval n * ∑ k ∈ Finset.range N,
          (@inner ℝ L2UnitInterval _ (energyEmbedding w) (canonicalHilbertBasis k)) ^ 2 ≤
          ‖h1GradToL2 w.1‖ ^ 2 := fun N ↦ by
        have hpart : ∑ k ∈ Finset.range N,
            (@inner ℝ L2UnitInterval _ (energyEmbedding w) (canonicalHilbertBasis k)) ^ 2 ≤
            ∑ k ∈ Finset.range N, (canonicalEigenval k / canonicalEigenval n) *
              (@inner ℝ L2UnitInterval _ (energyEmbedding w) (canonicalHilbertBasis k)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hkn : k < n
          · rw [hzero k hkn]; simp
          · have hlam : canonicalEigenval n ≤ canonicalEigenval k :=
              canonicalEigenval_strictMono.monotone (Nat.le_of_not_lt hkn)
            have hrat : 1 ≤ canonicalEigenval k / canonicalEigenval n :=
              (one_le_div (canonicalEigenval_pos n)).mpr hlam
            nlinarith [sq_nonneg (@inner ℝ L2UnitInterval _ (energyEmbedding w)
              (canonicalHilbertBasis k))]
        have hmul := mul_le_mul_of_nonneg_left hpart (canonicalEigenval_pos n).le
        conv_rhs at hmul => rw [Finset.mul_sum]
        have hsimp : ∑ k ∈ Finset.range N,
            canonicalEigenval n * ((canonicalEigenval k / canonicalEigenval n) *
              (@inner ℝ L2UnitInterval _ (energyEmbedding w) (canonicalHilbertBasis k)) ^ 2) =
            ∑ k ∈ Finset.range N, canonicalEigenval k *
              (@inner ℝ L2UnitInterval _ (energyEmbedding w)
                (canonicalHilbertBasis k)) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by field_simp [(canonicalEigenval_pos n).ne']
        rw [hsimp] at hmul
        exact hmul.trans (hbessel N)
      exact le_of_tendsto
        (tendsto_const_nhds (x := canonicalEigenval n) |>.mul hparseval.tendsto_sum_nat)
        (Eventually.of_forall hle_tail)
    have htot : pMin * canonicalEigenval n * ‖energyEmbedding w‖ ^ 2 ≤
        slEigenval hp hp_pos n * ‖energyEmbedding w‖ ^ 2 := by
      calc pMin * canonicalEigenval n * ‖energyEmbedding w‖ ^ 2
        _ = pMin * (canonicalEigenval n * ‖energyEmbedding w‖ ^ 2) := by ring
        _ ≤ pMin * ‖h1GradToL2 w.1‖ ^ 2 := mul_le_mul_of_nonneg_left hgrad_lower hpMin_nn
        _ ≤ energyForm p hp w w := hB_lower_grad
        _ ≤ slEigenval hp hp_pos n * ‖energyEmbedding w‖ ^ 2 := hB_upper
    nlinarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpMin_nn)
      (canonicalEigenval_pos n).le).trans (slEigenval_pos hp hp_pos n).le

/-- Modal boundary-actuation effectiveness coefficient $\beta_n(p) = -p(1)\Phi_n'(1)$ for
general diffusivity $p \in C^1([0, 1])$, $p > 0$. -/
noncomputable def slBeta {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) : ℝ :=
  -p 1 * h2Deriv1 (slEigenfunH2 hp hp_pos n)

theorem slBeta_def {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) (n : ℕ) :
    slBeta hp hp_pos n = -p 1 * h2Deriv1 (slEigenfunH2 hp hp_pos n) := by rfl

theorem modalControlCoeff_sl_eq {p b : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x)
    (hb : ContDiffOn ℝ 2 b (Icc 0 1)) (hb0 : derivWithin b (Icc 0 1) 0 = 0) (hb1 : b 1 = -1)
    (qc : ℝ) (n : ℕ) :
    modalControlCoeff (slEigenval hp hp_pos n) qc
      (∫ x in (0 : ℝ)..1,
        b x * h2ValRep (slEigenfunH2 hp hp_pos n) (projIcc 0 1 zero_le_one x))
      (∫ x in (0 : ℝ)..1,
        liftingForcing p qc b x *
          h2ValRep (slEigenfunH2 hp hp_pos n) (projIcc 0 1 zero_le_one x)) =
      slBeta hp hp_pos n :=
  modalControlCoeff_eq_boundary hp hb hb0 hb1 (inSystemDomain_slEigenfunH2 hp hp_pos n)
    (sturmLiouvilleOpH2_slEigenfunH2 hp hp_pos n)

/-- Pohozaev boundary-derivative estimate: there exists $C_p \ge 0$ (depending only on $p$) such
that $\beta_n(p)^2 = (p(1)\Phi_n'(1))^2 \le C_p \lambda_n(p)$ for all $n \in \mathbb{N}$. -/
theorem exists_pohozaev_bound_slBeta_sq {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ n : ℕ, (slBeta hp hp_pos n) ^ 2 ≤ Cp * slEigenval hp hp_pos n := by
  obtain ⟨_, pMax, _, hp_bds⟩ := exists_pos_bounds_Icc hp hp_pos
  have hp'_cont : Continuous (deriv p) := hp.continuous_deriv le_rfl
  obtain ⟨xdMax, _, hxdMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.2 zero_le_one⟩ hp'_cont.continuousOn.abs
  let D : ℝ := |deriv p xdMax|
  refine ⟨2 * pMax + D, ?_, fun n ↦ ?_⟩
  · linarith [lt_of_lt_of_le (hp_pos 0 (left_mem_Icc.2 zero_le_one))
      (hp_bds 0 (left_mem_Icc.2 zero_le_one)).2, abs_nonneg (deriv p xdMax)]
  · obtain ⟨φ, hφ_cd, hφ_rep, hφ_drep, hφ_F⟩ := (slSpec_prop hp hp_pos).2.2.2.2.2.1 n
    let Φ := slEigenfunH2 hp hp_pos n
    let lam := slEigenval hp hp_pos n
    have hdom := inSystemDomain_slEigenfunH2 hp hp_pos n
    have heig := sturmLiouvilleOpH2_slEigenfunH2 hp hp_pos n
    have hφ1 : φ 1 = 0 := by
      rw [← hφ_rep ⟨1, right_mem_Icc.2 zero_le_one⟩, ← h2Val1_def Φ]
      exact (inSystemDomain_iff.mp hdom).2
    have hnorm1 : ∫ x in (0 : ℝ)..1, (φ x) ^ 2 = 1 := by
      have h1 : ‖h2ValLp Φ‖ = 1 := by
        rw [h2ValLp_slEigenfunH2 hp hp_pos n]
        exact (slHilbertBasis hp hp_pos).orthonormal.1 n
      have hsq : ‖h2ValLp Φ‖ ^ 2 = 1 := by rw [h1]; norm_num
      rw [← real_inner_self_eq_norm_sq] at hsq
      have hLp_eq : h2ValLp Φ =
          (memLp_unitIntervalMeasure_of_continuousOn hφ_cd.continuousOn).toLp φ := by
        apply MeasureTheory.Lp.ext
        rw [h2ValLp_apply]
        have ha := h1ToL2_val_ae_eq_rep (h2Lower Φ)
        have hb := (memLp_unitIntervalMeasure_of_continuousOn hφ_cd.continuousOn).coeFn_toLp
        have h_icc : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Icc (0 : ℝ) 1 := by
          rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
        filter_upwards [ha, hb, h_icc] with x hx1 hx2 hx
        rw [hx1, hx2, ← h2ValRep_apply Φ, hφ_rep,
          congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
      rw [hLp_eq, inner_toLp_unitIntervalMeasure] at hsq
      simpa [sq] using hsq
    have hquad : ∫ x in (0 : ℝ)..1, p x * (derivWithin φ (Icc 0 1) x) ^ 2 = lam := by
      have hq := sturmLiouvilleOpH2_quadForm_eq hp hdom
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, h2ValLp_slEigenfunH2 hp hp_pos n,
        (slHilbertBasis hp hp_pos).orthonormal.1 n] at hq
      simp only [one_pow, mul_one] at hq
      have hcongr : (∫ x in (0 : ℝ)..1, p x * (h2DerivRep Φ (projIcc 0 1 zero_le_one x)) ^ 2) =
          ∫ x in (0 : ℝ)..1, p x * (derivWithin φ (Icc 0 1) x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le zero_le_one] at hx
        rw [hφ_drep, congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
      rw [← hcongr, ← hq]
    let dφ : ℝ → ℝ := derivWithin φ (Icc 0 1)
    let F : ℝ → ℝ := fun x ↦ -lam * ∫ t in (0 : ℝ)..x, φ t
    have hF_eq : ∀ x ∈ Icc (0 : ℝ) 1, p x * dφ x = F x := hφ_F
    have hF_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (-lam * φ x) (Icc 0 1) x :=
      hasDerivWithinAt_neg_mul_integral_Icc hφ_cd.continuousOn lam
    let H : ℝ → ℝ := fun x ↦ x * (F x) ^ 2 + lam * x * p x * (φ x) ^ 2
    have hH_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt H
          ((F x) ^ 2 + lam * (p x + x * deriv p x) * (φ x) ^ 2) (Icc 0 1) x := fun x hx ↦ by
      have hx_d : HasDerivWithinAt (fun y : ℝ ↦ y) 1 (Icc 0 1) x := hasDerivWithinAt_id x _
      have hp_d : HasDerivWithinAt p (deriv p x) (Icc 0 1) x :=
        (hp.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
      have hφ_d : HasDerivWithinAt φ (dφ x) (Icc 0 1) x :=
        ((hφ_cd.contDiffWithinAt hx).differentiableWithinAt (by norm_num)).hasDerivWithinAt
      have hd := (hx_d.mul ((hF_deriv x hx).pow 2)).add
        (((hx_d.mul hp_d).const_mul lam).mul (hφ_d.pow 2))
      refine (hd.congr (fun y _ ↦ by simp only [H, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
        (by simp only [H, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have hcancel : x * (2 * F x * (-lam * φ x)) + lam * (x * p x) * (2 * φ x * dφ x) = 0 := by
        calc _ = 2 * lam * x * φ x * (p x * dφ x - F x) := by ring
          _ = 2 * lam * x * φ x * 0 := by rw [hF_eq x hx, sub_self]
          _ = 0 := by ring
      linarith
    have hF_cont : ContinuousOn F (Icc 0 1) := fun x hx ↦ (hF_deriv x hx).continuousWithinAt
    have hint_F : IntervalIntegrable (fun x ↦ (F x) ^ 2) volume 0 1 :=
      (hF_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hint_2 : IntervalIntegrable
        (fun x ↦ lam * (p x + x * deriv p x) * (φ x) ^ 2) volume 0 1 :=
      ((continuousOn_const.mul (hp.continuous.continuousOn.add
        (continuousOn_id.mul hp'_cont.continuousOn))).mul
        (hφ_cd.continuousOn.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hH_cont : ContinuousOn H (Icc 0 1) :=
      (continuousOn_id.mul (hF_cont.pow 2)).add
        (((continuousOn_id.const_mul lam).mul hp.continuous.continuousOn).mul
          (hφ_cd.continuousOn.pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hH_cont
      (fun x hx ↦ ((hH_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt) (hint_F.add hint_2)
    have hH0 : H 0 = 0 := by simp [H]
    have hH1 : H 1 = (slBeta hp hp_pos n) ^ 2 := by
      have hd1 : h2Deriv1 Φ = dφ 1 := by
        rw [h2Deriv1_def, hφ_drep ⟨1, right_mem_Icc.2 zero_le_one⟩]
      rw [slBeta_def, hd1]
      simp only [H, hφ1, sq, mul_zero, add_zero, one_mul,
        ← hF_eq 1 (right_mem_Icc.2 zero_le_one)]
      ring
    have hbd_int : (∫ x in (0 : ℝ)..1,
        (F x) ^ 2 + lam * (p x + x * deriv p x) * (φ x) ^ 2) ≤ (2 * pMax + D) * lam := by
      rw [intervalIntegral.integral_add hint_F hint_2]
      have h1 : (∫ x in (0 : ℝ)..1, (F x) ^ 2) ≤ pMax * lam := by
        have hint_rhs : IntervalIntegrable (fun x ↦ pMax * (p x * (dφ x) ^ 2)) volume 0 1 :=
          (continuousOn_const.mul (hp.continuous.continuousOn.mul
            ((hφ_cd.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1)
              (by norm_num)).continuousOn.pow 2))).intervalIntegrable_of_Icc zero_le_one
        have hmono : (∫ x in (0 : ℝ)..1, (F x) ^ 2) ≤
            ∫ x in (0 : ℝ)..1, pMax * (p x * (dφ x) ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_F hint_rhs fun x hx ↦ ?_
          rw [← hF_eq x hx, show (p x * dφ x) ^ 2 = p x * (p x * (dφ x) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (hp_bds x hx).2
            (mul_nonneg (hp_pos x hx).le (sq_nonneg _))
        rw [intervalIntegral.integral_const_mul, hquad] at hmono; exact hmono
      have h2 : (∫ x in (0 : ℝ)..1, lam * (p x + x * deriv p x) * (φ x) ^ 2) ≤
          (pMax + D) * lam := by
        have hint_rhs :
            IntervalIntegrable (fun x ↦ lam * (pMax + D) * (φ x) ^ 2) volume 0 1 :=
          (continuousOn_const.mul (hφ_cd.continuousOn.pow 2)).intervalIntegrable_of_Icc zero_le_one
        have hmono : (∫ x in (0 : ℝ)..1, lam * (p x + x * deriv p x) * (φ x) ^ 2) ≤
            ∫ x in (0 : ℝ)..1, lam * (pMax + D) * (φ x) ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_2 hint_rhs fun x hx ↦ ?_
          have hxd_le : x * deriv p x ≤ D := by
            calc x * deriv p x ≤ |x * deriv p x| := le_abs_self _
              _ = |x| * |deriv p x| := abs_mul x (deriv p x)
              _ ≤ 1 * D := mul_le_mul (by rw [abs_of_nonneg hx.1]; exact hx.2) (hxdMax hx)
                (abs_nonneg _) zero_le_one
              _ = D := one_mul D
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (hp_bds x hx).2 hxd_le) (slEigenval_pos hp hp_pos n).le) (sq_nonneg _)
        rw [intervalIntegral.integral_const_mul, hnorm1, mul_one] at hmono; linarith
      linarith
    linarith [hftc, hH0, hH1]

/-- Square-summability of the resolvent-weighted tail boundary coefficients
$(\beta_{k + n_0}(p) / (\lambda_{k + n_0}(p) - q_c - \delta))_{k \ge 0}$ for any
$p \in C^1([0, 1])$ with $p > 0$. -/
theorem summable_slBeta_div_eigenval_sq {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x) {qc δ : ℝ} {n₀ : ℕ} :
    Summable (fun k : ℕ ↦
      (slBeta hp hp_pos (k + n₀) / (slEigenval hp hp_pos (k + n₀) - qc - δ)) ^ 2) := by
  obtain ⟨pMin, _, hpMin_pos, hpMin_le⟩ := exists_pos_bounds_Icc hp hp_pos
  obtain ⟨Cp, hCp0, hCp⟩ := exists_pohozaev_bound_slBeta_sq hp hp_pos
  have hcanon_tend : Filter.Tendsto canonicalEigenval Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sq_pos_of_pos Real.pi_pos))
    rw [canonicalEigenval_def]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
  have hlam_tend : Filter.Tendsto (slEigenval hp hp_pos) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ rayleigh_canonicalEigenval_le_slEigenval hp hp_pos
      (fun x hx ↦ (hpMin_le x hx).1) k) (hcanon_tend.const_mul_atTop hpMin_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlam_tend (Filter.eventually_ge_atTop (2 * |qc + δ| + 1)))
  let N₁ : ℕ := N₀ + 1
  let c : ℝ := 4 * Cp / (pMin * Real.pi ^ 2)
  have hc_sum : Summable (fun k : ℕ ↦ c * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)).mul_left c
  refine (summable_nat_add_iff N₁).mp ((hc_sum.comp_injective
    (add_left_injective N₁)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  have hlam_ge : 2 * |qc + δ| + 1 ≤ slEigenval hp hp_pos (k + N₁ + n₀) := hN₀ _ (by omega)
  have hden_ge : slEigenval hp hp_pos (k + N₁ + n₀) / 2 ≤
      slEigenval hp hp_pos (k + N₁ + n₀) - qc - δ := by linarith [le_abs_self (qc + δ)]
  have hlam_pos : 0 < slEigenval hp hp_pos (k + N₁ + n₀) := slEigenval_pos hp hp_pos _
  have hray := rayleigh_canonicalEigenval_le_slEigenval hp hp_pos
    (fun x hx ↦ (hpMin_le x hx).1) (k + N₁ + n₀)
  have hcanon_ge : ((k + N₁ : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 ≤ canonicalEigenval (k + N₁ + n₀) := by
    rw [canonicalEigenval_def]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2) (sq_nonneg _)
  have hstep : (slBeta hp hp_pos (k + N₁ + n₀) /
      (slEigenval hp hp_pos (k + N₁ + n₀) - qc - δ)) ^ 2 ≤
      c * (1 / ((k + N₁ : ℕ) : ℝ) ^ 2) := by
    calc (slBeta hp hp_pos (k + N₁ + n₀) / (slEigenval hp hp_pos (k + N₁ + n₀) - qc - δ)) ^ 2
      _ = (slBeta hp hp_pos (k + N₁ + n₀)) ^ 2 /
            (slEigenval hp hp_pos (k + N₁ + n₀) - qc - δ) ^ 2 := div_pow _ _ 2
      _ ≤ (Cp * slEigenval hp hp_pos (k + N₁ + n₀)) /
            (slEigenval hp hp_pos (k + N₁ + n₀) / 2) ^ 2 :=
          div_le_div₀ (by positivity) (hCp _) (by positivity)
            (pow_le_pow_left₀ (by positivity) hden_ge 2)
      _ = 4 * Cp / slEigenval hp hp_pos (k + N₁ + n₀) := by field_simp [hlam_pos.ne']; norm_num
      _ ≤ 4 * Cp / (pMin * (((k + N₁ : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            ((mul_le_mul_of_nonneg_left hcanon_ge hpMin_pos.le).trans hray)
      _ = c * (1 / ((k + N₁ : ℕ) : ℝ) ^ 2) := by simp only [c]; ring
  simpa only [Nat.add_assoc, add_right_comm k N₁ n₀] using hstep

end Papers.arxiv_2511_11997
