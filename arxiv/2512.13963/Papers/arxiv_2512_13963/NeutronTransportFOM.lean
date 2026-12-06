module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quincy Huhn, Jean C. Ragusa, Youngsoo Choi, "Offline Maximizing Minimally Invasive Proper
Orthogonal Decomposition for Reduced Order Modeling of $S_n$ Radiation Transport", arXiv:2512.13963
(2025-12-15), https://arxiv.org/abs/2512.13963v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2512_13963.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linter.Style

/-!
# Neutron Transport Full Order Model (`eq:BTE` and `eq:GMRES`)

Formalizes the continuous and multigroup Boltzmann neutron transport equation (`eq:BTE`,
Eq. (1), `main.tex:78-82`), matrix-free downstream transport sweeps—both the general $S_N$ /
multigroup / Discontinuous Galerkin per-angle cell-by-cell block sweep (`dgSweep`) and scalar
lower-triangular forward substitution (`forwardSweep`, `main.tex:96-97`)—and the sweep-eliminated
GMRES scalar-flux reformulation (`eq:GMRES`, Eq. (3), `main.tex:91-95`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13963

open MeasureTheory Set Filter
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator BigOperators

/-! ### 1. Continuous & Multigroup Steady-State Boltzmann Neutron Transport Equation -/

section ContinuousBTE

/-- For an isotropic differential scattering cross section
$\sigma_s(\vec{r}, E' \to E, \vec{\Omega}' \to \vec{\Omega}) = \frac{1}{4\pi} \Sigma_{s,0}(\vec{r},
E' \to E)$ independent of angle and integrable on $S^2 \times (0, \infty)$, the angular integral
collapses to the `scalarFlux` moment. -/
theorem scatteringTerm_isotropic (M : NeutronCrossSections)
    (σs0 : SpaceVec → ℝ → ℝ → ℝ)
    (hiso : ∀ r E' E Ω' Ω, M.sigmaS r E' E Ω' Ω = (4 * Real.pi)⁻¹ * σs0 r E' E)
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ)
    (hint : IntegrableOn (fun p : KineticTransport.UnitSphere 3 × ℝ ↦
      σs0 r p.2 E * ψ r p.1 p.2) (Set.univ ×ˢ Ioi 0)
      ((KineticTransport.sphereMeasure 3).prod volume)) :
    scatteringTerm M ψ r Ω E =
      (4 * Real.pi)⁻¹ * ∫ E' in Ioi (0 : ℝ), σs0 r E' E * scalarFlux ψ r E' := by
  rw [scatteringTerm_def]
  have heq : (fun Ω' : KineticTransport.UnitSphere 3 ↦
      ∫ E' in Ioi (0 : ℝ), M.sigmaS r E' E Ω' Ω * ψ r Ω' E') =
      fun Ω' ↦ (4 * Real.pi)⁻¹ * ∫ E' in Ioi (0 : ℝ), σs0 r E' E * ψ r Ω' E' := by
    ext Ω'
    have hmul : (fun E' : ℝ ↦ M.sigmaS r E' E Ω' Ω * ψ r Ω' E') =
        fun E' ↦ (4 * Real.pi)⁻¹ * (σs0 r E' E * ψ r Ω' E') := by
      ext E'; rw [hiso r E' E Ω' Ω, mul_assoc]
    rw [hmul, integral_const_mul]
  rw [heq, integral_const_mul]
  congr 1
  let f : KineticTransport.UnitSphere 3 × ℝ → ℝ := fun p ↦ σs0 r p.2 E * ψ r p.1 p.2
  have hf_int : Integrable f
      ((KineticTransport.sphereMeasure 3).prod (volume.restrict (Ioi 0))) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint
    exact hint
  rw [show (fun Ω' ↦ ∫ E' in Ioi (0 : ℝ), σs0 r E' E * ψ r Ω' E') =
      fun Ω' ↦ ∫ E', f (Ω', E') ∂(volume.restrict (Ioi 0)) from rfl]
  rw [← integral_prod f hf_int, integral_prod_symm f hf_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun E' _ ↦ ?_
  dsimp only [f]
  rw [integral_const_mul, scalarFlux_def]

/-- Non-degenerate continuous BTE solution witness with both nonzero spatial streaming and nonzero
integrable scattering on $\mathbb{R}^3 \times S^2 \times (0, 1)$. -/
theorem solvesBteAt_exponential_isotropic_witness :
    ∃ (M : NeutronCrossSections)
      (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (r₀ : SpaceVec) (Ω₀ : KineticTransport.UnitSphere 3),
      (∀ r E, 0 < M.sigmaT r E) ∧
      (∀ r E', ∀ E ∈ Ioo (0 : ℝ) 1, ∀ Ω' Ω, 0 < M.sigmaS r E' E Ω' Ω) ∧
      0 < streamingTerm ψ r₀ Ω₀ (1 / 2) ∧
      0 < scatteringTerm M ψ r₀ Ω₀ (1 / 2) ∧
      ∀ r Ω, ∀ E ∈ Ioo (0 : ℝ) 1, solvesBteAt M ψ r Ω E := by
  let chi : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  let L0 : SpaceVec →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL0_apply : ∀ x : SpaceVec, L0 x = x.ofLp 0 := fun _ ↦ rfl
  let ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun r _ E ↦ L0 r * chi E
  let M : NeutronCrossSections :=
    { sigmaT := fun _ _ ↦ 2
      sigmaS := fun _ _ E _ _ ↦ (4 * Real.pi)⁻¹ * chi E
      source := fun r Ω E ↦ (Ω.1.ofLp 0 + L0 r) * chi E
      sigmaT_nonneg := fun _ _ ↦ by norm_num
      sigmaS_nonneg := fun _ _ E _ _ ↦
        mul_nonneg (inv_nonneg.mpr (by positivity))
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) E) }
  let e₀ : SpaceVec := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let Ω₀ : KineticTransport.UnitSphere 3 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  have hstream_all : ∀ (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ),
      DifferentiableAt ℝ (fun x : SpaceVec ↦ ψ x Ω E) r ∧
        streamingTerm ψ r Ω E = Ω.1.ofLp 0 * chi E := by
    intro r Ω E
    have hd : HasFDerivAt (fun x : SpaceVec ↦ L0 x * chi E) (chi E • L0) r := by
      refine (L0.hasFDerivAt.mul_const (chi E)).congr_fderiv ?_
      ext v; simp [smul_apply, smul_eq_mul]
    refine ⟨hd.differentiableAt, ?_⟩
    rw [streamingTerm_def, show (fun x : SpaceVec ↦ ψ x Ω E) = fun x ↦ L0 x * chi E from rfl,
      hd.fderiv, smul_apply, hL0_apply, smul_eq_mul, mul_comm]
  have hchi_int : IntegrableOn chi (Ioi 0) volume := by
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ioo]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hint1 |>.integrableOn
  have hchi_val : ∫ E' in Ioi (0 : ℝ), chi E' = 1 := by
    have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
      Set.inter_eq_self_of_subset_right (fun _ hx ↦ hx.1)
    rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, Measure.real,
      Real.volume_Ioo]
    norm_num
  have hscat_all : ∀ (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ),
      IntegrableOn
        (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ M.sigmaS r p.2 E p.1 Ω * ψ r p.1 p.2)
        (Set.univ ×ˢ Ioi 0) ((KineticTransport.sphereMeasure 3).prod volume) ∧
      scatteringTerm M ψ r Ω E = L0 r * chi E := by
    intro r Ω E
    let c : ℝ := (4 * Real.pi)⁻¹ * chi E * L0 r
    have hconst_sph : IntegrableOn (fun _ : KineticTransport.UnitSphere 3 ↦ c) Set.univ
        (KineticTransport.sphereMeasure 3) := integrableOn_const
    have hint_prod : IntegrableOn
        (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ M.sigmaS r p.2 E p.1 Ω * ψ r p.1 p.2)
        (Set.univ ×ˢ Ioi 0) ((KineticTransport.sphereMeasure 3).prod volume) := by
      have hp := hconst_sph.integrable.smul_prod hchi_int.integrable
      rw [IntegrableOn, ← Measure.prod_restrict]
      refine hp.congr (ae_of_all _ fun p ↦ ?_)
      simp only [M, ψ, c, smul_eq_mul]; ring
    refine ⟨hint_prod, ?_⟩
    rw [scatteringTerm_def]
    have dinner : ∀ Ω' : KineticTransport.UnitSphere 3,
        (∫ E' in Ioi (0 : ℝ), M.sigmaS r E' E Ω' Ω * ψ r Ω' E') = c := fun Ω' ↦ by
      have h1 : (fun E' : ℝ ↦ M.sigmaS r E' E Ω' Ω * ψ r Ω' E') = fun E' ↦ c * chi E' := by
        ext E'; simp only [M, ψ, c]; ring
      rw [h1, integral_const_mul, hchi_val, mul_one]
    simp_rw [dinner]
    rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def,
      KineticTransport.sphereArea_three]
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    simp only [c]; field_simp [hpi]
  have hchi_half : chi (1 / 2) = 1 :=
    Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) _
  have he0_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  refine ⟨M, ψ, e₀, Ω₀, fun _ _ ↦ by norm_num [M], ?_, ?_, ?_, ?_⟩
  · intro _ _ E hE _ _
    have hcE : chi E = 1 := Set.indicator_of_mem hE _
    simp only [M, hcE, mul_one]; positivity
  · rw [(hstream_all e₀ Ω₀ (1 / 2)).2, hchi_half]; simp [Ω₀, he0_0]
  · rw [(hscat_all e₀ Ω₀ (1 / 2)).2, hL0_apply, he0_0, hchi_half]; norm_num
  · intro r Ω E _
    rw [solvesBteAt_iff]
    refine ⟨(hstream_all r Ω E).1, (hscat_all r Ω E).1, ?_⟩
    rw [(hstream_all r Ω E).2, (hscat_all r Ω E).2]; simp only [M, ψ]; ring

/-- Multigroup energy discretization of the continuous steady-state Boltzmann transport equation
(Eq. (1), `main.tex:82`): partitioning $(0, \infty)$ into $G$ disjoint measurable energy groups
$I_0, \dots, I_{G-1}$ with group-constant total cross section $\sigma_{t,g}(\vec{r})$ and
group-integrated transfer cross section $\sigma_{s,g'\to g}(\vec{r}, \vec{\Omega}' \to
\vec{\Omega}) = \int_{I_g} \sigma_s(\vec{r}, E' \to E, \vec{\Omega}' \to \vec{\Omega})\, dE$,
integrating Eq. (1) over $E \in I_g$ yields the coupled multigroup balance equation. -/
theorem multigroupBte_of_solvesBteAt
    (M : NeutronCrossSections)
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3)
    {G : ℕ} (I : Fin G → Set ℝ)
    (hI_meas : ∀ g', MeasurableSet (I g'))
    (hI_disj : Pairwise (Function.onFun Disjoint I))
    (hI_union : (⋃ g', I g') = Ioi (0 : ℝ))
    (σtG : SpaceVec → Fin G → ℝ)
    (σsG : SpaceVec → Fin G → Fin G →
      KineticTransport.UnitSphere 3 → KineticTransport.UnitSphere 3 → ℝ)
    (g : Fin G)
    (hσt : ∀ E ∈ I g, M.sigmaT r E = σtG r g)
    (hσs : ∀ g' Ω', ∀ E' ∈ I g', (∫ E in I g, M.sigmaS r E' E Ω' Ω) = σsG r g' g Ω' Ω)
    (hsol : ∀ E ∈ I g, solvesBteAt M ψ r Ω E)
    (hint_stream : IntegrableOn (fun E ↦ streamingTerm ψ r Ω E) (I g))
    (hint_ψ : ∀ g' Ω', IntegrableOn (fun E' ↦ ψ r Ω' E') (I g'))
    (hint_src : IntegrableOn (fun E ↦ M.source r Ω E) (I g))
    (hint_scat_prod : IntegrableOn
      (fun q : ℝ × KineticTransport.UnitSphere 3 × ℝ ↦
        M.sigmaS r q.2.2 q.1 q.2.1 Ω * ψ r q.2.1 q.2.2)
      (I g ×ˢ Set.univ ×ˢ Ioi (0 : ℝ))
      (volume.prod ((KineticTransport.sphereMeasure 3).prod volume)))
    (hint_σs_Ω : ∀ g', Integrable
      (fun Ω' : KineticTransport.UnitSphere 3 ↦ σsG r g' g Ω' Ω * ∫ E' in I g', ψ r Ω' E')
      (KineticTransport.sphereMeasure 3)) :
    (∫ E in I g, streamingTerm ψ r Ω E) + σtG r g * (∫ E in I g, ψ r Ω E) =
      (∑ g' : Fin G,
        ∫ Ω' : KineticTransport.UnitSphere 3,
          σsG r g' g Ω' Ω * (∫ E' in I g', ψ r Ω' E') ∂(KineticTransport.sphereMeasure 3)) +
      ∫ E in I g, M.source r Ω E := by
  let μS := KineticTransport.sphereMeasure 3
  let μg : Measure ℝ := volume.restrict (I g)
  let μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × KineticTransport.UnitSphere 3 × ℝ → ℝ :=
    fun q ↦ M.sigmaS r q.2.2 q.1 q.2.1 Ω * ψ r q.2.1 q.2.2
  have hF_int : Integrable F (μg.prod (μS.prod μ0)) := by
    rw [IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ] at hint_scat_prod
    exact hint_scat_prod
  have hscat_slice : ∀ E ∈ I g, (∫ p, F (E, p) ∂(μS.prod μ0)) = scatteringTerm M ψ r Ω E := by
    intro E hE
    have hp : Integrable (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ F (E, p)) (μS.prod μ0) := by
      have h2 := ((solvesBteAt_iff _ _ _ _ _).mp (hsol E hE)).2.1
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
      exact h2
    rw [integral_prod _ hp, scatteringTerm_def]
  have hint_scat_E : IntegrableOn (fun E ↦ scatteringTerm M ψ r Ω E) (I g) := by
    refine hF_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (hI_meas g)] with E hE
    exact hscat_slice E hE
  have hint_tot : IntegrableOn (fun E ↦ M.sigmaT r E * ψ r Ω E) (I g) := by
    refine ((hint_ψ g Ω).const_mul (σtG r g)).congr ?_
    filter_upwards [ae_restrict_mem (hI_meas g)] with E hE
    rw [hσt E hE]
  have hpt_int : (∫ E in I g, (streamingTerm ψ r Ω E + M.sigmaT r E * ψ r Ω E)) =
      ∫ E in I g, (scatteringTerm M ψ r Ω E + M.source r Ω E) :=
    setIntegral_congr_fun (hI_meas g) fun E hE ↦
      ((solvesBteAt_iff _ _ _ _ _).mp (hsol E hE)).2.2
  rw [integral_add hint_stream hint_tot, integral_add hint_scat_E hint_src] at hpt_int
  have htot_eq : (∫ E in I g, M.sigmaT r E * ψ r Ω E) = σtG r g * ∫ E in I g, ψ r Ω E := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (hI_meas g) fun E hE ↦ by rw [hσt E hE]
  have hscat_eq : (∫ E in I g, scatteringTerm M ψ r Ω E) =
      ∑ g' : Fin G,
        ∫ Ω' : KineticTransport.UnitSphere 3,
          σsG r g' g Ω' Ω * (∫ E' in I g', ψ r Ω' E') ∂μS := by
    have hstep1 : (∫ E in I g, scatteringTerm M ψ r Ω E) = ∫ q, F q ∂(μg.prod (μS.prod μ0)) := by
      rw [integral_prod F hF_int]
      exact setIntegral_congr_fun (hI_meas g) fun E hE ↦ (hscat_slice E hE).symm
    rw [hstep1, integral_prod_symm F hF_int]
    have hp_int : Integrable (fun p ↦ ∫ E, F (E, p) ∂μg) (μS.prod μ0) := hF_int.integral_prod_right
    rw [integral_prod _ hp_int]
    have hΩ_ae : ∀ᵐ Ω' ∂μS,
        (∫ E', (∫ E, F (E, Ω', E') ∂μg) ∂μ0) =
          ∑ g' : Fin G, σsG r g' g Ω' Ω * (∫ E' in I g', ψ r Ω' E') := by
      filter_upwards [hp_int.prod_right_ae] with Ω' hΩ'
      have huniv_eq : (⋃ g' ∈ (Finset.univ : Finset (Fin G)), I g') = Ioi (0 : ℝ) := by
        rw [← hI_union]; ext x; simp
      have hΩ'_union : IntegrableOn (fun E' ↦ ∫ E in I g, F (E, Ω', E'))
          (⋃ g' ∈ (Finset.univ : Finset (Fin G)), I g') := by
        rw [huniv_eq]; exact hΩ'
      have hsplit : ∀ s : Finset (Fin G),
          IntegrableOn (fun E' ↦ ∫ E in I g, F (E, Ω', E')) (⋃ g' ∈ s, I g') →
          (∫ E' in ⋃ g' ∈ s, I g', ∫ E in I g, F (E, Ω', E')) =
            ∑ g' ∈ s, ∫ E' in I g', ∫ E in I g, F (E, Ω', E') := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          rw [Finset.set_biUnion_insert] at hs ⊢
          rw [Finset.sum_insert ha, ← ih (hs.mono_set subset_union_right)]
          exact setIntegral_union
            (Set.disjoint_iUnion_right.mpr fun b ↦
              Set.disjoint_iUnion_right.mpr fun hb ↦ hI_disj (ne_of_mem_of_not_mem hb ha).symm)
            (s.measurableSet_biUnion fun b _ ↦ hI_meas b)
            (hs.mono_set subset_union_left) (hs.mono_set subset_union_right)
      change (∫ E' in Ioi (0 : ℝ), ∫ E in I g, F (E, Ω', E')) = _
      rw [← huniv_eq, hsplit _ hΩ'_union]
      refine Finset.sum_congr rfl fun g' _ ↦ ?_
      have hE'_congr : (∫ E' in I g', ∫ E in I g, F (E, Ω', E')) =
          ∫ E' in I g', σsG r g' g Ω' Ω * ψ r Ω' E' := by
        refine setIntegral_congr_fun (hI_meas g') fun E' hE' ↦ ?_
        dsimp only [F]; rw [integral_mul_const, hσs g' Ω' E' hE']
      rw [hE'_congr, integral_const_mul]
    rw [integral_congr_ae hΩ_ae]
    have hsum_Ω : ∀ s : Finset (Fin G),
        Integrable (fun Ω' ↦ ∑ g' ∈ s, σsG r g' g Ω' Ω * (∫ E' in I g', ψ r Ω' E')) μS := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hint_σs_Ω a).add ih
    induction (Finset.univ : Finset (Fin G)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [← ih]; exact integral_add (hint_σs_Ω a) (hsum_Ω s)
  linarith

/-- Joint non-vacuity witness for `multigroupBte_of_solvesBteAt`: instantiating the continuous
2-group partition $I_0 = (0, 1)$, $I_1 = [1, \infty)$ of $(0, \infty)$ on the witness from
`solvesBteAt_exponential_isotropic_witness` simultaneously satisfies all partition, group
cross-section, and integrability hypotheses with nonzero streaming and scattering terms. -/
theorem multigroupBte_exponential_isotropic_witness :
    ∃ (M : NeutronCrossSections)
      (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (r₀ : SpaceVec) (Ω₀ : KineticTransport.UnitSphere 3)
      (I : Fin 2 → Set ℝ)
      (σtG : SpaceVec → Fin 2 → ℝ)
      (σsG : SpaceVec → Fin 2 → Fin 2 →
        KineticTransport.UnitSphere 3 → KineticTransport.UnitSphere 3 → ℝ),
      (∀ g', MeasurableSet (I g')) ∧
      Pairwise (Function.onFun Disjoint I) ∧
      (⋃ g', I g') = Ioi (0 : ℝ) ∧
      (∀ E ∈ I 0, M.sigmaT r₀ E = σtG r₀ 0) ∧
      (∀ g' Ω', ∀ E' ∈ I g', (∫ E in I 0, M.sigmaS r₀ E' E Ω' Ω₀) = σsG r₀ g' 0 Ω' Ω₀) ∧
      (∀ E ∈ I 0, solvesBteAt M ψ r₀ Ω₀ E) ∧
      0 < (∫ E in I 0, streamingTerm ψ r₀ Ω₀ E) ∧
      0 < σsG r₀ 0 0 Ω₀ Ω₀ ∧
      (∫ E in I 0, streamingTerm ψ r₀ Ω₀ E) + σtG r₀ 0 * (∫ E in I 0, ψ r₀ Ω₀ E) =
        (∑ g' : Fin 2,
          ∫ Ω' : KineticTransport.UnitSphere 3,
            σsG r₀ g' 0 Ω' Ω₀ * (∫ E' in I g', ψ r₀ Ω' E')
              ∂(KineticTransport.sphereMeasure 3)) +
        ∫ E in I 0, M.source r₀ Ω₀ E := by
  let chi : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  let L0 : SpaceVec →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL0_apply : ∀ x : SpaceVec, L0 x = x.ofLp 0 := fun _ ↦ rfl
  let ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun r _ E ↦ L0 r * chi E
  let M : NeutronCrossSections :=
    { sigmaT := fun _ _ ↦ 2
      sigmaS := fun _ _ E _ _ ↦ (4 * Real.pi)⁻¹ * chi E
      source := fun r Ω E ↦ (Ω.1.ofLp 0 + L0 r) * chi E
      sigmaT_nonneg := fun _ _ ↦ by norm_num
      sigmaS_nonneg := fun _ _ E _ _ ↦
        mul_nonneg (inv_nonneg.mpr (by positivity))
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) E) }
  let e₀ : SpaceVec := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let Ω₀ : KineticTransport.UnitSphere 3 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  let I : Fin 2 → Set ℝ := ![Ioo (0 : ℝ) 1, Ici (1 : ℝ)]
  let σtG : SpaceVec → Fin 2 → ℝ := fun _ _ ↦ 2
  let σsG : SpaceVec → Fin 2 → Fin 2 →
      KineticTransport.UnitSphere 3 → KineticTransport.UnitSphere 3 → ℝ :=
    fun _ _ g _ _ ↦ if g = 0 then (4 * Real.pi)⁻¹ else 0
  have hI_meas : ∀ g', MeasurableSet (I g') := fun g' ↦ by
    fin_cases g'
    · exact measurableSet_Ioo
    · exact measurableSet_Ici
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx0 hx1
      exact not_le_of_gt hx0.2 hx1
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx0
      exact not_le_of_gt hx0.2 hx1
    · exact absurd rfl hab
  have hI_union : (⋃ g', I g') = Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi, I]
    constructor
    · rintro (⟨hx0, _⟩ | hx1)
      · exact hx0
      · linarith
    · intro hx0
      by_cases hx1 : x < 1
      · exact Or.inl ⟨hx0, hx1⟩
      · exact Or.inr (le_of_not_gt hx1)
  have hstream_all : ∀ (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ),
      DifferentiableAt ℝ (fun x : SpaceVec ↦ ψ x Ω E) r ∧
        streamingTerm ψ r Ω E = Ω.1.ofLp 0 * chi E := by
    intro r Ω E
    have hd : HasFDerivAt (fun x : SpaceVec ↦ L0 x * chi E) (chi E • L0) r := by
      refine (L0.hasFDerivAt.mul_const (chi E)).congr_fderiv ?_
      ext v; simp [smul_apply, smul_eq_mul]
    refine ⟨hd.differentiableAt, ?_⟩
    rw [streamingTerm_def, show (fun x : SpaceVec ↦ ψ x Ω E) = fun x ↦ L0 x * chi E from rfl,
      hd.fderiv, smul_apply, hL0_apply, smul_eq_mul, mul_comm]
  have hchi_int_Ioo : IntegrableOn chi (Ioo (0 : ℝ) 1) volume := by
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ioo]
    refine hint1.congr_fun ?_ measurableSet_Ioo
    intro x hx
    exact (Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ))).symm
  have hchi_int_Ioi : IntegrableOn chi (Ioi 0) volume := by
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ioo]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hint1 |>.integrableOn
  have hchi_int_Ici : IntegrableOn chi (Ici (1 : ℝ)) volume := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici (1 : ℝ)) volume).congr_fun
      ?_ measurableSet_Ici
    intro x (hx : (1 : ℝ) ≤ x)
    exact (Set.indicator_of_notMem (fun h : x ∈ Ioo (0 : ℝ) 1 ↦ not_le_of_gt h.2 hx) _).symm
  have hchi_val_Ioo : ∫ E in Ioo (0 : ℝ) 1, chi E = 1 := by
    have hinter : Ioo (0 : ℝ) 1 ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := Set.inter_self _
    rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, Measure.real,
      Real.volume_Ioo]
    norm_num
  have hchi_val_Ioi : ∫ E' in Ioi (0 : ℝ), chi E' = 1 := by
    have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
      Set.inter_eq_self_of_subset_right (fun _ hx ↦ hx.1)
    rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, Measure.real,
      Real.volume_Ioo]
    norm_num
  have hscat_all : ∀ (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ),
      IntegrableOn
        (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ M.sigmaS r p.2 E p.1 Ω * ψ r p.1 p.2)
        (Set.univ ×ˢ Ioi 0) ((KineticTransport.sphereMeasure 3).prod volume) ∧
      scatteringTerm M ψ r Ω E = L0 r * chi E := by
    intro r Ω E
    let c : ℝ := (4 * Real.pi)⁻¹ * chi E * L0 r
    have hconst_sph : IntegrableOn (fun _ : KineticTransport.UnitSphere 3 ↦ c) Set.univ
        (KineticTransport.sphereMeasure 3) := integrableOn_const
    have hint_prod : IntegrableOn
        (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ M.sigmaS r p.2 E p.1 Ω * ψ r p.1 p.2)
        (Set.univ ×ˢ Ioi 0) ((KineticTransport.sphereMeasure 3).prod volume) := by
      have hp := hconst_sph.integrable.smul_prod hchi_int_Ioi.integrable
      rw [IntegrableOn, ← Measure.prod_restrict]
      refine hp.congr (ae_of_all _ fun p ↦ ?_)
      simp only [M, ψ, c, smul_eq_mul]; ring
    refine ⟨hint_prod, ?_⟩
    rw [scatteringTerm_def]
    have dinner : ∀ Ω' : KineticTransport.UnitSphere 3,
        (∫ E' in Ioi (0 : ℝ), M.sigmaS r E' E Ω' Ω * ψ r Ω' E') = c := fun Ω' ↦ by
      have h1 : (fun E' : ℝ ↦ M.sigmaS r E' E Ω' Ω * ψ r Ω' E') = fun E' ↦ c * chi E' := by
        ext E'; simp only [M, ψ, c]; ring
      rw [h1, integral_const_mul, hchi_val_Ioi, mul_one]
    simp_rw [dinner]
    rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def,
      KineticTransport.sphereArea_three]
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    simp only [c]; field_simp [hpi]
  have hσt : ∀ E ∈ I 0, M.sigmaT e₀ E = σtG e₀ 0 := fun _ _ ↦ rfl
  have hσs : ∀ g' Ω', ∀ E' ∈ I g', (∫ E in I 0, M.sigmaS e₀ E' E Ω' Ω₀) = σsG e₀ g' 0 Ω' Ω₀ := by
    intro g' Ω' E' _
    change (∫ E in Ioo (0 : ℝ) 1, (4 * Real.pi)⁻¹ * chi E) = (4 * Real.pi)⁻¹
    rw [integral_const_mul, hchi_val_Ioo, mul_one]
  have hsol : ∀ E ∈ I 0, solvesBteAt M ψ e₀ Ω₀ E := by
    intro E _
    rw [solvesBteAt_iff]
    refine ⟨(hstream_all e₀ Ω₀ E).1, (hscat_all e₀ Ω₀ E).1, ?_⟩
    rw [(hstream_all e₀ Ω₀ E).2, (hscat_all e₀ Ω₀ E).2]
    simp only [M, ψ]; ring
  have he0_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hint_stream : IntegrableOn (fun E ↦ streamingTerm ψ e₀ Ω₀ E) (I 0) := by
    have hmul : IntegrableOn (fun E ↦ Ω₀.1.ofLp 0 * chi E) (Ioo (0 : ℝ) 1) volume :=
      hchi_int_Ioo.const_mul (Ω₀.1.ofLp 0)
    refine hmul.congr_fun ?_ measurableSet_Ioo
    intro E _; exact ((hstream_all e₀ Ω₀ E).2).symm
  have hint_ψ : ∀ g' Ω', IntegrableOn (fun E' ↦ ψ e₀ Ω' E') (I g') := by
    intro g' Ω'
    fin_cases g'
    · exact hchi_int_Ioo.const_mul (L0 e₀)
    · exact hchi_int_Ici.const_mul (L0 e₀)
  have hint_src : IntegrableOn (fun E ↦ M.source e₀ Ω₀ E) (I 0) :=
    hchi_int_Ioo.const_mul (Ω₀.1.ofLp 0 + L0 e₀)
  have hint_scat_prod : IntegrableOn
      (fun q : ℝ × KineticTransport.UnitSphere 3 × ℝ ↦
        M.sigmaS e₀ q.2.2 q.1 q.2.1 Ω₀ * ψ e₀ q.2.1 q.2.2)
      (I 0 ×ˢ Set.univ ×ˢ Ioi (0 : ℝ))
      (volume.prod ((KineticTransport.sphereMeasure 3).prod volume)) := by
    have h1 : IntegrableOn (fun E ↦ (4 * Real.pi)⁻¹ * chi E) (Ioo (0 : ℝ) 1) volume :=
      hchi_int_Ioo.const_mul (4 * Real.pi)⁻¹
    have h2 : Integrable (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ L0 e₀ * chi p.2)
        ((KineticTransport.sphereMeasure 3).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hconst_sph : Integrable (fun _ : KineticTransport.UnitSphere 3 ↦ L0 e₀)
          (KineticTransport.sphereMeasure 3) := integrable_const _
      have hp := hconst_sph.smul_prod hchi_int_Ioi.integrable
      exact hp.congr (ae_of_all _ fun p ↦ by simp [smul_eq_mul])
    have hp := h1.integrable.smul_prod h2
    rw [IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
    change Integrable (fun q ↦ M.sigmaS e₀ q.2.2 q.1 q.2.1 Ω₀ * ψ e₀ q.2.1 q.2.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((KineticTransport.sphereMeasure 3).prod (volume.restrict (Ioi (0 : ℝ)))))
    refine hp.congr (ae_of_all _ fun q ↦ ?_)
    simp only [M, ψ, smul_eq_mul]
  have hint_σs_Ω : ∀ g', Integrable
      (fun Ω' : KineticTransport.UnitSphere 3 ↦ σsG e₀ g' 0 Ω' Ω₀ * ∫ E' in I g', ψ e₀ Ω' E')
      (KineticTransport.sphereMeasure 3) := by
    intro g'
    change Integrable (fun _ : KineticTransport.UnitSphere 3 ↦
      σsG e₀ g' 0 Ω₀ Ω₀ * ∫ E' in I g', L0 e₀ * chi E') (KineticTransport.sphereMeasure 3)
    exact integrable_const _
  have hmult := multigroupBte_of_solvesBteAt M ψ e₀ Ω₀ I hI_meas hI_disj hI_union σtG σsG 0
    hσt hσs hsol hint_stream hint_ψ hint_src hint_scat_prod hint_σs_Ω
  have hstream_pos : 0 < ∫ E in I 0, streamingTerm ψ e₀ Ω₀ E := by
    have hcongr : (∫ E in I 0, streamingTerm ψ e₀ Ω₀ E) =
        ∫ E in Ioo (0 : ℝ) 1, Ω₀.1.ofLp 0 * chi E :=
      setIntegral_congr_fun measurableSet_Ioo fun E _ ↦ (hstream_all e₀ Ω₀ E).2
    rw [hcongr, integral_const_mul, hchi_val_Ioo, mul_one]
    simp [Ω₀, he0_0]
  have hσs_pos : 0 < σsG e₀ 0 0 Ω₀ Ω₀ := by
    change 0 < (4 * Real.pi)⁻¹; positivity
  exact ⟨M, ψ, e₀, Ω₀, I, σtG, σsG, hI_meas, hI_disj, hI_union, hσt, hσs, hsol,
    hstream_pos, hσs_pos, hmult⟩

end ContinuousBTE

/-! ### 2. Discretized Multigroup $S_N$ / DG Transport System & GMRES Reformulation -/

section DiscreteSystem

variable {α μ : Type*} [Fintype α] [Fintype μ] [DecidableEq α] [DecidableEq μ]

private lemma inv_loss_mul (sys : DiscreteTransportEqs α μ) : sys.lossOp⁻¹ * sys.lossOp = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp sys.lossOp_isUnit)

private lemma mul_inv_loss (sys : DiscreteTransportEqs α μ) : sys.lossOp * sys.lossOp⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp sys.lossOp_isUnit)

/-- Equivalence of the coupled discrete transport equations and the sweep-eliminated GMRES system:
$\phi$ solves $(I - D L^{-1} M S)\phi = D L^{-1} Q_e$ if and only if there exists $\psi$
solving $L \psi = M S \phi + Q_e$ and $\phi = D \psi$. -/
theorem DiscreteTransportEqs.gmres_equiv_system (sys : DiscreteTransportEqs α μ)
    (φ : EuclideanSpace ℝ μ) :
    sys.eliminatedMatrix.toEuclideanLin φ = sys.eliminatedRhs ↔
      ∃ ψ : EuclideanSpace ℝ α, sys.SolvesDiscreteSystem ψ φ := by
  have hLinv_L : ∀ v : EuclideanSpace ℝ α,
      sys.lossOp⁻¹.toEuclideanLin (sys.lossOp.toEuclideanLin v) = v := fun v ↦ by
    apply WithLp.ofLp_injective 2
    change sys.lossOp⁻¹ *ᵥ (sys.lossOp *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, inv_loss_mul sys, Matrix.one_mulVec]
  have hL_Linv : ∀ v : EuclideanSpace ℝ α,
      sys.lossOp.toEuclideanLin (sys.lossOp⁻¹.toEuclideanLin v) = v := fun v ↦ by
    apply WithLp.ofLp_injective 2
    change sys.lossOp *ᵥ (sys.lossOp⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, mul_inv_loss sys, Matrix.one_mulVec]
  have hA_apply : sys.eliminatedMatrix.toEuclideanLin φ =
      φ - sys.discreteToMoment.toEuclideanLin
        (sys.lossOp⁻¹.toEuclideanLin
          (sys.momentToDiscrete.toEuclideanLin (sys.scatterOp.toEuclideanLin φ))) := by
    rw [DiscreteTransportEqs.eliminatedMatrix_def]
    apply WithLp.ofLp_injective 2
    change (1 - sys.discreteToMoment * sys.lossOp⁻¹ * sys.momentToDiscrete * sys.scatterOp) *ᵥ
        φ.ofLp =
      φ.ofLp - sys.discreteToMoment *ᵥ
        (sys.lossOp⁻¹ *ᵥ (sys.momentToDiscrete *ᵥ (sys.scatterOp *ᵥ φ.ofLp)))
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb_apply : sys.eliminatedRhs =
      sys.discreteToMoment.toEuclideanLin (sys.lossOp⁻¹.toEuclideanLin sys.externalSource) := by
    rw [DiscreteTransportEqs.eliminatedRhs_def]
    apply WithLp.ofLp_injective 2
    change (sys.discreteToMoment * sys.lossOp⁻¹) *ᵥ sys.externalSource.ofLp =
      sys.discreteToMoment *ᵥ (sys.lossOp⁻¹ *ᵥ sys.externalSource.ofLp)
    rw [Matrix.mulVec_mulVec]
  constructor
  · intro hgmres
    let ψ := sys.lossOp⁻¹.toEuclideanLin
      (sys.momentToDiscrete.toEuclideanLin (sys.scatterOp.toEuclideanLin φ) + sys.externalSource)
    refine ⟨ψ, ?_⟩
    rw [DiscreteTransportEqs.solvesDiscreteSystem_iff]
    refine ⟨hL_Linv _, ?_⟩
    rw [hA_apply, hb_apply] at hgmres
    have hsub : φ = sys.discreteToMoment.toEuclideanLin
        (sys.lossOp⁻¹.toEuclideanLin
          (sys.momentToDiscrete.toEuclideanLin (sys.scatterOp.toEuclideanLin φ))) +
        sys.discreteToMoment.toEuclideanLin (sys.lossOp⁻¹.toEuclideanLin sys.externalSource) := by
      rw [← hgmres]; abel
    rw [hsub, ← map_add, ← map_add]
  · intro ⟨ψ, hsol⟩
    rw [DiscreteTransportEqs.solvesDiscreteSystem_iff] at hsol
    rcases hsol with ⟨hLψ, hφ⟩
    have hψ_eq : ψ = sys.lossOp⁻¹.toEuclideanLin
        (sys.momentToDiscrete.toEuclideanLin (sys.scatterOp.toEuclideanLin φ) +
          sys.externalSource) := by
      rw [← hLψ, hLinv_L]
    rw [hA_apply, hb_apply]; nth_rw 1 [hφ]; rw [hψ_eq, map_add, map_add]; abel

/-- When the scattering iteration norm satisfies $\lVert D L^{-1} M S \rVert_2 < 1$ (subcritical
contractive scattering), $A = I - D L^{-1} M S$ is invertible (`IsUnit`) and
$\lVert A^{-1} \rVert_2 \le (1 - \lVert D L^{-1} M S \rVert_2)^{-1}$. -/
theorem DiscreteTransportEqs.isUnit_and_norm_inv_le_of_opNorm_lt_one
    (sys : DiscreteTransportEqs α μ)
    (hK : ‖sys.scatteringIterationOp‖ < 1) :
    IsUnit sys.eliminatedMatrix ∧
      ‖sys.eliminatedMatrix⁻¹‖ ≤ (1 - ‖sys.scatteringIterationOp‖)⁻¹ := by
  have hone_le : ‖(1 : Matrix μ μ ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix μ μ ℝ)) x = x := by
      apply WithLp.ofLp_injective 2
      change (1 : Matrix μ μ ℝ) *ᵥ x.ofLp = x.ofLp
      rw [Matrix.one_mulVec]
    rw [hid, one_mul]
  have hnorm : ‖(1 : Matrix μ μ ℝ)⁻¹‖ * ‖-sys.scatteringIterationOp‖ < 1 := by
    rw [inv_one, norm_neg]
    exact (mul_le_mul_of_nonneg_right hone_le (norm_nonneg _)).trans_lt (by simpa using hK)
  have hres := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hnorm
  rw [← sub_eq_add_neg, ← eliminatedMatrix_eq_one_sub] at hres
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [inv_one, norm_neg, inv_eq_one_div]
  have hden1_pos : 0 < 1 - ‖(1 : Matrix μ μ ℝ)‖ * ‖sys.scatteringIterationOp‖ := by
    nlinarith [norm_nonneg sys.scatteringIterationOp]
  exact (div_le_div_of_nonneg_right hone_le hden1_pos.le).trans
    (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hK)
      (by nlinarith [norm_nonneg sys.scatteringIterationOp]))

/-- Exact finite termination of GMRES on the sweep-eliminated scalar-flux system in at most
`Fintype.card μ` iterations. -/
theorem DiscreteTransportEqs.gmres_finite_termination (sys : DiscreteTransportEqs α μ)
    (hA : IsUnit sys.eliminatedMatrix) (φ₀ : EuclideanSpace ℝ μ) {k : ℕ}
    (hk : Fintype.card μ ≤ k) :
    sys.eliminatedRhs -
      sys.eliminatedMatrix.toEuclideanLin
        (sys.eliminatedMatrix.gmresIterate sys.eliminatedRhs φ₀ k) = 0 :=
  Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA sys.eliminatedRhs φ₀ hk

/-- Under the scattering contraction condition $\lVert D L^{-1} M S \rVert_2 < 1$, GMRES
applied to the sweep-eliminated scalar-flux system satisfies Elman's accretive residual contraction
bound with rate $\sqrt{1 - (1 - \lVert K \rVert_2)^2 / \lVert A \rVert_2^2}$ on `[Nonempty μ]`. -/
theorem DiscreteTransportEqs.gmres_contractive_convergence [Nonempty μ]
    (sys : DiscreteTransportEqs α μ) (hK : ‖sys.scatteringIterationOp‖ < 1)
    (φ₀ : EuclideanSpace ℝ μ) (k : ℕ) :
    let A := sys.eliminatedMatrix
    let b := sys.eliminatedRhs
    let ν := 1 - ‖sys.scatteringIterationOp‖
    IsUnit A ∧
      0 < ν ∧
      ν ≤ ‖A‖ ∧
      ‖b - A.toEuclideanLin (A.gmresIterate b φ₀ k)‖ ≤
        Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k * ‖b - A.toEuclideanLin φ₀‖ := by
  intro A b ν
  have hunit : IsUnit A := (sys.isUnit_and_norm_inv_le_of_opNorm_lt_one hK).1
  have hν : 0 < ν := sub_pos.mpr hK
  have hacc : ∀ v : EuclideanSpace ℝ μ, ν * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
    intro v
    have hKv : |⟪v, sys.scatteringIterationOp.toEuclideanLin v⟫_ℝ| ≤
        ‖sys.scatteringIterationOp‖ * ‖v‖ ^ 2 := by
      calc |⟪v, sys.scatteringIterationOp.toEuclideanLin v⟫_ℝ|
          ≤ ‖v‖ * ‖sys.scatteringIterationOp.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖sys.scatteringIterationOp‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (sys.scatteringIterationOp.l2_opNorm_mulVec v)
              (norm_nonneg v)
        _ = ‖sys.scatteringIterationOp‖ * ‖v‖ ^ 2 := by ring
    have hAv : A.toEuclideanLin v = v - sys.scatteringIterationOp.toEuclideanLin v := by
      dsimp only [A]
      rw [DiscreteTransportEqs.eliminatedMatrix_eq_one_sub]
      apply WithLp.ofLp_injective 2
      change (1 - sys.scatteringIterationOp) *ᵥ v.ofLp =
        v.ofLp - sys.scatteringIterationOp *ᵥ v.ofLp
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hAv, inner_sub_right, real_inner_self_eq_norm_sq]
    have hle := (abs_le.mp hKv).2
    dsimp only [ν]; linarith
  obtain ⟨hν_le, hbound⟩ :=
    Matrix.le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge hunit hν hacc b φ₀ k
  exact ⟨hunit, hν, hν_le, hbound⟩

end DiscreteSystem

/-! ### 3. Matrix-Free Downstream Forward Substitution (`forwardSweep`) -/

section ForwardSweep

/-- A finite lower-triangular transport sweep matrix $L$ ordered downstream with nonzero diagonal
entries ($L_{ij} = 0$ for $i < j$ and $L_{ii} \ne 0$) is unconditionally invertible (`IsUnit L`). -/
theorem isUnit_of_isLowerTriangular_pos_diag {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (htri : L.IsLowerTriangular) (hdiag : ∀ i : Fin n, L i i ≠ 0) :
    IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L htri]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)

/-- Auxiliary coordinatewise downstream forward-substitution recursion solving a lower-triangular
system $L \psi = q$ cell-by-cell from upstream boundary `i = 0` to downstream `i = n - 1`:
$$\psi_i = \frac{1}{L_{ii}} \Bigl(q_i - \sum_{j < i} L_{ij} \psi_j\Bigr).$$ -/
@[nolint defsWithUnderscore]
noncomputable def forwardSweepAux {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) : Fin n → ℝ
  | ⟨i, hi⟩ =>
    (L ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ *
      (q ⟨i, hi⟩ -
        ∑ j : Fin i, L ⟨i, hi⟩ ⟨j.1, lt_trans j.2 hi⟩ *
          forwardSweepAux L q ⟨j.1, lt_trans j.2 hi⟩)
termination_by i => i.1

theorem forwardSweepAux_eq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (i : Fin n) :
    forwardSweepAux L q i =
      (L i i)⁻¹ *
        (q i - ∑ j : Fin i.1,
          L i ⟨j.1, lt_trans j.2 i.2⟩ * forwardSweepAux L q ⟨j.1, lt_trans j.2 i.2⟩) := by
  cases i with
  | mk val isLt => rw [forwardSweepAux]

/-- Matrix-free cell-by-cell downstream transport sweep operator recreating $L^{-1} q$ on
`EuclideanSpace ℝ (Fin n)` via `forwardSweepAux` without assembling $L^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def forwardSweep {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (forwardSweepAux L q.ofLp)

theorem forwardSweep_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    forwardSweep L q = WithLp.toLp 2 (forwardSweepAux L q.ofLp) := by rfl

@[simp, grind =]
theorem forwardSweep_ofLp_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (forwardSweep L q).ofLp i = forwardSweepAux L q.ofLp i := by rfl

/-- Downstream forward substitution `forwardSweep L q` solves $L \psi = q$ identically whenever $L$
is lower-triangular (`L.IsLowerTriangular`) with nonzero diagonal (`∀ i, L i i ≠ 0`). -/
theorem toEuclideanLin_forwardSweep {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (htri : L.IsLowerTriangular) (hdiag : ∀ i : Fin n, L i i ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    L.toEuclideanLin (forwardSweep L q) = q := by
  apply WithLp.ofLp_injective 2
  ext i
  change (L *ᵥ forwardSweepAux L q.ofLp) i = q.ofLp i
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < i.1)]
  have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < i.1),
      L i j * forwardSweepAux L q.ofLp j = L i i * forwardSweepAux L q.ofLp i := by
    rw [Finset.sum_eq_single i]
    · intro j hj hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have hij : i < j := lt_of_le_of_ne hj hne.symm
      rw [htri hij, zero_mul]
    · intro hi_not
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl _⟩) hi_not
  have hlt : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
      L i j * forwardSweepAux L q.ofLp j =
      ∑ j : Fin i.1, L i ⟨j.1, lt_trans j.2 i.2⟩ *
        forwardSweepAux L q.ofLp ⟨j.1, lt_trans j.2 i.2⟩ := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun b _ ↦ ⟨⟨b.1, lt_trans b.2 i.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hge, hlt, forwardSweepAux_eq, ← mul_assoc, mul_inv_cancel₀ (hdiag i), one_mul]
  ring

/-- Cell-by-cell downstream forward substitution recreates the global inverse operator action
$L^{-1} q$ without assembling $L^{-1}$. -/
theorem forwardSweep_eq_inv_toEuclideanLin {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (htri : L.IsLowerTriangular) (hdiag : ∀ i : Fin n, L i i ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    forwardSweep L q = L⁻¹.toEuclideanLin q := by
  have hdet : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_of_isLowerTriangular_pos_diag L htri hdiag)
  have hsol' : L *ᵥ (forwardSweep L q).ofLp = q.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_forwardSweep htri hdiag q)
  apply WithLp.ofLp_injective 2
  change (forwardSweep L q).ofLp = L⁻¹ *ᵥ q.ofLp
  rw [← hsol', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hdet, Matrix.one_mulVec]

end ForwardSweep

/-! ### 4. $S_N$ / Multigroup / Discontinuous Galerkin Block Transport Sweep (`dgSweep`) -/

section SnDgBlockSweep

/-- Angular-group-cell-DG-DOF index space `Fin Na × Fin Ng × Fin Nc × Fin Nloc` for an
$S_N$ discrete-ordinates ($N_a$ angles), multigroup ($N_g$ groups), Discontinuous Galerkin
($N_c$ spatial cells with $N_{\mathrm{loc}}$ local spatial degrees of freedom per cell) transport
discretization (`main.tex:82, 96`). -/
@[nolint defsWithUnderscore]
abbrev SnDgIdx (Na Ng Nc Nloc : ℕ) := Fin Na × Fin Ng × Fin Nc × Fin Nloc

/-- Local $N_{\mathrm{loc}} \times N_{\mathrm{loc}}$ Discontinuous Galerkin diagonal cell block
$L_{c,c}^{(a,g)}$ for discrete angle `a`, energy group `g`, and spatial cell `c`. -/
@[expose, nolint defsWithUnderscore] def dgCellBlock {Na Ng Nc Nloc : ℕ}
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (a : Fin Na) (g : Fin Ng) (c : Fin Nc) : Matrix (Fin Nloc) (Fin Nloc) ℝ :=
  Matrix.of fun p p' ↦ L (a, g, c, p) (a, g, c, p')

/-- Off-diagonal spatial cell-to-cell upwind coupling block $L_{c,c'}^{(a,g)}$ for discrete
angle `a`, energy group `g`, target cell `c`, and source cell `c'`. -/
@[nolint defsWithUnderscore]
def dgCellCouplingBlock {Na Ng Nc Nloc : ℕ}
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (a : Fin Na) (g : Fin Ng) (c c' : Fin Nc) : Matrix (Fin Nloc) (Fin Nloc) ℝ :=
  Matrix.of fun p p' ↦ L (a, g, c, p) (a, g, c', p')

/-- Predicate asserting that `L` is an $S_N$ / multigroup / Discontinuous Galerkin sweep
loss operator under per-angle downstream spatial cell orderings
`π : Fin Na → Equiv.Perm (Fin Nc)`:
1. `L` decouples distinct discrete angles and energy groups (`a ≠ a' ∨ g ≠ g'`);
2. within each `(a, g)`, `L` is block lower-triangular along the downstream ordering `π a`
   (zero coupling from downstream stage `s'` to upstream stage `s < s'`);
3. every local spatial cell DG block `dgCellBlock L a g c` is invertible (`IsUnit`). -/
@[expose, nolint defsWithUnderscore] def IsDgBlockSweepOp {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ) : Prop :=
  (∀ a a' g g' c c' p p', (a ≠ a' ∨ g ≠ g') → L (a, g, c, p) (a', g', c', p') = 0) ∧
    (∀ a g (s s' : Fin Nc) p p', s < s' → L (a, g, π a s, p) (a, g, π a s', p') = 0) ∧
    (∀ a g c, IsUnit (dgCellBlock L a g c))

/-- Stage-ordered cell-by-cell Discontinuous Galerkin forward sweep for discrete angle `a` and
energy group `g` along downstream cell ordering `π a`: starts at boundary stage `s = 0` and
inverts each local $N_{\mathrm{loc}} \times N_{\mathrm{loc}}$ cell DG block downstream. -/
@[nolint defsWithUnderscore]
noncomputable def dgSweepStageAux {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (a : Fin Na) (g : Fin Ng) (q : SnDgIdx Na Ng Nc Nloc → ℝ) :
    Fin Nc → Fin Nloc → ℝ
  | ⟨s, hs⟩ =>
    (dgCellBlock L a g (π a ⟨s, hs⟩))⁻¹ *ᵥ
      fun p ↦ q (a, g, π a ⟨s, hs⟩, p) -
        ∑ s' : Fin s,
          (dgCellCouplingBlock L a g (π a ⟨s, hs⟩) (π a ⟨s'.1, lt_trans s'.2 hs⟩) *ᵥ
            dgSweepStageAux π L a g q ⟨s'.1, lt_trans s'.2 hs⟩) p
termination_by s => s.1

theorem dgSweepStageAux_eq {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (a : Fin Na) (g : Fin Ng) (q : SnDgIdx Na Ng Nc Nloc → ℝ) (s : Fin Nc) :
    dgSweepStageAux π L a g q s =
      (dgCellBlock L a g (π a s))⁻¹ *ᵥ
        fun p ↦ q (a, g, π a s, p) -
          ∑ s' : Fin s.1,
            (dgCellCouplingBlock L a g (π a s) (π a ⟨s'.1, lt_trans s'.2 s.2⟩) *ᵥ
              dgSweepStageAux π L a g q ⟨s'.1, lt_trans s'.2 s.2⟩) p := by
  cases s with
  | mk val isLt => rw [dgSweepStageAux]

/-- Matrix-free $S_N$ / multigroup / Discontinuous Galerkin cell-by-cell transport sweep operator
recreating $L^{-1} q$ on `EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc)` by inverting only local
$N_{\mathrm{loc}} \times N_{\mathrm{loc}}$ cell DG blocks along each angle's downstream cell
permutation `π a`. -/
@[nolint defsWithUnderscore]
noncomputable def dgSweep {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (q : EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc)) :
    EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc) :=
  WithLp.toLp 2 fun idx ↦
    dgSweepStageAux π L idx.1 idx.2.1 q.ofLp ((π idx.1).symm idx.2.2.1) idx.2.2.2

theorem dgSweep_def {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (q : EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc)) :
    dgSweep π L q = WithLp.toLp 2 fun idx ↦
      dgSweepStageAux π L idx.1 idx.2.1 q.ofLp ((π idx.1).symm idx.2.2.1) idx.2.2.2 := by rfl

@[simp, grind =]
theorem dgSweep_ofLp_apply {Na Ng Nc Nloc : ℕ}
    (π : Fin Na → Equiv.Perm (Fin Nc))
    (L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ)
    (q : EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc)) (idx : SnDgIdx Na Ng Nc Nloc) :
    (dgSweep π L q).ofLp idx =
      dgSweepStageAux π L idx.1 idx.2.1 q.ofLp ((π idx.1).symm idx.2.2.1) idx.2.2.2 := by rfl

/-- Cell-by-cell Discontinuous Galerkin sweeping `dgSweep π L q` solves $L \psi = q$ identically
for every $S_N$ / multigroup / DG block-sweep loss operator `L`. -/
theorem toEuclideanLin_dgSweep {Na Ng Nc Nloc : ℕ}
    {π : Fin Na → Equiv.Perm (Fin Nc)}
    {L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ}
    (hL : IsDgBlockSweepOp π L)
    (q : EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc)) :
    L.toEuclideanLin (dgSweep π L q) = q := by
  rcases hL with ⟨hdec, hcausal, hcell⟩
  apply WithLp.ofLp_injective 2
  ext ⟨a, g, c, p⟩
  change (L *ᵥ (dgSweep π L q).ofLp) (a, g, c, p) = q.ofLp (a, g, c, p)
  let s : Fin Nc := (π a).symm c
  have hs : π a s = c := (π a).apply_symm_apply c
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a _ (fun ha ↦ absurd (Finset.mem_univ _) ha),
    Finset.sum_eq_single g _ (fun hg ↦ absurd (Finset.mem_univ _) hg)]
  swap
  · intro g' _ hg'
    refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun p' _ ↦ ?_
    rw [hdec a a g g' c c' p p' (Or.inr hg'.symm), zero_mul]
  swap
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun g' _ ↦ Finset.sum_eq_zero fun c' _ ↦
      Finset.sum_eq_zero fun p' _ ↦ ?_
    rw [hdec a a' g g' c c' p p' (Or.inl ha'.symm), zero_mul]
  rw [← Fintype.sum_equiv (π a) _ _ (fun _ ↦ rfl)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s' : Fin Nc ↦ s'.1 < s.1)]
  have hge : ∑ s' ∈ Finset.univ.filter (fun s' : Fin Nc ↦ ¬ s'.1 < s.1),
      ∑ p' : Fin Nloc, L (a, g, c, p) (a, g, π a s', p') *
        (dgSweep π L q).ofLp (a, g, π a s', p') =
      (dgCellBlock L a g (π a s) *ᵥ dgSweepStageAux π L a g q.ofLp s) p := by
    rw [Finset.sum_eq_single s]
    · simp only [dgSweep_ofLp_apply, hs, dgCellBlock, Matrix.mulVec,
        dotProduct, Matrix.of_apply, s]
    · intro s' hs' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs'
      have hss' : s < s' := lt_of_le_of_ne hs' hne.symm
      refine Finset.sum_eq_zero fun p' _ ↦ ?_
      rw [← hs, hcausal a g s s' p p' hss', zero_mul]
    · intro hs_not
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, lt_irrefl _⟩) hs_not
  have hlt : ∑ s' ∈ Finset.univ.filter (fun s' : Fin Nc ↦ s'.1 < s.1),
      ∑ p' : Fin Nloc, L (a, g, c, p) (a, g, π a s', p') *
        (dgSweep π L q).ofLp (a, g, π a s', p') =
      ∑ s' : Fin s.1,
        (dgCellCouplingBlock L a g (π a s) (π a ⟨s'.1, lt_trans s'.2 s.2⟩) *ᵥ
          dgSweepStageAux π L a g q.ofLp ⟨s'.1, lt_trans s'.2 s.2⟩) p := by
    refine Finset.sum_bij (fun s' hs' ↦ ⟨s'.1, (Finset.mem_filter.mp hs').2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ y _ hxy ↦ Fin.ext (by simpa using congrArg Fin.val hxy))
      (fun b _ ↦ ⟨⟨b.1, lt_trans b.2 s.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun s' _ ↦ ?_)
    simp only [dgSweep_ofLp_apply, Equiv.symm_apply_apply, hs, dgCellCouplingBlock,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.eta]
  have hdet : IsUnit (dgCellBlock L a g (π a s)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hcell a g (π a s))
  have hcancel : dgCellBlock L a g (π a s) * (dgCellBlock L a g (π a s))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [add_comm, hge, hlt, dgSweepStageAux_eq, Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec,
    hs]
  ring

/-- Any $S_N$ / multigroup / DG block-sweep loss operator `L` satisfying `IsDgBlockSweepOp π L`
is globally invertible (`IsUnit L`). -/
theorem isUnit_of_isDgBlockSweepOp {Na Ng Nc Nloc : ℕ}
    {π : Fin Na → Equiv.Perm (Fin Nc)}
    {L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ}
    (hL : IsDgBlockSweepOp π L) : IsUnit L := by
  let R : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ :=
    Matrix.of fun i j ↦ (dgSweep π L (WithLp.toLp 2 (Pi.single j 1))).ofLp i
  have hLR : L * R = 1 := by
    ext i j
    have hsol := congrArg (fun v : EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc) ↦ v.ofLp i)
      (toEuclideanLin_dgSweep hL (WithLp.toLp 2 (Pi.single j 1)))
    simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hsol
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : L.det * R.det = 1 := by rw [← Matrix.det_mul, hLR, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- Per-angle cell-by-cell Discontinuous Galerkin sweeping `dgSweep π L` recreates the global
inverse operator action $L^{-1} q$ without assembling $L^{-1}$. -/
theorem dgSweep_eq_inv_toEuclideanLin {Na Ng Nc Nloc : ℕ}
    {π : Fin Na → Equiv.Perm (Fin Nc)}
    {L : Matrix (SnDgIdx Na Ng Nc Nloc) (SnDgIdx Na Ng Nc Nloc) ℝ}
    (hL : IsDgBlockSweepOp π L)
    (q : EuclideanSpace ℝ (SnDgIdx Na Ng Nc Nloc)) :
    dgSweep π L q = L⁻¹.toEuclideanLin q := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_of_isDgBlockSweepOp hL)
  have hsol : L *ᵥ (dgSweep π L q).ofLp = q.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_dgSweep hL q)
  apply WithLp.ofLp_injective 2
  change (dgSweep π L q).ofLp = L⁻¹ *ᵥ q.ofLp
  rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hdet, Matrix.one_mulVec]

/-- Lift a single-angle, single-group, scalar-DOF lower-triangular matrix `L : Matrix (Fin Nc)
(Fin Nc) ℝ` to `SnDgIdx 1 1 Nc 1`, recovering `forwardSweep` as the `Na = Ng = Nloc = 1`, `π = id`
special case of `dgSweep`. -/
@[nolint defsWithUnderscore]
def liftScalarLossOp {Nc : ℕ} (L : Matrix (Fin Nc) (Fin Nc) ℝ) :
    Matrix (SnDgIdx 1 1 Nc 1) (SnDgIdx 1 1 Nc 1) ℝ :=
  Matrix.of fun i j ↦ L i.2.2.1 j.2.2.1

theorem isDgBlockSweepOp_liftScalarLossOp {Nc : ℕ} {L : Matrix (Fin Nc) (Fin Nc) ℝ}
    (htri : L.IsLowerTriangular) (hdiag : ∀ c : Fin Nc, L c c ≠ 0) :
    IsDgBlockSweepOp (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' g g' _ _ _ _ hne
    fin_cases a; fin_cases a'; fin_cases g; fin_cases g'
    simp at hne
  · intro a g s s' p p' hlt
    simpa [liftScalarLossOp] using htri hlt
  · intro a g c
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 : (dgCellBlock (liftScalarLossOp L) a g c).det = L c c := by
      simp [dgCellBlock, liftScalarLossOp]
    rw [h1]
    exact isUnit_iff_ne_zero.mpr (hdiag c)

theorem forwardSweep_eq_dgSweep {Nc : ℕ} {L : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hdiag : ∀ c : Fin Nc, L c c ≠ 0)
    (q : EuclideanSpace ℝ (Fin Nc)) (c : Fin Nc) :
    (forwardSweep L q).ofLp c =
      (dgSweep (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L)
        (WithLp.toLp 2 fun idx : SnDgIdx 1 1 Nc 1 ↦ q.ofLp idx.2.2.1)).ofLp (0, 0, c, 0) := by
  have h1 : (dgSweep (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L)
        (WithLp.toLp 2 fun idx : SnDgIdx 1 1 Nc 1 ↦ q.ofLp idx.2.2.1)).ofLp (0, 0, c, 0) =
      dgSweepStageAux (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L) 0 0
        (fun idx ↦ q.ofLp idx.2.2.1) c 0 := rfl
  rw [h1]
  have haux : ∀ (s : Fin Nc),
      forwardSweepAux L q.ofLp s =
        dgSweepStageAux (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L) 0 0
          (fun idx ↦ q.ofLp idx.2.2.1) s 0 := by
    intro ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [forwardSweepAux_eq, dgSweepStageAux_eq]
      simp only [Equiv.refl_apply]
      have hinv : ((dgCellBlock (liftScalarLossOp L) 0 0 ⟨k, hk⟩)⁻¹ *ᵥ
          fun p ↦ q.ofLp ⟨k, hk⟩ - ∑ s' : Fin k,
            (dgCellCouplingBlock (liftScalarLossOp L) 0 0 ⟨k, hk⟩ ⟨s'.1, lt_trans s'.2 hk⟩ *ᵥ
              dgSweepStageAux (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L) 0 0
                (fun idx ↦ q.ofLp idx.2.2.1) ⟨s'.1, lt_trans s'.2 hk⟩) p) 0 =
          (L ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ * (q.ofLp ⟨k, hk⟩ - ∑ s' : Fin k,
            L ⟨k, hk⟩ ⟨s'.1, lt_trans s'.2 hk⟩ *
              dgSweepStageAux (fun _ : Fin 1 ↦ Equiv.refl (Fin Nc)) (liftScalarLossOp L) 0 0
                (fun idx ↦ q.ofLp idx.2.2.1) ⟨s'.1, lt_trans s'.2 hk⟩ 0) := by
        have hblock : dgCellBlock (liftScalarLossOp L) 0 0 ⟨k, hk⟩ =
            Matrix.of fun _ _ : Fin 1 ↦ L ⟨k, hk⟩ ⟨k, hk⟩ := rfl
        have hbinv : (dgCellBlock (liftScalarLossOp L) 0 0 ⟨k, hk⟩)⁻¹ =
            Matrix.of fun _ _ : Fin 1 ↦ (L ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ := by
          refine Matrix.inv_eq_right_inv ?_
          ext a b; fin_cases a; fin_cases b
          simp [hblock, Matrix.mul_apply, mul_inv_cancel₀ (hdiag ⟨k, hk⟩)]
        rw [hbinv]
        simp [Matrix.mulVec, dotProduct, dgCellCouplingBlock, liftScalarLossOp]
      rw [hinv]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih j.1 j.2 (lt_trans j.2 hk)]
  exact haux c

/-- **Opposite-direction $S_2$ / 2-cell / 2-DOF Discontinuous Galerkin sweep witness**:
on `SnDgIdx 2 1 2 2` ($2$ discrete angles, $1$ energy group, $2$ spatial cells, $2$ DG spatial
DOFs per cell), angle `0` sweeps downstream `0 → 1` (`π 0 = 1`) while opposing angle `1` sweeps
downstream `1 → 0` (`π 1 = Equiv.swap 0 1`) with non-diagonal $2 \times 2$ cell DG blocks.
The global matrix `L` is **not** lower triangular in the fixed index order, yet
`IsDgBlockSweepOp π L` holds, `IsUnit L`, and `dgSweep π L q = L⁻¹.toEuclideanLin q`. -/
theorem dgSweep_opposite_angles_witness :
    ∃ (π : Fin 2 → Equiv.Perm (Fin 2))
      (L : Matrix (SnDgIdx 2 1 2 2) (SnDgIdx 2 1 2 2) ℝ),
      ¬ L.IsLowerTriangular ∧
      IsDgBlockSweepOp π L ∧
      IsUnit L ∧
      (∀ q : EuclideanSpace ℝ (SnDgIdx 2 1 2 2), dgSweep π L q = L⁻¹.toEuclideanLin q) := by
  let π : Fin 2 → Equiv.Perm (Fin 2) := fun a ↦ if a = 0 then Equiv.refl _ else Equiv.swap 0 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p p' ↦ if p = 0 ∧ p' = 0 then 3 else if p = 0 ∧ p' = 1 then 1
      else if p = 1 ∧ p' = 1 then 2 else 0
  let L : Matrix (SnDgIdx 2 1 2 2) (SnDgIdx 2 1 2 2) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then
        if i.2.2.1 = j.2.2.1 then B i.2.2.2 j.2.2.2
        else if (π i.1).symm i.2.2.1 = 1 ∧ (π i.1).symm j.2.2.1 = 0 ∧ i.2.2.2 = j.2.2.2 then -1
        else 0
      else 0
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [B]
  have hnot_tri : ¬ L.IsLowerTriangular := by
    intro htri
    have hlt : ((1, 0, 0, 0) : SnDgIdx 2 1 2 2) < (1, 0, 1, 0) := by
      simp [Prod.lt_iff]
    have h0 := htri hlt
    simp [L, π] at h0
  have hL : IsDgBlockSweepOp π L := by
    refine ⟨?_, ?_, ?_⟩
    · intro a a' g g' c c' p p' hne
      have hne' : ¬ (a = a' ∧ g = g') := fun ⟨ha, hg⟩ ↦ hne.elim (· ha) (· hg)
      simp [L, hne']
    · intro a g s s' p p' hlt
      have hs0 : s = 0 := by
        fin_cases s <;> fin_cases s' <;> first | rfl | exact absurd hlt (by decide)
      have hs1 : s' = 1 := by
        fin_cases s <;> fin_cases s' <;> first | rfl | exact absurd hlt (by decide)
      subst hs0 hs1
      have hneq : π a 0 ≠ π a 1 := (π a).injective.ne (by decide)
      simp [L, hneq]
    · intro a g c
      have hEq : dgCellBlock L a g c = B := by
        ext p p'
        simp [dgCellBlock, L]
      rw [hEq]
      exact hB
  exact ⟨π, L, hnot_tri, hL, isUnit_of_isDgBlockSweepOp hL,
    fun q ↦ dgSweep_eq_inv_toEuclideanLin hL q⟩

end SnDgBlockSweep

/-! ### 5. Nontrivial 2-DOF Non-Symmetric Discrete Transport Witness -/

section ConcreteWitness

/-- Non-symmetric lower-triangular $2 \times 2$ streaming-loss operator $L$ with downwind coupling
(cell $0 \to 1$), modeling discrete-ordinate sweep ordering. -/
@[nolint defsWithUnderscore]
noncomputable def witnessLossOp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i = 1 ∧ j = 0 then -1 else 0

/-- $2 \times 2$ discrete scattering operator with down-scattering from index $0$ to index $1$. -/
@[nolint defsWithUnderscore]
noncomputable def witnessScatterOp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 4 : ℝ) else if i = 1 ∧ j = 0 then (1 / 4 : ℝ)
    else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0

/-- Concrete non-diagonal 2-DOF discrete transport system verifying that `DiscreteTransportEqs`
hypotheses (`lossOp_isUnit`, coupled system ↔ GMRES system, `forwardSweep` inversion, and
subcritical contraction $\lVert D L^{-1} M S \rVert_2 < 1$) are jointly inhabited. -/
@[nolint defsWithUnderscore]
noncomputable def witnessTransportEqs : DiscreteTransportEqs (Fin 2) (Fin 2) where
  lossOp := witnessLossOp
  momentToDiscrete := 1
  scatterOp := witnessScatterOp
  discreteToMoment := 1
  externalSource := WithLp.toLp 2 fun i ↦ if i = 0 then (2 : ℝ) else 1
  lossOp_isUnit := isUnit_of_isLowerTriangular_pos_diag witnessLossOp
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [witnessLossOp])
    (fun i ↦ by fin_cases i <;> simp [witnessLossOp])

private lemma witnessLossOp_inv_entries :
    witnessLossOp⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then (1 / 4 : ℝ) else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessLossOp]; norm_num

/-- The concrete lower-triangular transport witness `witnessTransportEqs` has subcritical
contraction $\lVert D L^{-1} M S \rVert_2 < 1$, non-symmetric eliminated matrix, invertible
`eliminatedMatrix`, exact `forwardSweep` evaluation of $b = D L^{-1} Q_e$, and exact GMRES
convergence within $2$ iterations. -/
theorem witnessTransportEqs_contractive_and_exact :
    witnessTransportEqs.eliminatedMatrix ≠
        (witnessTransportEqs.eliminatedMatrix)ᵀ ∧
      ‖witnessTransportEqs.scatteringIterationOp‖ < 1 ∧
      IsUnit witnessTransportEqs.eliminatedMatrix ∧
      forwardSweep witnessLossOp witnessTransportEqs.externalSource =
        witnessTransportEqs.eliminatedRhs ∧
      witnessTransportEqs.eliminatedRhs -
        witnessTransportEqs.eliminatedMatrix.toEuclideanLin
          (witnessTransportEqs.eliminatedMatrix.gmresIterate
            witnessTransportEqs.eliminatedRhs 0 2) = 0 := by
  have hK_entry : witnessTransportEqs.scatteringIterationOp =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 / 8 : ℝ)
        else if i = 1 ∧ j = 0 then (3 / 16 : ℝ)
        else if i = 1 ∧ j = 1 then (1 / 4 : ℝ) else 0 := by
    rw [DiscreteTransportEqs.scatteringIterationOp_def]
    ext i j
    simp only [witnessTransportEqs, Matrix.one_mul, Matrix.mul_one, witnessLossOp_inv_entries,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [witnessScatterOp] <;> norm_num
  have hnsym : witnessTransportEqs.eliminatedMatrix ≠
      (witnessTransportEqs.eliminatedMatrix)ᵀ := by
    intro heq
    have h10 := congrFun (congrFun heq 1) 0
    rw [DiscreteTransportEqs.eliminatedMatrix_eq_one_sub] at h10
    simp [Matrix.sub_apply, Matrix.transpose_apply, hK_entry] at h10
  have hK_norm : ‖witnessTransportEqs.scatteringIterationOp‖ < 1 := by
    refine (Matrix.l2_opNorm_le_sqrt_sum_sq_entries _).trans_lt ?_
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    simp only [Fin.sum_univ_two, hK_entry, Matrix.of_apply]; norm_num
  have hsweep : forwardSweep witnessLossOp witnessTransportEqs.externalSource =
      witnessTransportEqs.eliminatedRhs := by
    rw [forwardSweep_eq_inv_toEuclideanLin
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [witnessLossOp])
      (fun i ↦ by fin_cases i <;> simp [witnessLossOp]), DiscreteTransportEqs.eliminatedRhs_def]
    simp [witnessTransportEqs]
  have hunit := (witnessTransportEqs.isUnit_and_norm_inv_le_of_opNorm_lt_one hK_norm).1
  exact ⟨hnsym, hK_norm, hunit, hsweep,
    witnessTransportEqs.gmres_finite_termination hunit 0 (by simp)⟩

end ConcreteWitness

end Papers.arxiv_2512_13963
