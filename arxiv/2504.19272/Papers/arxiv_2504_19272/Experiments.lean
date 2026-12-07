module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Fischer, Claudio F. Paganini,
   "Causal Fermion Systems: Spacetime as the web of correlations of a many-body quantum system",
   arXiv:2504.19272 (v1), https://arxiv.org/abs/2504.19272, DOI:
   https://doi.org/10.1088/1361-6382/ae2379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19272.Superposition
public import Papers.arxiv_2504_19272.CausalCorrelations
public import Papers.arxiv_2504_19272.ContinuumLimit
public import PaperLib.Analysis.Fourier.HegerfeldtSpreading

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Description of Experiments and Quantum Reference Frames in CFS

Formalization of Section 5 ("Description of Experiments",
`main.tex`, L1286–1473) of Fischer and Paganini
(arXiv:2504.19272v1):

* **Hilbert-space dimension lower bound (`main.tex:1296-1297`)**: existence of a regular point in
  $\mathcal{F}_n^{\mathrm{reg}}$ forces $\dim \mathcal{H} \ge 2n$
  (`two_mul_le_rank_of_mem_cfsRegularSet`, `two_mul_le_finrank_of_regular_mem_spacetime`,
  `cfsRegularSet_eq_empty_of_finrank_lt`).
* **Probe–background split (`main.tex:1329-1335`)**: `ProbeBackgroundSplit`, `IsOrthogonalSplit`,
  projection sum $\Omega = \omega_P + \omega_B$, expectation-value and subsystem-measure additivity,
  and the single-fermion probe regular-point obstruction.
* **Corollary 5.1 (`main.tex:1371-1377`)**: all negative-energy states in the Minkowski continuum
  limit are delocalized (`diracHamiltonian_eq_affine`,
  `eq_zero_of_hasCompactSupport_of_negEnergyDiracEigenstate`,
  `eq_zero_of_negEnergyDiracEvolution_ae_zero_on_spacetimeOpen`,
  `eq_zero_of_negEnergyDiracEvolution_ae_zero_on_open`,
  `isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero`,
  `isDelocalized_localCorrelationCFS_of_dense_nonzero`, `cor_minkowski_continuum_delocalized`,
  the infinite-dimensional $L^2$ witness `exists_minkowski_l2_negEnergy_delocalized_witness`,
  and the concrete 4-state Dirac-sea witness `exists_minkowski_diracSea_all_delocalized_witness`).
* **Preferred reference frames & quasi-delocalized states (`main.tex:1398-1425`)**:
  `delocalizedBasisCount`, `IsPreferredBasis`, `exists_preferredBasis`,
  `preferredBackgroundSubspace`, `IsQuasiDelocalized`, `quasiBackgroundSubspace`, and
  causal enlargement (`isLocalizedIn_ssubset_of_isDelocalized`).
* **Three-sector macroscopic superposition split (`main.tex:1427-1472`)**:
  `ProbeEarthBackgroundSplit`, $\Omega = \omega_P + \omega_E + \omega_B$, subsystem-spacetime
  causal-relation invariance (`subsystemSpacetime_causal_invariance`), and
  `IsSpatialSuperpositionState`.

## Source correspondence

* `main.tex`, Section 5 (`L1286–1473`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology ENNReal FourierTransform

namespace Papers.arxiv_2504_19272

section RegularDimensionBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Existence of any regular operator `x ∈ cfsRegularSet H n` forces
`(2 * n : Cardinal) ≤ Module.rank ℂ H` (`main.tex:1296-1297`). -/
theorem two_mul_le_rank_of_mem_cfsRegularSet {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsRegularSet H n) : ((2 * n : ℕ) : Cardinal) ≤ Module.rank ℂ H := by
  have _ :=
    finiteDimensional_range_of_mem_cfsOperatorSet (cfsRegularSet_subset_cfsOperatorSet H n hx)
  have hdim : Module.finrank ℂ (LinearMap.range x.toLinearMap) = 2 * n :=
    finrank_range_eq_two_mul_of_mem_cfsRegularSet hx
  have hrank : Module.rank ℂ (LinearMap.range x.toLinearMap) = ((2 * n : ℕ) : Cardinal) := by
    rw [← Module.finrank_eq_rank ℂ (LinearMap.range x.toLinearMap), hdim]
  exact hrank ▸ Submodule.rank_le (LinearMap.range x.toLinearMap)

/-- Finite-dimensional regular-point Hilbert-space bound (`main.tex:1296-1297`):
if `x ∈ cfsRegularSet H n`, then `2 * n ≤ Module.finrank ℂ H`. -/
theorem two_mul_le_finrank_of_mem_cfsRegularSet [FiniteDimensional ℂ H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsRegularSet H n) : 2 * n ≤ Module.finrank ℂ H := by
  rw [← finrank_range_eq_two_mul_of_mem_cfsRegularSet hx]
  exact Submodule.finrank_le (LinearMap.range x.toLinearMap)

/-- If a CFS spacetime contains a regular point (`(cfs.spacetime ∩ cfsRegularSet H n).Nonempty`),
then `2 * n ≤ Module.finrank ℂ H` (`main.tex:1296-1297`). -/
theorem two_mul_le_finrank_of_regular_mem_spacetime [TopologicalSpace.SeparableSpace H]
    [FiniteDimensional ℂ H] {n : ℕ} {cfs : CausalFermionSystem H n}
    (hne : (cfs.spacetime ∩ cfsRegularSet H n).Nonempty) : 2 * n ≤ Module.finrank ℂ H :=
  let ⟨_, hx⟩ := hne
  two_mul_le_finrank_of_mem_cfsRegularSet hx.2

/-- If `Module.finrank ℂ H < 2 * n`, there are no regular points (`cfsRegularSet H n = ∅`). -/
theorem cfsRegularSet_eq_empty_of_finrank_lt [FiniteDimensional ℂ H] {n : ℕ}
    (hlt : Module.finrank ℂ H < 2 * n) : cfsRegularSet H n = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact absurd (two_mul_le_finrank_of_mem_cfsRegularSet hx) (not_le.mpr hlt)

end RegularDimensionBound

section ProbeBackgroundSplit

/-- Orthogonal direct-sum decomposition of a Hilbert space `H = P ⊕ Q` (`main.tex:1329-1330`). -/
def IsOrthogonalSplit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P Q : Submodule ℂ H) : Prop :=
  (∀ u ∈ P, ∀ v ∈ Q, ⟪u, v⟫_ℂ = 0) ∧ P ⊔ Q = ⊤

theorem isOrthogonalSplit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P Q : Submodule ℂ H) :
    IsOrthogonalSplit P Q ↔ (∀ u ∈ P, ∀ v ∈ Q, ⟪u, v⟫_ℂ = 0) ∧ P ⊔ Q = ⊤ :=
  Iff.rfl

/-- Orthogonal projections onto an orthogonal split `H = P ⊕ Q` satisfy `π_P + π_Q = id`. -/
theorem starProjection_add_of_isOrthogonalSplit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P Q : Submodule ℂ H}
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (hsplit : IsOrthogonalSplit P Q) :
    P.starProjection + Q.starProjection = ContinuousLinearMap.id ℂ H := by
  ext1 w
  have hw : w ∈ P ⊔ Q := by rw [hsplit.2]; exact Submodule.mem_top
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hw
  have hp_proj : P.starProjection (p + q) = p := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hp ?_
    rw [add_sub_cancel_left, Submodule.mem_orthogonal]
    exact fun u hu ↦ hsplit.1 u hu q hq
  have hq_proj : Q.starProjection (p + q) = q := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hq ?_
    rw [add_sub_cancel_right, Submodule.mem_orthogonal]
    intro v hv
    rw [← inner_conj_symm, hsplit.1 p hp v hv, map_zero]
  rw [add_apply, hp_proj, hq_proj, ContinuousLinearMap.id_apply]

/-- Expectation-value additivity across an orthogonal split `H = P ⊕ Q`. -/
theorem expectationValue_add_of_isOrthogonalSplit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) {P Q : Submodule ℂ H}
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hP_tc : P.starProjection ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hQ_tc : Q.starProjection ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hsplit : IsOrthogonalSplit P Q) (O : H →L[ℂ] H) :
    expectationValue n P O + expectationValue n Q O = expectationValue n (⊤ : Submodule ℂ H) O := by
  have hPO_tc : P.starProjection ∘L O ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
        (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hP_tc)) O
  have hQO_tc : Q.starProjection ∘L O ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
        (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hQ_tc)) O
  have htop : (⊤ : Submodule ℂ H).starProjection = ContinuousLinearMap.id ℂ H := by
    rw [Submodule.starProjection_top]
  rw [expectationValue_def, expectationValue_def, expectationValue_def, ← mul_add,
    ← ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hPO_tc hQO_tc,
    ← ContinuousLinearMap.add_comp, starProjection_add_of_isOrthogonalSplit hsplit, htop]

/-- **Probe–background split** $\mathcal{H} = \mathcal{H}_P \oplus \mathcal{H}_B$
(`main.tex:1329-1335`) inside an auxiliary Hilbert space `aux : AuxiliaryHilbertSpace H H_aux`. -/
structure ProbeBackgroundSplit {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux]
    (aux : AuxiliaryHilbertSpace H H_aux) where
  /-- Probe subsystem $(\mathcal{H}_P, \omega_P)$. -/
  probe : Subsystem aux
  /-- Background subsystem $(\mathcal{H}_B, \omega_B)$. -/
  background : Subsystem aux
  /-- Orthogonality $\mathcal{H}_P \perp \mathcal{H}_B$. -/
  orthogonal : ∀ u ∈ probe.subspace, ∀ v ∈ background.subspace, ⟪u, v⟫_ℂ = 0
  /-- Direct-sum span $\mathcal{H}_P \oplus \mathcal{H}_B = \mathcal{H}$. -/
  sup_eq : probe.subspace ⊔ background.subspace = aux.physicalSubspace

/-- Orthogonality of the probe and background projections: `ω_P ∘L ω_B = 0`. -/
theorem ProbeBackgroundSplit.proj_comp_eq_zero {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux}
    (split : ProbeBackgroundSplit aux) :
    split.probe.proj ∘L split.background.proj = 0 := by
  have _ : CompleteSpace split.probe.subspace := split.probe.isClosed.completeSpace_coe
  have _ : CompleteSpace split.background.subspace := split.background.isClosed.completeSpace_coe
  have _ : split.probe.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : split.background.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [Subsystem.proj_def, Subsystem.proj_def]
  ext1 w
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
  rw [sub_zero, Submodule.mem_orthogonal]
  intro u hu
  exact split.orthogonal u hu _ (Submodule.starProjection_apply_mem _ w)

/-- Projection additivity $\Omega = \omega_P + \omega_B$ for any `ProbeBackgroundSplit`
(`main.tex:1330`). -/
theorem ProbeBackgroundSplit.proj_add_eq {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux}
    (split : ProbeBackgroundSplit aux) :
    split.probe.proj + split.background.proj = (totalSystem aux).proj := by
  have _ : CompleteSpace split.probe.subspace := split.probe.isClosed.completeSpace_coe
  have _ : CompleteSpace split.background.subspace := split.background.isClosed.completeSpace_coe
  have _ : CompleteSpace (totalSystem aux).subspace := (totalSystem aux).isClosed.completeSpace_coe
  have _ : split.probe.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : split.background.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : (totalSystem aux).subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [Subsystem.proj_def, Subsystem.proj_def, Subsystem.proj_def]
  ext1 w
  have hw : (totalSystem aux).subspace.starProjection w ∈
      split.probe.subspace ⊔ split.background.subspace := by
    rw [split.sup_eq, ← totalSystem_subspace aux]
    exact Submodule.starProjection_apply_mem _ w
  obtain ⟨p, hp, b, hb, hpb⟩ := Submodule.mem_sup.mp hw
  have hdiff : w - (p + b) ∈ aux.physicalSubspaceᗮ := by
    rw [hpb, ← totalSystem_subspace aux]
    exact Submodule.sub_starProjection_mem_orthogonal (K := (totalSystem aux).subspace) w
  have hp_proj : split.probe.subspace.starProjection w = p := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hp ?_
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hdiff_u : ⟪u, w - (p + b)⟫_ℂ = 0 := hdiff u (split.probe.le_physical hu)
    have hbu : ⟪u, b⟫_ℂ = 0 := split.orthogonal u hu b hb
    have hid : ⟪u, w - p⟫_ℂ = ⟪u, w - (p + b)⟫_ℂ + ⟪u, b⟫_ℂ := by
      rw [sub_add_eq_sub_sub, inner_sub_right, inner_sub_right, inner_sub_right]; ring
    rw [hid, hdiff_u, hbu, add_zero]
  have hb_proj : split.background.subspace.starProjection w = b := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hb ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hdiff_v : ⟪v, w - (p + b)⟫_ℂ = 0 := hdiff v (split.background.le_physical hv)
    have hpv : ⟪v, p⟫_ℂ = 0 := by
      rw [← inner_conj_symm, split.orthogonal p hp v hv, map_zero]
    have hid : ⟪v, w - b⟫_ℂ = ⟪v, w - (p + b)⟫_ℂ + ⟪v, p⟫_ℂ := by
      rw [add_comm p b, sub_add_eq_sub_sub, inner_sub_right, inner_sub_right, inner_sub_right]; ring
    rw [hid, hdiff_v, hpv, add_zero]
  rw [add_apply, hp_proj, hb_proj, hpb]

/-- An idealized single-fermion probe (`finrank H_P = 1`) admits no regular CFS points for any
spin dimension `n ≥ 1` (`main.tex:1334-1335, 1467`). -/
theorem ProbeBackgroundSplit.single_fermion_probe_no_regular {H H_aux : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux]
    {aux : AuxiliaryHilbertSpace H H_aux} (split : ProbeBackgroundSplit aux)
    (h1 : Module.finrank ℂ split.probe.subspace = 1) {n : ℕ} (hn : 1 ≤ n) :
    let _ : CompleteSpace split.probe.subspace := split.probe.isClosed.completeSpace_coe
    cfsRegularSet split.probe.subspace n = ∅ := by
  intro _
  have _ : FiniteDimensional ℂ split.probe.subspace :=
    Module.finite_of_finrank_eq_succ h1
  exact cfsRegularSet_eq_empty_of_finrank_lt (by omega)

end ProbeBackgroundSplit

section ContinuumMinkowskiDelocalization

/-- Affine momentum decomposition of the free massive Dirac Hamiltonian (`main.tex:1024, 1376`):
`H_D(m, k) = m γ⁰ + ∑ j, kⱼ (γ⁰ γ^{j+1})`. -/
theorem diracHamiltonian_eq_affine (m : ℝ) (k : Fin 3 → ℝ) :
    Dirac.diracHamiltonian m k =
      (m : ℂ) • Dirac.gamma 0 +
        ∑ j : Fin 3, (k j : ℂ) • (Dirac.gamma 0 * Dirac.gamma j.succ) := by
  rw [Dirac.diracHamiltonian_def, mul_add, Finset.mul_sum, mul_smul_comm, mul_one, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm]

/-- **Spatial anti-localization of negative-energy Dirac eigenstates**
(`main.tex:1376`, citing Hegerfeldt 1974 and Finster–Röder 2023):
for `0 < m`, no nonzero spatially compactly supported state `ψ : Fin 4 → L²(ℝ³, ℂ)` solves the
negative-energy Dirac eigenvalue equation
`H_D(m, 2πξ) 𝓕ψ(ξ) = -√(m² + |2πξ|²) 𝓕ψ(ξ)` a.e. -/
theorem eq_zero_of_hasCompactSupport_of_negEnergyDiracEigenstate {m R : ℝ} (hm : 0 < m)
    {ψ : Fin 4 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hsupp : ∀ b : Fin 4, ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R → ψ b x = 0)
    (heig : ∀ᵐ ξ ∂volume,
      Dirac.diracHamiltonian m (fun j ↦ 2 * Real.pi * ξ j) *ᵥ
          (fun b ↦ Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ (ψ b) ξ) =
        (-Real.sqrt (m ^ 2 + ∑ j : Fin 3, (2 * Real.pi * ξ j) ^ 2) : ℂ) •
          (fun b ↦ Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ (ψ b) ξ)) :
    ψ = 0 := by
  let m' : ℝ := m / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hm' : 0 < m' := div_pos hm hpi
  let H₀ : Matrix (Fin 4) (Fin 4) ℂ := (m' : ℂ) • Dirac.gamma 0
  let H_dir : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := fun j ↦ Dirac.gamma 0 * Dirac.gamma j.succ
  refine MeasureTheory.eq_zero_of_hasCompactSupport_of_negDispersionEigenstate hm' H₀ H_dir
    hsupp ?_
  filter_upwards [heig] with ξ hξ
  have hL : H₀ + ∑ j : Fin 3, (ξ j : ℂ) • H_dir j =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) • Dirac.diracHamiltonian m (fun j ↦ 2 * Real.pi * ξ j) := by
    rw [diracHamiltonian_eq_affine, smul_add, smul_smul, Finset.smul_sum]
    congr 1
    · ext a b; simp [H₀, m', Complex.real_smul, div_eq_mul_inv, mul_comm]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp [H_dir]; rw [smul_smul]; congr 1; field_simp [Real.pi_ne_zero]
  have hR : -(MeasureTheory.relativisticDispersion 3 m' ξ : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (-Real.sqrt (m ^ 2 + ∑ j : Fin 3, (2 * Real.pi * ξ j) ^ 2) : ℂ) := by
    have hsum_sq : ∑ j : Fin 3, (2 * Real.pi * ξ j) ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    have hdisp : (2 * Real.pi) * MeasureTheory.relativisticDispersion 3 m' ξ =
        Real.sqrt (m ^ 2 + ∑ j : Fin 3, (2 * Real.pi * ξ j) ^ 2) := by
      rw [MeasureTheory.relativisticDispersion_def, hsum_sq,
        show (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 from rfl,
        ← Real.sqrt_sq hpi.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpi.le]
      congr 1; dsimp [m']; field_simp [Real.pi_ne_zero]; ring
    have hdispC : ((2 * Real.pi : ℝ) : ℂ) * (MeasureTheory.relativisticDispersion 3 m' ξ : ℂ) =
        (Real.sqrt (m ^ 2 + ∑ j : Fin 3, (2 * Real.pi * ξ j) ^ 2) : ℂ) := by
      exact_mod_cast hdisp
    calc -(MeasureTheory.relativisticDispersion 3 m' ξ : ℂ)
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (-(((2 * Real.pi : ℝ) : ℂ) *
              (MeasureTheory.relativisticDispersion 3 m' ξ : ℂ))) := by
          push_cast; field_simp [Real.pi_ne_zero]
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (-Real.sqrt (m ^ 2 + ∑ j : Fin 3, (2 * Real.pi * ξ j) ^ 2) : ℂ) := by
          rw [hdispC]
  rw [hL, Matrix.smul_mulVec, hξ, smul_smul, ← hR]

/-- **Spacetime open-set non-vanishing for negative-energy Dirac evolutions**
(`main.tex:1376`): a nonzero negative-energy Dirac spinor evolution
`t ↦ fun b ↦ posFreqEvolution 3 m t (ψ b)` cannot vanish a.e. on any nonempty open spacetime
region `W ⊆ ℝ × ℝ³`. -/
theorem eq_zero_of_negEnergyDiracEvolution_ae_zero_on_spacetimeOpen {m : ℝ}
    {ψ : Fin 4 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hWopen : IsOpen W) (hWne : W.Nonempty)
    (hzero : ∀ᵐ p ∂(volume.prod volume), p ∈ W →
      ∀ b : Fin 4, MeasureTheory.posFreqEvolution 3 m p.1 (ψ b) p.2 = 0) :
    ψ = 0 := by
  ext1 b
  exact MeasureTheory.eq_zero_of_posFreqEvolution_ae_zero_on_spacetimeOpen hWopen hWne
    (by filter_upwards [hzero] with p hp hpW; exact hp hpW b)

/-- **Spacetime cylinder open-set non-vanishing for negative-energy Dirac evolutions**
(`main.tex:1376`): a nonzero negative-energy Dirac spinor evolution
`t ↦ fun b ↦ posFreqEvolution 3 m t (ψ b)` cannot vanish a.e. on any nonempty open spatial region
`U ⊆ ℝ³` across a nonempty time interval `(a, b)`. -/
theorem eq_zero_of_negEnergyDiracEvolution_ae_zero_on_open {m : ℝ}
    {ψ : Fin 4 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hUopen : IsOpen U) (hUne : U.Nonempty)
    {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂volume, x ∈ U →
      ∀ c : Fin 4, MeasureTheory.posFreqEvolution 3 m t (ψ c) x = 0) :
    ψ = 0 := by
  ext1 c
  exact MeasureTheory.eq_zero_of_posFreqEvolution_ae_zero_on_open hUopen hUne hab
    (fun t ht ↦ by filter_upwards [hzero t ht] with x hx hxU; exact hx hxU c)

private lemma rangeStarProjection_apply_ne_zero_of_apply_ne_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hSA : IsSelfAdjoint A) (hFR : A.toLinearMap.HasFiniteRange) {u : H} (hAu : A u ≠ 0) :
    ContinuousLinearMap.rangeStarProjection A u ≠ 0 := by
  intro h0
  have _ := ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hFR
  rw [ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR] at h0
  have hu_orth : u ∈ (LinearMap.range A.toLinearMap)ᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff _).mp h0
  apply hAu
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hmem : A (A u) ∈ LinearMap.range A.toLinearMap := ⟨A u, rfl⟩
  have h1 := hu_orth (A (A u)) hmem
  rw [← ContinuousLinearMap.adjoint_inner_right, hSA.adjoint_eq] at h1
  exact h1

/-- If `E x` is surjective onto `ℂ⁴` and `E x u ≠ 0`, then `localCorrelationMapOfEval E x u ≠ 0`
(on an arbitrary complex Hilbert space `H`). -/
theorem localCorrelationMapOfEval_apply_ne_zero_of_surjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) {x : Fin 4 → ℝ}
    (hsurj : LinearMap.range (E x).toLinearMap = ⊤) {u : H} (hux : E x u ≠ 0) :
    localCorrelationMapOfEval E x u ≠ 0 := by
  let T := E x
  have hgTu : gamma0CLM (T u) ≠ 0 := fun h0 ↦ hux (by
    have h := congrArg gamma0CLM h0
    have hsq : Dirac.gamma 0 * Dirac.gamma 0 = 1 := by simpa [sq] using Dirac.gamma_zero_sq
    have hid : gamma0CLM (gamma0CLM (T u)) = T u := by
      ext i
      rw [gamma0CLM_apply, gamma0CLM_apply, Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
    simpa [hid] using h)
  have hadj_inj : Function.Injective T.adjoint := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have hmem : w ∈ LinearMap.range T.toLinearMap := hsurj ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hmem
    change T v = w at hv
    nth_rw 2 [← hv]
    rw [← ContinuousLinearMap.adjoint_inner_left, hw, inner_zero_left]
  rw [localCorrelationMapOfEval_def, neg_apply, neg_ne_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact fun h0 ↦ hgTu (hadj_inj (by simpa using h0))

/-- If `spinorEvalCLM ψ x` is surjective onto `ℂ⁴` and `ψ u x ≠ 0`, then
`localCorrelationMap ψ x u ≠ 0`
(and hence `physicalWaveFunction u (localCorrelationMap ψ x) ≠ 0`). -/
theorem localCorrelationMap_apply_ne_zero_of_surjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) {x : Fin 4 → ℝ}
    (hsurj : LinearMap.range (spinorEvalCLM ψ x).toLinearMap = ⊤) {u : H} (hux : ψ u x ≠ 0) :
    localCorrelationMap ψ x u ≠ 0 := by
  rw [localCorrelationMap_eq_ofEval]
  refine localCorrelationMapOfEval_apply_ne_zero_of_surjective (spinorEvalCMap ψ)
    (by simpa [spinorEvalCMap_apply] using hsurj) ?_
  intro h0
  apply hux
  have := congrArg WithLp.ofLp h0
  simpa [spinorEvalCMap_apply, spinorEvalCLM_apply] using this

/-- General Minkowski continuum-limit delocalization bridge (`main.tex:1371-1377`) on an
arbitrary separable complex Hilbert space `H`: for any open-positive Borel measure `μ` on `ℝ^{1,3}`
and `cfs = localCorrelationCFSOfEval E μ`, if `{x | localCorrelationMapOfEval E x u ≠ 0}` is dense
in `ℝ^{1,3}`, then `IsDelocalized cfs u`. -/
theorem isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4)))
    (μ : Measure (Fin 4 → ℝ)) [μ.IsOpenPosMeasure] {u : H}
    (hdense : Dense {x : Fin 4 → ℝ | localCorrelationMapOfEval E x u ≠ 0}) :
    IsDelocalized (localCorrelationCFSOfEval E μ) u := by
  let cfs := localCorrelationCFSOfEval E μ
  let F := localCorrelationMapOfEval E
  have hF_cont : Continuous F := continuous_localCorrelationMapOfEval E
  have hF_meas : Measurable F := hF_cont.measurable
  have hsupp_sub : cfs.spacetime ⊆ closure (Set.range F) := by
    rw [CausalFermionSystem.spacetime_def]
    refine Measure.support_subset_of_isClosed isClosed_closure ?_
    dsimp only [cfs]
    rw [localCorrelationCFSOfEval_measure, mem_ae_iff,
      Measure.map_apply hF_meas isClosed_closure.measurableSet.compl]
    have hpre : F ⁻¹' (closure (Set.range F))ᶜ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact subset_closure (Set.mem_range_self x)
    rw [hpre, measure_empty]
  have hrange_sub : Set.range F ⊆ oneParticleSpacetime cfs u := by
    rintro _ ⟨x₀, rfl⟩
    rw [oneParticleSpacetime_def, Measure.mem_support_iff_forall]
    intro V hV
    by_contra hzero_lt
    have hzero : oneParticleMeasure cfs u V = 0 := le_antisymm (not_lt.mp hzero_lt) bot_le
    have hzero_int : oneParticleMeasure cfs u (interior V) = 0 :=
      measure_mono_null interior_subset hzero
    let g : (H →L[ℂ] H) → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (1 / (2 * ((2 : ℕ) : ℝ)) * ‖physicalWaveFunction u y‖ ^ 2)
    have hsm : AEStronglyMeasurable (fun y : H →L[ℂ] H ↦ physicalWaveFunction u y)
        (cfs.measure.restrict (interior V)) := by
      simp_rw [physicalWaveFunction_def]
      exact (ContinuousLinearMap.apply ℂ H u).continuous.comp_aestronglyMeasurable
        (aeStronglyMeasurable_spinProjection cfs).restrict
    have hg_meas : AEMeasurable g (cfs.measure.restrict (interior V)) :=
      (hsm.norm.aemeasurable.pow_const 2 |>.const_mul _).ennreal_ofReal
    rw [oneParticleMeasure_def, withDensity_apply _ isOpen_interior.measurableSet,
      lintegral_eq_zero_iff' hg_meas] at hzero_int
    have hnull_e0 : (cfs.measure.restrict (interior V)) {y : H →L[ℂ] H | g y ≠ 0} = 0 :=
      ae_iff.mp hzero_int
    obtain ⟨N, hEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hnull_e0
    have hM_meas : MeasurableSet (N ∩ interior V) := hN_meas.inter isOpen_interior.measurableSet
    have hM_null : cfs.measure (N ∩ interior V) = 0 := by
      rwa [← Measure.restrict_apply hN_meas]
    let W₁ : Set (Fin 4 → ℝ) := F ⁻¹' interior V
    have hW₁_open : IsOpen W₁ := isOpen_interior.preimage hF_cont
    have hW₁_ne : W₁.Nonempty := ⟨x₀, mem_interior_iff_mem_nhds.mpr hV⟩
    obtain ⟨x₁, hx₁_W, hx₁_dense⟩ := hdense.inter_open_nonempty W₁ hW₁_open hW₁_ne
    have hFu_cont : Continuous fun x : Fin 4 → ℝ ↦ F x u :=
      (ContinuousLinearMap.apply ℂ H u).continuous.comp hF_cont
    let W₂ : Set (Fin 4 → ℝ) := W₁ ∩ {x : Fin 4 → ℝ | F x u ≠ 0}
    have hW₂_open : IsOpen W₂ := hW₁_open.inter (isOpen_ne.preimage hFu_cont)
    have hW₂_ne : W₂.Nonempty := ⟨x₁, hx₁_W, hx₁_dense⟩
    have hW₂_sub : W₂ ⊆ F ⁻¹' (N ∩ interior V) := fun x hx ↦ by
      refine ⟨hEN ?_, hx.1⟩
      have hmem := localCorrelationMapOfEval_mem_cfsOperatorSet E x
      have hmem' := (mem_cfsOperatorSet_iff H 2 (F x)).mp hmem
      have hpi : physicalWaveFunction u (F x) ≠ 0 := by
        rw [physicalWaveFunction_def, spinProjection_def]
        exact rangeStarProjection_apply_ne_zero_of_apply_ne_zero hmem'.1 hmem'.2.1 hx.2
      change ENNReal.ofReal ((1 / (2 * (2 : ℝ))) * ‖physicalWaveFunction u (F x)‖ ^ 2) ≠ 0
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have hnorm : 0 < ‖physicalWaveFunction u (F x)‖ := norm_pos_iff.mpr hpi
      positivity
    have hμ_zero : μ W₂ = 0 := by
      refine measure_mono_null hW₂_sub ?_
      dsimp only [cfs] at hM_null
      rwa [localCorrelationCFSOfEval_measure, Measure.map_apply hF_meas hM_meas] at hM_null
    exact (hW₂_open.measure_pos μ hW₂_ne).ne' hμ_zero
  rw [isDelocalized_iff]
  refine Set.Subset.antisymm (oneParticleSpacetime_subset_spacetime cfs u) ?_
  exact hsupp_sub.trans ((isClosed_oneParticleSpacetime cfs u).closure_subset_iff.mpr hrange_sub)

/-- Finite-dimensional specialization of
`isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero`. -/
theorem isDelocalized_localCorrelationCFS_of_dense_nonzero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ))
    (μ : Measure (Fin 4 → ℝ)) [μ.IsOpenPosMeasure] {u : H}
    (hdense : Dense {x : Fin 4 → ℝ | localCorrelationMap ψ x u ≠ 0}) :
    IsDelocalized (localCorrelationCFS ψ μ) u := by
  have hsys : localCorrelationCFS ψ μ = localCorrelationCFSOfEval (spinorEvalCMap ψ) μ := by
    ext : 1
    rw [localCorrelationCFS_measure, localCorrelationCFSOfEval_measure,
      localCorrelationMap_eq_ofEval]
  rw [hsys]
  refine isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero (spinorEvalCMap ψ) μ ?_
  simpa [← localCorrelationMap_eq_ofEval] using hdense

/-- **Corollary 5.1 (`main.tex:1371-1377`)**: in a Minkowski continuum-limit CFS
`localCorrelationCFSOfEval E μ` on an arbitrary separable complex Hilbert space `H` where the spinor
evaluation `E x` has dense full range onto `ℂ⁴`, every state `u : H` evolving as a nonzero
continuous $L^2(\mathbb{R}^3, \mathbb{C}^4)$ negative-energy Dirac evolution (`posFreqEvolution`)
is delocalized (`IsDelocalized (localCorrelationCFSOfEval E μ) u`).
The proof composes Hegerfeldt's open-set non-vanishing theorem
(`eq_zero_of_negEnergyDiracEvolution_ae_zero_on_open`) with
`isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero`. -/
theorem cor_minkowski_continuum_delocalized {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4)))
    (μ : Measure (Fin 4 → ℝ)) [μ.IsOpenPosMeasure]
    (hdense_surj : Dense {x : Fin 4 → ℝ | LinearMap.range (E x).toLinearMap = ⊤})
    {m : ℝ} {u : H} {ψ₀ : Fin 4 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hψ₀ : ψ₀ ≠ 0)
    (hevol : ∀ t : ℝ, ∀ b : Fin 4,
      (fun x3 : EuclideanSpace ℝ (Fin 3) ↦ (E (Fin.cons t x3.ofLp) u).ofLp b) =ᵐ[volume]
        MeasureTheory.posFreqEvolution 3 m t (ψ₀ b)) :
    IsDelocalized (localCorrelationCFSOfEval E μ) u := by
  refine isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero E μ ?_
  rw [Metric.dense_iff]
  intro x₀ r hr
  have hex_ne : ∃ x ∈ Metric.ball x₀ r, E x u ≠ 0 := by
    by_contra hvan
    push Not at hvan
    let t₀ : ℝ := x₀ 0
    let x3₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j : Fin 3 ↦ x₀ j.succ)
    let δ : ℝ := r / 2
    have hδ : 0 < δ := by positivity
    have hball_sub : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ x3 ∈ Metric.ball x3₀ δ,
        Fin.cons t x3.ofLp ∈ Metric.ball x₀ r := by
      intro t ht x3 hx3
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦ ?_)
        (by dsimp [δ]; linarith)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have ht' : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa [t₀] using ht'.le
      · have hj1 : ‖x3.ofLp j - x3₀.ofLp j‖ ≤ ‖x3 - x3₀‖ := PiLp.norm_apply_le (x3 - x3₀) j
        have hj2 : ‖x3 - x3₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx3
        simpa [x3₀] using (hj1.trans_lt hj2).le
    have hzero_all : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ c : Fin 4, ∀ᵐ x3 ∂volume,
        x3 ∈ Metric.ball x3₀ δ → MeasureTheory.posFreqEvolution 3 m t (ψ₀ c) x3 = 0 :=
      fun t ht c ↦ by
        filter_upwards [hevol t c] with x3 hx3 hmem
        have hzeroE : E (Fin.cons t x3.ofLp) u = 0 := hvan _ (hball_sub t ht x3 hmem)
        have hzero_c : (E (Fin.cons t x3.ofLp) u).ofLp c = 0 := by
          simpa using congrArg (fun z : EuclideanSpace ℂ (Fin 4) ↦ z.ofLp c) hzeroE
        rw [← hx3, hzero_c]
    have hzero : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ᵐ x3 ∂volume,
        x3 ∈ Metric.ball x3₀ δ → ∀ c : Fin 4, MeasureTheory.posFreqEvolution 3 m t (ψ₀ c) x3 = 0 :=
      fun t ht ↦ (ae_all_iff.mpr (hzero_all t ht)).mono fun x3 hx3 hmem c ↦ hx3 c hmem
    exact hψ₀ (eq_zero_of_negEnergyDiracEvolution_ae_zero_on_open Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hδ) (by linarith) hzero)
  obtain ⟨x₁, hx₁_ball, hx₁_ne⟩ := hex_ne
  have hEu_cont : Continuous fun x : Fin 4 → ℝ ↦ E x u :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 4)) u).continuous.comp E.continuous
  let W : Set (Fin 4 → ℝ) := Metric.ball x₀ r ∩ {x : Fin 4 → ℝ | E x u ≠ 0}
  have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_ne.preimage hEu_cont)
  have hW_ne : W.Nonempty := ⟨x₁, hx₁_ball, hx₁_ne⟩
  obtain ⟨x, ⟨hx_ball, hx_ne⟩, hsurj⟩ := hdense_surj.inter_open_nonempty W hW_open hW_ne
  exact ⟨x, hx_ball, localCorrelationMapOfEval_apply_ne_zero_of_surjective E hsurj hx_ne⟩

private lemma coeFn_fourierInv_toLp_Euc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑((Lp.fourierTransformₗᵢ E ℂ).symm (hf₂.toLp f)) =ᵐ[volume] 𝓕⁻ f := by
  change ⇑(𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

private def gaussTest3D (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ := (Real.exp (-‖ξ‖ ^ 2) : ℂ)

private lemma continuous_gaussTest3D : Continuous gaussTest3D := by
  rw [show gaussTest3D = fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖ξ‖ ^ 2) : ℂ) from rfl]
  fun_prop

private lemma integrable_gaussTest3D : Integrable gaussTest3D volume := by
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 3)) (b := (1 : ℂ)) (by simp) 0 0
  refine h0.congr (Eventually.of_forall fun ξ ↦ ?_)
  simp [gaussTest3D, Complex.ofReal_exp]

private lemma memLp_gaussTest3D : MemLp gaussTest3D 2 volume := by
  have hb_re : 0 < (2 : ℂ).re := by simp
  have h2 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 3)) (b := (2 : ℂ)) hb_re 0 0
  refine (memLp_two_iff_integrable_sq_norm continuous_gaussTest3D.aestronglyMeasurable).mpr
    (h2.norm.congr (Eventually.of_forall fun ξ ↦ ?_))
  simp only [gaussTest3D, zero_mul, add_zero, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 1
  rw [show -(2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-(2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  ring

private def gaussTest3DLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  memLp_gaussTest3D.toLp gaussTest3D

private lemma gaussTest3DLp_ne_zero : gaussTest3DLp ≠ 0 := by
  intro h0
  rw [gaussTest3DLp] at h0
  have hae : gaussTest3D =ᵐ[volume] 0 :=
    memLp_gaussTest3D.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume)
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne'
  have hnot : ∃ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, gaussTest3D ξ = 0 := by
    by_contra hnone
    push Not at hnone
    exact hball (measure_mono_null (fun _ h ↦ hnone _ h) (ae_iff.mp hae))
  obtain ⟨ξ, _, hξ⟩ := hnot
  exact (Real.exp_pos _).ne' (Complex.ofReal_eq_zero.mp hξ)

private def gaussEvolFreq3D (m t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (MeasureTheory.relativisticDispersion 3 m ξ : ℂ) * (t : ℂ)) *
    gaussTest3D ξ

private lemma norm_gaussEvolFreq3D (m t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖gaussEvolFreq3D m t ξ‖ = ‖gaussTest3D ξ‖ := by
  rw [gaussEvolFreq3D, norm_mul]
  have hnorm1 : ‖Complex.exp
      (Complex.I * (MeasureTheory.relativisticDispersion 3 m ξ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (Complex.I * (MeasureTheory.relativisticDispersion 3 m ξ : ℂ) * (t : ℂ)).re = 0 := by
      simp [mul_assoc]
    rw [hre, Real.exp_zero]
  rw [hnorm1, one_mul]

private lemma continuous_gaussEvolFreq3D (m t : ℝ) : Continuous (gaussEvolFreq3D m t) := by
  have := MeasureTheory.continuous_relativisticDispersion 3 m
  rw [show gaussEvolFreq3D m t = fun ξ ↦ Complex.exp
    (Complex.I * (MeasureTheory.relativisticDispersion 3 m ξ : ℂ) * (t : ℂ)) *
      gaussTest3D ξ from rfl]
  exact (Complex.continuous_exp.comp (((continuous_const.mul
    (Complex.continuous_ofReal.comp this)).mul continuous_const))).mul continuous_gaussTest3D

private lemma integrable_gaussEvolFreq3D (m t : ℝ) : Integrable (gaussEvolFreq3D m t) volume :=
  integrable_gaussTest3D.norm.mono' (continuous_gaussEvolFreq3D m t).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ (norm_gaussEvolFreq3D m t ξ).le)

private lemma memLp_gaussEvolFreq3D (m t : ℝ) : MemLp (gaussEvolFreq3D m t) 2 volume :=
  memLp_gaussTest3D.norm.mono' (continuous_gaussEvolFreq3D m t).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ (norm_gaussEvolFreq3D m t ξ).le)

private def gaussEvol3D (m t : ℝ) (x3 : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  𝓕⁻ (gaussEvolFreq3D m t) x3

private lemma continuous_gaussEvol3D (m : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ gaussEvol3D m p.1 p.2) := by
  simp only [gaussEvol3D, Real.fourierInv_eq']
  refine continuous_of_dominated
    (F := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp ((↑(2 * Real.pi * ⟪ξ, p.2⟫_ℝ) * Complex.I)) • gaussEvolFreq3D m p.1 ξ)
    (bound := fun ξ ↦ ‖gaussTest3D ξ‖) ?_ ?_ integrable_gaussTest3D.norm ?_
  · intro p
    have h1 : Continuous fun ξ ↦
        Complex.exp ((↑(2 * Real.pi * ⟪ξ, p.2⟫_ℝ) * Complex.I)) •
          gaussEvolFreq3D m p.1 ξ := by
      have hphase : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp ((↑(2 * Real.pi * ⟪ξ, p.2⟫_ℝ) * Complex.I)) := by fun_prop
      exact hphase.smul (continuous_gaussEvolFreq3D m p.1)
    exact h1.aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [smul_eq_mul, norm_mul, norm_gaussEvolFreq3D]
    have hnorm1 : ‖Complex.exp (↑(2 * Real.pi * ⟪ξ, p.2⟫_ℝ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hnorm1, one_mul]
  · refine Eventually.of_forall fun ξ ↦ ?_
    have := MeasureTheory.continuous_relativisticDispersion 3 m
    have hphase : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp ((↑(2 * Real.pi * ⟪ξ, p.2⟫_ℝ) * Complex.I)) := by fun_prop
    have hevol : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        gaussEvolFreq3D m p.1 ξ := by
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ gaussEvolFreq3D m p.1 ξ) = fun p ↦
        Complex.exp (Complex.I * (MeasureTheory.relativisticDispersion 3 m ξ : ℂ) * (p.1 : ℂ)) *
          gaussTest3D ξ from rfl]
      fun_prop
    exact hphase.smul hevol

private lemma gaussEvol3D_ae_eq_posFreqEvolution (m t : ℝ) :
    (fun x3 : EuclideanSpace ℝ (Fin 3) ↦ gaussEvol3D m t x3) =ᵐ[volume]
      MeasureTheory.posFreqEvolution 3 m t gaussTest3DLp := by
  have hmul : MeasureTheory.posFreqMultiplier 3 m t gaussTest3DLp =
      (memLp_gaussEvolFreq3D m t).toLp (gaussEvolFreq3D m t) := by
    apply Lp.ext
    filter_upwards [MeasureTheory.coeFn_posFreqMultiplier 3 m t gaussTest3DLp,
      memLp_gaussTest3D.coeFn_toLp, (memLp_gaussEvolFreq3D m t).coeFn_toLp] with ξ h1 h2 h3
    rw [h1, gaussTest3DLp, h2, h3, gaussEvolFreq3D]
  rw [MeasureTheory.posFreqEvolution_def, hmul]
  exact (coeFn_fourierInv_toLp_Euc (integrable_gaussEvolFreq3D m t)
    (memLp_gaussEvolFreq3D m t)).symm

private lemma continuous_prod_eval_aux (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ f p.1 p.2)) :
    Continuous (fun x : Fin 4 → ℝ ↦ f (x 0) (WithLp.toLp 2 (fun j : Fin 3 ↦ x j.succ))) := by
  have h1 : Continuous fun x : Fin 4 → ℝ ↦
      (x 0, (WithLp.toLp 2 (fun j : Fin 3 ↦ x j.succ) : EuclideanSpace ℝ (Fin 3))) :=
    (continuous_apply 0).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_apply j.succ))
  exact hf.comp h1

private def gaussEvolCMap (m : ℝ) : C(Fin 4 → ℝ, ℂ) :=
  ⟨fun x ↦ gaussEvol3D m (x 0) (WithLp.toLp 2 (fun j : Fin 3 ↦ x j.succ)),
    continuous_prod_eval_aux (gaussEvol3D m) (continuous_gaussEvol3D m)⟩

private lemma dense_gaussEvolCMap_ne_zero (m : ℝ) :
    Dense {x : Fin 4 → ℝ | gaussEvolCMap m x ≠ 0} := by
  rw [Metric.dense_iff]
  intro x₀ r hr
  by_contra hvan
  push Not at hvan
  have hvan' : ∀ z ∈ Metric.ball x₀ r, gaussEvolCMap m z = 0 := fun z hz ↦ by
    by_contra hne
    exact Set.notMem_empty z (hvan ▸ ⟨hz, hne⟩)
  let t₀ : ℝ := x₀ 0
  let x3₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j : Fin 3 ↦ x₀ j.succ)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := by positivity
  have hball_sub : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ x3 ∈ Metric.ball x3₀ δ,
      Fin.cons t x3.ofLp ∈ Metric.ball x₀ r := by
    intro t ht x3 hx3
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦ ?_)
      (by dsimp [δ]; linarith)
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have ht' : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa [t₀] using ht'.le
    · have hj1 : ‖x3.ofLp j - x3₀.ofLp j‖ ≤ ‖x3 - x3₀‖ := PiLp.norm_apply_le (x3 - x3₀) j
      have hj2 : ‖x3 - x3₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx3
      simpa [x3₀] using (hj1.trans_lt hj2).le
  have hzero : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ᵐ x3 ∂volume,
      x3 ∈ Metric.ball x3₀ δ → MeasureTheory.posFreqEvolution 3 m t gaussTest3DLp x3 = 0 :=
    fun t ht ↦ by
      filter_upwards [gaussEvol3D_ae_eq_posFreqEvolution m t] with x3 hx3 hmem
      have hfx : gaussEvolCMap m (Fin.cons t x3.ofLp) = 0 := hvan' _ (hball_sub t ht x3 hmem)
      have hft : gaussEvol3D m t x3 = 0 := by simpa [gaussEvolCMap] using hfx
      rw [← hx3, hft]
  exact gaussTest3DLp_ne_zero (MeasureTheory.eq_zero_of_posFreqEvolution_ae_zero_on_open
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ) (by linarith) hzero)

private def lpProj4 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 (fun j : Fin 4 ↦ w j)
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c u ↦ by ext j; simp }
    1 fun w ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun j : Fin 4 ↦ w j)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum_w : Summable fun k : ℕ ↦ ‖w k‖ ^ 2 := by
          simpa using (lp.memℓp w).summable (by norm_num)
        have hle_sum : (∑ j : Fin 4, ‖w j‖ ^ 2) ≤ ∑' k : ℕ, ‖w k‖ ^ 2 := by
          calc (∑ j : Fin 4, ‖w j‖ ^ 2)
              = ∑ k ∈ Finset.range 4, ‖w k‖ ^ 2 := by
                  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖w k‖ ^ 2)]
            _ ≤ ∑' k : ℕ, ‖w k‖ ^ 2 :=
                hsum_w.sum_le_tsum (Finset.range 4) (fun _ _ ↦ sq_nonneg _)
        have hnorm_lp : ‖w‖ ^ 2 = ∑' k : ℕ, ‖w k‖ ^ 2 := by
          simpa using (lp.norm_rpow_eq_tsum (by norm_num) w)
        simpa [hnorm_lp, Real.norm_eq_abs, sq_abs] using hle_sum
      exact le_of_sq_le_sq hsq (norm_nonneg w)

private lemma lpProj4_apply (w : lp (fun _ : ℕ ↦ ℂ) 2) (j : Fin 4) :
    (lpProj4 w).ofLp j = w j := rfl

/-- Infinite-dimensional non-vacuity witness for **Corollary 5.1**: on the infinite-dimensional
separable Hilbert space `ℓ²(ℕ, ℂ)`, for any `m : ℝ` there exist a continuous spinor evaluation map
`E` with dense full range onto `ℂ⁴` and a nonzero state `u : ℓ²(ℕ, ℂ)` evolving via a nonzero
$L^2(\mathbb{R}^3, \mathbb{C}^4)$ negative-energy `posFreqEvolution`, so
`cor_minkowski_continuum_delocalized` yields `IsDelocalized (localCorrelationCFSOfEval E volume) u`.
-/
theorem exists_minkowski_l2_negEnergy_delocalized_witness (m : ℝ) :
    let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
      lp.separableSpace (by norm_num)
    ∃ (E : C(Fin 4 → ℝ, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 4)))
      (u : lp (fun _ : ℕ ↦ ℂ) 2)
      (ψ₀ : Fin 4 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
      u ≠ 0 ∧ ψ₀ ≠ 0 ∧
      Dense {x : Fin 4 → ℝ | LinearMap.range (E x).toLinearMap = ⊤} ∧
      (∀ t : ℝ, ∀ b : Fin 4,
        (fun x3 : EuclideanSpace ℝ (Fin 3) ↦ (E (Fin.cons t x3.ofLp) u).ofLp b) =ᵐ[volume]
          MeasureTheory.posFreqEvolution 3 m t (ψ₀ b)) ∧
      IsDelocalized (localCorrelationCFSOfEval E volume) u := by
  intro instSep
  let E : C(Fin 4 → ℝ, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin 4)) :=
    ⟨fun x ↦ gaussEvolCMap m x • lpProj4, (gaussEvolCMap m).continuous.smul continuous_const⟩
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let ψ₀ : Fin 4 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    fun b ↦ if b = 0 then gaussTest3DLp else 0
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w 0) h0
    simp [u] at h1
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ gaussTest3DLp_ne_zero (by simpa [ψ₀] using congrFun h0 0)
  have hdense_surj : Dense {x : Fin 4 → ℝ | LinearMap.range (E x).toLinearMap = ⊤} := by
    refine (dense_gaussEvolCMap_ne_zero m).mono fun x hx ↦ ?_
    change LinearMap.range (E x).toLinearMap = ⊤
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨∑ j : Fin 4, ((gaussEvolCMap m x)⁻¹ * y.ofLp j) • lp.single 2 (j : ℕ) (1 : ℂ), ?_⟩
    ext k
    change (gaussEvolCMap m x) * (lpProj4 (∑ j : Fin 4,
      ((gaussEvolCMap m x)⁻¹ * y.ofLp j) • lp.single 2 (j : ℕ) (1 : ℂ))).ofLp k = y.ofLp k
    rw [lpProj4_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply,
      Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hevol : ∀ t : ℝ, ∀ b : Fin 4,
      (fun x3 : EuclideanSpace ℝ (Fin 3) ↦ (E (Fin.cons t x3.ofLp) u).ofLp b) =ᵐ[volume]
        MeasureTheory.posFreqEvolution 3 m t (ψ₀ b) := fun t b ↦ by
    have hpt : ∀ x3 : EuclideanSpace ℝ (Fin 3), (E (Fin.cons t x3.ofLp) u).ofLp b =
        gaussEvolCMap m (Fin.cons t x3.ofLp) * u b := fun _ ↦ rfl
    simp_rw [hpt]
    by_cases hb : b = 0
    · subst hb
      filter_upwards [gaussEvol3D_ae_eq_posFreqEvolution m t] with x3 hx3
      have hu0 : u (0 : ℕ) = 1 := by simp [u]
      simpa [gaussEvolCMap, hu0, ψ₀] using hx3
    · have hu_b : u (b : ℕ) = 0 := by simp [u, Fin.val_eq_zero_iff, hb]
      have hψ_b : ψ₀ b = 0 := by simp [ψ₀, hb]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with x3 hx3
      rw [hu_b, mul_zero, hψ_b, MeasureTheory.posFreqEvolution_def, map_zero, map_zero]
      exact hx3.symm
  exact ⟨E, u, ψ₀, hu_ne, hψ₀_ne, hdense_surj, hevol,
    cor_minkowski_continuum_delocalized E volume hdense_surj hψ₀_ne hevol⟩

/-- Non-vacuity witness for **Corollary 5.1**: on the 4-state negative-energy Minkowski Dirac sea
of Section 4 (`m > 0`) equipped with Lebesgue measure, every nonzero state
`u : EuclideanSpace ℂ (Fin 4)` is delocalized (`IsDelocalized (localCorrelationCFS ... volume) u`),
and `localCorrelationMap` takes values in $\mathcal{F}_2^{\mathrm{reg}}$ everywhere on `ℝ^{1,3}`. -/
theorem exists_minkowski_diracSea_all_delocalized_witness {m : ℝ} (hm : 0 < m) :
    ∃ φ : Fin 4 → C(Fin 4 → ℝ, Fin 4 → ℂ),
      (∀ i : Fin 4, IsDiracSolution m (fun x ↦ φ i x)) ∧
      (∀ x : Fin 4 → ℝ, localCorrelationMap (waveFunctionMap φ) x ∈
        cfsRegularSet (EuclideanSpace ℂ (Fin 4)) 2) ∧
      (∀ u : EuclideanSpace ℂ (Fin 4), u ≠ 0 →
        IsDelocalized (localCorrelationCFS (waveFunctionMap φ) volume) u) := by
  let k0 : Fin 3 → ℝ := 0
  let k1 : Fin 3 → ℝ := ![0, 0, m]
  let E0 : ℝ := Real.sqrt (m ^ 2 + ∑ j : Fin 3, k0 j ^ 2)
  let E1 : ℝ := Real.sqrt (m ^ 2 + ∑ j : Fin 3, k1 j ^ 2)
  have hE0 : E0 = m := by simp [E0, k0, Real.sqrt_sq hm.le]
  have hE1_gt : m < E1 := by
    have hsum : ∑ j : Fin 3, k1 j ^ 2 = m ^ 2 := by rw [Fin.sum_univ_three]; simp [k1]
    have hsq : m ^ 2 < m ^ 2 + ∑ j : Fin 3, k1 j ^ 2 :=
      lt_add_of_pos_right _ (by rw [hsum]; exact sq_pos_of_pos hm)
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ < Real.sqrt (m ^ 2 + ∑ j : Fin 3, k1 j ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg m) hsq
  let k4_1 : Fin 4 → ℝ := Fin.cons (-E1) k1
  let P1 : Matrix (Fin 4) (Fin 4) ℂ :=
    Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) + (m : ℂ) • 1
  let w : Fin 4 → (Fin 4 → ℂ) :=
    ![![0, 0, 1, 0], ![0, 0, 0, 1], P1 *ᵥ ![1, 0, 0, 0], P1 *ᵥ ![0, 1, 0, 0]]
  have hgamma0_ham : ∀ E : ℝ, ∀ k : Fin 3 → ℝ,
      Dirac.gamma 0 * (Dirac.diracHamiltonian m k + (E : ℂ) • 1) =
        -(Dirac.feynmanSlash (fun μ ↦ ((Fin.cons (-E) k : Fin 4 → ℝ) μ : ℂ)) - (m : ℂ) • 1) := by
    intro E k
    rw [Dirac.diracHamiltonian_def, mul_add, ← mul_assoc,
      show Dirac.gamma 0 * Dirac.gamma 0 = 1 by simpa [sq] using Dirac.gamma_zero_sq,
      one_mul, mul_smul_comm, mul_one, Dirac.feynmanSlash_def, Dirac.feynmanSlashCov_def,
      Fin.sum_univ_three, Fin.sum_univ_four]
    ext a b
    simp only [Dirac.lowerIndex_apply, Fin.cons_zero, Fin.isValue,
      Dirac.minkowskiSign_zero, Dirac.minkowskiSign_one, Dirac.minkowskiSign_two,
      Dirac.minkowskiSign_three, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hc : (Fin.cons (-E) k : Fin 4 → ℝ) 1 = k 0 ∧
        (Fin.cons (-E) k : Fin 4 → ℝ) 2 = k 1 ∧
        (Fin.cons (-E) k : Fin 4 → ℝ) 3 = k 2 := ⟨rfl, rfl, rfl⟩
    rw [hc.1, hc.2.1, hc.2.2]; push_cast; ring
  have hw_eig : ∀ i : Fin 4,
      Dirac.diracHamiltonian m (if i = 0 ∨ i = 1 then k0 else k1) *ᵥ w i =
        ((-Real.sqrt (m ^ 2 + ∑ j : Fin 3,
          (if i = 0 ∨ i = 1 then k0 else k1) j ^ 2) : ℝ) : ℂ) • w i := by
    have hP1_sq : (Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) - (m : ℂ) • 1) * P1 = 0 := by
      rw [show (Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) - (m : ℂ) • 1) * P1 =
          Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) ^ 2 - ((m ^ 2 : ℝ) : ℂ) • 1 by
        dsimp [P1]; ext a b; simp [Matrix.sub_mul, Matrix.mul_add, sq]; ring, Dirac.feynmanSlash_sq]
      have hsq : Dirac.minkowskiCovSq (fun μ ↦ (k4_1 μ : ℂ)) = ((m ^ 2 : ℝ) : ℂ) := by
        rw [Dirac.minkowskiCovSq_def, Dirac.minkowskiCovInner_def]
        have hk : k4_1 0 = -E1 ∧ k4_1 1 = 0 ∧ k4_1 2 = 0 ∧ k4_1 3 = m := ⟨rfl, rfl, rfl, rfl⟩
        rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
        have hE1_sq : E1 ^ 2 = m ^ 2 + m ^ 2 := by
          dsimp [E1]; rw [Real.sq_sqrt (by positivity)]; simp [k1, Fin.sum_univ_three]
        have hE1_sqC : (E1 : ℂ) ^ 2 = ((m ^ 2 + m ^ 2 : ℝ) : ℂ) := by exact_mod_cast hE1_sq
        push_cast at hE1_sqC ⊢; linear_combination hE1_sqC
      rw [hsq, Complex.ofReal_pow, sub_self]
    have hham_of_P1 (u₀ : Fin 4 → ℂ) :
        Dirac.diracHamiltonian m k1 *ᵥ (P1 *ᵥ u₀) = ((-E1 : ℝ) : ℂ) • (P1 *ᵥ u₀) := by
      have h0 : -(Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) - (m : ℂ) • 1) *ᵥ (P1 *ᵥ u₀) = 0 := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, hP1_sq, Matrix.zero_mulVec, neg_zero]
      rw [← hgamma0_ham E1 k1, ← Matrix.mulVec_mulVec] at h0
      have h1 := congrArg (fun v ↦ Dirac.gamma 0 *ᵥ v) h0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        show Dirac.gamma 0 * Dirac.gamma 0 = 1 by simpa [sq] using Dirac.gamma_zero_sq,
        Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      exact eq_neg_of_add_eq_zero_left h1 |>.trans (by simp [neg_smul])
    have hham0 : Dirac.diracHamiltonian m k0 = (m : ℂ) • Dirac.gamma 0 := by
      rw [Dirac.diracHamiltonian_def]; simp [k0]
    have hdiag (v : Fin 4 → ℂ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
        Dirac.diracHamiltonian m k0 *ᵥ v = ((-E0 : ℝ) : ℂ) • v := by
      rw [hham0, hE0, Matrix.smul_mulVec, Dirac.gamma_zero_eq_diagonal]
      ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, hv0, hv1]
    intro i; fin_cases i
    · exact hdiag _ rfl rfl
    · exact hdiag _ rfl rfl
    · exact hham_of_P1 ![1, 0, 0, 0]
    · exact hham_of_P1 ![0, 1, 0, 0]
  let φ_fn : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun i ↦
    negEnergyPlaneWave m (if i = 0 ∨ i = 1 then k0 else k1) (w i)
  have hsol : ∀ i : Fin 4, IsDiracSolution m (φ_fn i) := fun i ↦
    isDiracSolution_negEnergyPlaneWave m _ (hw_eig i)
  let φ : Fin 4 → C(Fin 4 → ℝ, Fin 4 → ℂ) :=
    fun i ↦ ⟨φ_fn i, ((isDiracSolution_def m _).mp (hsol i)).1.continuous⟩
  have hlin_indep : ∀ x : Fin 4 → ℝ,
      Function.Injective (spinorEvalCLM (waveFunctionMap φ) x).toLinearMap := fun x ↦ by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    let T := spinorEvalCLM (waveFunctionMap φ) x
    have hTu0 : ∑ i : Fin 4, u i • φ i x = 0 := by
      have h0 : T u = 0 := LinearMap.mem_ker.mp hu
      have h1 := congrArg WithLp.ofLp h0
      simpa [T, spinorEvalCLM_apply, waveFunctionMap_apply] using h1
    let c : Fin 4 → ℂ := fun i ↦
      Complex.exp (-Complex.I * ((Dirac.minkowskiInnerReal (Fin.cons
        (-Real.sqrt (m ^ 2 + ∑ j : Fin 3,
          (if i = 0 ∨ i = 1 then k0 else k1) j ^ 2))
        (if i = 0 ∨ i = 1 then k0 else k1)) x : ℝ) : ℂ))
    have hc_ne : ∀ i : Fin 4, c i ≠ 0 := fun i ↦ Complex.exp_ne_zero _
    have hsum_w : ∑ i : Fin 4, (u i * c i) • w i = 0 := by
      simpa [φ, φ_fn, negEnergyPlaneWave_def, c, smul_smul] using hTu0
    have hg0_neg (v : Fin 4 → ℂ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
        (1 + Dirac.gamma 0) *ᵥ v = 0 := by
      have hv : Dirac.gamma 0 *ᵥ v = -v := by
        rw [Dirac.gamma_zero_eq_diagonal]
        ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, hv0, hv1]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hv, add_neg_cancel]
    have h1g_slash : (1 + Dirac.gamma 0) * P1 =
        ((m - E1 : ℝ) : ℂ) • (1 + Dirac.gamma 0) +
          (m : ℂ) • (Dirac.gamma 3 * (Dirac.gamma 0 - 1)) := by
      have hslash_eq : Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) =
          ((-E1 : ℝ) : ℂ) • Dirac.gamma 0 - (m : ℂ) • Dirac.gamma 3 := by
        rw [Dirac.feynmanSlash_def, Dirac.feynmanSlashCov_def, Fin.sum_univ_four]
        dsimp only [k4_1, k1]
        simp only [Dirac.lowerIndex_apply, Fin.cons_zero, Dirac.minkowskiSign_zero,
          Dirac.minkowskiSign_one, Dirac.minkowskiSign_two, Dirac.minkowskiSign_three]
        simp [sub_eq_add_neg, neg_smul]
      have h03 : Dirac.gamma 0 * Dirac.gamma 3 = -(Dirac.gamma 3 * Dirac.gamma 0) := by
        have h := Dirac.gamma_mul_add_mul 0 3
        have heta : Dirac.minkowskiEta 0 3 = 0 := by rw [Dirac.minkowskiEta_def]; simp
        rw [heta, Complex.ofReal_zero, mul_zero, zero_smul] at h
        exact eq_neg_of_add_eq_zero_left h
      have hg0_sq : Dirac.gamma 0 * Dirac.gamma 0 = 1 := by simpa [sq] using Dirac.gamma_zero_sq
      dsimp [P1]; rw [hslash_eq]
      simp only [mul_add, mul_sub, add_mul, one_mul, mul_one, mul_smul_comm, hg0_sq, h03]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_sub]
      ring
    have hg0_proj (e : Fin 4 → ℂ) (he2 : e 2 = 0) (he3 : e 3 = 0) :
        (1 + Dirac.gamma 0) *ᵥ (P1 *ᵥ e) = ((2 * (m - E1) : ℝ) : ℂ) • e := by
      have he_eig : Dirac.gamma 0 *ᵥ e = e := by
        rw [Dirac.gamma_zero_eq_diagonal]
        ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, he2, he3]
      have he_sub : (Dirac.gamma 0 - 1) *ᵥ e = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, he_eig, sub_self]
      have he_add : (1 + Dirac.gamma 0) *ᵥ e = (2 : ℂ) • e := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, he_eig, two_smul]
      rw [Matrix.mulVec_mulVec, h1g_slash, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, he_sub, Matrix.mulVec_zero, smul_zero,
        add_zero, he_add, smul_smul]
      congr 1; push_cast; ring
    have hg0_w0 : (1 + Dirac.gamma 0) *ᵥ w 0 = 0 := hg0_neg _ rfl rfl
    have hg0_w1 : (1 + Dirac.gamma 0) *ᵥ w 1 = 0 := hg0_neg _ rfl rfl
    have hg0_w2 : (1 + Dirac.gamma 0) *ᵥ w 2 = ((2 * (m - E1) : ℝ) : ℂ) • ![1, 0, 0, 0] :=
      hg0_proj _ rfl rfl
    have hg0_w3 : (1 + Dirac.gamma 0) *ᵥ w 3 = ((2 * (m - E1) : ℝ) : ℂ) • ![0, 1, 0, 0] :=
      hg0_proj _ rfl rfl
    have hproj := congrArg (fun v ↦ (1 + Dirac.gamma 0) *ᵥ v) hsum_w
    rw [Matrix.mulVec_zero, Fin.sum_univ_four, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hg0_w0, hg0_w1, hg0_w2, hg0_w3, smul_zero, smul_zero, zero_add,
      zero_add] at hproj
    have hmE : ((2 * (m - E1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hE1_gt.ne))
    have hu2c : u 2 * c 2 = 0 :=
      (mul_eq_zero.mp (by simpa using congrFun hproj 0)).resolve_right hmE
    have hu3c : u 3 * c 3 = 0 :=
      (mul_eq_zero.mp (by simpa using congrFun hproj 1)).resolve_right hmE
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hu2c).resolve_right (hc_ne 2)
    have hu3 : u 3 = 0 := (mul_eq_zero.mp hu3c).resolve_right (hc_ne 3)
    rw [Fin.sum_univ_four, hu2, hu3, zero_mul, zero_mul, zero_smul, zero_smul, add_zero,
      add_zero] at hsum_w
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by simpa [w] using congrFun hsum_w 2)).resolve_right
      (hc_ne 0)
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by simpa [w] using congrFun hsum_w 3)).resolve_right
      (hc_ne 1)
    ext i; fin_cases i <;> simp [hu0, hu1, hu2, hu3]
  have hbij : ∀ x : Fin 4 → ℝ,
      Function.Bijective (spinorEvalCLM (waveFunctionMap φ) x).toLinearMap := fun x ↦
    ⟨hlin_indep x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
      (hlin_indep x)⟩
  refine ⟨φ, hsol, fun x ↦ ?_, fun u hu ↦ ?_⟩
  · let eT : EuclideanSpace ℂ (Fin 4) ≃L[ℂ] EuclideanSpace ℂ (Fin 4) :=
      (LinearEquiv.ofBijective (spinorEvalCLM (waveFunctionMap φ) x).toLinearMap
        (hbij x)).toContinuousLinearEquiv
    have hFR0 : gamma0CLM.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
    have hmem := (mem_cfsOperatorSet_iff _ 2 _).mp
      (localCorrelationMap_mem_cfsOperatorSet (waveFunctionMap φ) x)
    rw [mem_cfsRegularSet_iff]
    refine ⟨hmem.1, hmem.2.1, ?_, ?_⟩
    · rw [localCorrelationMap_def, ContinuousLinearMap.posEigenvalueCount_neg]
      exact (ContinuousLinearMap.negEigenvalueCount_adjoint_comp_eq isSelfAdjoint_gamma0CLM hFR0
        eT).trans negEigenvalueCount_gamma0CLM
    · rw [localCorrelationMap_def, ContinuousLinearMap.negEigenvalueCount_neg]
      exact (ContinuousLinearMap.posEigenvalueCount_adjoint_comp_eq isSelfAdjoint_gamma0CLM hFR0
        eT).trans posEigenvalueCount_gamma0CLM
  · refine isDelocalized_localCorrelationCFS_of_dense_nonzero (waveFunctionMap φ) volume ?_
    refine dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ subset_closure ?_)
    refine localCorrelationMap_apply_ne_zero_of_surjective (waveFunctionMap φ)
      (LinearMap.range_eq_top.mpr (hbij x).2) fun h0 ↦ hu ?_
    have hTu : spinorEvalCLM (waveFunctionMap φ) x u = 0 := by
      ext i; have := congrFun h0 i; simpa [spinorEvalCLM_apply] using this
    exact hlin_indep x (by simpa using hTu)

end ContinuumMinkowskiDelocalization

section PreferredReferenceFrames

/-- Number of delocalized vectors in an orthonormal basis `b` (`main.tex:1401-1403`). -/
def delocalizedBasisCount {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Fintype ι] {n : ℕ}
    (cfs : CausalFermionSystem H n) (b : OrthonormalBasis ι ℂ H) : ℕ :=
  (@Finset.filter ι (fun i : ι ↦ IsDelocalized cfs (b i)) (Classical.decPred _) Finset.univ).card

/-- A basis `b` is a **preferred basis** (`main.tex:1403`) if it maximizes the number of
delocalized basis vectors over all orthonormal bases indexed by `ι`. -/
def IsPreferredBasis {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Fintype ι] {n : ℕ}
    (cfs : CausalFermionSystem H n) (b : OrthonormalBasis ι ℂ H) : Prop :=
  ∀ b' : OrthonormalBasis ι ℂ H, delocalizedBasisCount cfs b' ≤ delocalizedBasisCount cfs b

/-- Every finite-dimensional Hilbert space admits a preferred orthonormal basis maximizing the
number of delocalized states (`main.tex:1403`). -/
theorem exists_preferredBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [FiniteDimensional ℂ H] {n : ℕ}
    (cfs : CausalFermionSystem H n) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H, IsPreferredBasis cfs b := by
  classical
  let S : Finset ℕ := (Finset.range (Module.finrank ℂ H + 1)).filter fun k ↦
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H, delocalizedBasisCount cfs b = k
  let b₀ := stdOrthonormalBasis ℂ H
  have hmem₀ : delocalizedBasisCount cfs b₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin _))),
    b₀, rfl⟩
  obtain ⟨kmax, hkmax_mem, hkmax_le⟩ :=
    Finset.exists_max_image S id ⟨delocalizedBasisCount cfs b₀, hmem₀⟩
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hkmax_mem).2
  refine ⟨b, fun b' ↦ ?_⟩
  have hmem' : delocalizedBasisCount cfs b' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin _))),
    b', rfl⟩
  exact (hkmax_le _ hmem').trans_eq hb.symm

/-- Background subspace $\mathcal{H}_B = \mathrm{span}\{u_i \mid u_i \text{ delocalized}\}$
(`main.tex:1405`). -/
def preferredBackgroundSubspace {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Fintype ι] {n : ℕ}
    (cfs : CausalFermionSystem H n) (b : OrthonormalBasis ι ℂ H) : Submodule ℂ H :=
  Submodule.span ℂ {u : H | ∃ i : ι, b i = u ∧ IsDelocalized cfs u}

/-- Non-background complement $\mathrm{span}\{u_i \mid \neg \text{IsDelocalized } u_i\}$
(`main.tex:1406-1408`). -/
def preferredNonBackgroundSubspace {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Fintype ι] {n : ℕ}
    (cfs : CausalFermionSystem H n) (b : OrthonormalBasis ι ℂ H) : Submodule ℂ H :=
  Submodule.span ℂ {u : H | ∃ i : ι, b i = u ∧ ¬ IsDelocalized cfs u}

/-- In finite dimension, `(preferredNonBackgroundSubspace cfs b, preferredBackgroundSubspace cfs b)`
forms an orthogonal split of `H` (`main.tex:1404-1408`). -/
theorem isOrthogonalSplit_preferred {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Fintype ι]
    {n : ℕ} (cfs : CausalFermionSystem H n) (b : OrthonormalBasis ι ℂ H) :
    IsOrthogonalSplit (preferredNonBackgroundSubspace cfs b)
      (preferredBackgroundSubspace cfs b) := by
  classical
  have horth := orthonormal_iff_ite.mp b.orthonormal
  refine ⟨fun u hu v hv ↦ ?_, ?_⟩
  · refine Submodule.span_induction (p := fun w _ ↦ ∀ z ∈ preferredBackgroundSubspace cfs b,
      ⟪w, z⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu v hv
    · rintro _ ⟨i, rfl, hni⟩ z hz
      refine Submodule.span_induction (p := fun w _ ↦ ⟪b i, w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl, hj⟩
        have hij : i ≠ j := fun h ↦ hni (h ▸ hj)
        simp [horth, hij]
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    · intro z _; exact inner_zero_left _
    · intro x y _ _ hx hy z hz; rw [inner_add_left, hx z hz, hy z hz, add_zero]
    · intro c x _ hx z hz; rw [inner_smul_left, hx z hz, mul_zero]
  · rw [eq_top_iff]; intro w _
    rw [← b.sum_repr' w]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hdel : IsDelocalized cfs (b i)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl, hdel⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl, hdel⟩)

/-- **Quasi-delocalized state** with respect to a laboratory region `U_L` and expansion factor `C`
(`main.tex:1412`): `U_L ⊆ M_u` and every spacetime region `U ⊇ U_L` localizing `u` has
`C * ρ(U_L) ≤ ρ(U)`. -/
def IsQuasiDelocalized {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U_L : Set (H →L[ℂ] H)) (C : ℝ≥0∞) (u : H) : Prop :=
  U_L ⊆ oneParticleSpacetime cfs u ∧
    ∀ U : Set (H →L[ℂ] H), U ⊆ cfs.spacetime → U_L ⊆ U → IsLocalizedIn cfs u U →
      C * cfs.measure U_L ≤ cfs.measure U

theorem isQuasiDelocalized_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U_L : Set (H →L[ℂ] H)) (C : ℝ≥0∞) (u : H) :
    IsQuasiDelocalized cfs U_L C u ↔
      U_L ⊆ oneParticleSpacetime cfs u ∧
        ∀ U : Set (H →L[ℂ] H), U ⊆ cfs.spacetime → U_L ⊆ U → IsLocalizedIn cfs u U →
          C * cfs.measure U_L ≤ cfs.measure U :=
  show IsQuasiDelocalized cfs U_L C u ↔ _ from by rw [IsQuasiDelocalized]

/-- Quasi-delocalized background subspace
$\mathcal{H}_B = \mathrm{span}\{u_i \mid u_i \text{ quasi-delocalized w.r.t. } \mathcal{U}_L\}$
(`main.tex:1417`). -/
def quasiBackgroundSubspace {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Fintype ι] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U_L : Set (H →L[ℂ] H)) (C : ℝ≥0∞)
    (b : OrthonormalBasis ι ℂ H) : Submodule ℂ H :=
  Submodule.span ℂ {u : H | ∃ i : ι, b i = u ∧ IsQuasiDelocalized cfs U_L C u}

/-- If `u` is delocalized (`M_u = M`) and `U_L ⊆ M` omits some point `x ∈ M` spacelike to every
point of `U_L`, then `u` is NOT localized in `U_L`, and every localizing region `U ⊇ U_L`
strictly contains `U_L` (`U_L ⊂ U`) (`main.tex:1412`). -/
theorem isLocalizedIn_ssubset_of_isDelocalized {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) {u : H} (hdel : IsDelocalized cfs u)
    {U_L : Set (H →L[ℂ] H)} (hsep : ∃ x ∈ cfs.spacetime, ∀ y ∈ U_L, IsSpacelike n x y) :
    ¬ IsLocalizedIn cfs u U_L ∧
      ∀ U : Set (H →L[ℂ] H), U_L ⊆ U → IsLocalizedIn cfs u U → U_L ⊂ U := by
  obtain ⟨x, hxM, hxs⟩ := hsep
  have hnot : ¬ IsLocalizedIn cfs u U_L := fun hloc ↦ by
    have hxMu : x ∈ oneParticleSpacetime cfs u := by rwa [(isDelocalized_iff cfs u).mp hdel]
    rw [isLocalizedIn_iff] at hloc
    obtain ⟨y, hyU, hysep⟩ := hloc.2 x hxMu
    exact ((isCausallySeparated_iff n x y).mp hysep) (hxs y hyU)
  refine ⟨hnot, fun U hsub hloc ↦ ?_⟩
  refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnot (heq ▸ hloc)⟩

end PreferredReferenceFrames

section MacroscopicSuperposition

/-- **Three-sector decomposition**
$\mathcal{H} = \mathcal{H}_P \oplus \mathcal{H}_E \oplus \mathcal{H}_B$ (`main.tex:1442-1445`) of
probe, Earth/macroscopic object, and background subsystems. -/
structure ProbeEarthBackgroundSplit {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux]
    (aux : AuxiliaryHilbertSpace H H_aux) where
  /-- Probe subsystem $(\mathcal{H}_P, \omega_P)$. -/
  probe : Subsystem aux
  /-- Macroscopic/Earth subsystem $(\mathcal{H}_E, \omega_E)$. -/
  earth : Subsystem aux
  /-- Background subsystem $(\mathcal{H}_B, \omega_B)$. -/
  background : Subsystem aux
  /-- $\mathcal{H}_P \perp \mathcal{H}_E$. -/
  ortho_PE : ∀ u ∈ probe.subspace, ∀ v ∈ earth.subspace, ⟪u, v⟫_ℂ = 0
  /-- $\mathcal{H}_P \perp \mathcal{H}_B$. -/
  ortho_PB : ∀ u ∈ probe.subspace, ∀ v ∈ background.subspace, ⟪u, v⟫_ℂ = 0
  /-- $\mathcal{H}_E \perp \mathcal{H}_B$. -/
  ortho_EB : ∀ u ∈ earth.subspace, ∀ v ∈ background.subspace, ⟪u, v⟫_ℂ = 0
  /-- Direct-sum decomposition
  $\mathcal{H}_P \oplus \mathcal{H}_E \oplus \mathcal{H}_B = \mathcal{H}$. -/
  sup_eq : probe.subspace ⊔ earth.subspace ⊔ background.subspace = aux.physicalSubspace

/-- Projection additivity $\Omega = \omega_P + \omega_E + \omega_B$ for a three-sector split
(`main.tex:1443-1445`). -/
theorem ProbeEarthBackgroundSplit.proj_add_eq {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux}
    (split : ProbeEarthBackgroundSplit aux) :
    split.probe.proj + split.earth.proj + split.background.proj = (totalSystem aux).proj := by
  have _ : CompleteSpace split.probe.subspace := split.probe.isClosed.completeSpace_coe
  have _ : CompleteSpace split.earth.subspace := split.earth.isClosed.completeSpace_coe
  have _ : CompleteSpace split.background.subspace := split.background.isClosed.completeSpace_coe
  have _ : CompleteSpace (totalSystem aux).subspace := (totalSystem aux).isClosed.completeSpace_coe
  have _ : split.probe.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : split.earth.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : split.background.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : (totalSystem aux).subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [Subsystem.proj_def, Subsystem.proj_def, Subsystem.proj_def, Subsystem.proj_def]
  ext1 w
  have hw : (totalSystem aux).subspace.starProjection w ∈
      split.probe.subspace ⊔ split.earth.subspace ⊔ split.background.subspace := by
    rw [split.sup_eq, ← totalSystem_subspace aux]
    exact Submodule.starProjection_apply_mem _ w
  obtain ⟨pe, hpe, b, hb, hpeb⟩ := Submodule.mem_sup.mp hw
  obtain ⟨p, hp, e, he, rfl⟩ := Submodule.mem_sup.mp hpe
  have hdiff : w - (p + e + b) ∈ aux.physicalSubspaceᗮ := by
    rw [hpeb, ← totalSystem_subspace aux]
    exact Submodule.sub_starProjection_mem_orthogonal (K := (totalSystem aux).subspace) w
  have hp_proj : split.probe.subspace.starProjection w = p := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hp ?_
    rw [Submodule.mem_orthogonal]; intro u hu
    have hdiff_u : ⟪u, w - (p + e + b)⟫_ℂ = 0 := hdiff u (split.probe.le_physical hu)
    have heu : ⟪u, e⟫_ℂ = 0 := split.ortho_PE u hu e he
    have hbu : ⟪u, b⟫_ℂ = 0 := split.ortho_PB u hu b hb
    have hid : ⟪u, w - p⟫_ℂ = ⟪u, w - (p + e + b)⟫_ℂ + ⟪u, e⟫_ℂ + ⟪u, b⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, inner_add_right, inner_add_right]; ring
    rw [hid, hdiff_u, heu, hbu, add_zero, add_zero]
  have he_proj : split.earth.subspace.starProjection w = e := by
    refine Submodule.eq_starProjection_of_mem_orthogonal he ?_
    rw [Submodule.mem_orthogonal]; intro v hv
    have hdiff_v : ⟪v, w - (p + e + b)⟫_ℂ = 0 := hdiff v (split.earth.le_physical hv)
    have hpv : ⟪v, p⟫_ℂ = 0 := by
      rw [← inner_conj_symm, split.ortho_PE p hp v hv, map_zero]
    have hbv : ⟪v, b⟫_ℂ = 0 := split.ortho_EB v hv b hb
    have hid : ⟪v, w - e⟫_ℂ = ⟪v, w - (p + e + b)⟫_ℂ + ⟪v, p⟫_ℂ + ⟪v, b⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, inner_add_right, inner_add_right]; ring
    rw [hid, hdiff_v, hpv, hbv, add_zero, add_zero]
  have hb_proj : split.background.subspace.starProjection w = b := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hb ?_
    rw [Submodule.mem_orthogonal]; intro z hz
    have hdiff_z : ⟪z, w - (p + e + b)⟫_ℂ = 0 := hdiff z (split.background.le_physical hz)
    have hpz : ⟪z, p⟫_ℂ = 0 := by
      rw [← inner_conj_symm, split.ortho_PB p hp z hz, map_zero]
    have hez : ⟪z, e⟫_ℂ = 0 := by
      rw [← inner_conj_symm, split.ortho_EB e he z hz, map_zero]
    have hid : ⟪z, w - b⟫_ℂ = ⟪z, w - (p + e + b)⟫_ℂ + ⟪z, p⟫_ℂ + ⟪z, e⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, inner_add_right, inner_add_right]; ring
    rw [hid, hdiff_z, hpz, hez, add_zero, add_zero]
  rw [add_apply, add_apply, hp_proj, he_proj, hb_proj, hpeb]

/-- **No superposition of macroscopic causal structure** (`main.tex:1456-1458`, applying
`cor:fixcausalstructure`): for any two subsystem spacetimes `M_{S₁}` and `M_{S₂}` on `H` (e.g.,
`H_E ⊕ H_B`, `H_P ⊕ H_B`, `H_B`, or `H`), the causal relation and Lagrangian between any two points
`x, y ∈ M_{S₁} ∩ M_{S₂}` are invariant across the subsystem choice and identical to `M`. -/
theorem subsystemSpacetime_causal_invariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (S₁ S₂ : Submodule ℂ H) [S₁.HasOrthogonalProjection]
    [S₂.HasOrthogonalProjection] {x y : H →L[ℂ] H}
    (hx : x ∈ subsystemSpacetime n cfs S₁ ∩ subsystemSpacetime n cfs S₂)
    (hy : y ∈ subsystemSpacetime n cfs S₁ ∩ subsystemSpacetime n cfs S₂) :
    x ∈ cfs.spacetime ∧ y ∈ cfs.spacetime ∧
      (let x₁ : subsystemSpacetime n cfs S₁ := ⟨x, hx.1⟩
       let y₁ : subsystemSpacetime n cfs S₁ := ⟨y, hy.1⟩
       let x₂ : subsystemSpacetime n cfs S₂ := ⟨x, hx.2⟩
       let y₂ : subsystemSpacetime n cfs S₂ := ⟨y, hy.2⟩
       let x_m : cfs.spacetime := ⟨x, subsystemSpacetime_subset_spacetime n cfs S₁ hx.1⟩
       let y_m : cfs.spacetime := ⟨y, subsystemSpacetime_subset_spacetime n cfs S₁ hy.1⟩
       (IsSpacelike n (x₁ : H →L[ℂ] H) y₁ ↔ IsSpacelike n (x₂ : H →L[ℂ] H) y₂) ∧
       (IsSpacelike n (x₁ : H →L[ℂ] H) y₁ ↔ IsSpacelike n (x_m : H →L[ℂ] H) y_m) ∧
       (IsTimelike n (x₁ : H →L[ℂ] H) y₁ ↔ IsTimelike n (x₂ : H →L[ℂ] H) y₂) ∧
       (IsLightlike n (x₁ : H →L[ℂ] H) y₁ ↔ IsLightlike n (x₂ : H →L[ℂ] H) y₂) ∧
       causalLagrangian n (x₁ : H →L[ℂ] H) y₁ = causalLagrangian n (x₂ : H →L[ℂ] H) y₂) :=
  ⟨subsystemSpacetime_subset_spacetime n cfs S₁ hx.1,
    subsystemSpacetime_subset_spacetime n cfs S₁ hy.1, ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩⟩

/-- **Spatial superposition state** (`main.tex:1461-1466`): `u` is localized in `U₁ ∪ U₂` where
every point of `U₁` is spacelike separated from every point of `U₂`. -/
def IsSpatialSuperpositionState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U₁ U₂ : Set (H →L[ℂ] H)) (u : H) : Prop :=
  IsLocalizedIn cfs u (U₁ ∪ U₂) ∧ ∀ x ∈ U₁, ∀ y ∈ U₂, IsSpacelike n x y

theorem isSpatialSuperpositionState_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U₁ U₂ : Set (H →L[ℂ] H)) (u : H) :
    IsSpatialSuperpositionState cfs U₁ U₂ u ↔
      IsLocalizedIn cfs u (U₁ ∪ U₂) ∧ ∀ x ∈ U₁, ∀ y ∈ U₂, IsSpacelike n x y :=
  show IsSpatialSuperpositionState cfs U₁ U₂ u ↔ _ from by rw [IsSpatialSuperpositionState]

end MacroscopicSuperposition

end Papers.arxiv_2504_19272
