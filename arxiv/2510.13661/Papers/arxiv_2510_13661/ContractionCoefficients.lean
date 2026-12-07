module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2510_13661.DualityAndKKT
import Papers.arxiv_2510_13661.EITApproximation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Secret Local and Global Contraction Coefficients

Formalization of the contraction-coefficient theory in Emmanouil M. Athanasakos, Nicholas
Kalouptsidis, and Hariprasad Manjunath, *Local Information-Theoretic Security via Euclidean
Geometry* (`arXiv:2510.13661v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.standardLocalContractionCoeff`,
  `Papers.arxiv_2510_13661.standardLocalContractionCoeff_dtmGram_le_one`,
  `Papers.arxiv_2510_13661.genRayleigh_smul`,
  `Papers.arxiv_2510_13661.secretLocalContractionCoeff_eq_sSup_bounded`:
  standard local contraction coefficient, DTM contraction bound, scale invariance of the
  generalized Rayleigh quotient, and invariance under local threshold constraints.
- `Papers.arxiv_2510_13661.exists_principal_genEigenvector`,
  `Papers.arxiv_2510_13661.exists_principal_genEigenvector_mulVec`,
  `Papers.arxiv_2510_13661.isGreatest_genEigenvalues_secretLocalContractionCoeff`,
  `Papers.arxiv_2510_13661.secretLocalContractionCoeff_nonneg`:
  variational characterization of $\eta_{\mathrm{loc}}^{\mathrm{sec}}$ as the largest generalized
  eigenvalue of $(V, \Lambda)$ restricted to $\mathcal{S}^{\perp}$.
- `Papers.arxiv_2510_13661.isSDPDualFeasible_zero_secretLocalContractionCoeff`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_le_secretLocalContractionCoeff_mul`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_le_standardLocalContractionCoeff_mul`:
  dual-feasibility connection and leakage- and rate-based upper bounds on approximate local
  secrecy capacity.
- `Papers.arxiv_2510_13661.quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda`,
  `Papers.arxiv_2510_13661.eit_utility_le_secretLocalContractionCoeff_mul_leakage`,
  `Papers.arxiv_2510_13661.eit_utility_eq_of_principal_genEigenvector`,
  `Papers.arxiv_2510_13661.eitObjective_le_secretLocalContractionCoeff_mul_eitObjective`,
  `Papers.arxiv_2510_13661.eitObjective_le_secretLocalContractionCoeff_mul`,
  `Papers.arxiv_2510_13661.eitObjective_eq_of_principal_genEigenvector`:
  operational utility-to-leakage bounds and tightness on principal generalized eigenvectors.
- `Papers.arxiv_2510_13661.slic_achieved_ratio_eq`,
  `Papers.arxiv_2510_13661.slic_achieved_ratio_le_secretLocalContractionCoeff`,
  `Papers.arxiv_2510_13661.slic_achieved_ratio_leakage_dominant`,
  `Papers.arxiv_2510_13661.slic_achieved_ratio_rate_dominant`:
  exact achieved utility-to-leakage ratio from KKT stationarity and regime specializations.
- `Papers.arxiv_2510_13661.discreteKLDiv_le_chiSqDivFinite`,
  `Papers.arxiv_2510_13661.channelOutputPMF_le_inv_pMin_mul`,
  `Papers.arxiv_2510_13661.pMin_div_two_mul_chiSqDivFinite_le_discreteKLDiv`,
  `Papers.arxiv_2510_13661.bddAbove_secretGlobalContractionSet`,
  `Papers.arxiv_2510_13661.secretGlobalContractionCoeff_le`,
  `Papers.arxiv_2510_13661.secretLocalContractionCoeff_le_secretGlobalContractionCoeff`,
  `Papers.arxiv_2510_13661.secret_contraction_global_local_bounds`:
  non-asymptotic KL–$\chi^2$ comparison inequalities and two-sided bounds
  $\eta_{\mathrm{loc}}^{\mathrm{sec}} \le \eta_{\mathrm{glo}}^{\mathrm{sec}} \le
  \frac{2}{P_{\min}} \eta_{\mathrm{loc}}^{\mathrm{sec}}$.

## Source correspondence

- Section VII-A (`eq:eta_loc_standard`, `ath_SIC_EIT_v12.tex:1051-1054`) and Section VII-B
  Definition 2 (`def:secret_local_contraction_coefficient_final`, `ath_SIC_EIT_v12.tex:1062-1068`):
  `standardLocalContractionCoeff`, `standardLocalContractionCoeff_dtmGram_le_one`,
  `genRayleigh_smul`, `secretLocalContractionCoeff_eq_sSup_bounded`.
- Section VII-B Theorem 12 (`thm:char_eta_loc_sec_final`, `ath_SIC_EIT_v12.tex:1070-1079`),
  Remark 3 (`rem:clic_eta_connection`, `ath_SIC_EIT_v12.tex:1081-1086`), and Appendix J
  (`ath_SIC_EIT_v12.tex:1775-1804`):
  `exists_principal_genEigenvector`, `exists_principal_genEigenvector_mulVec`,
  `isGreatest_genEigenvalues_secretLocalContractionCoeff`,
  `approxLocalSecrecyCapacity_le_secretLocalContractionCoeff_mul`.
- Section VII-C Lemma 13 (`lem:eta_loc_sec_bound_final`, `ath_SIC_EIT_v12.tex:1091-1100`) and
  Appendix K (`ath_SIC_EIT_v12.tex:1807-1838`):
  `quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda`,
  `eit_utility_le_secretLocalContractionCoeff_mul_leakage`,
  `eit_utility_eq_of_principal_genEigenvector`,
  `eitObjective_le_secretLocalContractionCoeff_mul_eitObjective`,
  `eitObjective_eq_of_principal_genEigenvector`.
- Section VII-C Theorem 14 (`thm:slic_achieved_ratio_final`, `ath_SIC_EIT_v12.tex:1121-1142`) and
  Appendix L (`ath_SIC_EIT_v12.tex:1843-1865`):
  `slic_achieved_ratio_eq`, `slic_achieved_ratio_le_secretLocalContractionCoeff`,
  `slic_achieved_ratio_leakage_dominant`, `slic_achieved_ratio_rate_dominant`.
- Section VII-D (`eq:eta_glo_sec_definition_sec7_v2`, Lemma 15 `lem:glo_ge_loc_sec_final`,
  `ath_SIC_EIT_v12.tex:1147-1165`) and Appendix M (`ath_SIC_EIT_v12.tex:1867-1921`):
  `discreteKLDiv_le_chiSqDivFinite`, `pMin_div_two_mul_chiSqDivFinite_le_discreteKLDiv`,
  `secretGlobalContractionCoeff_le`,
  `secretLocalContractionCoeff_le_secretGlobalContractionCoeff`,
  `secret_contraction_global_local_bounds`.

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
regarding the minimization vs. maximization sense in Remark 3 (`rem:clic_eta_connection`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology
open Filter InformationTheory Matrix Set

namespace Papers.arxiv_2510_13661

/-! ### Private algebraic and geometric helpers -/

section Helpers

variable {X : Type*} [Fintype X]

private lemma dotProduct_self_nonneg (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff (v : X → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    have hx : v x * v x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp h x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hx
  · rintro rfl
    simp

private lemma dotProduct_self_pos_of_ne_zero {v : X → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg v) fun h ↦ hv ((dotProduct_self_eq_zero_iff v).mp h.symm)

private lemma smul_dotProduct_mulVec (A : Matrix X X ℝ) (c : ℝ) (v : X → ℝ) :
    (c • v) ⬝ᵥ (A *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq]
  ring

private lemma dotProduct_mulVec_comm_of_isHermitian {A : Matrix X X ℝ} (hA : A.IsHermitian)
    (v w : X → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

private lemma ofLp_dotProduct_self (u : EuclideanSpace ℝ X) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma toLp_norm_sq (v : X → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v :=
  (ofLp_dotProduct_self (WithLp.toLp 2 v)).symm

private lemma toLp_norm_pos_of_ne_zero {v : X → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ := by
  have hne : ‖WithLp.toLp 2 v‖ ≠ 0 := by
    intro h
    have hsq : v ⬝ᵥ v = 0 := by rw [← toLp_norm_sq v, h, zero_pow two_ne_zero]
    exact hv ((dotProduct_self_eq_zero_iff v).mp hsq)
  exact lt_of_le_of_ne (norm_nonneg _) hne.symm

private lemma exists_nonzero_ortho_sqrtVec (hX : 2 ≤ Fintype.card X) (pX : PMF X) :
    ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 := by
  classical
  obtain ⟨x₁, x₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
  by_cases hx₁ : sqrtVec pX x₁ = 0
  · refine ⟨fun x ↦ if x = x₁ then 1 else 0, ?_, ?_⟩
    · simp only [dotProduct]
      rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte, one_mul, hx₁]
      · intro x _ hx
        simp [hx]
      · intro h
        exact absurd (Finset.mem_univ x₁) h
    · intro h0
      have h1 := congr_fun h0 x₁
      simp at h1
  · let L : X → ℝ := fun x ↦ if x = x₁ then sqrtVec pX x₂ else if x = x₂ then -sqrtVec pX x₁ else 0
    refine ⟨L, ?_, ?_⟩
    · simp only [dotProduct]
      have hsupp : ∀ x : X, x ∉ ({x₁, x₂} : Finset X) → L x * sqrtVec pX x = 0 := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [L, hx.1, hx.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({x₁, x₂} : Finset X))
        (fun x _ hx ↦ hsupp x hx), Finset.sum_pair hne]
      simp only [L, ↓reduceIte, hne.symm]
      ring
    · intro h0
      have h2 := congr_fun h0 x₂
      simp only [L, hne.symm, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at h2
      exact hx₁ h2

private lemma isCompact_unitSphere_perturb (pX : PMF X) :
    IsCompact {u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1} := by
  have hEq : {u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1} =
      (perturbationSubspace pX : Set (EuclideanSpace ℝ X)) ∩ Metric.sphere 0 1 := by
    ext u
    simp
  rw [hEq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ X) 1).inter_left
    (Submodule.isClosed_of_finiteDimensional _)

private lemma normalize_mem_unitSphere_perturb {pX : PMF X} {L : X → ℝ}
    (hLo : L ⬝ᵥ sqrtVec pX = 0) (hLne : L ≠ 0) :
    ‖WithLp.toLp 2 L‖⁻¹ • WithLp.toLp 2 L ∈
      {u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1} := by
  have hpos : 0 < ‖WithLp.toLp 2 L‖ := toLp_norm_pos_of_ne_zero hLne
  refine ⟨?_, ?_⟩
  · rw [mem_perturbationSubspace_iff]
    change (‖WithLp.toLp 2 L‖⁻¹ • L) ⬝ᵥ sqrtVec pX = 0
    rw [smul_dotProduct, smul_eq_mul, hLo, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma dotProduct_mulVec_eq_zero_of_psd_and_quad_eq_zero {pX : PMF X} {M : Matrix X X ℝ}
    (hM : M.IsHermitian) (hpsd : ∀ u : X → ℝ, u ⬝ᵥ sqrtVec pX = 0 → 0 ≤ u ⬝ᵥ (M *ᵥ u))
    {v w : X → ℝ} (hv : v ⬝ᵥ sqrtVec pX = 0) (hw : w ⬝ᵥ sqrtVec pX = 0)
    (hv0 : v ⬝ᵥ (M *ᵥ v) = 0) : w ⬝ᵥ (M *ᵥ v) = 0 := by
  set b := w ⬝ᵥ (M *ᵥ v)
  set a := w ⬝ᵥ (M *ᵥ w)
  have ha : 0 ≤ a := hpsd w hw
  by_contra hb
  set t := -b / (a + 1)
  have hvw : (v + t • w) ⬝ᵥ sqrtVec pX = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hv, hw, mul_zero, add_zero]
  have hnn := hpsd (v + t • w) hvw
  have hexp : (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) = 2 * t * b + t ^ 2 * a := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hv0,
      dotProduct_mulVec_comm_of_isHermitian hM v w]
    change 0 + t * b + (t * b + t * (t * a)) = 2 * t * b + t ^ 2 * a
    ring
  rw [hexp] at hnn
  have hden : 0 < a + 1 := by linarith
  have hval : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    simp only [t]
    field_simp [hden.ne']
    ring
  rw [hval] at hnn
  have hnum : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hb) (by linarith)
  have hneg : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hden)
  linarith

private lemma exists_max_genRayleigh_on_sphere {pX : PMF X} {V Λ : Matrix X X ℝ}
    (hΛ_pd : IsPosDefOnPerturb pX Λ)
    (hne : ({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty) :
    ∃ uStar : EuclideanSpace ℝ X,
      uStar ∈ perturbationSubspace pX ∧ ‖uStar‖ = 1 ∧
      0 < uStar.ofLp ⬝ᵥ (Λ *ᵥ uStar.ofLp) ∧
      (uStar.ofLp ⬝ᵥ (V *ᵥ uStar.ofLp)) / (uStar.ofLp ⬝ᵥ (Λ *ᵥ uStar.ofLp)) =
        secretLocalContractionCoeff pX V Λ ∧
      ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 →
        L ⬝ᵥ (V *ᵥ L) ≤
          secretLocalContractionCoeff pX V Λ * (L ⬝ᵥ (Λ *ᵥ L)) := by
  set S₁ : Set (EuclideanSpace ℝ X) := {u | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}
  let R : EuclideanSpace ℝ X → ℝ :=
    fun u ↦ (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) / (u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp))
  have hquad_cont : ∀ A : Matrix X X ℝ, Continuous (fun u : EuclideanSpace ℝ X ↦
      u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) := fun A ↦ by
    have hofLp : Continuous (fun u : EuclideanSpace ℝ X ↦ u.ofLp) :=
      PiLp.continuous_ofLp 2 (fun _ : X ↦ ℝ)
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hden_pos : ∀ u ∈ S₁, 0 < u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp) := fun u hu ↦ by
    have hortho : u.ofLp ⬝ᵥ sqrtVec pX = 0 := (mem_perturbationSubspace_iff pX u).mp hu.1
    have hne0 : u.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖u‖ ^ 2 = 0 := by rw [← ofLp_dotProduct_self, h0, dotProduct_zero]
      rw [hu.2, one_pow] at h1
      norm_num at h1
    exact hΛ_pd u.ofLp hortho hne0
  have hR_cont : ContinuousOn R S₁ :=
    (hquad_cont V).continuousOn.div (hquad_cont Λ).continuousOn fun u hu ↦ (hden_pos u hu).ne'
  obtain ⟨uStar, huStar_mem, huStar_max⟩ :=
    (isCompact_unitSphere_perturb pX).exists_isMaxOn hne hR_cont
  have hle_R : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → 0 < L ⬝ᵥ (Λ *ᵥ L) →
      (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) ≤ R uStar := by
    intro L hLo hLΛ
    have hLne : L ≠ 0 := by
      rintro rfl
      simp at hLΛ
    have hpos : 0 < ‖WithLp.toLp 2 L‖ := toLp_norm_pos_of_ne_zero hLne
    let u : EuclideanSpace ℝ X := ‖WithLp.toLp 2 L‖⁻¹ • WithLp.toLp 2 L
    have huS : u ∈ S₁ := normalize_mem_unitSphere_perturb hLo hLne
    have hRu : R u = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) := by
      change ((‖WithLp.toLp 2 L‖⁻¹ • L) ⬝ᵥ (V *ᵥ (‖WithLp.toLp 2 L‖⁻¹ • L))) /
          ((‖WithLp.toLp 2 L‖⁻¹ • L) ⬝ᵥ (Λ *ᵥ (‖WithLp.toLp 2 L‖⁻¹ • L))) = _
      rw [smul_dotProduct_mulVec, smul_dotProduct_mulVec,
        mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hpos.ne'))]
    rw [← hRu]
    exact huStar_max huS
  have hgreat : IsGreatest
      {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
        r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))} (R uStar) := by
    refine ⟨⟨uStar.ofLp, (mem_perturbationSubspace_iff pX uStar).mp huStar_mem.1,
      hden_pos uStar huStar_mem, rfl⟩, ?_⟩
    rintro _ ⟨L, hLo, hLΛ, rfl⟩
    exact hle_R L hLo hLΛ
  have hη : secretLocalContractionCoeff pX V Λ = R uStar := by
    rw [secretLocalContractionCoeff_def]
    exact hgreat.csSup_eq
  refine ⟨uStar, huStar_mem.1, huStar_mem.2, hden_pos uStar huStar_mem, hη.symm, fun L hLo ↦ ?_⟩
  by_cases hL0 : L = 0
  · simp [hL0]
  · have hLΛ : 0 < L ⬝ᵥ (Λ *ᵥ L) := hΛ_pd L hLo hL0
    rw [hη]
    exact (div_le_iff₀ hLΛ).mp (hle_R L hLo hLΛ)

end Helpers

/-! ### 1. Standard Local Contraction Coefficient and Scale Invariance -/

section DefinitionAndScaleInvariance

variable {X Y : Type*}

/-- Standard local contraction coefficient
$\eta_{\mathrm{loc}} = \sup_{\mathbf{L} \in \mathcal{S}^{\perp},\, \mathbf{L} \ne \mathbf{0}}
\frac{\mathbf{L}^{\mathsf{T}} V \mathbf{L}}{\mathbf{L}^{\mathsf{T}} \mathbf{L}}$
for a reference input PMF `pX` and symmetric matrix `V`. -/
def standardLocalContractionCoeff [Fintype X] (pX : PMF X) (V : Matrix X X ℝ) : ℝ :=
  sSup {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧ r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ L)}

/-- Definitional unfolding of `standardLocalContractionCoeff`. -/
theorem standardLocalContractionCoeff_def [Fintype X] (pX : PMF X) (V : Matrix X X ℝ) :
    standardLocalContractionCoeff pX V =
      sSup {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
        r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ L)} := by rfl

/-- The standard local contraction coefficient coincides with `secretLocalContractionCoeff` when
the denominator matrix is the identity matrix. -/
theorem standardLocalContractionCoeff_eq_secretLocalContractionCoeff_one [Fintype X]
    [DecidableEq X] (pX : PMF X) (V : Matrix X X ℝ) :
    standardLocalContractionCoeff pX V = secretLocalContractionCoeff pX V 1 := by
  rw [standardLocalContractionCoeff_def, secretLocalContractionCoeff_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Matrix.one_mulVec]
  constructor
  · rintro ⟨L, hLo, hLne, rfl⟩
    exact ⟨L, hLo, dotProduct_self_pos_of_ne_zero hLne, rfl⟩
  · rintro ⟨L, hLo, hpos, rfl⟩
    have hLne : L ≠ 0 := by
      rintro rfl
      simp at hpos
    exact ⟨L, hLo, hLne, rfl⟩

/-- Nonnegativity of `standardLocalContractionCoeff` for any positive semidefinite matrix `V`. -/
theorem standardLocalContractionCoeff_nonneg [Fintype X] (pX : PMF X) {V : Matrix X X ℝ}
    (hV : V.PosSemidef) : 0 ≤ standardLocalContractionCoeff pX V := by
  rw [standardLocalContractionCoeff_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨L, _, _, rfl⟩
  have hnum : 0 ≤ L ⬝ᵥ (V *ᵥ L) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2 L
  exact div_nonneg hnum (dotProduct_self_nonneg L)

/-- Contraction bound for a channel's Divergence Transfer Matrix Gram matrix:
$\eta_{\mathrm{loc}}(P_X, B_{Y|X}^{\mathsf{T}} B_{Y|X}) \le 1$. -/
theorem standardLocalContractionCoeff_dtmGram_le_one [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal) :
    standardLocalContractionCoeff pX (dtmGram pX W) ≤ 1 := by
  rw [standardLocalContractionCoeff_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨L, _, hLne, rfl⟩
  exact (div_le_one (dotProduct_self_pos_of_ne_zero hLne)).mpr
    (dotProduct_dtmGram_mulVec_le pX W hPY L)

/-- Scale invariance of the generalized Rayleigh quotient: multiplying `L` by any nonzero scalar
`c` leaves the ratio `(L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))` unchanged. -/
theorem genRayleigh_smul [Fintype X] (V Λ : Matrix X X ℝ) (L : X → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ((c • L) ⬝ᵥ (V *ᵥ (c • L))) / ((c • L) ⬝ᵥ (Λ *ᵥ (c • L))) =
      (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) := by
  rw [smul_dotProduct_mulVec, smul_dotProduct_mulVec, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Adding an arbitrary local validity threshold `L ⬝ᵥ (Λ *ᵥ L) ≤ δ` (`0 < δ`) does not change
the supremum defining `secretLocalContractionCoeff`. -/
theorem secretLocalContractionCoeff_eq_sSup_bounded [Fintype X] (pX : PMF X)
    (V Λ : Matrix X X ℝ) {δ : ℝ} (hδ : 0 < δ) :
    secretLocalContractionCoeff pX V Λ =
      sSup {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
        L ⬝ᵥ (Λ *ᵥ L) ≤ δ ∧ r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))} := by
  rw [secretLocalContractionCoeff_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L, hLo, hLΛ, rfl⟩
    set c : ℝ := Real.sqrt (δ / (L ⬝ᵥ (Λ *ᵥ L)))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hδ hLΛ)
    have hc_sq : c ^ 2 = δ / (L ⬝ᵥ (Λ *ᵥ L)) := Real.sq_sqrt (div_pos hδ hLΛ).le
    refine ⟨c • L, ?_, ?_, ?_, ?_⟩
    · rw [smul_dotProduct, smul_eq_mul, hLo, mul_zero]
    · rw [smul_dotProduct_mulVec, hc_sq, div_mul_cancel₀ _ hLΛ.ne']
      exact hδ
    · rw [smul_dotProduct_mulVec, hc_sq, div_mul_cancel₀ _ hLΛ.ne']
    · exact (genRayleigh_smul V Λ L hc_pos.ne').symm
  · rintro ⟨L, hLo, hLΛ, _, rfl⟩
    exact ⟨L, hLo, hLΛ, rfl⟩

end DefinitionAndScaleInvariance

/-! ### 2. Generalized Eigenvalue Characterization of $\eta_{\mathrm{loc}}^{\mathrm{sec}}$ -/

section GeneralizedEigenvalueCharacterization

variable {X : Type*}

/-- Nonnegativity of `secretLocalContractionCoeff` whenever `L ⬝ᵥ (V *ᵥ L) ≥ 0` for all `L`. -/
theorem secretLocalContractionCoeff_nonneg_of_quad_nonneg [Fintype X] (pX : PMF X)
    {V : Matrix X X ℝ} (hV : ∀ L : X → ℝ, 0 ≤ L ⬝ᵥ (V *ᵥ L)) (Λ : Matrix X X ℝ) :
    0 ≤ secretLocalContractionCoeff pX V Λ := by
  rw [secretLocalContractionCoeff_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨L, _, hLΛ, rfl⟩
  exact div_nonneg (hV L) hLΛ.le

/-- Nonnegativity of `secretLocalContractionCoeff` for any positive semidefinite matrix `V`. -/
theorem secretLocalContractionCoeff_nonneg [Fintype X] (pX : PMF X) {V : Matrix X X ℝ}
    (hV : V.PosSemidef) (Λ : Matrix X X ℝ) :
    0 ≤ secretLocalContractionCoeff pX V Λ :=
  secretLocalContractionCoeff_nonneg_of_quad_nonneg pX
    (fun L ↦ by simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2 L)
    Λ

/-- Existence of a principal generalized eigenvector in $\mathcal{S}^{\perp}$ attaining
`secretLocalContractionCoeff pX V Λ` and satisfying the subspace generalized eigenvalue equation
`w ⬝ᵥ (V *ᵥ L) = η * (w ⬝ᵥ (Λ *ᵥ L))` for all `w ∈ S^⊥`. -/
theorem exists_principal_genEigenvector [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    (hX : 2 ≤ Fintype.card X) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛ_pd : IsPosDefOnPerturb pX Λ) :
    ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
      (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) = secretLocalContractionCoeff pX V Λ ∧
      ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 →
        w ⬝ᵥ (V *ᵥ L) = secretLocalContractionCoeff pX V Λ * (w ⬝ᵥ (Λ *ᵥ L)) := by
  obtain ⟨L₀, hL₀o, hL₀ne⟩ := exists_nonzero_ortho_sqrtVec hX pX
  have hne : ({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty :=
    ⟨_, normalize_mem_unitSphere_perturb hL₀o hL₀ne⟩
  obtain ⟨uStar, huStar_orth, huStar_norm, huStar_Λ, huStar_eq, hquad_le⟩ :=
    exists_max_genRayleigh_on_sphere (V := V) hΛ_pd hne
  set η : ℝ := secretLocalContractionCoeff pX V Λ
  set L : X → ℝ := uStar.ofLp
  have hLo : L ⬝ᵥ sqrtVec pX = 0 := (mem_perturbationSubspace_iff pX uStar).mp huStar_orth
  have hLne : L ≠ 0 := by
    intro h0
    have h1 : ‖uStar‖ ^ 2 = 0 := by
      rw [← ofLp_dotProduct_self]
      change L ⬝ᵥ L = 0
      rw [h0, dotProduct_zero]
    rw [huStar_norm, one_pow] at h1
    norm_num at h1
  set M : Matrix X X ℝ := η • Λ - V
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      hΛ.eq, hV.eq]
  have hM_quad : ∀ v w : X → ℝ, v ⬝ᵥ (M *ᵥ w) = η * (v ⬝ᵥ (Λ *ᵥ w)) - v ⬝ᵥ (V *ᵥ w) := by
    intro v w
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hM_psd : ∀ v : X → ℝ, v ⬝ᵥ sqrtVec pX = 0 → 0 ≤ v ⬝ᵥ (M *ᵥ v) := fun v hv ↦ by
    rw [hM_quad]
    linarith [hquad_le v hv]
  have hML0 : L ⬝ᵥ (M *ᵥ L) = 0 := by
    rw [hM_quad]
    have hmul : L ⬝ᵥ (V *ᵥ L) = η * (L ⬝ᵥ (Λ *ᵥ L)) := by
      have hdiv := huStar_eq
      exact (div_eq_iff huStar_Λ.ne').mp hdiv
    linarith
  refine ⟨L, hLo, hLne, huStar_Λ, huStar_eq, fun w hw ↦ ?_⟩
  have h0 := dotProduct_mulVec_eq_zero_of_psd_and_quad_eq_zero hM_herm hM_psd hLo hw hML0
  rw [hM_quad] at h0
  linarith

/-- Full-space generalized eigenvector equation: when `V` and `Λ` additionally fix `sqrtVec pX`,
the principal generalized eigenvector attaining `secretLocalContractionCoeff` satisfies
`V *ᵥ L = secretLocalContractionCoeff pX V Λ • (Λ *ᵥ L)`. -/
theorem exists_principal_genEigenvector_mulVec [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    (hX : 2 ≤ Fintype.card X) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛ_pd : IsPosDefOnPerturb pX Λ)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX) :
    ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
      (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) = secretLocalContractionCoeff pX V Λ ∧
      V *ᵥ L = secretLocalContractionCoeff pX V Λ • (Λ *ᵥ L) := by
  obtain ⟨L, hLo, hLne, hLΛ, hratio, heig⟩ :=
    exists_principal_genEigenvector hX hV hΛ hΛ_pd
  set η : ℝ := secretLocalContractionCoeff pX V Λ
  set r : X → ℝ := V *ᵥ L - η • (Λ *ᵥ L)
  have hVL_o : (V *ᵥ L) ⬝ᵥ sqrtVec pX = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_isHermitian hV, hV_eig, hLo]
  have hΛL_o : (Λ *ᵥ L) ⬝ᵥ sqrtVec pX = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_isHermitian hΛ, hΛ_eig, hLo]
  have hr_o : r ⬝ᵥ sqrtVec pX = 0 := by
    simp only [r, sub_dotProduct, smul_dotProduct, smul_eq_mul, hVL_o, hΛL_o, mul_zero, sub_zero]
  have hrr : r ⬝ᵥ r = 0 := by
    calc r ⬝ᵥ r
        = r ⬝ᵥ (V *ᵥ L) - η * (r ⬝ᵥ (Λ *ᵥ L)) := by
          simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = 0 := by linarith [heig r hr_o]
  have hr0 : r = 0 := (dotProduct_self_eq_zero_iff r).mp hrr
  exact ⟨L, hLo, hLne, hLΛ, hratio, sub_eq_zero.mp hr0⟩

/-- Quadratic upper bound on $\mathcal{S}^{\perp}$: for every perturbation vector `L` orthogonal to
`sqrtVec pX`, `L ⬝ᵥ (V *ᵥ L) ≤ secretLocalContractionCoeff pX V Λ * (L ⬝ᵥ (Λ *ᵥ L))`. -/
theorem quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hΛ_pd : IsPosDefOnPerturb pX Λ)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    L ⬝ᵥ (V *ᵥ L) ≤ secretLocalContractionCoeff pX V Λ * (L ⬝ᵥ (Λ *ᵥ L)) := by
  by_cases hL0 : L = 0
  · simp [hL0]
  · have hne : ({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty :=
      ⟨_, normalize_mem_unitSphere_perturb hL hL0⟩
    obtain ⟨_, _, _, _, _, hquad_le⟩ := exists_max_genRayleigh_on_sphere (V := V) hΛ_pd hne
    exact hquad_le L hL

/-- Variational characterization of the secret local contraction coefficient: under symmetry and
positive definiteness of `Λ` on $\mathcal{S}^{\perp}$, `secretLocalContractionCoeff pX V Λ` is
the greatest generalized eigenvalue of the matrix pencil `(V, Λ)` restricted to
$\mathcal{S}^{\perp}$. -/
theorem isGreatest_genEigenvalues_secretLocalContractionCoeff [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hX : 2 ≤ Fintype.card X) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛ_pd : IsPosDefOnPerturb pX Λ) :
    IsGreatest
      {d : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
        ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ (Λ *ᵥ L))}
      (secretLocalContractionCoeff pX V Λ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hLo, hLne, _, _, heig⟩ := exists_principal_genEigenvector hX hV hΛ hΛ_pd
    exact ⟨L, hLo, hLne, heig⟩
  · rintro d ⟨L, hLo, hLne, heig⟩
    have hLΛ : 0 < L ⬝ᵥ (Λ *ᵥ L) := hΛ_pd L hLo hLne
    have hquad := quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda (V := V) hΛ_pd hLo
    rw [heig L hLo] at hquad
    exact le_of_mul_le_mul_right hquad hLΛ

end GeneralizedEigenvalueCharacterization

/-! ### 3. Dual SDP Feasibility and Upper Bounds on Approximate Local Secrecy Capacity -/

section DualConnection

variable {U X : Type*}

/-- The pair `(0, secretLocalContractionCoeff pX V Λ)` is feasible for the exact 2-variable dual
SDP whenever `V` is positive semidefinite and `Λ` is positive definite on $\mathcal{S}^{\perp}$. -/
theorem isSDPDualFeasible_zero_secretLocalContractionCoeff [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hV_psd : V.PosSemidef) (hΛ_pd : IsPosDefOnPerturb pX Λ) :
    IsSDPDualFeasible pX V Λ 0 (secretLocalContractionCoeff pX V Λ) := by
  rw [isSDPDualFeasible_iff]
  refine ⟨le_rfl, secretLocalContractionCoeff_nonneg pX hV_psd Λ, fun L hL ↦ ?_⟩
  simpa only [zero_mul, zero_add] using
    quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda hΛ_pd hL

/-- Leakage-regime upper bound on approximate local secrecy capacity:
$C_{\mathrm{SIC}} \le \eta_{\mathrm{loc}}^{\mathrm{sec}} \cdot \Theta$. -/
theorem approxLocalSecrecyCapacity_le_secretLocalContractionCoeff_mul (U : Type*)
    [Fintype U] [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ} {ε R Θ : ℝ}
    (hV_psd : V.PosSemidef) (hΛ_pd : IsPosDefOnPerturb pX Λ)
    (hε : ε ≠ 0) (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ ≤
      secretLocalContractionCoeff pX V Λ * Θ := by
  rw [approxLocalSecrecyCapacity_eq_eitOptValue U pX V Λ hε R Θ]
  refine (eitOptValue_le_sdpDualOpt U hR hΘ).trans ?_
  rw [sdpDualOpt_def]
  have hdual := isSDPDualFeasible_zero_secretLocalContractionCoeff hV_psd hΛ_pd
  have hle : sInf {v : ℝ | ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R + ν * Θ} ≤
      0 * R + secretLocalContractionCoeff pX V Λ * Θ := by
    refine csInf_le ⟨0, ?_⟩ ⟨0, secretLocalContractionCoeff pX V Λ, hdual, rfl⟩
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR) (mul_nonneg hν hΘ)
  simpa only [zero_mul, zero_add] using hle

/-- Rate-regime upper bound on approximate local secrecy capacity:
$C_{\mathrm{SIC}} \le \eta_{\mathrm{loc}} \cdot R$. -/
theorem approxLocalSecrecyCapacity_le_standardLocalContractionCoeff_mul (U : Type*)
    [Fintype U] [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ} {ε R Θ : ℝ}
    (hV_psd : V.PosSemidef) (hε : ε ≠ 0) (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ ≤
      standardLocalContractionCoeff pX V * R := by
  classical
  have h1_pd : IsPosDefOnPerturb pX (1 : Matrix X X ℝ) := by
    rw [isPosDefOnPerturb_iff]
    intro L _ hLne
    rw [Matrix.one_mulVec]
    exact dotProduct_self_pos_of_ne_zero hLne
  have hdual : IsSDPDualFeasible pX V Λ (standardLocalContractionCoeff pX V) 0 := by
    rw [isSDPDualFeasible_iff]
    refine ⟨standardLocalContractionCoeff_nonneg pX hV_psd, le_rfl, fun L hL ↦ ?_⟩
    rw [standardLocalContractionCoeff_eq_secretLocalContractionCoeff_one pX V, zero_mul, add_zero]
    simpa only [Matrix.one_mulVec] using
      quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda h1_pd hL
  rw [approxLocalSecrecyCapacity_eq_eitOptValue U pX V Λ hε R Θ]
  refine (eitOptValue_le_sdpDualOpt U hR hΘ).trans ?_
  rw [sdpDualOpt_def]
  have hle : sInf {v : ℝ | ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R + ν * Θ} ≤
      standardLocalContractionCoeff pX V * R + 0 * Θ := by
    refine csInf_le ⟨0, ?_⟩ ⟨standardLocalContractionCoeff pX V, 0, hdual, rfl⟩
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR) (mul_nonneg hν hΘ)
  simpa only [zero_mul, add_zero] using hle

end DualConnection

/-! ### 4. Operational Utility-to-Leakage Bounds -/

section OperationalBounds

variable {U X : Type*}

/-- Single-vector operational bound: the EIT-approximated utility is bounded by
`secretLocalContractionCoeff pX V Λ` times the EIT-approximated leakage. -/
theorem eit_utility_le_secretLocalContractionCoeff_mul_leakage [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hΛ_pd : IsPosDefOnPerturb pX Λ)
    (ε : ℝ) {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    (ε ^ 2 / 2) * (L ⬝ᵥ (V *ᵥ L)) ≤
      secretLocalContractionCoeff pX V Λ * ((ε ^ 2 / 2) * (L ⬝ᵥ (Λ *ᵥ L))) := by
  have h := quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda (V := V) hΛ_pd hL
  have hε : 0 ≤ ε ^ 2 / 2 := by positivity
  calc (ε ^ 2 / 2) * (L ⬝ᵥ (V *ᵥ L))
      ≤ (ε ^ 2 / 2) * (secretLocalContractionCoeff pX V Λ * (L ⬝ᵥ (Λ *ᵥ L))) :=
        mul_le_mul_of_nonneg_left h hε
    _ = secretLocalContractionCoeff pX V Λ * ((ε ^ 2 / 2) * (L ⬝ᵥ (Λ *ᵥ L))) := by ring

/-- Equality holds in the single-vector operational bound whenever `L` satisfies the principal
generalized eigenvector equation on $\mathcal{S}^{\perp}$. -/
theorem eit_utility_eq_of_principal_genEigenvector [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (ε : ℝ) {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0)
    (heig : ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 →
      w ⬝ᵥ (V *ᵥ L) = secretLocalContractionCoeff pX V Λ * (w ⬝ᵥ (Λ *ᵥ L))) :
    (ε ^ 2 / 2) * (L ⬝ᵥ (V *ᵥ L)) =
      secretLocalContractionCoeff pX V Λ * ((ε ^ 2 / 2) * (L ⬝ᵥ (Λ *ᵥ L))) := by
  rw [heig L hL]
  ring

/-- Unscaled ensemble operational bound: for any source PMF `pU` and valid perturbation family `L`,
`eitObjective V pU L ≤ secretLocalContractionCoeff pX V Λ * eitObjective Λ pU L`. -/
theorem eitObjective_le_secretLocalContractionCoeff_mul_eitObjective [Fintype U] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} (hΛ_pd : IsPosDefOnPerturb pX Λ)
    (pU : PMF U) {L : U → X → ℝ} (hOrtho : ∀ u : U, L u ⬝ᵥ sqrtVec pX = 0) :
    eitObjective V pU L ≤ secretLocalContractionCoeff pX V Λ * eitObjective Λ pU L := by
  rw [eitObjective_def, eitObjective_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have h := quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda (V := V) hΛ_pd (hOrtho u)
  calc (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u))
      ≤ (pU u).toReal * (secretLocalContractionCoeff pX V Λ * (L u ⬝ᵥ (Λ *ᵥ L u))) :=
        mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
    _ = secretLocalContractionCoeff pX V Λ * ((pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) := by ring

/-- Ensemble operational bound: for any source PMF `pU` and valid perturbation family `L`,
the scaled EIT utility is bounded by `secretLocalContractionCoeff pX V Λ` times the scaled EIT
leakage. -/
theorem eitObjective_le_secretLocalContractionCoeff_mul [Fintype U] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} (hΛ_pd : IsPosDefOnPerturb pX Λ)
    (ε : ℝ) (pU : PMF U) {L : U → X → ℝ} (hOrtho : ∀ u : U, L u ⬝ᵥ sqrtVec pX = 0) :
    (ε ^ 2 / 2) * eitObjective V pU L ≤
      secretLocalContractionCoeff pX V Λ * ((ε ^ 2 / 2) * eitObjective Λ pU L) := by
  have h := eitObjective_le_secretLocalContractionCoeff_mul_eitObjective (V := V) hΛ_pd pU hOrtho
  have hε : 0 ≤ ε ^ 2 / 2 := by positivity
  calc (ε ^ 2 / 2) * eitObjective V pU L
      ≤ (ε ^ 2 / 2) * (secretLocalContractionCoeff pX V Λ * eitObjective Λ pU L) :=
        mul_le_mul_of_nonneg_left h hε
    _ = secretLocalContractionCoeff pX V Λ * ((ε ^ 2 / 2) * eitObjective Λ pU L) := by ring

/-- Ensemble equality condition: the operational utility-to-leakage bound holds with equality when
every perturbation vector in the support of `pU` is a principal generalized eigenvector on
$\mathcal{S}^{\perp}$. -/
theorem eitObjective_eq_of_principal_genEigenvector [Fintype U] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} (ε : ℝ) (pU : PMF U) {L : U → X → ℝ}
    (hOrtho : ∀ u : U, L u ⬝ᵥ sqrtVec pX = 0)
    (heig : ∀ u : U, 0 < (pU u).toReal → ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 →
      w ⬝ᵥ (V *ᵥ L u) = secretLocalContractionCoeff pX V Λ * (w ⬝ᵥ (Λ *ᵥ L u))) :
    (ε ^ 2 / 2) * eitObjective V pU L =
      secretLocalContractionCoeff pX V Λ * ((ε ^ 2 / 2) * eitObjective Λ pU L) := by
  have hsum : eitObjective V pU L = secretLocalContractionCoeff pX V Λ * eitObjective Λ pU L := by
    rw [eitObjective_def, eitObjective_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases (ENNReal.toReal_nonneg (a := pU u)).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · rw [heig u hp_pos (L u) (hOrtho u)]
      ring
  rw [hsum]
  ring

end OperationalBounds

/-! ### 5. Achieved Utility-to-Leakage Ratio from KKT Stationarity -/

section AchievedRatio

variable {X : Type*}

/-- Exact utility-to-leakage ratio formula at a KKT-stationary perturbation vector `L`:
given `(-V + ρ • 1 + ν • Λ) *ᵥ L = 0` and `0 < L ⬝ᵥ (Λ *ᵥ L)`,
`(L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) = ν + ρ * ((L ⬝ᵥ L) / (L ⬝ᵥ (Λ *ᵥ L)))`. -/
theorem slic_achieved_ratio_eq [Fintype X] [DecidableEq X] {V Λ : Matrix X X ℝ}
    {ρ ν : ℝ} {L : X → ℝ}
    (hstat : (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L = 0)
    (hLΛ : 0 < L ⬝ᵥ (Λ *ᵥ L)) :
    (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) = ν + ρ * ((L ⬝ᵥ L) / (L ⬝ᵥ (Λ *ᵥ L))) := by
  have h0 : L ⬝ᵥ ((-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L) = 0 := by
    rw [hstat, dotProduct_zero]
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul] at h0
  have hV : L ⬝ᵥ (V *ᵥ L) = ρ * (L ⬝ᵥ L) + ν * (L ⬝ᵥ (Λ *ᵥ L)) := by linarith
  rw [hV]
  field_simp [hLΛ.ne']
  ring

/-- The utility-to-leakage ratio achieved by any valid perturbation vector with positive leakage is
bounded above by `secretLocalContractionCoeff pX V Λ`. -/
theorem slic_achieved_ratio_le_secretLocalContractionCoeff [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hΛ_pd : IsPosDefOnPerturb pX Λ)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) (hLΛ : 0 < L ⬝ᵥ (Λ *ᵥ L)) :
    (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) ≤ secretLocalContractionCoeff pX V Λ :=
  (div_le_iff₀ hLΛ).mpr (quad_V_le_secretLocalContractionCoeff_mul_quad_Lambda hΛ_pd hL)

/-- Leakage-dominant specialization of the achieved ratio: when `ρ = 0` and
`ν = secretLocalContractionCoeff pX V Λ`, the achieved utility-to-leakage ratio equals
`secretLocalContractionCoeff pX V Λ`. -/
theorem slic_achieved_ratio_leakage_dominant [Fintype X] [DecidableEq X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {ρ ν : ℝ} {L : X → ℝ}
    (hstat : (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L = 0)
    (hLΛ : 0 < L ⬝ᵥ (Λ *ᵥ L)) (hρ : ρ = 0)
    (hν : ν = secretLocalContractionCoeff pX V Λ) :
    (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) = secretLocalContractionCoeff pX V Λ := by
  rw [slic_achieved_ratio_eq hstat hLΛ, hρ, hν, zero_mul, add_zero]

/-- Rate-dominant specialization of the achieved ratio: when `ν = 0`, the achieved
utility-to-leakage ratio equals `ρ * ((L ⬝ᵥ L) / (L ⬝ᵥ (Λ *ᵥ L)))`. -/
theorem slic_achieved_ratio_rate_dominant [Fintype X] [DecidableEq X]
    {V Λ : Matrix X X ℝ} {ρ ν : ℝ} {L : X → ℝ}
    (hstat : (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L = 0)
    (hLΛ : 0 < L ⬝ᵥ (Λ *ᵥ L)) (hν : ν = 0) :
    (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L)) = ρ * ((L ⬝ᵥ L) / (L ⬝ᵥ (Λ *ᵥ L))) := by
  rw [slic_achieved_ratio_eq hstat hLΛ, hν, zero_add]

end AchievedRatio

/-! ### 6. KL–$\chi^2$ Comparison Inequalities and Global–Local Contraction Bounds -/

section GlobalLocalBounds

variable {U X Y Z : Type*}

/-- Non-asymptotic upper bound of discrete KL divergence by Pearson $\chi^2$-divergence:
$D_{\mathrm{KL}}(q \Vert p) \le \chi^2(q, p)$ whenever
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p)$. -/
theorem discreteKLDiv_le_chiSqDivFinite [Fintype Y] (q p : PMF Y)
    (hsupp : ∀ y : Y, (p y).toReal = 0 → (q y).toReal = 0) :
    discreteKLDiv (fun y ↦ (q y).toReal) (fun y ↦ (p y).toReal) ≤
      UnifiedDiv.chiSqDivFinite (fun y ↦ (q y).toReal) (fun y ↦ (p y).toReal) := by
  rw [discreteKLDiv_eq_sum, UnifiedDiv.chiSqDivFinite_def]
  have hdiff : ∑ y : Y, ((q y).toReal - (p y).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, q.sum_toReal_eq_one, p.sum_toReal_eq_one, sub_self]
  have hlhs :
      ∑ y : Y, (q y).toReal * Real.log ((q y).toReal / (p y).toReal) =
        ∑ y : Y, ((q y).toReal * Real.log ((q y).toReal / (p y).toReal) -
          (q y).toReal + (p y).toReal) := by
    have hsplit :
        ∑ y : Y, ((q y).toReal * Real.log ((q y).toReal / (p y).toReal) -
            (q y).toReal + (p y).toReal) =
          (∑ y : Y, (q y).toReal * Real.log ((q y).toReal / (p y).toReal)) -
            ∑ y : Y, ((q y).toReal - (p y).toReal) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsplit, hdiff, sub_zero]
  rw [hlhs]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases (ENNReal.toReal_nonneg (a := p y)).eq_or_lt with hp0 | hp_pos
  · have hq0 : (q y).toReal = 0 := hsupp y hp0.symm
    simp [← hp0, hq0]
  · rcases (ENNReal.toReal_nonneg (a := q y)).eq_or_lt with hq0 | hq_pos
    · rw [← hq0]
      simp only [zero_mul, sub_zero, zero_add, zero_sub, neg_sq]
      rw [sq, mul_div_cancel_right₀ _ hp_pos.ne']
    · have hlog : Real.log ((q y).toReal / (p y).toReal) ≤ (q y).toReal / (p y).toReal - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have halg : (q y).toReal * ((q y).toReal / (p y).toReal - 1) - (q y).toReal + (p y).toReal =
          ((q y).toReal - (p y).toReal) ^ 2 / (p y).toReal := by
        field_simp [hp_pos.ne']
        ring
      linarith

/-- Elementary quadratic lower bound for the KL generator $t \log t - t + 1$ on $[0, M]$ with
$M \ge 1$: $\frac{1}{2 M} (t - 1)^2 \le t \log t - t + 1$. -/
private lemma real_mul_log_sub_add_one_ge_sq {M t : ℝ} (hM : 1 ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    (1 / (2 * M)) * (t - 1) ^ 2 ≤ t * Real.log t - t + 1 := by
  have hM_pos : 0 < M := by linarith
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp only [zero_sub, neg_sq, one_pow, mul_one, zero_mul, sub_zero, zero_add]
    have h2M : (1 : ℝ) ≤ 2 * M := by linarith
    exact (div_le_one (by positivity : (0 : ℝ) < 2 * M)).mpr h2M
  · let φ : ℝ → ℝ := fun x ↦ x * Real.log x - x + 1 - (1 / (2 * M)) * (x - 1) ^ 2
    let dφ : ℝ → ℝ := fun x ↦ Real.log x - (x - 1) / M
    have hderiv_φ : ∀ x : ℝ, 0 < x → HasDerivAt φ (dφ x) x := fun x hx ↦ by
      have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
      have hsub1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y + 1)
          (1 * Real.log x + x * x⁻¹ - 1) x :=
        (hmul.sub (hasDerivAt_id x)).add_const (1 : ℝ)
      have hquad : HasDerivAt (fun y : ℝ ↦ (1 / (2 * M)) * (y - 1) ^ 2)
          ((1 / (2 * M)) * (2 * (x - 1) ^ (2 - 1) * 1)) x :=
        (((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2).const_mul (1 / (2 * M))
      convert hsub1.sub hquad using 1
      dsimp only [dφ]
      field_simp [hx.ne', hM_pos.ne']
      ring
    have hderiv_dφ : ∀ x : ℝ, 0 < x → HasDerivAt dφ (x⁻¹ - 1 / M) x := fun x hx ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) / M) (1 / M) x :=
        ((hasDerivAt_id x).sub_const (1 : ℝ)).div_const M
      exact (Real.hasDerivAt_log hx.ne').sub hlin
    have hdφ_mono : MonotoneOn dφ (Ioc 0 M) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 M) ?_ ?_ ?_
      · exact fun x hx ↦ (hderiv_dφ x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hderiv_dφ x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hderiv_dφ x hx'.1).deriv]
        have hinv : 1 / M ≤ x⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hx'.1 hx'.2
        linarith
    have h1_mem : (1 : ℝ) ∈ Ioc 0 M := ⟨zero_lt_one, hM⟩
    have hdφ_1 : dφ 1 = 0 := by simp [dφ]
    have hφ_1 : φ 1 = 0 := by simp [φ]
    have hφ_nonneg : 0 ≤ φ t := by
      rcases le_total t 1 with ht1 | ht1
      · have hφ_anti : AntitoneOn φ (Ioc 0 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
          · exact fun x hx ↦ (hderiv_φ x hx.1).continuousAt.continuousWithinAt
          · exact fun x hx ↦
              (hderiv_φ x (interior_subset hx).1).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx' := interior_subset hx
            rw [(hderiv_φ x hx'.1).deriv]
            have hle := hdφ_mono ⟨hx'.1, hx'.2.trans hM⟩ h1_mem hx'.2
            linarith
        have h := hφ_anti ⟨ht_pos, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
        linarith
      · have hφ_mono : MonotoneOn φ (Icc 1 M) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 1 M) ?_ ?_ ?_
          · exact fun x hx ↦ (hderiv_φ x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt
              |>.continuousWithinAt
          · exact fun x hx ↦
              (hderiv_φ x (lt_of_lt_of_le zero_lt_one (interior_subset hx).1)).differentiableAt
                |>.differentiableWithinAt
          · intro x hx
            have hx' := interior_subset hx
            have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx'.1
            rw [(hderiv_φ x hx0).deriv]
            have hge := hdφ_mono h1_mem ⟨hx0, hx'.2⟩ hx'.1
            linarith
        have h := hφ_mono ⟨le_rfl, hM⟩ ⟨ht1, htM⟩ ht1
        linarith
    dsimp only [φ] at hφ_nonneg
    linarith

/-- Likelihood-ratio bound for pushed-forward distributions: for any input PMF `q` and channel `W`,
`(channelOutputPMF q W z).toReal ≤ (pMin pX)⁻¹ * (channelOutputPMF pX W z).toReal`. -/
theorem channelOutputPMF_le_inv_pMin_mul [Fintype X] {pX : PMF X}
    (hPX : ∀ x, 0 < (pX x).toReal) (q : PMF X) (W : DiscreteChannel X Z) (z : Z) :
    (channelOutputPMF q W z).toReal ≤ (pMin pX)⁻¹ * (channelOutputPMF pX W z).toReal := by
  have hpMin_pos : 0 < pMin pX := pMin_pos hPX
  rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hq_le_one : (q x).toReal ≤ 1 := by
    rw [← q.sum_toReal_eq_one]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hone_le : 1 ≤ (pMin pX)⁻¹ * (pX x).toReal := by
    have hle := pMin_le pX x
    have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpMin_pos).le
    rwa [inv_mul_cancel₀ hpMin_pos.ne'] at hmul
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq_le_one.trans hone_le) ENNReal.toReal_nonneg

/-- Non-asymptotic lower bound of output KL divergence by Pearson $\chi^2$-divergence with
constant `pMin pX / 2`, valid for every input PMF `q` and discrete channel `W` (without requiring
strictly positive output marginals). -/
theorem pMin_div_two_mul_chiSqDivFinite_le_discreteKLDiv [Fintype X] [Fintype Z]
    {pX : PMF X} (hPX : ∀ x, 0 < (pX x).toReal) (q : PMF X) (W : DiscreteChannel X Z) :
    (pMin pX / 2) *
        UnifiedDiv.chiSqDivFinite (fun z ↦ (channelOutputPMF q W z).toReal)
          (fun z ↦ (channelOutputPMF pX W z).toReal) ≤
      discreteKLDiv (fun z ↦ (channelOutputPMF q W z).toReal)
        (fun z ↦ (channelOutputPMF pX W z).toReal) := by
  have hpMin_pos : 0 < pMin pX := pMin_pos hPX
  have hM : 1 ≤ (pMin pX)⁻¹ := one_le_inv₀ hpMin_pos |>.mpr (pMin_le_one pX)
  rw [discreteKLDiv_eq_sum, UnifiedDiv.chiSqDivFinite_def, Finset.mul_sum]
  have hdiff :
      ∑ z : Z, ((channelOutputPMF q W z).toReal - (channelOutputPMF pX W z).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, (channelOutputPMF q W).sum_toReal_eq_one,
      (channelOutputPMF pX W).sum_toReal_eq_one, sub_self]
  have hrhs :
      ∑ z : Z, (channelOutputPMF q W z).toReal *
          Real.log ((channelOutputPMF q W z).toReal / (channelOutputPMF pX W z).toReal) =
        ∑ z : Z, ((channelOutputPMF q W z).toReal *
          Real.log ((channelOutputPMF q W z).toReal / (channelOutputPMF pX W z).toReal) -
          (channelOutputPMF q W z).toReal + (channelOutputPMF pX W z).toReal) := by
    have hsplit :
        ∑ z : Z, ((channelOutputPMF q W z).toReal *
            Real.log ((channelOutputPMF q W z).toReal / (channelOutputPMF pX W z).toReal) -
            (channelOutputPMF q W z).toReal + (channelOutputPMF pX W z).toReal) =
          (∑ z : Z, (channelOutputPMF q W z).toReal *
            Real.log ((channelOutputPMF q W z).toReal / (channelOutputPMF pX W z).toReal)) -
            ∑ z : Z, ((channelOutputPMF q W z).toReal - (channelOutputPMF pX W z).toReal) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hsplit, hdiff, sub_zero]
  rw [hrhs]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  set a : ℝ := (channelOutputPMF q W z).toReal
  set b : ℝ := (channelOutputPMF pX W z).toReal
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have hratio_le : a ≤ (pMin pX)⁻¹ * b := channelOutputPMF_le_inv_pMin_mul hPX q W z
  rcases (ENNReal.toReal_nonneg (a := channelOutputPMF pX W z)).eq_or_lt with hb0 | hb_pos
  · have hb_eq : b = 0 := hb0.symm
    have ha_eq : a = 0 := le_antisymm (by simpa [hb_eq] using hratio_le) ha_nn
    simp [ha_eq, hb_eq]
  · have hb_pos' : 0 < b := hb_pos
    have ht0 : 0 ≤ a / b := div_nonneg ha_nn hb_pos'.le
    have htM : a / b ≤ (pMin pX)⁻¹ := (div_le_iff₀ hb_pos').mpr hratio_le
    have hcore := real_mul_log_sub_add_one_ge_sq hM ht0 htM
    have hmul := mul_le_mul_of_nonneg_left hcore hb_pos'.le
    have hlhs_eq :
        b * (1 / (2 * (pMin pX)⁻¹) * (a / b - 1) ^ 2) =
          pMin pX / 2 * ((a - b) ^ 2 / b) := by
      field_simp [hpMin_pos.ne', hb_pos'.ne']
    have hrhs_eq :
        b * (a / b * Real.log (a / b) - a / b + 1) = a * Real.log (a / b) - a + b := by
      field_simp [hb_pos'.ne']
    linarith

private lemma sic_ratio_le_two_div_pMin_mul [Fintype U] [Fintype X]
    [Fintype Y] [Fintype Z] {pX : PMF X} {W_Y : DiscreteChannel X Y} {W_Z : DiscreteChannel X Z}
    {R Θ : ℝ} (hPX : ∀ x, 0 < (pX x).toReal)
    (hΛ_pd : IsPosDefOnPerturb pX (dtmGram pX W_Z))
    {pU : PMF U} {W_XU : DiscreteChannel U X}
    (hfeas : IsSICFeasible pX W_Z R Θ pU W_XU)
    (hposZ : 0 < channelMutualInfoNat pU (composeChannel W_XU W_Z)) :
    channelMutualInfoNat pU (composeChannel W_XU W_Y) /
        channelMutualInfoNat pU (composeChannel W_XU W_Z) ≤
      (2 / pMin pX) * secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) := by
  let L : U → X → ℝ := fun u x ↦ ((W_XU u x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal
  have hLo : ∀ u : U, L u ⬝ᵥ sqrtVec pX = 0 := fun u ↦
    scaled_diff_dotProduct_sqrtVec pX (W_XU u) hPX
  have hCons : channelOutputPMF pU W_XU = pX := hfeas.2.2
  have hIUY_le : channelMutualInfoNat pU (composeChannel W_XU W_Y) ≤
      eitObjective (dtmGram pX W_Y) pU L := by
    rw [channelMutualInfoNat_eq_sum_discreteKLDiv, channelOutputPMF_composeChannel, hCons,
      eitObjective_def]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [composeChannel_apply, ← chiSqDivFinite_output_eq_dtmGram_quad pX (W_XU u) W_Y hPX]
    refine discreteKLDiv_le_chiSqDivFinite (channelOutputPMF (W_XU u) W_Y)
      (channelOutputPMF pX W_Y) fun y hy ↦ ?_
    have hle := channelOutputPMF_le_inv_pMin_mul hPX (W_XU u) W_Y y
    exact le_antisymm (by simpa [hy] using hle) ENNReal.toReal_nonneg
  have hIUZ_ge : (pMin pX / 2) * eitObjective (dtmGram pX W_Z) pU L ≤
      channelMutualInfoNat pU (composeChannel W_XU W_Z) := by
    rw [channelMutualInfoNat_eq_sum_discreteKLDiv, channelOutputPMF_composeChannel, hCons,
      eitObjective_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hstep := pMin_div_two_mul_chiSqDivFinite_le_discreteKLDiv hPX (W_XU u) W_Z
    rw [chiSqDivFinite_output_eq_dtmGram_quad pX (W_XU u) W_Z hPX] at hstep
    rw [composeChannel_apply]
    calc pMin pX / 2 * ((pU u).toReal * (L u ⬝ᵥ (dtmGram pX W_Z *ᵥ L u)))
        = (pU u).toReal * (pMin pX / 2 * (L u ⬝ᵥ (dtmGram pX W_Z *ᵥ L u))) := by ring
      _ ≤ (pU u).toReal * discreteKLDiv (fun z ↦ (channelOutputPMF (W_XU u) W_Z z).toReal)
            (fun z ↦ (channelOutputPMF pX W_Z z).toReal) :=
          mul_le_mul_of_nonneg_left hstep ENNReal.toReal_nonneg
  have hcontr : eitObjective (dtmGram pX W_Y) pU L ≤
      secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) *
        eitObjective (dtmGram pX W_Z) pU L :=
    eitObjective_le_secretLocalContractionCoeff_mul_eitObjective hΛ_pd pU hLo
  have hpMin_pos : 0 < pMin pX := pMin_pos hPX
  have hη_nn : 0 ≤ secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) :=
    secretLocalContractionCoeff_nonneg pX (dtmGram_posSemidef pX W_Y) (dtmGram pX W_Z)
  have hObjZ_le : eitObjective (dtmGram pX W_Z) pU L ≤
      (2 / pMin pX) * channelMutualInfoNat pU (composeChannel W_XU W_Z) := by
    have hmul := mul_le_mul_of_nonneg_left hIUZ_ge (div_pos two_pos hpMin_pos).le
    have hcancel : (2 / pMin pX) * (pMin pX / 2) = 1 := by field_simp [hpMin_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have hprod : channelMutualInfoNat pU (composeChannel W_XU W_Y) ≤
      ((2 / pMin pX) * secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z)) *
        channelMutualInfoNat pU (composeChannel W_XU W_Z) := by
    calc channelMutualInfoNat pU (composeChannel W_XU W_Y)
        ≤ eitObjective (dtmGram pX W_Y) pU L := hIUY_le
      _ ≤ secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) *
            eitObjective (dtmGram pX W_Z) pU L := hcontr
      _ ≤ secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) *
            ((2 / pMin pX) * channelMutualInfoNat pU (composeChannel W_XU W_Z)) :=
          mul_le_mul_of_nonneg_left hObjZ_le hη_nn
      _ = ((2 / pMin pX) * secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z)) *
            channelMutualInfoNat pU (composeChannel W_XU W_Z) := by ring
  exact (div_le_iff₀ hposZ).mpr hprod

/-- The set of achievable global utility-to-leakage ratios defining `secretGlobalContractionCoeff`
is bounded above whenever `pX` lies in the relative interior of the simplex and Eve's DTM Gram
matrix is positive definite on $\mathcal{S}^{\perp}$. -/
theorem bddAbove_secretGlobalContractionSet (U : Type*) [Fintype U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hΛ_pd : IsPosDefOnPerturb pX (dtmGram pX W_Z)) :
    BddAbove {r : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
      IsSICFeasible pX W_Z R Θ pU W_XU ∧
      0 < channelMutualInfoNat pU (composeChannel W_XU W_Z) ∧
      r = channelMutualInfoNat pU (composeChannel W_XU W_Y) /
        channelMutualInfoNat pU (composeChannel W_XU W_Z)} := by
  refine ⟨(2 / pMin pX) * secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z), ?_⟩
  rintro _ ⟨pU, W_XU, hfeas, hposZ, rfl⟩
  exact sic_ratio_le_two_div_pMin_mul hPX hΛ_pd hfeas hposZ

/-- Upper bound on the global secret contraction coefficient:
$\eta_{\mathrm{glo}}^{\mathrm{sec}} \le \frac{2}{P_{\min}} \eta_{\mathrm{loc}}^{\mathrm{sec}}$. -/
theorem secretGlobalContractionCoeff_le (U : Type*) [Fintype U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    (R Θ : ℝ) (hPX : ∀ x, 0 < (pX x).toReal)
    (hΛ_pd : IsPosDefOnPerturb pX (dtmGram pX W_Z)) :
    secretGlobalContractionCoeff U pX W_Y W_Z R Θ ≤
      (2 / pMin pX) * secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) := by
  rw [secretGlobalContractionCoeff_def]
  have hbd_nn : 0 ≤ (2 / pMin pX) *
      secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) :=
    mul_nonneg (div_pos two_pos (pMin_pos hPX)).le
      (secretLocalContractionCoeff_nonneg pX (dtmGram_posSemidef pX W_Y) (dtmGram pX W_Z))
  refine Real.sSup_le ?_ hbd_nn
  rintro _ ⟨pU, W_XU, hfeas, hposZ, rfl⟩
  exact sic_ratio_le_two_div_pMin_mul hPX hΛ_pd hfeas hposZ

/-- Lower bound on the global secret contraction coefficient:
$\eta_{\mathrm{loc}}^{\mathrm{sec}} \le \eta_{\mathrm{glo}}^{\mathrm{sec}}$, proved by sending
the EIT perturbation scale $\epsilon \to 0$ along a symmetric binary encoding aligned with the
principal generalized eigenvector. -/
theorem secretLocalContractionCoeff_le_secretGlobalContractionCoeff (U : Type*) [Fintype U]
    [Fintype X] [Fintype Y] [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y)
    (W_Z : DiscreteChannel X Z) {R Θ : ℝ}
    (hU : 2 ≤ Fintype.card U) (hX : 2 ≤ Fintype.card X)
    (hR : 0 < R) (hΘ : 0 < Θ)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (hPZ : ∀ z, 0 < (channelOutputPMF pX W_Z z).toReal)
    (hΛ_pd : IsPosDefOnPerturb pX (dtmGram pX W_Z)) :
    secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) ≤
      secretGlobalContractionCoeff U pX W_Y W_Z R Θ := by
  classical
  set V : Matrix X X ℝ := dtmGram pX W_Y
  set Λ : Matrix X X ℝ := dtmGram pX W_Z
  set η : ℝ := secretLocalContractionCoeff pX V Λ
  obtain ⟨L_eig, hLeig_o, _, hLeig_Λ, hLeig_ratio, _⟩ :=
    exists_principal_genEigenvector hX (dtmGram_isHermitian pX W_Y)
      (dtmGram_isHermitian pX W_Z) hΛ_pd
  obtain ⟨u₁, u₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
  let f : U → ℝ≥0∞ :=
    fun u ↦ if u = u₁ then (2 : ℝ≥0∞)⁻¹ else if u = u₂ then (2 : ℝ≥0∞)⁻¹ else 0
  have hf_sum : ∑ u : U, f u = 1 := by
    have hsupp2 : ∀ u : U, u ∉ ({u₁, u₂} : Finset U) → f u = 0 := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [f, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U))
      (fun u _ hu ↦ hsupp2 u hu), Finset.sum_pair hne]
    simp [f, hne.symm, ENNReal.inv_two_add_inv_two]
  let pU : PMF U := PMF.ofFintype f hf_sum
  have hpU₁ : (pU u₁).toReal = 1 / 2 := by simp [pU, f]
  have hpU₂ : (pU u₂).toReal = 1 / 2 := by simp [pU, f, hne.symm]
  let L : U → X → ℝ := fun u ↦ if u = u₁ then L_eig else if u = u₂ then -L_eig else 0
  have hOrtho : ∀ u : U, L u ⬝ᵥ sqrtVec pX = 0 := fun u ↦ by
    by_cases h1 : u = u₁
    · simp [L, h1, hLeig_o]
    · by_cases h2 : u = u₂
      · simp [L, h2, hne.symm, neg_dotProduct, hLeig_o]
      · simp [L, h1, h2]
  have hCons : ∀ x : X, ∑ u : U, (pU u).toReal * L u x = 0 := fun x ↦ by
    have hsupp2 : ∀ u : U, u ∉ ({u₁, u₂} : Finset U) → (pU u).toReal * L u x = 0 := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [L, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U))
      (fun u _ hu ↦ hsupp2 u hu), Finset.sum_pair hne]
    simp only [L, ↓reduceIte, hne.symm, hpU₁, hpU₂, Pi.neg_apply]
    ring
  have hObj : ∀ A : Matrix X X ℝ, eitObjective A pU L = L_eig ⬝ᵥ (A *ᵥ L_eig) := fun A ↦ by
    rw [eitObjective_def]
    have hsupp2 : ∀ u : U, u ∉ ({u₁, u₂} : Finset U) →
        (pU u).toReal * (L u ⬝ᵥ (A *ᵥ L u)) = 0 := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [L, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U))
      (fun u _ hu ↦ hsupp2 u hu), Finset.sum_pair hne]
    simp only [L, ↓reduceIte, hne.symm, hpU₁, hpU₂, Matrix.mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg]
    ring
  have hObjV : eitObjective (dtmGram pX W_Y) pU L = L_eig ⬝ᵥ (V *ᵥ L_eig) := hObj V
  have hObjΛ : eitObjective (dtmGram pX W_Z) pU L = L_eig ⬝ᵥ (Λ *ᵥ L_eig) := hObj Λ
  have htendX : Tendsto (fun ε : ℝ ↦ channelMutualInfoNat pU (perturbedChannel pX L ε))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (tendsto_perturbed_IUX_zero pU pX hPX L hOrtho hCons).mono_left nhdsWithin_le_nhds
  have htendZ0 : Tendsto
      (fun ε : ℝ ↦ channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (tendsto_perturbed_IUZ_zero pU pX W_Z hPX hPZ L hOrtho hCons).mono_left nhdsWithin_le_nhds
  have htendY_div : Tendsto
      (fun ε : ℝ ↦
        channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y) / (ε ^ 2 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (L_eig ⬝ᵥ (V *ᵥ L_eig))) := by
    have h := tendsto_perturbed_IUY_div pU pX W_Y hPX hPY L hOrtho hCons
    rwa [hObjV] at h
  have htendZ_div : Tendsto
      (fun ε : ℝ ↦
        channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) / (ε ^ 2 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (L_eig ⬝ᵥ (Λ *ᵥ L_eig))) := by
    have h := tendsto_perturbed_IUZ_div pU pX W_Z hPX hPZ L hOrtho hCons
    rwa [hObjΛ] at h
  have htend_ratio : Tendsto
      (fun ε : ℝ ↦
        channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y) /
          channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z))
      (𝓝[≠] (0 : ℝ)) (𝓝 η) := by
    have hdiv := htendY_div.div htendZ_div hLeig_Λ.ne'
    rw [hLeig_ratio] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hden : ε ^ 2 / 2 ≠ 0 := (div_pos (sq_pos_of_ne_zero hε) two_pos).ne'
    simpa only [Pi.div_apply] using div_div_div_cancel_right₀ hden _ _
  have hev_R : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      channelMutualInfoNat pU (perturbedChannel pX L ε) ≤ R :=
    (htendX.eventually (Iio_mem_nhds hR)).mono fun _ h ↦ h.le
  have hev_Θ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) ≤ Θ :=
    (htendZ0.eventually (Iio_mem_nhds hΘ)).mono fun _ h ↦ h.le
  have hev_Zpos : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      0 < channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) := by
    filter_upwards [htendZ_div.eventually (Ioi_mem_nhds hLeig_Λ), self_mem_nhdsWithin]
      with ε hε_pos (hε : ε ≠ 0)
    have hden : 0 < ε ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hε) two_pos
    exact (div_pos_iff_of_pos_right hden).mp hε_pos
  have hev_le : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y) /
          channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) ≤
        secretGlobalContractionCoeff U pX W_Y W_Z R Θ := by
    filter_upwards [hev_R, hev_Θ, hev_Zpos] with ε hεR hεΘ hεZ
    rw [secretGlobalContractionCoeff_def]
    refine le_csSup (bddAbove_secretGlobalContractionSet U pX W_Y W_Z R Θ hPX hΛ_pd) ?_
    exact ⟨pU, perturbedChannel pX L ε,
      ⟨hεR, hεΘ, channelOutputPMF_perturbed_eq pU pX L ε hCons⟩, hεZ, rfl⟩
  exact le_of_tendsto htend_ratio hev_le

/-- Two-sided global–local secret contraction coefficient bounds:
$\eta_{\mathrm{loc}}^{\mathrm{sec}} \le \eta_{\mathrm{glo}}^{\mathrm{sec}} \le
\frac{2}{P_{\min}} \eta_{\mathrm{loc}}^{\mathrm{sec}}$. -/
theorem secret_contraction_global_local_bounds (U : Type*) [Fintype U] [Fintype X] [Fintype Y]
    [Fintype Z] (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z)
    {R Θ : ℝ} (hU : 2 ≤ Fintype.card U) (hX : 2 ≤ Fintype.card X)
    (hR : 0 < R) (hΘ : 0 < Θ)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (hPZ : ∀ z, 0 < (channelOutputPMF pX W_Z z).toReal)
    (hΛ_pd : IsPosDefOnPerturb pX (dtmGram pX W_Z)) :
    secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) ≤
        secretGlobalContractionCoeff U pX W_Y W_Z R Θ ∧
      secretGlobalContractionCoeff U pX W_Y W_Z R Θ ≤
        (2 / pMin pX) * secretLocalContractionCoeff pX (dtmGram pX W_Y) (dtmGram pX W_Z) :=
  ⟨secretLocalContractionCoeff_le_secretGlobalContractionCoeff U pX W_Y W_Z
      hU hX hR hΘ hPX hPY hPZ hΛ_pd,
    secretGlobalContractionCoeff_le U pX W_Y W_Z R Θ hPX hΛ_pd⟩

end GlobalLocalBounds

end Papers.arxiv_2510_13661

end
