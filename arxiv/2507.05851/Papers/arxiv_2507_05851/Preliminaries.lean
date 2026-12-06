module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gol'dshtein, Yaroslav Kopylov,
   Roman Panenko, "Some Poincaré--Sobolev inequalities for differential forms",
   arXiv:2507.05851v1, https://arxiv.org/abs/2507.05851. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FormSobolev.Manifold
public import PaperLib.Analysis.Sobolev.FormSobolev.ManifoldMeasure
public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Preliminaries and Compactness of the Iwaniec–Lutoborski Operator

This module formalizes Section 1 (`GKP2025.tex`, L111–407) of Gol'dshtein, Kopylov, and Panenko,
*Some Poincaré--Sobolev inequalities for differential forms*, `arXiv:2507.05851v1`:

1. **Sobolev spaces of `L^p` differential forms**: paper-level interfaces on the canonical
   `FormSobolev` carriers for `\Omega^k_p`, `\Omega^k_{p,p}`, `Z^k_p`, and `B^k_p` on both open
   Euclidean domains and oriented Riemannian manifolds, including `B^k_p ≤ Z^k_p ≤ \Omega^k_{p,p}`.
2. **Iwaniec–Lutoborski homotopy operator `T` and compactness (Theorem 1.1, `GKP2025.tex:170`)**:
   the vector kernel `\zeta` (Eq. (1), `GKP2025.tex:159`), its finite-cutoff reduction to
   `Ioc 0 (diam D)`, the coordinate kernels `K^i_k` (Eq. (2), `GKP2025.tex:196`), the operator
   kernel `ilOpKernel` with its `‖x - z‖^{1 - n}` weakly singular bound, the bounded linear operator
   `ilOperatorLp : FormLp E D (k + 1) p →L[ℝ] FormLp E D k q` (and its `k ≥ 1` counterpart
   `ilOperatorLpOfPos : FormLp E D k p →L[ℝ] FormLp E D (k - 1) q`) for `1 ≤ p, q ≤ ∞` with
   `p⁻¹ < q⁻¹ + n⁻¹`, and its compactness via radial cutoff approximation, Arzelà–Ascoli, and
   Young's convolution inequality.
3. **Radial kernel integral and Stirling asymptotics**: the exact ball integral of `‖x‖^{1 - n}`,
   Stirling's asymptotic equivalence for `2 π^{(n + 2) / 2} / Γ((n + 2) / 2)`, and its
   faster-than-`O((n / (2 π^2))^{-(n + 1) / 2})` decay.

## Main declarations

* `Papers.arxiv_2507_05851.OmegaLp`, `Papers.arxiv_2507_05851.OmegaWpp`,
  `Papers.arxiv_2507_05851.ClosedForms`, `Papers.arxiv_2507_05851.ExactForms`,
  `Papers.arxiv_2507_05851.exactForms_le_closedForms`
* `Papers.arxiv_2507_05851.ManifoldOmegaLp`, `Papers.arxiv_2507_05851.ManifoldOmegaWpp`,
  `Papers.arxiv_2507_05851.manifoldWppNorm`, `Papers.arxiv_2507_05851.ManifoldClosedForms`,
  `Papers.arxiv_2507_05851.ManifoldExactForms`,
  `Papers.arxiv_2507_05851.manifoldExactForms_le_manifoldClosedForms`
* `Papers.arxiv_2507_05851.ilZeta`, `Papers.arxiv_2507_05851.ilZeta_eq_integral_Ioc`,
  `Papers.arxiv_2507_05851.norm_ilZeta_le`, `Papers.arxiv_2507_05851.ilKernelCoord`,
  `Papers.arxiv_2507_05851.ilOpKernel`, `Papers.arxiv_2507_05851.ilOperatorLp`,
  `Papers.arxiv_2507_05851.isCompactOperator_ilOperatorLp`,
  `Papers.arxiv_2507_05851.ilOperatorLpOfPos`,
  `Papers.arxiv_2507_05851.isCompactOperator_ilOperatorLpOfPos`
* `Papers.arxiv_2507_05851.integral_ball_norm_rpow_one_sub`,
  `Papers.arxiv_2507_05851.tendsto_sphereArea_div_stirling`,
  `Papers.arxiv_2507_05851.sphereArea_isEquivalent_stirling`,
  `Papers.arxiv_2507_05851.sphereArea_isLittleO_superexp`

## Source correspondence

* `GKP2025.tex`, Section 1 (L111–407):
  Definitions 1–2 (L115–144), Eq. (1) (L159–162), Eq. (2) (L195–197),
  Theorem 1.1 (L170–214), radial kernel integral (L225–231), Stirling asymptotics
  (L232–241).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05851

open Asymptotics Bundle ContinuousLinearMap Filter FormSobolev MeasureTheory Metric Module Set
  TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### Spaces of `L^p` and Sobolev Differential Forms -/

section EuclideanFormSpaces

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Banach space `\Omega^k_p(\Omega)` of `p`-integrable differential `k`-forms on an open
Euclidean domain `\Omega \subseteq E`. -/
@[nolint defsWithUnderscore]
abbrev OmegaLp (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞) : Type _ :=
  FormLp E (Ω : Set E) k p

/-- The Sobolev subspace `\Omega^k_{p,p}(\Omega) \subseteq \Omega^k_p(\Omega)` of `L^p`
differential `k`-forms whose distributional exterior derivative lies in `L^p`. -/
@[expose, nolint defsWithUnderscore]
def OmegaWpp {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞) :
    Submodule ℝ (OmegaLp E Ω k p) where
  carrier := {ω : OmegaLp E Ω k p | FormLp.HasDistExtDeriv o Ω ω}
  zero_mem' := FormLp.hasDistExtDeriv_zero o Ω k p
  add_mem' h₁ h₂ := FormLp.hasDistExtDeriv_add h₁ h₂
  smul_mem' c _ h := FormLp.hasDistExtDeriv_smul c h

/-- The submodule `Z^k_p(\Omega)` of distributionally closed `L^p` differential `k`-forms. -/
@[nolint defsWithUnderscore]
abbrev ClosedForms {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (k : ℕ)
    (p : ℝ≥0∞) : Submodule ℝ (OmegaLp E Ω k p) :=
  ClosedFormLp E o Ω k p

/-- The submodule `B^k_p(\Omega)` of distributionally exact `L^p` differential `k`-forms. -/
@[nolint defsWithUnderscore]
abbrev ExactForms {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (k : ℕ)
    (p : ℝ≥0∞) : Submodule ℝ (OmegaLp E Ω k p) :=
  ExactFormLp E o Ω k p

variable {E}

@[simp]
theorem mem_omegaWpp_iff {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞)
    (ω : OmegaLp E Ω k p) :
    ω ∈ OmegaWpp E o Ω k p ↔ FormLp.HasDistExtDeriv o Ω ω :=
  Iff.rfl

/-- Every closed `L^p` differential `k`-form lies in `\Omega^k_{p,p}(\Omega)`. -/
theorem closedForms_le_omegaWpp {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    (k : ℕ) (p : ℝ≥0∞) :
    ClosedForms E o Ω k p ≤ OmegaWpp E o Ω k p := fun _ hω ↦
  ⟨0, hω.congr_ae (ae_eq_refl _) (formLp_coeFn_zero Ω (k + 1) p).symm⟩

/-- Every exact `L^p` differential `k`-form on `\Omega` is closed. -/
theorem exactForms_le_closedForms {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    (k : ℕ) (p : ℝ≥0∞) :
    ExactForms E o Ω k p ≤ ClosedForms E o Ω k p :=
  exactFormLp_le_closedFormLp o Ω k p

/-- On a closed `L^p` differential form, the graph norm `FormWppNorm` reduces to the `L^p` norm. -/
theorem formWppNorm_eq_norm_of_mem_closedForms {n : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {Ω : Opens E} {k : ℕ} {p : ℝ≥0∞} {ω : OmegaLp E Ω k p}
    (hω : ω ∈ ClosedForms E o Ω k p) :
    FormWppNorm o Ω p ω = ‖ω‖ := by
  have hd : FormLp.distExtDeriv o Ω ω = 0 :=
    FormLp.distExtDeriv_eq_of_hasDistExtDeriv hdim o Ω
      (hω.congr_ae (ae_eq_refl _) (formLp_coeFn_zero Ω (k + 1) p).symm)
  simp [FormWppNorm_def, hd]

end EuclideanFormSpaces

section ManifoldFormSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Banach space `\Omega^k_p(M)` of `p`-integrable differential `k`-forms on an oriented
Riemannian manifold `(M, g)`. -/
@[nolint defsWithUnderscore]
abbrev ManifoldOmegaLp (k : ℕ) (p : ℝ≥0∞) : Type _ :=
  ManifoldFormLp I M k p

/-- The Sobolev subspace `\Omega^k_{p,p}(M) \subseteq \Omega^k_p(M)` of `L^p` differential
`k`-forms on `(M, g, o)` whose distributional exterior derivative lies in `L^p`. -/
@[expose, nolint defsWithUnderscore]
def ManifoldOmegaWpp {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ)
    (p : ℝ≥0∞) : Submodule ℝ (ManifoldOmegaLp I M k p) where
  carrier := {ω : ManifoldOmegaLp I M k p | ManifoldFormLp.HasDistExtDeriv o ω}
  zero_mem' :=
    ⟨0, (HasManifoldDistributionalExtDeriv.zero o k).congr_ae
      (manifoldFormLp_toRoughForm_zero k p) (manifoldFormLp_toRoughForm_zero (k + 1) p)⟩
  add_mem' := by
    rintro ω₁ ω₂ ⟨η₁, h₁⟩ ⟨η₂, h₂⟩
    exact ⟨η₁ + η₂, (h₁.add h₂).congr_ae
      (manifoldFormLp_toRoughForm_add ω₁ ω₂) (manifoldFormLp_toRoughForm_add η₁ η₂)⟩
  smul_mem' := by
    rintro c ω ⟨η, h⟩
    exact ⟨c • η, (h.smul c).congr_ae
      (manifoldFormLp_toRoughForm_smul c ω) (manifoldFormLp_toRoughForm_smul c η)⟩

/-- The Sobolev graph norm `‖ω‖_{L^p} + ‖dω‖_{L^p}` on `ManifoldOmegaLp I M k p`. -/
@[nolint defsWithUnderscore]
abbrev manifoldWppNorm {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldOmegaLp I M k p) : ℝ :=
  ManifoldFormWppNorm o ω

/-- The submodule `Z^k_p(M)` of distributionally closed `L^p` differential `k`-forms on `M`. -/
@[nolint defsWithUnderscore]
abbrev ManifoldClosedForms {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ)
    (p : ℝ≥0∞) : Submodule ℝ (ManifoldOmegaLp I M k p) :=
  ManifoldClosedFormLp I M o k p

/-- The submodule `B^k_p(M)` of distributionally exact `L^p` differential `k`-forms on `M`. -/
@[nolint defsWithUnderscore]
abbrev ManifoldExactForms {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ)
    (p : ℝ≥0∞) : Submodule ℝ (ManifoldOmegaLp I M k p) :=
  ManifoldExactFormLp I M o k p

variable {I M}

@[simp]
theorem mem_manifoldOmegaWpp_iff {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ)
    (p : ℝ≥0∞) (ω : ManifoldOmegaLp I M k p) :
    ω ∈ ManifoldOmegaWpp I M o k p ↔ ManifoldFormLp.HasDistExtDeriv o ω :=
  Iff.rfl

omit [T2Space M] [LocallyCompactSpace M] in
theorem manifoldWppNorm_def {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldOmegaLp I M k p) :
    manifoldWppNorm I M o ω = ‖ω‖ + ‖ManifoldFormLp.distExtDeriv o ω‖ :=
  rfl

omit [T2Space M] [LocallyCompactSpace M] in
theorem manifoldWppNorm_nonneg {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldOmegaLp I M k p) :
    0 ≤ manifoldWppNorm I M o ω :=
  ManifoldFormWppNorm_nonneg o ω

/-- Every closed `L^p` differential `k`-form on `(M, g, o)` lies in `\Omega^k_{p,p}(M)`. -/
theorem manifoldClosedForms_le_manifoldOmegaWpp {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    (k : ℕ) (p : ℝ≥0∞) :
    ManifoldClosedForms I M o k p ≤ ManifoldOmegaWpp I M o k p := fun _ hω ↦
  ⟨0, hω.congr_ae (ae_of_all _ fun _ ↦ rfl) (manifoldFormLp_toRoughForm_zero (k + 1) p)⟩

/-- Every exact `L^p` differential `k`-form on `(M, g, o)` is closed. -/
theorem manifoldExactForms_le_manifoldClosedForms {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    (k : ℕ) (p : ℝ≥0∞) :
    ManifoldExactForms I M o k p ≤ ManifoldClosedForms I M o k p :=
  manifoldExactFormLp_le_manifoldClosedFormLp o k p

end ManifoldFormSpaces

/-! ### The Iwaniec–Lutoborski Homotopy Operator and Compactness -/

section IwaniecLutoborski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector kernel `\zeta_k(z, h)` of the Iwaniec–Lutoborski homotopy operator on `k`-forms,
taking value `0` on the singular locus `h = 0`. -/
@[expose, nolint defsWithUnderscore]
def ilZeta (k : ℕ) (φ : E → ℝ) (z h : E) : E := by
  classical
  exact if h = 0 then 0
    else ∑ ν ∈ Finset.Icc k (Module.finrank ℝ E),
      ((Module.finrank ℝ E - k).choose (ν - k) : ℝ) •
        ((‖h‖ ^ ν)⁻¹ •
          (∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h))) • h)

@[simp]
theorem ilZeta_zero (k : ℕ) (φ : E → ℝ) (z : E) : ilZeta k φ z 0 = 0 := by
  classical simp [ilZeta]

/-- Explicit formula for `ilZeta k φ z h` when `h ≠ 0`. -/
theorem ilZeta_of_ne_zero (k : ℕ) (φ : E → ℝ) (z : E) {h : E} (hh : h ≠ 0) :
    ilZeta k φ z h =
      ∑ ν ∈ Finset.Icc k (Module.finrank ℝ E),
        ((Module.finrank ℝ E - k).choose (ν - k) : ℝ) •
          ((‖h‖ ^ ν)⁻¹ •
            (∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h))) • h) := by
  classical simp [ilZeta, hh]

/-- The `i`-th coordinate kernel `K^i_k(z, h) = ⟪b_i, \zeta_k(z, h)⟫` relative to an orthonormal
basis `b` of `E`. -/
@[expose, nolint defsWithUnderscore]
def ilKernelCoord (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) (φ : E → ℝ) (i : Fin (Module.finrank ℝ E)) (z h : E) : ℝ :=
  ⟪b i, ilZeta k φ z h⟫_ℝ

theorem ilKernelCoord_def (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) (φ : E → ℝ) (i : Fin (Module.finrank ℝ E)) (z h : E) :
    ilKernelCoord b k φ i z h = ⟪b i, ilZeta k φ z h⟫_ℝ :=
  rfl

/-- Explicit expansion of the coordinate kernel `K^i_k(z, h)` for `h ≠ 0`. -/
theorem ilKernelCoord_eq_sum (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) (φ : E → ℝ) (i : Fin (Module.finrank ℝ E)) (z : E) {h : E} (hh : h ≠ 0) :
    ilKernelCoord b k φ i z h =
      ∑ ν ∈ Finset.Icc k (Module.finrank ℝ E),
        ((Module.finrank ℝ E - k).choose (ν - k) : ℝ) * (⟪b i, h⟫_ℝ / ‖h‖ ^ ν) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h)) := by
  rw [ilKernelCoord_def, ilZeta_of_ne_zero k φ z hh, inner_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring

private lemma phi_sub_unit_eq_zero_of_diam_lt {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ D) {z h : E} (hz : z ∈ closure D) (hh : h ≠ 0)
    {s : ℝ} (hs : diam D < s) :
    φ (z - s • (‖h‖⁻¹ • h)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hdist : dist z (z - s • (‖h‖⁻¹ • h)) ≤ diam D := by
    rw [← diam_closure]
    exact dist_le_diam_of_mem hDb.closure hz (subset_closure (hφ_supp hmem))
  have hs0 : 0 < s := diam_nonneg.trans_lt hs
  have hnorm_u : ‖‖h‖⁻¹ • h‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
  have hdist_eq : dist z (z - s • (‖h‖⁻¹ • h)) = s := by
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs0.le, hnorm_u, mul_one]
  linarith

/-- Finite-cutoff identity: for `z ∈ closure D` and `h ≠ 0`, each ray integral in `ilZeta` reduces
from `(0, ∞)` to the finite interval `(0, diam D]`. -/
theorem ilZeta_eq_integral_Ioc {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ D) (k : ℕ) {z h : E}
    (hz : z ∈ closure D) (hh : h ≠ 0) :
    ilZeta k φ z h =
      ∑ ν ∈ Finset.Icc k (Module.finrank ℝ E),
        ((Module.finrank ℝ E - k).choose (ν - k) : ℝ) •
          ((‖h‖ ^ ν)⁻¹ •
            (∫ s in Set.Ioc (0 : ℝ) (diam D), s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h))) • h) := by
  rw [ilZeta_of_ne_zero k φ z hh]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 3
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun s ⟨hsIoi, hsNotIoc⟩ ↦ ?_
  have hsgt : diam D < s := lt_of_not_ge fun hle ↦ hsNotIoc ⟨hsIoi, hle⟩
  rw [phi_sub_unit_eq_zero_of_diam_lt hDb hφ_supp hz hh hsgt, mul_zero]

variable [FiniteDimensional ℝ E]

/-- Interior contraction `u ↦ (ι_u : ⋀^{k+1} E →L ⋀^k E)` as a continuous linear map. -/
private def interiorContractLM (k : ℕ) :
    E →ₗ[ℝ] (⋀[ℝ]^(k + 1) E →L[ℝ] ⋀[ℝ]^k E) where
  toFun u := (interiorContract u k).toContinuousLinearMap
  map_add' u v := by
    ext1 ω; apply (alternatingFormEquiv E k).injective
    simp [alternatingFormEquiv_interiorContract]
  map_smul' c u := by
    ext1 ω; apply (alternatingFormEquiv E k).injective
    simp [alternatingFormEquiv_interiorContract]

private def interiorContractCLM (k : ℕ) :
    E →L[ℝ] (⋀[ℝ]^(k + 1) E →L[ℝ] ⋀[ℝ]^k E) :=
  (interiorContractLM (E := E) k).toContinuousLinearMap

private lemma norm_interiorContractCLM_le (k : ℕ) (u : E) :
    ‖(interiorContract u k).toContinuousLinearMap‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun ω ↦ norm_interiorContract_le u k ω

/-- The pointwise operator kernel `x, z ↦ ι_{\zeta_{k+1}(z, x - z)}` of the Iwaniec–Lutoborski
operator mapping `(k + 1)`-forms to `k`-forms. -/
@[expose, nolint defsWithUnderscore]
def ilOpKernel (k : ℕ) (φ : E → ℝ) (x z : E) :
    ⋀[ℝ]^(k + 1) E →L[ℝ] ⋀[ℝ]^k E :=
  (interiorContract (ilZeta (k + 1) φ z (x - z)) k).toContinuousLinearMap

theorem ilOpKernel_def (k : ℕ) (φ : E → ℝ) (x z : E) :
    ilOpKernel k φ x z =
      (interiorContract (ilZeta (k + 1) φ z (x - z)) k).toContinuousLinearMap :=
  rfl

@[simp]
theorem ilOpKernel_self (k : ℕ) (φ : E → ℝ) (x : E) :
    ilOpKernel k φ x x = 0 := by
  ext1 ω
  apply (alternatingFormEquiv E k).injective
  simp [ilOpKernel, alternatingFormEquiv_interiorContract]

/-- Evaluating `ilOpKernel k φ x z v` as an alternating `k`-form agrees with contracting the
`(k + 1)`-form `v` in its first slot by `\zeta_{k+1}(z, x - z)`. -/
@[simp]
theorem alternatingFormEquiv_ilOpKernel (k : ℕ) (φ : E → ℝ) (x z : E) (v : ⋀[ℝ]^(k + 1) E) :
    alternatingFormEquiv E k (ilOpKernel k φ x z v) =
      (alternatingFormEquiv E (k + 1) v).curryLeft (ilZeta (k + 1) φ z (x - z)) := by
  simp [ilOpKernel]

/-- Expansion of `ilOpKernel` in an orthonormal basis via the coordinate kernels `ilKernelCoord`. -/
theorem ilOpKernel_eq_sum_ilKernelCoord (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) (φ : E → ℝ) (x z : E) :
    ilOpKernel k φ x z =
      ∑ i : Fin (Module.finrank ℝ E),
        ilKernelCoord b (k + 1) φ i z (x - z) •
          (interiorContract (b i) k).toContinuousLinearMap := by
  have hexp : ilZeta (k + 1) φ z (x - z) =
      ∑ i : Fin (Module.finrank ℝ E), ilKernelCoord b (k + 1) φ i z (x - z) • b i := by
    conv_lhs => rw [← b.sum_repr' (ilZeta (k + 1) φ z (x - z))]
    rfl
  change interiorContractLM k (ilZeta (k + 1) φ z (x - z)) = _
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; rfl

/-- Weakly singular bound for the vector kernel `\zeta_k(z, h)` when `1 ≤ k`, `z ∈ closure D`,
and `0 < ‖h‖ ≤ diam D`. -/
theorem norm_ilZeta_le [Nontrivial E] {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ D) {M : ℝ} (hM : 0 ≤ M)
    (hφ_bound : ∀ y, |φ y| ≤ M) {k : ℕ} (hk : 1 ≤ k) {z h : E}
    (hz : z ∈ closure D) (hh : h ≠ 0) (hhd : ‖h‖ ≤ diam D) :
    ‖ilZeta k φ z h‖ ≤
      (2 : ℝ) ^ (Module.finrank ℝ E - k) * M * diam D ^ Module.finrank ℝ E *
        ‖h‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
  set n := Module.finrank ℝ E; set d := diam D
  have hd : 0 ≤ d := diam_nonneg
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hn : 1 ≤ n := Module.finrank_pos
  rw [ilZeta_eq_integral_Ioc hDb hφ_supp k hz hh]
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun ν ↦
      ((n - k).choose (ν - k) : ℝ) * (M * d ^ n * ‖h‖ ^ (1 - (n : ℝ)))) fun ν hν ↦ ?_).trans ?_
  · rcases Finset.mem_Icc.mp hν with ⟨hkν, hνn⟩
    have hν1 : 1 ≤ ν := hk.trans hkν
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hhpos.le ν)), Real.norm_eq_abs]
    have hint : |∫ s in Set.Ioc (0 : ℝ) d, s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h))| ≤ M * d ^ ν := by
      have h1 := norm_setIntegral_le_of_norm_le_const
        (f := fun s : ℝ ↦ s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h))) (s := Set.Ioc (0 : ℝ) d)
        (μ := volume) (C := d ^ (ν - 1) * M)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
          exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _) (hφ_bound _)
            (abs_nonneg _) (pow_nonneg hd _))
      rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hd, sub_zero] at h1
      calc _ ≤ d ^ (ν - 1) * M * d := h1
        _ = M * (d ^ (ν - 1) * d) := by ring
        _ = M * d ^ ν := by rw [← pow_succ, Nat.sub_add_cancel hν1]
    have hpow_h : (‖h‖ ^ ν)⁻¹ * ‖h‖ = ‖h‖ ^ (n - ν) * ‖h‖ ^ (1 - (n : ℝ)) := by
      have h1 : ‖h‖ ^ (1 - (n : ℝ)) = (‖h‖ ^ (n - 1))⁻¹ := by
        rw [show (1 : ℝ) - (n : ℝ) = -((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring, Real.rpow_neg hhpos.le, Real.rpow_natCast]
      have hsplit : ‖h‖ ^ (n - 1) = ‖h‖ ^ (n - ν) * ‖h‖ ^ (ν - 1) := by
        rw [← pow_add, show (n - ν) + (ν - 1) = n - 1 by omega]
      have hνsplit : ‖h‖ ^ ν = ‖h‖ ^ (ν - 1) * ‖h‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hν1]
      rw [h1, hsplit, hνsplit]; field_simp [hhpos.ne']
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc (‖h‖ ^ ν)⁻¹ *
          (|∫ s in Set.Ioc (0 : ℝ) d, s ^ (ν - 1) * φ (z - s • (‖h‖⁻¹ • h))| * ‖h‖)
        ≤ (‖h‖ ^ ν)⁻¹ * (M * d ^ ν * ‖h‖) := by gcongr
      _ = M * d ^ ν * ((‖h‖ ^ ν)⁻¹ * ‖h‖) := by ring
      _ = M * d ^ ν * (‖h‖ ^ (n - ν) * ‖h‖ ^ (1 - (n : ℝ))) := by rw [hpow_h]
      _ ≤ M * d ^ ν * (d ^ (n - ν) * ‖h‖ ^ (1 - (n : ℝ))) := by gcongr
      _ = M * (d ^ ν * d ^ (n - ν)) * ‖h‖ ^ (1 - (n : ℝ)) := by ring
      _ = M * d ^ n * ‖h‖ ^ (1 - (n : ℝ)) := by rw [← pow_add, Nat.add_sub_of_le hνn]
  · rw [← Finset.sum_mul]
    have hsum_le : (∑ ν ∈ Finset.Icc k n, ((n - k).choose (ν - k) : ℝ)) ≤ (2 : ℝ) ^ (n - k) := by
      by_cases hkn : k ≤ n
      · have hbij : ∑ ν ∈ Finset.Icc k n, (n - k).choose (ν - k) =
            ∑ j ∈ Finset.range (n - k + 1), (n - k).choose j := by
          refine Finset.sum_nbij (fun ν ↦ ν - k) (fun ν hν ↦ Finset.mem_range.mpr ?_)
            (fun ν₁ h₁ ν₂ h₂ h ↦ ?_) (fun j hj ↦ ⟨j + k, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩)
            (fun _ _ ↦ rfl)
          · rcases Finset.mem_Icc.mp hν with ⟨_, hνn⟩; omega
          · rcases Finset.mem_Icc.mp h₁ with ⟨_, _⟩
            rcases Finset.mem_Icc.mp h₂ with ⟨_, _⟩; dsimp only at h; omega
          · have := Finset.mem_range.mp hj; omega
          · dsimp only; omega
        rw [show (∑ ν ∈ Finset.Icc k n, ((n - k).choose (ν - k) : ℝ)) =
          ((∑ ν ∈ Finset.Icc k n, (n - k).choose (ν - k) : ℕ) : ℝ) by push_cast; rfl,
          hbij, Nat.sum_range_choose]
        push_cast; exact le_rfl
      · rw [Finset.Icc_eq_empty hkn, Finset.sum_empty]; positivity
    calc _ ≤ (2 : ℝ) ^ (n - k) * (M * d ^ n * ‖h‖ ^ (1 - (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (2 : ℝ) ^ (n - k) * M * d ^ n * ‖h‖ ^ (1 - (n : ℝ)) := by ring

/-- Weakly singular operator norm bound for `ilOpKernel k φ x z` on a bounded domain `D`. -/
theorem norm_ilOpKernel_le [Nontrivial E] {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ D) {M : ℝ} (hM : 0 ≤ M)
    (hφ_bound : ∀ y, |φ y| ≤ M) (k : ℕ) {x z : E}
    (hx : x ∈ closure D) (hz : z ∈ closure D) (hxz : x ≠ z) :
    ‖ilOpKernel k φ x z‖ ≤
      (2 : ℝ) ^ (Module.finrank ℝ E - (k + 1)) * M * diam D ^ Module.finrank ℝ E *
        ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
  have hdist : ‖x - z‖ ≤ diam D := by
    rw [← diam_closure, ← dist_eq_norm]
    exact dist_le_diam_of_mem hDb.closure hx hz
  exact (norm_interiorContractCLM_le k _).trans
    (norm_ilZeta_le hDb hφ_supp hM hφ_bound (Nat.succ_le_succ (Nat.zero_le k))
      hz (sub_ne_zero.mpr hxz) hdist)

private lemma exists_bound_of_continuous_tsupport_subset {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, |φ y| ≤ M := by
  obtain ⟨C, hC⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ closure D
  · exact (Real.norm_eq_abs _ ▸ hC y hy).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (subset_closure (hφ_supp h)), abs_zero]
    exact le_max_right _ _

/-- Continuity of the vector kernel `ilZeta k φ` away from `h = 0`. -/
theorem continuousOn_ilZeta {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ D) (k : ℕ) :
    ContinuousOn (Function.uncurry (ilZeta k φ)) (Set.univ ×ˢ {h : E | h ≠ 0}) := by
  obtain ⟨M, hM, hφ_bound⟩ := exists_bound_of_continuous_tsupport_subset hDb hφ_cont hφ_supp
  obtain ⟨R_D, hRD⟩ := hDb.subset_ball (0 : E)
  rw [(isOpen_univ.prod isOpen_ne).continuousOn_iff]
  rintro ⟨z₀, h₀⟩ ⟨_, hh₀⟩
  set S : ℝ := ‖z₀‖ + 1 + max R_D 0
  have hS : 0 ≤ S := by positivity
  have hnhds : (Metric.ball z₀ 1 ×ˢ {h : E | h ≠ 0} : Set (E × E)) ∈ 𝓝 (z₀, h₀) :=
    (isOpen_ball.prod isOpen_ne).mem_nhds ⟨mem_ball_self zero_lt_one, hh₀⟩
  have hIoi_eq : ∀ p ∈ (Metric.ball z₀ 1 ×ˢ {h : E | h ≠ 0} : Set (E × E)), ∀ ν : ℕ,
      (∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (p.1 - s • (‖p.2‖⁻¹ • p.2))) =
      ∫ s in Set.Ioc (0 : ℝ) S, s ^ (ν - 1) * φ (p.1 - s • (‖p.2‖⁻¹ • p.2)) := by
    rintro ⟨z, h⟩ ⟨hz, hh⟩ ν
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun s ⟨hsIoi, hsNotIoc⟩ ↦ ?_
    have hsgt : S < s := lt_of_not_ge fun hle ↦ hsNotIoc ⟨hsIoi, hle⟩
    have hphi0 : φ (z - s • (‖h‖⁻¹ • h)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hyD : ‖z - s • (‖h‖⁻¹ • h)‖ < R_D := mem_ball_zero_iff.mp (hRD (hφ_supp hmem))
      have hnorm_u : ‖‖h‖⁻¹ • h‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
      have hsz : ‖z‖ < ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        linarith [norm_sub_norm_le z z₀]
      have hlb : s - ‖z‖ ≤ ‖z - s • (‖h‖⁻¹ • h)‖ := by
        have htri := norm_sub_norm_le (s • (‖h‖⁻¹ • h)) z
        rw [norm_smul, Real.norm_of_nonneg hsIoi.le, hnorm_u, mul_one, norm_sub_rev] at htri
        exact htri
      linarith [le_max_left R_D 0]
    rw [hphi0, mul_zero]
  have hcont_int : ∀ ν : ℕ, ContinuousAt
      (fun p : E × E ↦ ∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (p.1 - s • (‖p.2‖⁻¹ • p.2)))
      (z₀, h₀) := fun ν ↦ by
    rw [continuousAt_congr (Filter.eventually_of_mem hnhds fun p hp ↦ hIoi_eq p hp ν)]
    refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ S ^ (ν - 1) * M)
      (Filter.Eventually.of_forall fun p ↦ (by fun_prop : Continuous fun s : ℝ ↦
        s ^ (ν - 1) * φ (p.1 - s • (‖p.2‖⁻¹ • p.2))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
        exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _) (hφ_bound _)
          (abs_nonneg _) (pow_nonneg hS _))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (Filter.Eventually.of_forall fun s ↦ by
        have hunit : ContinuousAt (fun p : E × E ↦ ‖p.2‖⁻¹ • p.2) (z₀, h₀) :=
          ((continuous_norm.comp continuous_snd).continuousAt.inv₀
            (norm_ne_zero_iff.mpr hh₀)).smul continuous_snd.continuousAt
        exact continuousAt_const.mul
          (hφ_cont.continuousAt.comp (continuous_fst.continuousAt.sub
            (continuousAt_const.smul hunit))))
  have hev_zeta : Function.uncurry (ilZeta k φ) =ᶠ[𝓝 (z₀, h₀)]
      fun p : E × E ↦ ∑ ν ∈ Finset.Icc k (Module.finrank ℝ E),
        ((Module.finrank ℝ E - k).choose (ν - k) : ℝ) •
          ((‖p.2‖ ^ ν)⁻¹ •
            (∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (p.1 - s • (‖p.2‖⁻¹ • p.2))) • p.2) :=
    Filter.eventually_of_mem hnhds fun p hp ↦ ilZeta_of_ne_zero k φ p.1 hp.2
  rw [continuousAt_congr hev_zeta]
  have hterm : ∀ ν : ℕ, ContinuousAt (fun p : E × E ↦
      ((Module.finrank ℝ E - k).choose (ν - k) : ℝ) • ((‖p.2‖ ^ ν)⁻¹ •
        (∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * φ (p.1 - s • (‖p.2‖⁻¹ • p.2))) • p.2)) (z₀, h₀) :=
    fun ν ↦ continuousAt_const.smul
      ((((continuous_norm.comp continuous_snd).pow ν).continuousAt.inv₀
        (pow_ne_zero ν (norm_ne_zero_iff.mpr hh₀))).smul
        ((hcont_int ν).smul continuous_snd.continuousAt))
  refine Finset.induction_on (Finset.Icc k (Module.finrank ℝ E))
    (by simp [continuousAt_const]) fun a s has ih ↦ by
      simp only [Finset.sum_insert has]; exact (hterm a).add ih

private lemma continuousOn_ilOpKernel {D : Set E} (hDb : Bornology.IsBounded D)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ D) (k : ℕ) :
    ContinuousOn (Function.uncurry (ilOpKernel k φ)) {p : E × E | p.1 ≠ p.2} :=
  (interiorContractCLM (E := E) k).continuous.comp_continuousOn <|
    (continuousOn_ilZeta hDb hφ_cont hφ_supp (k + 1)).comp
      (continuous_snd.prodMk (continuous_fst.sub continuous_snd)).continuousOn
      fun _ hp ↦ ⟨trivial, sub_ne_zero.mpr hp⟩

private def radialCutoff (δ t : ℝ) : ℝ := max 0 (min 1 (2 * t / δ - 1))

private lemma continuous_radialCutoff (δ : ℝ) : Continuous (radialCutoff δ) :=
  continuous_const.max (continuous_const.min
    (((continuous_const.mul continuous_id).div_const δ).sub continuous_const))

private lemma radialCutoff_nonneg (δ t : ℝ) : 0 ≤ radialCutoff δ t := le_max_left _ _

private lemma radialCutoff_le_one (δ t : ℝ) : radialCutoff δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ / 2) :
    radialCutoff δ t = 0 := by
  have hle : 2 * t / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; linarith
  simp [radialCutoff, min_eq_right (hle.trans zero_le_one), hle]

private lemma radialCutoff_eq_one_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    radialCutoff δ t = 1 := by
  have hge : 1 ≤ 2 * t / δ - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]; linarith
  simp [radialCutoff, min_eq_left hge]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuous_radialCutoff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : E → E → F} (hK : ContinuousOn (Function.uncurry K) {p : E × E | p.1 ≠ p.2})
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous (Function.uncurry fun x z ↦ radialCutoff δ ‖x - z‖ • K x z) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, z₀⟩
  by_cases hxz : x₀ = z₀
  · subst hxz
    have hopen : IsOpen {p : E × E | ‖p.1 - p.2‖ < δ / 2} :=
      isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const
    have h0 : ContinuousAt (fun _ : E × E ↦ (0 : F)) (x₀, x₀) := continuousAt_const
    refine h0.congr ?_
    filter_upwards [hopen.mem_nhds (show ‖x₀ - x₀‖ < δ / 2 by simp [half_pos hδ])] with p hp
    simp [Function.uncurry, radialCutoff_eq_zero_of_le hδ hp.le]
  · exact (((continuous_radialCutoff δ).comp
      (continuous_norm.comp (continuous_fst.sub continuous_snd))).continuousAt).smul
      (hK.continuousAt ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxz))

private lemma measurable_of_continuousOn_open_of_eq_zero {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : ContinuousOn f U) (hf0 : ∀ x ∉ U, f x = 0) :
    Measurable f := by
  classical
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun V hV ↦ ?_
  have hpre : f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (if (0 : Y) ∈ V then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> by_cases h0 : (0 : Y) ∈ V <;> simp [hx, h0, hf0]
  rw [hpre]
  refine (hf.isOpen_inter_preimage hU hV).measurableSet.union ?_
  split_ifs
  · exact hU.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

/-! #### Weakly Singular Kernel Estimates and Compactness via Young's Inequality -/

section KernelCompactness

variable [MeasurableSpace E] [BorelSpace E]

/-- Compactness of a continuous-kernel integral operator `Lp F₁ p (D) →L[ℝ] C(closure D, F₂)` via
Arzelà–Ascoli. -/
private lemma exists_compact_continuousMap_factor {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [ProperSpace F₂]
    {D : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hDb : Bornology.IsBounded (D : Set E))
    (K : E → E → (F₁ →L[ℝ] F₂)) (hK_cont : Continuous (Function.uncurry K)) :
    let _ : CompactSpace (closure (D : Set E)) :=
      isCompact_iff_compactSpace.mp hDb.isCompact_closure
    ∃ S : Lp F₁ p (volume.restrict (D : Set E)) →L[ℝ] C(closure (D : Set E), F₂),
      IsCompactOperator S ∧
      ∀ ω (x : closure (D : Set E)), S ω x = ∫ z in (D : Set E), K x.1 z (ω z) := by
  set Kset : Set E := closure (D : Set E)
  have hK_comp : IsCompact Kset := hDb.isCompact_closure
  let _ : CompactSpace Kset := isCompact_iff_compactSpace.mp hK_comp
  have hp : 1 ≤ p := Fact.out; have hD_lt : volume (D : Set E) < ∞ := hDb.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict (D : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_lt⟩
  obtain ⟨M_K, hMK⟩ := (hK_comp.prod hK_comp).exists_bound_of_continuousOn hK_cont.continuousOn
  set MK : ℝ := max M_K 0; have hMK_nn : 0 ≤ MK := le_max_right _ _
  have hMK_le : ∀ x ∈ Kset, ∀ z ∈ Kset, ‖K x z‖ ≤ MK := fun x hx z hz ↦
    (hMK (x, z) ⟨hx, hz⟩).trans (le_max_left _ _)
  have hunif : UniformContinuousOn (Function.uncurry K) (Kset ×ˢ Kset) :=
    (hK_comp.prod hK_comp).uniformContinuousOn_of_continuous hK_cont.continuousOn
  set Cp : ℝ := ((volume (D : Set E)) ^ (1 - 1 / p.toReal)).toReal
  have hCp_nn : 0 ≤ Cp := ENNReal.toReal_nonneg
  have hL1_le : ∀ ω : Lp F₁ p (volume.restrict (D : Set E)),
      ∫ z in (D : Set E), ‖ω z‖ ≤ Cp * ‖ω‖ := fun ω ↦ by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (D : Set E))
      hp (Lp.aestronglyMeasurable ω)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h1
    have hne : eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) *
        (volume (D : Set E)) ^ (1 - 1 / p.toReal) ≠ ∞ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_ne_top ω) <| ENNReal.rpow_ne_top_of_nonneg (by
        rcases eq_or_ne p ∞ with rfl | hp_nt
        · simp
        · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_nt hp
          exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by linarith))) hD_lt.ne
    have hto := ENNReal.toReal_mono hne h1
    rw [ENNReal.toReal_mul, ← Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm
      (Lp.aestronglyMeasurable ω), ← integral_norm_eq_lintegral_eNorm
      (Lp.aestronglyMeasurable ω)] at hto
    simpa [Cp, mul_comm] using hto
  have hint_x : ∀ (ω : Lp F₁ p (volume.restrict (D : Set E))) (x : Kset),
      IntegrableOn (fun z ↦ K x.1 z (ω z)) (D : Set E) volume := fun ω x ↦ by
    refine (((Lp.memLp ω).integrable hp).norm.const_mul MK).mono'
      ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
          (Lp.aestronglyMeasurable ω))) ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
    exact ((K x.1 z).le_opNorm (ω z)).trans
      (mul_le_mul_of_nonneg_right (hMK_le x.1 x.2 z (subset_closure hz)) (norm_nonneg _))
  have hmod : ∀ ε : ℝ, 0 < ε → ∃ δ' > 0, ∀ x₁ x₂ : Kset, dist x₁ x₂ < δ' →
      ∀ ω : Lp F₁ p (volume.restrict (D : Set E)),
        ‖(∫ z in (D : Set E), K x₁.1 z (ω z)) - (∫ z in (D : Set E), K x₂.1 z (ω z))‖ ≤
          ε * Cp * ‖ω‖ := fun ε hε ↦ by
    obtain ⟨δ', hδ', hδ'_le⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
    refine ⟨δ', hδ', fun x₁ x₂ hx ω ↦ ?_⟩
    rw [← integral_sub (hint_x ω x₁) (hint_x ω x₂)]
    calc ‖∫ z in (D : Set E), (K x₁.1 z (ω z) - K x₂.1 z (ω z))‖
        ≤ ∫ z in (D : Set E), ‖K x₁.1 z (ω z) - K x₂.1 z (ω z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in (D : Set E), ε * ‖ω z‖ := by
          refine integral_mono_ae ((hint_x ω x₁).sub (hint_x ω x₂)).norm
            (((Lp.memLp ω).integrable hp).norm.const_mul ε) ?_
          filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
          have hdp : dist (x₁.1, z) (x₂.1, z) < δ' := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx
          have hKd : ‖K x₁.1 z - K x₂.1 z‖ < ε := by
            simpa [dist_eq_norm, Function.uncurry] using
              hδ'_le (x₁.1, z) ⟨x₁.2, subset_closure hz⟩ (x₂.1, z) ⟨x₂.2, subset_closure hz⟩ hdp
          exact (show ‖K x₁.1 z (ω z) - K x₂.1 z (ω z)‖ = ‖(K x₁.1 z - K x₂.1 z) (ω z)‖ by
              rw [sub_apply]).trans_le (((K x₁.1 z - K x₂.1 z).le_opNorm (ω z)).trans
              (mul_le_mul_of_nonneg_right hKd.le (norm_nonneg _)))
      _ = ε * ∫ z in (D : Set E), ‖ω z‖ := integral_const_mul _ _
      _ ≤ ε * (Cp * ‖ω‖) := mul_le_mul_of_nonneg_left (hL1_le ω) hε.le
      _ = ε * Cp * ‖ω‖ := by ring
  have hS_cont : ∀ ω : Lp F₁ p (volume.restrict (D : Set E)),
      Continuous (fun x : Kset ↦ ∫ z in (D : Set E), K x.1 z (ω z)) := fun ω ↦ by
    rw [Metric.continuous_iff]; intro x₁ ε hε
    have hden : 0 < Cp * ‖ω‖ + 1 := by positivity
    obtain ⟨δ', hδ', hδ'_bound⟩ := hmod (ε / (Cp * ‖ω‖ + 1)) (div_pos hε hden)
    refine ⟨δ', hδ', fun x₂ hx ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    calc _ ≤ (ε / (Cp * ‖ω‖ + 1)) * Cp * ‖ω‖ := hδ'_bound x₁ x₂ (by rwa [dist_comm]) ω
      _ = ε * (Cp * ‖ω‖ / (Cp * ‖ω‖ + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hε
      _ = ε := mul_one ε
  have hS_pt : ∀ (ω : Lp F₁ p (volume.restrict (D : Set E))) (x : Kset),
      ‖∫ z in (D : Set E), K x.1 z (ω z)‖ ≤ MK * Cp * ‖ω‖ := fun ω x ↦ by
    calc ‖∫ z in (D : Set E), K x.1 z (ω z)‖
        ≤ ∫ z in (D : Set E), ‖K x.1 z (ω z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in (D : Set E), MK * ‖ω z‖ := by
          refine integral_mono_ae (hint_x ω x).norm
            (((Lp.memLp ω).integrable hp).norm.const_mul MK) ?_
          filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
          exact ((K x.1 z).le_opNorm (ω z)).trans
            (mul_le_mul_of_nonneg_right (hMK_le x.1 x.2 z (subset_closure hz)) (norm_nonneg _))
      _ = MK * ∫ z in (D : Set E), ‖ω z‖ := integral_const_mul _ _
      _ ≤ MK * (Cp * ‖ω‖) := mul_le_mul_of_nonneg_left (hL1_le ω) hMK_nn
      _ = MK * Cp * ‖ω‖ := by ring
  let S_lin : Lp F₁ p (volume.restrict (D : Set E)) →ₗ[ℝ] C(Kset, F₂) :=
    { toFun := fun ω ↦ ⟨fun x ↦ ∫ z in (D : Set E), K x.1 z (ω z), hS_cont ω⟩
      map_add' := fun ω₁ ω₂ ↦ by
        ext1 x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← integral_add (hint_x ω₁ x) (hint_x ω₂ x)]
        exact integral_congr_ae <| (Lp.coeFn_add ω₁ ω₂).mono fun z hz ↦ by
          dsimp only; rw [hz, Pi.add_apply, map_add]
      map_smul' := fun c ω ↦ by
        ext1 x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae <| (Lp.coeFn_smul c ω).mono fun z hz ↦ by
          dsimp only; rw [hz, Pi.smul_apply, map_smul] }
  let S : Lp F₁ p (volume.restrict (D : Set E)) →L[ℝ] C(Kset, F₂) :=
    S_lin.mkContinuous (MK * Cp) fun ω ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ hS_pt ω x
  have hS_comp : IsCompactOperator S := by
    change IsCompactOperator (S : Lp F₁ p (volume.restrict (D : Set E)) →ₗ[ℝ] C(Kset, F₂))
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall
      (S : Lp F₁ p (volume.restrict (D : Set E)) →ₗ[ℝ] C(Kset, F₂)) zero_lt_one]
    have hrange : (S : Lp F₁ p (volume.restrict (D : Set E)) →ₗ[ℝ] C(Kset, F₂)) ''
        Metric.closedBall 0 1 =
        Set.range (fun ω : Metric.closedBall (0 : Lp F₁ p (volume.restrict (D : Set E))) 1 ↦
          S ω.1) := by ext y; simp
    rw [hrange]
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous (fun x₁ ↦ ?_) (fun x ↦ ?_)
    · rw [Metric.equicontinuousAt_iff]; intro ε hε
      have hden : 0 < Cp + 1 := by positivity
      obtain ⟨δ', hδ', hδ'_bound⟩ := hmod (ε / (Cp + 1)) (div_pos hε hden)
      refine ⟨δ', hδ', fun x₂ hx ω ↦ ?_⟩
      have hω1 : ‖ω.1‖ ≤ 1 := mem_closedBall_zero_iff.mp ω.2
      rw [dist_eq_norm]
      calc ‖S ω.1 x₁ - S ω.1 x₂‖
          ≤ (ε / (Cp + 1)) * Cp * ‖ω.1‖ := hδ'_bound x₁ x₂ (by rwa [dist_comm]) ω.1
        _ ≤ (ε / (Cp + 1)) * Cp * 1 := by gcongr
        _ = ε * (Cp / (Cp + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hε
        _ = ε := mul_one ε
    · refine ⟨Metric.closedBall (0 : F₂) (MK * Cp), isCompact_closedBall _ _, fun ω ↦ ?_⟩
      have hω1 : ‖ω.1‖ ≤ 1 := mem_closedBall_zero_iff.mp ω.2
      rw [mem_closedBall_zero_iff]
      exact (hS_pt ω.1 x).trans (by simpa using mul_le_mul_of_nonneg_left hω1 (by positivity))
  exact ⟨S, hS_comp, fun _ _ ↦ rfl⟩

/-- Continuous linear inclusion `C(closure D, F₂) →L[ℝ] Lp F₂ q (volume.restrict D)`. -/
private lemma exists_continuousMap_to_lp {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {D : Opens E} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E)) :
    let _ : CompactSpace (closure (D : Set E)) :=
      isCompact_iff_compactSpace.mp hDb.isCompact_closure
    ∃ J : C(closure (D : Set E), F₂) →L[ℝ] Lp F₂ q (volume.restrict (D : Set E)),
      ∀ g, ∀ᵐ x ∂volume.restrict (D : Set E), ∀ hx : x ∈ closure (D : Set E),
        ((J g : Lp F₂ q (volume.restrict (D : Set E))) : E → F₂) x = g ⟨x, hx⟩ := by
  classical
  set Kset : Set E := closure (D : Set E)
  let _ : CompactSpace Kset := isCompact_iff_compactSpace.mp hDb.isCompact_closure
  have hD_lt : volume (D : Set E) < ∞ := hDb.measure_lt_top
  let extFn : C(Kset, F₂) → E → F₂ := fun g x ↦ if hx : x ∈ Kset then g ⟨x, hx⟩ else 0
  have hest : ∀ g : C(Kset, F₂),
      eLpNorm (extFn g) q (volume.restrict (D : Set E)) ≤
        (volume (D : Set E)) ^ q.toReal⁻¹ * ENNReal.ofReal ‖g‖ := fun g ↦ by
    have hcont_on : ContinuousOn (extFn g) (D : Set E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (g.continuous.comp (continuous_inclusion subset_closure)).congr
        fun x ↦ by simp [extFn, Kset, subset_closure x.2]
    have hb := eLpNorm_le_of_ae_bound (p := q) (μ := volume.restrict (D : Set E)) (C := ‖g‖)
      (hcont_on.aestronglyMeasurable D.isOpen.measurableSet)
      (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Kset
        · simp [extFn, dite_eq_left hx, ContinuousMap.norm_coe_le_norm]
        · simp [extFn, dite_eq_right hx, norm_nonneg])
    rwa [Measure.restrict_apply_univ] at hb
  have hJ_mem : ∀ g : C(Kset, F₂), MemLp (extFn g) q (volume.restrict (D : Set E)) := fun g ↦
    (hest g).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hD_lt.ne) ENNReal.ofReal_lt_top)
  set Cq : ℝ := ((volume (D : Set E)) ^ q.toReal⁻¹).toReal
  let J_lin : C(Kset, F₂) →ₗ[ℝ] Lp F₂ q (volume.restrict (D : Set E)) :=
    { toFun := fun g ↦ (hJ_mem g).toLp _
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(hJ_mem (g₁ + g₂)).coeFn_toLp, (hJ_mem g₁).coeFn_toLp,
          (hJ_mem g₂).coeFn_toLp, Lp.coeFn_add ((hJ_mem g₁).toLp _) ((hJ_mem g₂).toLp _)]
          with x h12 h1 h2 hadd
        rw [h12, hadd, Pi.add_apply, h1, h2]; by_cases hx : x ∈ Kset <;> simp [extFn, hx]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(hJ_mem (c • g)).coeFn_toLp, (hJ_mem g).coeFn_toLp,
          Lp.coeFn_smul c ((hJ_mem g).toLp _)] with x hc h1 hsmul
        rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, h1]
        by_cases hx : x ∈ Kset <;> simp [extFn, hx] }
  refine ⟨J_lin.mkContinuous Cq fun g ↦ ?_, fun g ↦ (hJ_mem g).coeFn_toLp.mono fun x hx hxK ↦ ?_⟩
  · change ‖(hJ_mem g).toLp _‖ ≤ Cq * ‖g‖
    rw [Lp.norm_def, eLpNorm_congr_ae (hJ_mem g).coeFn_toLp]
    have hne := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (y := q.toReal⁻¹) (by positivity) hD_lt.ne)
      (ENNReal.ofReal_ne_top (r := ‖g‖))
    calc (eLpNorm (extFn g) q (volume.restrict (D : Set E))).toReal
        ≤ ((volume (D : Set E)) ^ q.toReal⁻¹ * ENNReal.ofReal ‖g‖).toReal :=
          ENNReal.toReal_mono hne (hest g)
      _ = Cq * ‖g‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  · change ((hJ_mem g).toLp _ : E → F₂) x = g ⟨x, hxK⟩
    rw [hx]; exact dite_eq_left hxK

private lemma isCompactOperator_of_continuous_kernel {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [ProperSpace F₂]
    {D : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hDb : Bornology.IsBounded (D : Set E))
    (K : E → E → (F₁ →L[ℝ] F₂)) (hK_cont : Continuous (Function.uncurry K))
    (T : Lp F₁ p (volume.restrict (D : Set E)) →L[ℝ] Lp F₂ q (volume.restrict (D : Set E)))
    (hT_ae : ∀ ω, ((T ω : Lp F₂ q (volume.restrict (D : Set E))) : E → F₂)
      =ᵐ[volume.restrict (D : Set E)] fun x ↦ ∫ z in (D : Set E), K x z (ω z)) :
    IsCompactOperator T := by
  let _ : CompactSpace (closure (D : Set E)) := isCompact_iff_compactSpace.mp hDb.isCompact_closure
  obtain ⟨S, hS_comp, hS_apply⟩ := exists_compact_continuousMap_factor (p := p) hDb K hK_cont
  obtain ⟨J, hJ_ae⟩ := exists_continuousMap_to_lp (F₂ := F₂) (q := q) hDb
  have hfac : (T : Lp F₁ p (volume.restrict (D : Set E)) →
      Lp F₂ q (volume.restrict (D : Set E))) = J ∘ S := funext fun ω ↦ Lp.ext <| by
    filter_upwards [hT_ae ω, hJ_ae (S ω), ae_restrict_mem D.isOpen.measurableSet]
      with x hxT hxJ hxD
    rw [hxT, Function.comp_apply, hxJ (subset_closure hxD), hS_apply]
  rw [hfac]; exact hS_comp.clm_comp J

variable (E) in
private def youngRadialBound (p q : ℝ≥0∞) (R : ℝ) : ℝ :=
  let n := Module.finrank ℝ E
  let r := (1 + (max p q)⁻¹ - p⁻¹)⁻¹
  ((n : ℝ) * volume.real (Metric.ball (0 : E) 1) *
    (R ^ ((n : ℝ) + (1 - (n : ℝ)) * r.toReal) /
      ((n : ℝ) + (1 - (n : ℝ)) * r.toReal))) ^ (1 / r.toReal)

variable [Nontrivial E]

private lemma ae_lt_top_of_eLpNorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hlt : eLpNorm F q μ < ∞) :
    ∀ᵐ x ∂μ, F x < ∞ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hF.aestronglyMeasurable] at hlt
    exact (ae_le_eLpNormEssSup (f := F) (μ := μ)).mono fun x hx ↦
      lt_of_le_of_lt (by simpa using hx) hlt
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hF.aestronglyMeasurable] at hlt
    simp only [eNorm_eq_self] at hlt
    have hlint : ∫⁻ x, F x ^ q.toReal ∂μ < ∞ := by
      by_contra hge
      rw [top_le_iff.mp (not_lt.mp hge), ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ∞ hlt
    filter_upwards [ae_lt_top' (hF.pow_const q.toReal) hlint.ne] with x hx
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.top_rpow_of_pos hqr] at hx
    exact lt_irrefl ∞ hx

omit [MeasurableSpace E] [BorelSpace E] in
private lemma young_params {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    let q' := max p q
    let r := (1 + q'⁻¹ - p⁻¹)⁻¹
    q ≤ q' ∧ 1 ≤ q' ∧ 1 ≤ r ∧ r ≠ 0 ∧ r ≠ ∞ ∧
      p⁻¹ + r⁻¹ = 1 + q'⁻¹ ∧
      -(Module.finrank ℝ E : ℝ) < (1 - (Module.finrank ℝ E : ℝ)) * r.toReal := by
  set n := Module.finrank ℝ E; set q' := max p q; set r := (1 + q'⁻¹ - p⁻¹)⁻¹
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hqq' : q ≤ q' := le_max_right p q
  have h1q' : 1 ≤ q' := hp.trans (le_max_left p q)
  have hp1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hr_inv : r⁻¹ = 1 + q'⁻¹ - p⁻¹ := inv_inv _
  have h1r : 1 ≤ r := by
    have hq'p : q'⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr (le_max_left p q)
    rw [← ENNReal.inv_le_one, hr_inv]; exact tsub_le_iff_right.mpr (by gcongr)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le h1r).ne'
  have hsum : p⁻¹ + r⁻¹ = 1 + q'⁻¹ := by
    rw [hr_inv]; exact add_tsub_cancel_of_le (hp1.trans le_self_add)
  have hlt_q' : p⁻¹ < q'⁻¹ + (n : ℝ≥0∞)⁻¹ := by
    rcases le_total p q with hle | hle
    · simpa [q', max_eq_right hle] using hpq
    · rw [show q' = p from max_eq_left hle]
      exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)).ne'
  have hr_inv_pos : 0 < r⁻¹ := by
    rw [hr_inv]; refine tsub_pos_iff_lt.mpr ?_
    have hn_le : (n : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast hn1)
    calc p⁻¹ < q'⁻¹ + (n : ℝ≥0∞)⁻¹ := hlt_q'
      _ ≤ q'⁻¹ + 1 := by gcongr
      _ = 1 + q'⁻¹ := add_comm _ _
  have hr_top : r ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.inv_top] at hr_inv_pos; exact lt_irrefl 0 hr_inv_pos
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hreal_ineq : -(n : ℝ) < (1 - (n : ℝ)) * r.toReal := by
    have hp_nt : p⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
    have hq'_nt : q'⁻¹ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr h1q')
    have hn_nt : (n : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hlt_real : (p⁻¹).toReal < (q'⁻¹).toReal + (n : ℝ)⁻¹ := by
      have h1 := (ENNReal.toReal_lt_toReal hp_nt (ENNReal.add_ne_top.2 ⟨hq'_nt, hn_nt⟩)).2 hlt_q'
      rwa [ENNReal.toReal_add hq'_nt hn_nt, show ((n : ℝ≥0∞)⁻¹).toReal = (n : ℝ)⁻¹ by simp] at h1
    have hrinv_real : r.toReal⁻¹ = 1 + (q'⁻¹).toReal - (p⁻¹).toReal := by
      rw [← ENNReal.toReal_inv, hr_inv, ENNReal.toReal_sub_of_le (hp1.trans le_self_add)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hq'_nt⟩),
        ENNReal.toReal_add ENNReal.one_ne_top hq'_nt, ENNReal.toReal_one]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h2 := mul_lt_mul_of_pos_right (show 1 - (n : ℝ)⁻¹ < r.toReal⁻¹ by linarith)
      (mul_pos hn_pos hr_pos)
    rw [show (1 - (n : ℝ)⁻¹) * ((n : ℝ) * r.toReal) = ((n : ℝ) - 1) * r.toReal by
        field_simp [hn_pos.ne'],
      show r.toReal⁻¹ * ((n : ℝ) * r.toReal) = (n : ℝ) by field_simp [hr_pos.ne']] at h2
    linarith
  exact ⟨hqq', h1q', h1r, hr0, hr_top, hsum, hreal_ineq⟩

private lemma youngRadialBound_nonneg {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ youngRadialBound E p q R := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := young_params (E := E) hp hpq
  exact Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      (div_nonneg (Real.rpow_nonneg hR _) (by linarith))) _

private lemma eLpNorm_radialKernel_eq {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) {R : ℝ} (hR : 0 ≤ R) :
    eLpNorm ((Metric.ball (0 : E) R).indicator
      fun h : E ↦ ‖h‖ₑ ^ (1 - (Module.finrank ℝ E : ℝ)))
      ((1 + (max p q)⁻¹ - p⁻¹)⁻¹) volume =
      ENNReal.ofReal (youngRadialBound E p q R) := by
  set n := Module.finrank ℝ E; set r := (1 + (max p q)⁻¹ - p⁻¹)⁻¹; set s := (1 - (n : ℝ)) * r.toReal
  obtain ⟨_, _, _, hr0, hr_top, _, hs⟩ := young_params (E := E) hp hpq
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hmeas : AEMeasurable ((Metric.ball (0 : E) R).indicator
      fun h : E ↦ ‖h‖ₑ ^ (1 - (n : ℝ))) volume :=
    ((measurable_eNorm.pow_const _).indicator measurableSet_ball).aemeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hmeas.aestronglyMeasurable]
  have hfun : (fun h : E ↦
      ‖(Metric.ball (0 : E) R).indicator (fun y : E ↦ ‖y‖ₑ ^ (1 - (n : ℝ))) h‖ₑ ^ r.toReal) =
      (Metric.ball (0 : E) R).indicator (fun y : E ↦ ‖y‖ₑ ^ s) := funext fun h ↦ by
    by_cases hh : h ∈ Metric.ball (0 : E) R
    · simp only [Set.indicator_of_mem hh, eNorm_eq_self, ← ENNReal.rpow_mul, s]
    · simp [Set.indicator_of_notMem hh, ENNReal.zero_rpow_of_pos hrpos]
  rw [hfun, lintegral_indicator measurableSet_ball,
    ← Measure.restrict_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume (0 : E) R)]
  have hsub : (fun y : E ↦ ‖y‖ₑ ^ s) = fun y : E ↦ ‖(0 : E) - y‖ₑ ^ s := by funext y; simp
  have hnn : 0 ≤ (n : ℝ) * volume.real (Metric.ball (0 : E) 1) *
      (R ^ ((n : ℝ) + s) / ((n : ℝ) + s)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      (div_nonneg (Real.rpow_nonneg hR _) (by linarith))
  rw [hsub, TauCeti.setLIntegral_closedBall_enorm_sub_rpow hs hR (0 : E)]
  dsimp only [youngRadialBound, n, r, s] at hnn ⊢
  rw [← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]

/-- Norm and integrability estimates for a weakly singular integral operator on finite-dimensional
normed spaces `F₁, F₂`. -/
private lemma kernelIntegral_estimates {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {D : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hDb : Bornology.IsBounded (D : Set E)) (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (K : E → E → (F₁ →L[ℝ] F₂)) (hK_meas : Measurable (Function.uncurry K))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hK_bound : ∀ x ∈ (D : Set E), ∀ z ∈ (D : Set E), x ≠ z →
      ‖K x z‖ ≤ if ‖x - z‖ < R then C * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) else 0)
    (ω : Lp F₁ p (volume.restrict (D : Set E))) :
    AEStronglyMeasurable (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) (volume.restrict (D : Set E)) ∧
    (∀ᵐ x ∂volume.restrict (D : Set E), IntegrableOn (fun z ↦ K x z (ω z)) (D : Set E) volume) ∧
    eLpNorm (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q (volume.restrict (D : Set E)) ≤
      ENNReal.ofReal (C * ((volume (D : Set E)) ^ (1 / q.toReal - 1 / (max p q).toReal)).toReal *
        youngRadialBound E p q R) * eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) := by
  set n := Module.finrank ℝ E; set q' := max p q; set r := (1 + q'⁻¹ - p⁻¹)⁻¹
  have hp : 1 ≤ p := Fact.out; have hq : 1 ≤ q := Fact.out
  obtain ⟨hqq', h1q', h1r, _, _, hsum, _⟩ := young_params (E := E) hp hpq
  set g : E → ℝ≥0∞ := (Metric.ball (0 : E) R).indicator fun h : E ↦ ‖h‖ₑ ^ (1 - (n : ℝ))
  have hg_meas : AEMeasurable g volume :=
    ((measurable_eNorm.pow_const _).indicator measurableSet_ball).aemeasurable
  have hg_norm : eLpNorm g r volume = ENNReal.ofReal (youngRadialBound E p q R) :=
    eLpNorm_radialKernel_eq hp hpq hR
  set V_factor : ℝ≥0∞ := (volume (D : Set E)) ^ (1 / q.toReal - 1 / q'.toReal)
  have hV_nt : V_factor ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hDb.measure_lt_top.ne
    rcases eq_or_ne q' ∞ with hq'top | hq'nt
    · simp [hq'top]
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' (ne_top_of_le_ne_top hq'nt hqq'))
        (ENNReal.toReal_mono hq'nt hqq'))
  set f_ext : E → ℝ≥0∞ := (D : Set E).indicator fun z ↦ ‖ω z‖ₑ
  have hω_m : AEStronglyMeasurable (ω : E → F₁) (volume.restrict (D : Set E)) :=
    Lp.aestronglyMeasurable ω
  have hf_m : AEMeasurable f_ext volume :=
    (aemeasurable_indicator_iff D.isOpen.measurableSet).mpr hω_m.eNorm
  have hf_norm : eLpNorm f_ext p volume = eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) := by
    have h1 : f_ext = fun z ↦ ‖(D : Set E).indicator (ω : E → F₁) z‖ₑ := funext fun z ↦ by
      by_cases hz : z ∈ (D : Set E) <;> simp [f_ext, hz]
    rw [h1, eLpNorm_eNorm _ ((aestronglyMeasurable_indicator_iff D.isOpen.measurableSet).mpr hω_m),
      eLpNorm_indicator_eq_eLpNorm_restrict D.isOpen.measurableSet.nullMeasurableSet]
  have hpt : ∀ x ∈ (D : Set E),
      ∫⁻ z in (D : Set E), ‖K x z (ω z)‖ₑ ∂volume ≤ ENNReal.ofReal C * (f_ext ⋆ₗ[volume] g) x := by
    intro x hx
    rw [lconvolution_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hconv_eq : ∫⁻ z, ENNReal.ofReal C * (f_ext z * g (-z + x)) ∂volume =
        ∫⁻ z in (D : Set E), ENNReal.ofReal C * (‖ω z‖ₑ * g (x - z)) ∂volume := by
      rw [← lintegral_indicator D.isOpen.measurableSet]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ (D : Set E) <;> simp [f_ext, hz, neg_add_eq_sub]
    rw [hconv_eq]
    refine setLIntegral_mono_ae' D.isOpen.measurableSet ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) x)] with z hzx hz
    have hxz : x ≠ z := fun h ↦ hzx (h.symm ▸ rfl)
    refine ((K x z).le_opENorm (ω z)).trans ?_
    have hKb : ‖K x z‖ₑ ≤ ENNReal.ofReal C * g (x - z) := by
      have hb := hK_bound x hx z hz hxz
      by_cases hlt : ‖x - z‖ < R
      · rw [ite_eq_left hlt] at hb
        have hmem : x - z ∈ Metric.ball (0 : E) R := by rwa [mem_ball_zero_iff]
        have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
        dsimp only [g]
        rw [Set.indicator_of_mem hmem, ← ofReal_norm (K x z), ← ofReal_norm (x - z),
          ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal hb
      · rw [ite_eq_right hlt] at hb
        rw [← ofReal_norm, le_antisymm hb (norm_nonneg _), ENNReal.ofReal_zero]; exact bot_le
    calc ‖K x z‖ₑ * ‖ω z‖ₑ ≤ (ENNReal.ofReal C * g (x - z)) * ‖ω z‖ₑ :=
          mul_le_mul_of_nonneg_right hKb bot_le
      _ = ENNReal.ofReal C * (‖ω z‖ₑ * g (x - z)) := by ring
  have hprod_m : AEStronglyMeasurable (fun p : E × E ↦ K p.1 p.2 (ω p.2))
      ((volume.restrict (D : Set E)).prod (volume.restrict (D : Set E))) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F₁) (F := F₂)).continuous.comp_aestronglyMeasurable
      (hK_meas.aestronglyMeasurable.prodMk hω_m.comp_snd)
  have hT_m : AEStronglyMeasurable (fun x ↦ ∫ z in (D : Set E), K x z (ω z))
      (volume.restrict (D : Set E)) := hprod_m.integral_prod_right'
  have hyoung : eLpNorm (f_ext ⋆ₗ[volume] g) q' volume ≤
      eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) *
        ENNReal.ofReal (youngRadialBound E p q R) := by
    rw [← hf_norm, ← hg_norm]; exact eLpNorm_lconvolution_le hp h1r hsum hf_m hg_meas
  have hconv_fin : ∀ᵐ x ∂volume, (f_ext ⋆ₗ[volume] g) x < ∞ :=
    ae_lt_top_of_eLpNorm_lt_top (aemeasurable_lconvolution hf_m hg_meas) h1q'
      (hyoung.trans_lt (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top ω) ENNReal.ofReal_lt_top))
  have hInt_ae : ∀ᵐ x ∂volume.restrict (D : Set E),
      IntegrableOn (fun z ↦ K x z (ω z)) (D : Set E) volume := by
    filter_upwards [ae_restrict_of_ae hconv_fin, ae_restrict_mem D.isOpen.measurableSet,
      hprod_m.prodMk_left] with x hxfin hxD hxmeas
    exact ⟨hxmeas, (hpt x hxD).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxfin)⟩
  have hnorm_le : eLpNorm (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q
      (volume.restrict (D : Set E)) ≤
      ENNReal.ofReal (C * V_factor.toReal * youngRadialBound E p q R) *
        eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) := by
    have h1 : eLpNorm (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q'
        (volume.restrict (D : Set E)) ≤
        ENNReal.ofReal C * eLpNorm (f_ext ⋆ₗ[volume] g) q' volume :=
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q' hT_m <|
        (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx ↦
          (eNorm_integral_le_lintegral_eNorm _).trans
            (by simpa [eNorm_eq_self] using hpt x hx)).trans
        (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ Measure.restrict_le_self) bot_le)
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (D : Set E)) hqq' hT_m
    rw [Measure.restrict_apply_univ] at h2
    calc eLpNorm (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q (volume.restrict (D : Set E))
        ≤ eLpNorm (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q' (volume.restrict (D : Set E)) *
            V_factor := h2
      _ ≤ (ENNReal.ofReal C * eLpNorm (f_ext ⋆ₗ[volume] g) q' volume) * V_factor := by gcongr
      _ ≤ (ENNReal.ofReal C * (eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) *
            ENNReal.ofReal (youngRadialBound E p q R))) * V_factor := by gcongr
      _ = ENNReal.ofReal (C * V_factor.toReal * youngRadialBound E p q R) *
            eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E)) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hC ENNReal.toReal_nonneg),
              ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hV_nt]; ring
  exact ⟨hT_m, hInt_ae, hnorm_le⟩

/-- Existence and norm bound for a weakly singular integral operator on `Lp`. -/
private lemma kernelIntegral_exists_clm {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {D : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hDb : Bornology.IsBounded (D : Set E)) (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (K : E → E → (F₁ →L[ℝ] F₂)) (hK_meas : Measurable (Function.uncurry K))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hK_bound : ∀ x ∈ (D : Set E), ∀ z ∈ (D : Set E), x ≠ z →
      ‖K x z‖ ≤ if ‖x - z‖ < R then C * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) else 0) :
    ∃ T : Lp F₁ p (volume.restrict (D : Set E)) →L[ℝ] Lp F₂ q (volume.restrict (D : Set E)),
      (∀ ω : Lp F₁ p (volume.restrict (D : Set E)),
        ((T ω : Lp F₂ q (volume.restrict (D : Set E))) : E → F₂)
          =ᵐ[volume.restrict (D : Set E)] fun x ↦ ∫ z in (D : Set E), K x z (ω z)) ∧
      (∀ ω : Lp F₁ p (volume.restrict (D : Set E)),
        ∀ᵐ x ∂volume.restrict (D : Set E),
          IntegrableOn (fun z ↦ K x z (ω z)) (D : Set E) volume) ∧
      ‖T‖ ≤
        C * ((volume (D : Set E)) ^ (1 / q.toReal - 1 / (max p q).toReal)).toReal *
          youngRadialBound E p q R := by
  set B : ℝ := C * ((volume (D : Set E)) ^ (1 / q.toReal - 1 / (max p q).toReal)).toReal *
    youngRadialBound E p q R
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg)
    (youngRadialBound_nonneg (E := E) Fact.out hpq hR)
  have hest := fun ω ↦ kernelIntegral_estimates hDb hpq K hK_meas hC hR hK_bound ω
  have hmem : ∀ ω : Lp F₁ p (volume.restrict (D : Set E)),
      MemLp (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q (volume.restrict (D : Set E)) := fun ω ↦
    (hest ω).2.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top ω))
  let Tlin : Lp F₁ p (volume.restrict (D : Set E)) →ₗ[ℝ] Lp F₂ q (volume.restrict (D : Set E)) :=
    { toFun := fun ω ↦ (hmem ω).toLp _
      map_add' := fun ω₁ ω₂ ↦ Lp.ext <| by
        filter_upwards [(hmem (ω₁ + ω₂)).coeFn_toLp, (hmem ω₁).coeFn_toLp, (hmem ω₂).coeFn_toLp,
          Lp.coeFn_add ((hmem ω₁).toLp _) ((hmem ω₂).toLp _), (hest ω₁).2.1, (hest ω₂).2.1]
          with x hx12 hx1 hx2 hadd hi1 hi2
        rw [hx12, hadd, Pi.add_apply, hx1, hx2, ← integral_add hi1 hi2]
        exact integral_congr_ae <| (Lp.coeFn_add ω₁ ω₂).mono fun z hz ↦ by
          dsimp only; rw [hz, Pi.add_apply, map_add]
      map_smul' := fun c ω ↦ Lp.ext <| by
        filter_upwards [(hmem (c • ω)).coeFn_toLp, (hmem ω).coeFn_toLp,
          Lp.coeFn_smul c ((hmem ω).toLp _)] with x hxc hx hsmul
        rw [hxc, RingHom.id_apply, hsmul, Pi.smul_apply, hx, ← integral_smul]
        exact integral_congr_ae <| (Lp.coeFn_smul c ω).mono fun z hz ↦ by
          dsimp only; rw [hz, Pi.smul_apply, map_smul] }
  have hbound : ∀ ω, ‖Tlin ω‖ ≤ B * ‖ω‖ := fun ω ↦ by
    change ‖(hmem ω).toLp _‖ ≤ B * ‖ω‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem ω).coeFn_toLp]
    calc (eLpNorm (fun x ↦ ∫ z in (D : Set E), K x z (ω z)) q (volume.restrict (D : Set E))).toReal
        ≤ (ENNReal.ofReal B * eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ω))
            (hest ω).2.2
      _ = B * (eLpNorm (ω : E → F₁) p (volume.restrict (D : Set E))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nn]
  exact ⟨Tlin.mkContinuous B hbound, fun ω ↦ (hmem ω).coeFn_toLp, fun ω ↦ (hest ω).2.1,
    LinearMap.mkContinuous_norm_le Tlin hB_nn hbound⟩

/-- General compactness criterion for weakly singular integral operators with kernel continuous off
the diagonal and bounded by `C ‖x - z‖^{1 - n}`. -/
private lemma isCompactOperator_of_weaklySingular_kernel {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {D : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hDb : Bornology.IsBounded (D : Set E)) (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (K : E → E → (F₁ →L[ℝ] F₂))
    (hK_cont : ContinuousOn (Function.uncurry K) {p : E × E | p.1 ≠ p.2})
    (hK_diag : ∀ x, K x x = 0) {C : ℝ} (hC : 0 ≤ C)
    (hK_bound : ∀ x ∈ (D : Set E), ∀ z ∈ (D : Set E), x ≠ z →
      ‖K x z‖ ≤ C * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
    (T : Lp F₁ p (volume.restrict (D : Set E)) →L[ℝ] Lp F₂ q (volume.restrict (D : Set E)))
    (hT_ae : ∀ ω, ((T ω : Lp F₂ q (volume.restrict (D : Set E))) : E → F₂)
      =ᵐ[volume.restrict (D : Set E)] fun x ↦ ∫ z in (D : Set E), K x z (ω z)) :
    IsCompactOperator T := by
  set n := Module.finrank ℝ E; set q' := max p q; set r := (1 + q'⁻¹ - p⁻¹)⁻¹
  obtain ⟨_, _, _, hr0, hr_top, _, hs⟩ := young_params (E := E) Fact.out hpq
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hns_pos : 0 < (n : ℝ) + (1 - (n : ℝ)) * r.toReal := by linarith
  have hK_meas : Measurable (Function.uncurry K) :=
    measurable_of_continuousOn_open_of_eq_zero (isOpen_ne_fun continuous_fst continuous_snd) hK_cont
      fun ⟨x, z⟩ h ↦ by simp only [Set.mem_ofPred_eq, not_not] at h; subst h; exact hK_diag x
  have hex_cutoff : ∀ m : ℕ,
      ∃ T_m : Lp F₁ p (volume.restrict (D : Set E)) →L[ℝ] Lp F₂ q (volume.restrict (D : Set E)),
        IsCompactOperator T_m ∧
        ‖T_m - T‖ ≤ C * ((volume (D : Set E)) ^ (1 / q.toReal - 1 / q'.toReal)).toReal *
          youngRadialBound E p q (1 / ((m : ℝ) + 1)) := fun m ↦ by
    set δ : ℝ := 1 / ((m : ℝ) + 1); have hδ : 0 < δ := by positivity
    let K_cut : E → E → (F₁ →L[ℝ] F₂) := fun x z ↦ radialCutoff δ ‖x - z‖ • K x z
    have hKcut_cont : Continuous (Function.uncurry K_cut) := continuous_radialCutoff_smul hK_cont hδ
    obtain ⟨T_m, hTm_ae, hTm_int, _⟩ := kernelIntegral_exists_clm (D := D) (p := p) (q := q)
      hDb hpq K_cut hKcut_cont.measurable (C := C) (R := diam (D : Set E) + 1) hC (by positivity)
      (fun x hx z hz hxz ↦ by
        have hlt : ‖x - z‖ < diam (D : Set E) + 1 :=
          lt_of_le_of_lt (dist_eq_norm x z ▸ dist_le_diam_of_mem hDb hx hz) (lt_add_one _)
        rw [ite_eq_left hlt, norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg δ _)]
        exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one δ _) (norm_nonneg _)).trans
          ((one_mul _).le.trans (hK_bound x hx z hz hxz)))
    have hTm_comp : IsCompactOperator T_m :=
      isCompactOperator_of_continuous_kernel hDb K_cut hKcut_cont T_m hTm_ae
    let K_diff : E → E → (F₁ →L[ℝ] F₂) := fun x z ↦ (1 - radialCutoff δ ‖x - z‖) • K x z
    have hKdiff_meas : Measurable (Function.uncurry K_diff) :=
      (continuous_const.sub ((continuous_radialCutoff δ).comp
        (continuous_norm.comp (continuous_fst.sub continuous_snd)))).measurable.smul hK_meas
    obtain ⟨R_m, hRm_ae, hRm_int, hRm_norm⟩ := kernelIntegral_exists_clm (D := D) (p := p) (q := q)
      hDb hpq K_diff hKdiff_meas hC hδ.le
      (fun x hx z hz hxz ↦ by
        by_cases hlt : ‖x - z‖ < δ
        · rw [ite_eq_left hlt]
          simp only [K_diff, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one δ _))]
          exact (mul_le_mul_of_nonneg_right (by linarith [radialCutoff_nonneg δ ‖x - z‖])
            (norm_nonneg _)).trans ((one_mul _).le.trans (hK_bound x hx z hz hxz))
        · rw [ite_eq_right hlt]; simp [K_diff, radialCutoff_eq_one_of_le hδ (not_lt.mp hlt)])
    have hsum_eq : T_m + R_m = T := by
      ext1 ω; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (T_m ω) (R_m ω), hT_ae ω, hTm_ae ω, hRm_ae ω,
        hTm_int ω, hRm_int ω] with x hxadd hxT hxTm hxRm hiTm hiRm
      rw [add_apply, hxadd, Pi.add_apply, hxTm, hxRm, hxT, ← integral_add hiTm hiRm]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [K_cut, K_diff, smul_apply]; rw [← add_smul, add_sub_cancel, one_smul]
    refine ⟨T_m, hTm_comp, ?_⟩
    rw [show T_m - T = -R_m by rw [← hsum_eq]; abel, norm_neg]; exact hRm_norm
  choose T_seq hT_comp hT_bound using hex_cutoff
  have hlim : Tendsto T_seq atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hT_bound ?_
    have hrpow1 : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / ((m : ℝ) + 1)) ^
        ((n : ℝ) + (1 - (n : ℝ)) * r.toReal)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hns_pos.ne'] using
        (Real.continuous_rpow_const hns_pos.le).continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
    have hinner : Tendsto (fun m : ℕ ↦ (n : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        (((1 : ℝ) / ((m : ℝ) + 1)) ^ ((n : ℝ) + (1 - (n : ℝ)) * r.toReal) /
          ((n : ℝ) + (1 - (n : ℝ)) * r.toReal))) atTop (𝓝 0) := by
      simpa using (hrpow1.div_const _).const_mul ((n : ℝ) * volume.real (Metric.ball (0 : E) 1))
    have houter : Tendsto (fun m : ℕ ↦ youngRadialBound E p q (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [youngRadialBound, Function.comp_def, Real.zero_rpow (one_div_pos.mpr hr_pos).ne']
        using (Real.continuous_rpow_const (one_div_pos.mpr hr_pos).le).continuousAt.tendsto.comp
          hinner
    simpa using houter.const_mul
      (C * ((volume (D : Set E)) ^ (1 / q.toReal - 1 / q'.toReal)).toReal)
  exact isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hT_comp)

private lemma ilOperatorLp_exists {k : ℕ} {φ : E → ℝ} {D : Opens E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E))
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ (D : Set E))
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    ∃ T : FormLp E D (k + 1) p →L[ℝ] FormLp E D k q,
      ∀ ω : FormLp E D (k + 1) p,
        ((T ω : FormLp E D k q) : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (D : Set E)]
          fun x ↦ ∫ z in (D : Set E), ilOpKernel k φ x z (ω z) := by
  obtain ⟨M, hM, hφ_bound⟩ := exists_bound_of_continuous_tsupport_subset hDb hφ_cont hφ_supp
  have hK_meas : Measurable (Function.uncurry (ilOpKernel k φ)) :=
    measurable_of_continuousOn_open_of_eq_zero (isOpen_ne_fun continuous_fst continuous_snd)
      (continuousOn_ilOpKernel hDb hφ_cont hφ_supp k)
      fun ⟨x, z⟩ h ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at h; subst h; exact ilOpKernel_self k φ x
  obtain ⟨T, hT_ae, _, _⟩ := kernelIntegral_exists_clm (D := D) (p := p) (q := q) hDb hpq
    (ilOpKernel k φ) hK_meas
    (C := (2 : ℝ) ^ (Module.finrank ℝ E - (k + 1)) * M * diam (D : Set E) ^ Module.finrank ℝ E)
    (R := diam (D : Set E) + 1) (by positivity) (by positivity)
    (fun x hx z hz hxz ↦ by
      have hlt : ‖x - z‖ < diam (D : Set E) + 1 :=
        lt_of_le_of_lt (dist_eq_norm x z ▸ dist_le_diam_of_mem hDb hx hz) (lt_add_one _)
      rw [ite_eq_left hlt]
      exact norm_ilOpKernel_le hDb hφ_supp hM hφ_bound k
        (subset_closure hx) (subset_closure hz) hxz)
  exact ⟨T, hT_ae⟩

/-- The Iwaniec–Lutoborski homotopy operator `T : \Omega^{k+1}_p(D) →L[ℝ] \Omega^k_q(D)` on a
bounded open domain `D ⊆ E` for `1 ≤ p, q ≤ ∞` satisfying `1/p - 1/q < 1/n`. -/
@[nolint defsWithUnderscore]
def ilOperatorLp {k : ℕ} {φ : E → ℝ} {D : Opens E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E))
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ (D : Set E))
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    FormLp E D (k + 1) p →L[ℝ] FormLp E D k q :=
  (ilOperatorLp_exists (k := k) hDb hφ_cont hφ_supp hpq).choose

/-- Pointwise a.e. integral formula for `ilOperatorLp`. -/
theorem ilOperatorLp_coeFn_ae {k : ℕ} {φ : E → ℝ} {D : Opens E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E))
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ (D : Set E))
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (ω : FormLp E D (k + 1) p) :
    ((ilOperatorLp (k := k) hDb hφ_cont hφ_supp hpq ω : FormLp E D k q) : E → ⋀[ℝ]^k E)
      =ᵐ[volume.restrict (D : Set E)]
      fun x ↦ ∫ z in (D : Set E), ilOpKernel k φ x z (ω z) :=
  (ilOperatorLp_exists (k := k) hDb hφ_cont hφ_supp hpq).choose_spec ω

/-- **Compactness of the Iwaniec–Lutoborski homotopy operator**: on a bounded open domain `D ⊆ E`,
for `1 ≤ p, q ≤ ∞` satisfying `1/p - 1/q < 1/n`, the operator
`T : \Omega^{k+1}_p(D) →L[ℝ] \Omega^k_q(D)` is compact. -/
theorem isCompactOperator_ilOperatorLp {k : ℕ} {φ : E → ℝ} {D : Opens E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E))
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ (D : Set E))
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    IsCompactOperator (ilOperatorLp (k := k) hDb hφ_cont hφ_supp hpq) := by
  obtain ⟨M, hM, hφ_bound⟩ := exists_bound_of_continuous_tsupport_subset hDb hφ_cont hφ_supp
  exact isCompactOperator_of_weaklySingular_kernel hDb hpq (ilOpKernel k φ)
    (continuousOn_ilOpKernel hDb hφ_cont hφ_supp k) (ilOpKernel_self k φ) (by positivity)
    (fun _ hx _ hz hxz ↦ norm_ilOpKernel_le hDb hφ_supp hM hφ_bound k
      (subset_closure hx) (subset_closure hz) hxz)
    (ilOperatorLp (k := k) hDb hφ_cont hφ_supp hpq)
    (ilOperatorLp_coeFn_ae (k := k) hDb hφ_cont hφ_supp hpq)

/-- The Iwaniec–Lutoborski homotopy operator `T : \Omega^k_p(D) →L[ℝ] \Omega^{k-1}_q(D)` indexed
by `1 ≤ k`. -/
@[expose, nolint defsWithUnderscore]
def ilOperatorLpOfPos {k : ℕ} (hk : 1 ≤ k) {φ : E → ℝ} {D : Opens E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E))
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ (D : Set E))
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    FormLp E D k p →L[ℝ] FormLp E D (k - 1) q :=
  match k, hk with
  | m + 1, _ => ilOperatorLp (k := m) hDb hφ_cont hφ_supp hpq

/-- **Compactness of the Iwaniec–Lutoborski homotopy operator** (`1 ≤ k` indexing):
`T : \Omega^k_p(D) →L[ℝ] \Omega^{k-1}_q(D)` is compact whenever `1/p - 1/q < 1/n`. -/
theorem isCompactOperator_ilOperatorLpOfPos {k : ℕ} (hk : 1 ≤ k) {φ : E → ℝ} {D : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hDb : Bornology.IsBounded (D : Set E))
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ (D : Set E))
    (hpq : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    IsCompactOperator (ilOperatorLpOfPos hk hDb hφ_cont hφ_supp hpq) :=
  match k, hk with
  | m + 1, _ => isCompactOperator_ilOperatorLp (k := m) hDb hφ_cont hφ_supp hpq

end KernelCompactness

end IwaniecLutoborski

/-! ### Radial Kernel Integral and Stirling Asymptotics -/

section RadialIntegralAndStirling

/-- Exact radial integral of the weakly singular kernel `‖x‖^{1 - n}` over the open `r`-ball
in an `n`-dimensional real inner product space (`n ≥ 1`):
`∫_{B(0, r)} ‖x‖^{1 - n} dx = r · 2 π^{n / 2} / Γ(n / 2)`. -/
theorem integral_ball_norm_rpow_one_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Metric.ball (0 : E) r, ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)) =
      r * (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [TauCeti.integral_norm_rpow_ball (E := E) (mu := volume) (by linarith) hr,
    add_sub_cancel, Real.rpow_one, div_one]
  have hvol : volume.real (Metric.ball (0 : E) 1) =
      Real.sqrt Real.pi ^ Module.finrank ℝ E / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    rw [Measure.real, InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal]
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le
  have hpi : Real.sqrt Real.pi ^ Module.finrank ℝ E = Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg, one_div_mul_eq_div]
  have hgam_ne : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hvol, hpi, Real.Gamma_add_one (by positivity)]
  field_simp [hn_pos.ne', hgam_ne]

/-- Stirling's asymptotic ratio for the surface area of the unit `(n + 1)`-sphere:
`(2 π^{(n+2)/2} / Γ((n+2)/2)) / (2 π^{(n+2)/2} e^{n/2} / (√(π n) (n/2)^{n/2})) → 1`. -/
theorem tendsto_sphereArea_div_stirling :
    Tendsto (fun n : ℕ ↦
      (2 * Real.pi ^ (((n : ℝ) + 2) / 2) / Real.Gamma (((n : ℝ) + 2) / 2)) /
      (2 * Real.pi ^ (((n : ℝ) + 2) / 2) * Real.exp ((n : ℝ) / 2) /
        (Real.sqrt (Real.pi * n) * ((n : ℝ) / 2) ^ ((n : ℝ) / 2))))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦
      (((n : ℝ) / 2 - 1 / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2 +
        Real.log (2 * Real.pi) / 2) - Real.log (Real.Gamma ((n : ℝ) / 2)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ 4 / (n : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      set y : ℝ := (n : ℝ) / 2; have hy : 0 < y := by positivity
      have harg : |((y : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
        rw [Complex.arg_ofReal_of_nonneg hy.le, abs_zero]; linarith [Real.pi_pos]
      have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (y : ℂ))
        (δ := Real.pi / 2) (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
        harg (Complex.ofReal_ne_zero.mpr hy.ne')
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hy.le, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hy).le] at hst
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hst.trans_eq (by dsimp [y]; ring)
    · simpa using tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp
      ((((n : ℝ) / 2 - 1 / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2 +
        Real.log (2 * Real.pi) / 2) - Real.log (Real.Gamma ((n : ℝ) / 2))))
      atTop (𝓝 1) := by
    simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set y : ℝ := (n : ℝ) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hy : 0 < y := by positivity
  have hgam_pos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hgam_add : Real.Gamma (((n : ℝ) + 2) / 2) = y * Real.Gamma y := by
    rw [show ((n : ℝ) + 2) / 2 = y + 1 by dsimp [y]; ring, Real.Gamma_add_one hy.ne']
  have hLHS : Real.exp (((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2) -
      Real.log (Real.Gamma y)) =
      Real.sqrt (2 * Real.pi) * y ^ (y - 1 / 2) * (Real.exp y)⁻¹ / Real.Gamma y := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log hgam_pos,
      mul_comm (y - 1 / 2), ← Real.rpow_def_of_pos hy,
      show Real.log (2 * Real.pi) / 2 = Real.log (2 * Real.pi) * (1 / 2) by ring,
      ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow]; ring
  have hsqrt : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * y ^ (1 / 2 : ℝ) := by
    rw [show Real.pi * (n : ℝ) = (2 * Real.pi) * y by dsimp [y]; ring,
      Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
  have hpow : y ^ (y - 1 / 2) * y = y ^ (1 / 2 : ℝ) * y ^ y := by
    rw [← Real.rpow_add_one hy.ne', ← Real.rpow_add hy]; congr 1; ring
  have hpi_ne : Real.pi ^ (((n : ℝ) + 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hexp_ne : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  rw [hLHS, hgam_add, hsqrt,
    show Real.sqrt (2 * Real.pi) * y ^ (y - 1 / 2) * (Real.exp y)⁻¹ / Real.Gamma y =
      Real.sqrt (2 * Real.pi) * (y ^ (y - 1 / 2) * y) / (y * Real.Gamma y * Real.exp y) by
      field_simp [hy.ne', hgam_pos.ne', hexp_ne], hpow]
  field_simp [hpi_ne, hy.ne', hgam_pos.ne', hexp_ne]

/-- Stirling asymptotic equivalence for `2 π^{(n+2)/2} / Γ((n+2)/2)`. -/
theorem sphereArea_isEquivalent_stirling :
    (fun n : ℕ ↦ 2 * Real.pi ^ (((n : ℝ) + 2) / 2) / Real.Gamma (((n : ℝ) + 2) / 2))
      ~[atTop]
    fun n : ℕ ↦ 2 * Real.pi ^ (((n : ℝ) + 2) / 2) * Real.exp ((n : ℝ) / 2) /
      (Real.sqrt (Real.pi * n) * ((n : ℝ) / 2) ^ ((n : ℝ) / 2)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_sphereArea_div_stirling

/-- Super-exponential decay: `2 π^{(n+2)/2} / Γ((n+2)/2) = o((n / (2 π^2))^{-(n+1)/2})` as
`n → ∞`. -/
theorem sphereArea_isLittleO_superexp :
    (fun n : ℕ ↦ 2 * Real.pi ^ (((n : ℝ) + 2) / 2) / Real.Gamma (((n : ℝ) + 2) / 2))
      =o[atTop]
    fun n : ℕ ↦ ((n : ℝ) / (2 * Real.pi ^ 2)) ^ (-(((n : ℝ) + 1) / 2)) := by
  set a : ℕ → ℝ := fun n ↦ 2 * Real.pi ^ (((n : ℝ) + 2) / 2) / Real.Gamma (((n : ℝ) + 2) / 2)
  set b : ℕ → ℝ := fun n ↦ 2 * Real.pi ^ (((n : ℝ) + 2) / 2) * Real.exp ((n : ℝ) / 2) /
    (Real.sqrt (Real.pi * n) * ((n : ℝ) / 2) ^ ((n : ℝ) / 2))
  set c : ℕ → ℝ := fun n ↦ ((n : ℝ) / (2 * Real.pi ^ 2)) ^ (-(((n : ℝ) + 1) / 2))
  have hbc : Tendsto (fun n : ℕ ↦ b n / c n) atTop (𝓝 0) := by
    have hlt : Real.sqrt (Real.exp 1 / Real.pi) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one Real.pi_pos]
      linarith [Real.exp_one_lt_d9, Real.pi_gt_d2]
    have hgeom : Tendsto (fun n : ℕ ↦ Real.sqrt (2 / Real.pi) *
        (Real.sqrt (Real.exp 1 / Real.pi)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hlt).const_mul
        (Real.sqrt (2 / Real.pi))
    refine hgeom.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hb_pos : 0 < b n := by dsimp [b]; positivity
    have hc_pos : 0 < c n := by dsimp [c]; positivity
    have hsq_pos : 0 < Real.sqrt (Real.exp 1 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    refine Real.log_injOn_pos
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos hsq_pos n))
      (div_pos hb_pos hc_pos) ?_
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (pow_pos hsq_pos n).ne',
      Real.log_pow, Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_div two_ne_zero hpi_pos.ne', Real.log_div (Real.exp_pos 1).ne' hpi_pos.ne',
      Real.log_exp, Real.log_div hb_pos.ne' hc_pos.ne']
    simp only [b, c]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hpi_pos _).ne',
      Real.log_rpow hpi_pos, Real.log_exp,
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_sqrt (by positivity), Real.log_mul hpi_pos.ne' hn_pos.ne',
      Real.log_rpow (by positivity), Real.log_div hn_pos.ne' two_ne_zero,
      Real.log_rpow (by positivity), Real.log_div hn_pos.ne' (by positivity),
      Real.log_mul two_ne_zero (pow_pos hpi_pos 2).ne', Real.log_pow]
    push_cast; ring
  have hac : Tendsto (fun n : ℕ ↦ a n / c n) atTop (𝓝 0) := by
    refine (by simpa only [one_mul] using tendsto_sphereArea_div_stirling.mul hbc :
      Tendsto (fun n : ℕ ↦ (a n / b n) * (b n / c n)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb_ne : b n ≠ 0 := (show 0 < b n by dsimp [b]; positivity).ne'
    field_simp [hb_ne]
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr hac
  filter_upwards [eventually_ge_atTop 1] with n hn hc0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact absurd hc0 (show 0 < c n by dsimp [c]; positivity).ne'

end RadialIntegralAndStirling

end Papers.arxiv_2507_05851
