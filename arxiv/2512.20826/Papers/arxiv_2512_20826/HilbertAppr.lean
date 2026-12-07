module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2512_20826.ConvexPrograms

import Papers.arxiv_2512_20826.Separation

/-!
# Approximability Models in Hilbert Spaces (`arxiv-2512.20826`)

Formalization of Section 3.3 of `arXiv:2512.20826v1`: affine-subspace approximability models
`K^{appr} = {f ∈ H | dist(f, g + V) ≤ ε}` in real inner product and Hilbert spaces, their support
functions, reproducing kernel Hilbert space (RKHS) point-evaluation representers, and second-order
cone programs (SOCPs) for optimal and fixed sup-affine estimation over `Convexity.StdSimplex`.
(The cross-Gramian Chebyshev center, affine full-recovery map, plug-in sup-affine representation,
and non-vacuity witness live in `Papers.«arxiv-2512.20826».HilbertChebyshev`.)

## Main declarations

* `Papers.«arxiv-2512.20826».apprModel`, `Papers.«arxiv-2512.20826».mem_apprModel_iff`,
  `Papers.«arxiv-2512.20826».infDist_translate_eq_norm_starProjection_orthogonal`,
  `Papers.«arxiv-2512.20826».mem_apprModel_iff_infDist`,
  `Papers.«arxiv-2512.20826».zero_mem_apprModel_of_infDist_lt`,
  `Papers.«arxiv-2512.20826».convex_apprModel`, `Papers.«arxiv-2512.20826».isClosed_apprModel`:
  approximability model `K^{appr}`.
* `Papers.«arxiv-2512.20826».esupportFun_apprModel_inner`,
  `Papers.«arxiv-2512.20826».esupportFun_apprModel`,
  `Papers.«arxiv-2512.20826».esupportFun_apprModel_inner_le_iff`,
  `Papers.«arxiv-2512.20826».supportFun_apprModel_inner`: support function and SOCP threshold
  equivalence.
* `Papers.«arxiv-2512.20826».rkhs_eval_eq_innerSL_kerFun`,
  `Papers.«arxiv-2512.20826».inner_kerFun_one`: RKHS point-evaluation Riesz representer.
* `Papers.«arxiv-2512.20826».hilbertObs`, `Papers.«arxiv-2512.20826».IsApprOptSOCPFeasible`,
  `Papers.«arxiv-2512.20826».isApprOptSOCPFeasible_iff_isSupLinearProgFeasible`,
  `Papers.«arxiv-2512.20826».exists_optimal_apprOptSOCP`,
  `Papers.«arxiv-2512.20826».exists_optimal_apprOptSOCP_of_infDist_lt`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_of_isLeast_apprOptSOCP`,
  `Papers.«arxiv-2512.20826».exists_optimal_apprOptSOCP_rkhs`: SOCP for optimal sup-affine
  estimation.
* `Papers.«arxiv-2512.20826».hilbertObsAdjoint`,
  `Papers.«arxiv-2512.20826».IsApprFixedSOCPFeasible`,
  `Papers.«arxiv-2512.20826».isApprFixedSOCPFeasible_iff_isFixedErrorProgFeasible`,
  `Papers.«arxiv-2512.20826».isLeast_apprFixedSOCP`,
  `Papers.«arxiv-2512.20826».worstCaseError_apprModel_supAffineFun_eq_sInf`: SOCP for fixed
  sup-affine error.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 3.3 (lines 1268--1290): `Papers.«arxiv-2512.20826».apprModel`,
  `Papers.«arxiv-2512.20826».mem_apprModel_iff_infDist`,
  `Papers.«arxiv-2512.20826».esupportFun_apprModel_inner`,
  `Papers.«arxiv-2512.20826».esupportFun_apprModel`,
  `Papers.«arxiv-2512.20826».esupportFun_apprModel_inner_le_iff`.
* Section 3.3 (lines 1294--1322): `Papers.«arxiv-2512.20826».rkhs_eval_eq_innerSL_kerFun`,
  `Papers.«arxiv-2512.20826».IsApprOptSOCPFeasible`,
  `Papers.«arxiv-2512.20826».exists_optimal_apprOptSOCP`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_of_isLeast_apprOptSOCP`,
  `Papers.«arxiv-2512.20826».exists_optimal_apprOptSOCP_rkhs`. (Note: line 1311 of the source
  writes `\tau^{(i_\star)}_i` as a bound-variable typo for `\sigma^{(i_\star)}_i` as in lines
  1303, 1316.)
* Section 3.3 (Eq. (13), lines 1323--1348):
  `Papers.«arxiv-2512.20826».IsApprFixedSOCPFeasible`,
  `Papers.«arxiv-2512.20826».isLeast_apprFixedSOCP`,
  `Papers.«arxiv-2512.20826».worstCaseError_apprModel_supAffineFun_eq_sInf`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2512_20826

/-! ### 1. Approximability model `K^{appr}` in real inner product spaces -/

section ApprModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Affine-subspace approximability model `K^{appr} = {f ∈ H | ‖P_{V^⊥}(f - g)‖ ≤ ε}`. -/
def apprModel (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) (ε : ℝ) : Set H :=
  {f : H | ‖Vᗮ.starProjection (f - g)‖ ≤ ε}

/-- Definitional expansion of `Papers.«arxiv-2512.20826».apprModel`. -/
theorem apprModel_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) (ε : ℝ) :
    apprModel V g ε = {f : H | ‖Vᗮ.starProjection (f - g)‖ ≤ ε} := by rfl

@[simp, grind =]
theorem mem_apprModel_iff {V : Submodule ℝ H} [V.HasOrthogonalProjection] {g : H} {ε : ℝ}
    {f : H} : f ∈ apprModel V g ε ↔ ‖Vᗮ.starProjection (f - g)‖ ≤ ε := Iff.rfl

/-- Distance from `f : H` to `g + V` equals `‖Vᗮ.starProjection (f - g)‖`. -/
theorem infDist_translate_eq_norm_starProjection_orthogonal (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (g f : H) :
    Metric.infDist f ((g + ·) '' (V : Set H)) = ‖Vᗮ.starProjection (f - g)‖ := by
  have hIso : Isometry (g + · : H → H) := Isometry.of_dist_eq fun x y ↦ dist_add_left g x y
  calc Metric.infDist f ((g + ·) '' (V : Set H))
      = Metric.infDist ((g + ·) (f - g)) ((g + ·) '' (V : Set H)) := by
          dsimp only; rw [add_sub_cancel]
    _ = Metric.infDist (f - g) (V : Set H) := Metric.infDist_image hIso
    _ = dist (f - g) (V.starProjection (f - g)) := (V.dist_starProjection_eq_infDist (f - g)).symm
    _ = ‖Vᗮ.starProjection (f - g)‖ := by rw [dist_eq_norm, Submodule.starProjection_orthogonal_val]

/-- Metric-distance characterization: `f ∈ apprModel V g ε ↔ dist(f, g + V) ≤ ε`. -/
theorem mem_apprModel_iff_infDist {V : Submodule ℝ H} [V.HasOrthogonalProjection] {g : H}
    {ε : ℝ} {f : H} : f ∈ apprModel V g ε ↔ Metric.infDist f ((g + ·) '' (V : Set H)) ≤ ε := by
  rw [mem_apprModel_iff, infDist_translate_eq_norm_starProjection_orthogonal]

/-- The affine offset `g` belongs to `apprModel V g ε` whenever `0 ≤ ε`. -/
theorem self_mem_apprModel (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H)
    {ε : ℝ} (hε : 0 ≤ ε) : g ∈ apprModel V g ε := by simp [hε]

/-- Nonemptiness of `apprModel V g ε` whenever `0 ≤ ε`. -/
theorem apprModel_nonempty (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H)
    {ε : ℝ} (hε : 0 ≤ ε) : (apprModel V g ε).Nonempty := ⟨g, self_mem_apprModel V g hε⟩

/-- Origin membership in `apprModel V g ε` holds if and only if `‖Vᗮ.starProjection g‖ ≤ ε`. -/
theorem zero_mem_apprModel_iff (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) (ε : ℝ) :
    (0 : H) ∈ apprModel V g ε ↔ ‖Vᗮ.starProjection g‖ ≤ ε := by
  rw [mem_apprModel_iff, zero_sub, map_neg, norm_neg]

/-- When `dist(g, V) < ε`, the origin belongs to `apprModel V g ε`. -/
theorem zero_mem_apprModel_of_infDist_lt {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {g : H} {ε : ℝ} (h : Metric.infDist g (V : Set H) < ε) : (0 : H) ∈ apprModel V g ε := by
  rw [zero_mem_apprModel_iff]
  have hdist : Metric.infDist g (V : Set H) = ‖Vᗮ.starProjection g‖ := by
    rw [← V.dist_starProjection_eq_infDist g, dist_eq_norm, Submodule.starProjection_orthogonal_val]
  exact (hdist ▸ h).le

/-- Convexity of the approximability model `apprModel V g ε`. -/
theorem convex_apprModel (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) (ε : ℝ) :
    Convex ℝ (apprModel V g ε) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_apprModel_iff] at hf₁ hf₂ ⊢
  have hsub : a • f₁ + b • f₂ - g = a • (f₁ - g) + b • (f₂ - g) := by
    calc a • f₁ + b • f₂ - g = a • f₁ + b • f₂ - (a + b) • g := by rw [hab, one_smul]
      _ = a • (f₁ - g) + b • (f₂ - g) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, map_add, map_smul, map_smul]
  calc ‖a • Vᗮ.starProjection (f₁ - g) + b • Vᗮ.starProjection (f₂ - g)‖
      ≤ ‖a • Vᗮ.starProjection (f₁ - g)‖ + ‖b • Vᗮ.starProjection (f₂ - g)‖ := norm_add_le _ _
    _ = a * ‖Vᗮ.starProjection (f₁ - g)‖ + b * ‖Vᗮ.starProjection (f₂ - g)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hf₁ ha)
        (mul_le_mul_of_nonneg_left hf₂ hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- Closedness of the approximability model `apprModel V g ε`. -/
theorem isClosed_apprModel (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) (ε : ℝ) :
    IsClosed (apprModel V g ε) := by
  rw [apprModel_def]; exact isClosed_le (by fun_prop) continuous_const

end ApprModel

/-! ### 2. Exact support function of `K^{appr}` -/

section SupportApprModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real support function of `apprModel V g ε` at `innerSL ℝ h` for `0 ≤ ε`. -/
theorem esupportFun_apprModel_inner (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (g : H) {ε : ℝ} (hε : 0 ≤ ε) (h : H) [Decidable (h ∈ Vᗮ)] :
    esupportFun (apprModel V g ε) (innerSL ℝ h) =
      if h ∈ Vᗮ then ((⟪h, g⟫_ℝ + ε * ‖h‖ : ℝ) : EReal) else ⊤ := by
  split_ifs with hh
  · apply le_antisymm
    · rw [esupportFun_le_coe_iff]; intro f hf; rw [mem_apprModel_iff] at hf
      have horth : ⟪h, V.starProjection (f - g)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (V.mem_orthogonal h).mp hh _ (Submodule.starProjection_apply_mem V (f - g))
      have hdecomp : f = g + V.starProjection (f - g) + Vᗮ.starProjection (f - g) := by
        rw [add_assoc, Submodule.starProjection_add_starProjection_orthogonal, add_sub_cancel]
      have hinner : ⟪h, f⟫_ℝ = ⟪h, g⟫_ℝ + ⟪h, Vᗮ.starProjection (f - g)⟫_ℝ := by
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, inner_add_right, horth, add_zero]
      have hcs := real_inner_le_norm h (Vᗮ.starProjection (f - g))
      have hbound : ‖h‖ * ‖Vᗮ.starProjection (f - g)‖ ≤ ε * ‖h‖ := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hf (norm_nonneg h)
      change ⟪h, f⟫_ℝ ≤ ⟪h, g⟫_ℝ + ε * ‖h‖; linarith
    · rw [esupportFun_def]
      by_cases hh0 : h = 0
      · subst hh0
        simpa using le_iSup₂ (f := fun f (_ : f ∈ apprModel V g ε) ↦
          ((innerSL ℝ (0 : H) f : ℝ) : EReal)) g (self_mem_apprModel V g hε)
      · have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        let f₀ : H := g + (ε / ‖h‖) • h
        have hf₀_mem : f₀ ∈ apprModel V g ε := by
          rw [mem_apprModel_iff, show f₀ - g = (ε / ‖h‖) • h from add_sub_cancel_left g _,
            Submodule.starProjection_eq_self_iff.mpr (Vᗮ.smul_mem (ε / ‖h‖) hh), norm_smul,
            Real.norm_of_nonneg (div_nonneg hε hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
        have hf₀_val : innerSL ℝ h f₀ = ⟪h, g⟫_ℝ + ε * ‖h‖ := by
          change ⟪h, g + (ε / ‖h‖) • h⟫_ℝ = ⟪h, g⟫_ℝ + ε * ‖h‖
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hne : ‖h‖ ≠ 0 := hnorm_pos.ne'
          field_simp [hne]
        rw [← hf₀_val]
        exact le_iSup₂ (f := fun f (_ : f ∈ apprModel V g ε) ↦
          ((innerSL ℝ h f : ℝ) : EReal)) f₀ hf₀_mem
  · by_contra hne
    obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
    have hex : ∃ v ∈ V, ⟪h, v⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hh ((V.mem_orthogonal h).mpr fun v hv ↦ by rw [real_inner_comm]; exact hall v hv)
    obtain ⟨v, hv, hhv⟩ := hex
    let t : ℝ := (r - ⟪h, g⟫_ℝ) / ⟪h, v⟫_ℝ
    let f₁ : H := g + t • v
    have hf₁_mem : f₁ ∈ apprModel V g ε := by
      rw [mem_apprModel_iff, show f₁ - g = t • v from add_sub_cancel_left g _,
        Submodule.starProjection_orthogonal_apply_eq_zero (V.smul_mem t hv), norm_zero]
      exact hε
    have hf₁_val : innerSL ℝ h f₁ = r := by
      change ⟪h, g + t • v⟫_ℝ = r
      rw [inner_add_right, inner_smul_right]; dsimp only [t]; field_simp [hhv]; ring
    have hle : (r : EReal) ≤ esupportFun (apprModel V g ε) (innerSL ℝ h) := by
      rw [← hf₁_val, esupportFun_def]
      exact le_iSup₂ (f := fun f (_ : f ∈ apprModel V g ε) ↦
        ((innerSL ℝ h f : ℝ) : EReal)) f₁ hf₁_mem
    exact lt_irrefl _ (hle.trans_lt hr)

/-- Continuous-dual form of the support function of `apprModel V g ε` in a real Hilbert space. -/
theorem esupportFun_apprModel [CompleteSpace H] (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (g : H) {ε : ℝ} (hε : 0 ≤ ε) (η : StrongDual ℝ H) [Decidable (∀ v ∈ V, η v = 0)] :
    esupportFun (apprModel V g ε) η =
      if ∀ v ∈ V, η v = 0 then ((η g + ε * ‖η‖ : ℝ) : EReal) else ⊤ := by
  classical
  let h : H := (InnerProductSpace.toDual ℝ H).symm η
  have hη_eq : (η : H → ℝ) = innerSL ℝ h := by
    ext f; exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (x := f) (y := η)).symm
  have horth : h ∈ Vᗮ ↔ ∀ v ∈ V, η v = 0 := by
    rw [V.mem_orthogonal]
    exact forall₂_congr fun v _ ↦ by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [hη_eq]
  rw [esupportFun_apprModel_inner V g hε h, (InnerProductSpace.toDual ℝ H).symm.norm_map η,
    (InnerProductSpace.toDual_symm_apply : ⟪h, g⟫_ℝ = η g)]
  exact ite_congr (propext horth) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Second-order cone threshold equivalence for `esupportFun (apprModel V g ε) (innerSL ℝ h)`. -/
theorem esupportFun_apprModel_inner_le_iff (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (g : H) {ε : ℝ} (hε : 0 ≤ ε) (h : H) (κ : ℝ) :
    esupportFun (apprModel V g ε) (innerSL ℝ h) ≤ (κ : EReal) ↔
      h ∈ Vᗮ ∧ ε * ‖h‖ ≤ κ - ⟪h, g⟫_ℝ := by
  classical
  rw [esupportFun_apprModel_inner V g hε h]; split_ifs with hh
  · rw [EReal.coe_le_coe_iff]; exact ⟨fun hle ↦ ⟨hh, by linarith⟩, fun ⟨_, hle⟩ ↦ by linarith⟩
  · simp [hh]

/-- Real-valued support function of `apprModel V g ε` at `innerSL ℝ h` when `0 ≤ ε` and
`h ∈ Vᗮ`. -/
theorem supportFun_apprModel_inner (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (g : H) {ε : ℝ} (hε : 0 ≤ ε) {h : H} (hh : h ∈ Vᗮ) :
    BddAbove ((innerSL ℝ h) '' apprModel V g ε) ∧
      supportFun (apprModel V g ε) (innerSL ℝ h) = ⟪h, g⟫_ℝ + ε * ‖h‖ := by
  classical
  have hesupp := esupportFun_apprModel_inner V g hε h
  simp only [hh, ↓reduceIte] at hesupp
  have hne := apprModel_nonempty V g hε
  obtain ⟨hbdd, _⟩ := (bddAbove_and_supportFun_le_iff hne).mpr (esupportFun_le_coe_iff.mp hesupp.le)
  have hcoe := esupportFun_eq_coe_supportFun hne hbdd
  rw [hesupp] at hcoe
  exact ⟨hbdd, EReal.coe_eq_coe_iff.mp hcoe.symm⟩

end SupportApprModel

/-! ### 3. RKHS point-evaluation Riesz representer -/

section RKHSRepresenter

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Reproducing property at `1 : ℝ` in a real-valued RKHS: `⟪RKHS.kerFun H x 1, f⟫_ℝ = f x`. -/
theorem inner_kerFun_one (x : X) (f : H) : ⟪RKHS.kerFun H x 1, f⟫_ℝ = f x := by simp

/-- Point evaluation `RKHS.eval H x` in a real RKHS equals `innerSL ℝ (RKHS.kerFun H x 1)`. -/
theorem rkhs_eval_eq_innerSL_kerFun (x : X) :
    RKHS.eval H x = innerSL ℝ (RKHS.kerFun H x 1) := by ext f; simp

end RKHSRepresenter

/-! ### 4. Second-order cone program for optimal sup-affine estimation on `K^{appr}` -/

section ApprOptSOCP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear observation map `Λ : H →ₗ[ℝ] (Fin m → ℝ)` given by `(hilbertObs u f) k = ⟪u k, f⟫_ℝ`. -/
noncomputable def hilbertObs {m : ℕ} (u : Fin m → H) : H →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun k ↦ (innerSL ℝ (u k)).toLinearMap

/-- Definitional expansion of `Papers.«arxiv-2512.20826».hilbertObs`. -/
theorem hilbertObs_def {m : ℕ} (u : Fin m → H) :
    hilbertObs u = LinearMap.pi fun k ↦ (innerSL ℝ (u k)).toLinearMap := by rfl

@[simp, grind =]
theorem hilbertObs_apply {m : ℕ} (u : Fin m → H) (f : H) (k : Fin m) :
    hilbertObs u f k = ⟪u k, f⟫_ℝ := by rfl

/-- Feasibility predicate for the SOCP constructing an optimal sup-affine estimator. -/
def IsApprOptSOCPFeasible {I : Type*} [Fintype I] {m : ℕ} (V : Submodule ℝ H) (g : H) (ε : ℝ)
    (u : Fin m → H) (w : I → H) (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ)
    (σ : I → Convexity.StdSimplex ℝ I) : Prop :=
  (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
  (∀ iStar, w iStar - ∑ k : Fin m, c iStar k • u k ∈ Vᗮ) ∧
  (∀ iStar, -∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k ∈ Vᗮ) ∧
  (∀ iStar, ε * ‖w iStar - ∑ k : Fin m, c iStar k • u k‖ ≤
    e' iStar - ⟪w iStar - ∑ k : Fin m, c iStar k • u k, g⟫_ℝ) ∧
  (∀ iStar, ε * ‖-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k‖ ≤
    e'' iStar - ⟪-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k, g⟫_ℝ)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsApprOptSOCPFeasible`. -/
theorem isApprOptSOCPFeasible_def {I : Type*} [Fintype I] {m : ℕ} (V : Submodule ℝ H) (g : H)
    (ε : ℝ) (u : Fin m → H) (w : I → H) (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ)
    (σ : I → Convexity.StdSimplex ℝ I) :
    IsApprOptSOCPFeasible V g ε u w e e' e'' c σ =
      ((∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
       (∀ iStar, w iStar - ∑ k : Fin m, c iStar k • u k ∈ Vᗮ) ∧
       (∀ iStar, -∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k ∈ Vᗮ) ∧
       (∀ iStar, ε * ‖w iStar - ∑ k : Fin m, c iStar k • u k‖ ≤
         e' iStar - ⟪w iStar - ∑ k : Fin m, c iStar k • u k, g⟫_ℝ) ∧
       (∀ iStar, ε * ‖-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k‖ ≤
         e'' iStar -
           ⟪-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k, g⟫_ℝ)) := by rfl

@[simp, grind =]
theorem isApprOptSOCPFeasible_iff {I : Type*} [Fintype I] {m : ℕ} {V : Submodule ℝ H} {g : H}
    {ε : ℝ} {u : Fin m → H} {w : I → H} {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ}
    {σ : I → Convexity.StdSimplex ℝ I} :
    IsApprOptSOCPFeasible V g ε u w e e' e'' c σ ↔
      (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
      (∀ iStar, w iStar - ∑ k : Fin m, c iStar k • u k ∈ Vᗮ) ∧
      (∀ iStar, -∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k ∈ Vᗮ) ∧
      (∀ iStar, ε * ‖w iStar - ∑ k : Fin m, c iStar k • u k‖ ≤
        e' iStar - ⟪w iStar - ∑ k : Fin m, c iStar k • u k, g⟫_ℝ) ∧
      (∀ iStar, ε * ‖-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k‖ ≤
        e'' iStar -
          ⟪-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k, g⟫_ℝ) := Iff.rfl

/-- Equivalence between `IsApprOptSOCPFeasible` and `IsSupLinearProgFeasible` over
`apprModel V g ε`. -/
theorem isApprOptSOCPFeasible_iff_isSupLinearProgFeasible {I : Type*} [Fintype I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin m → H) (w : I → H) (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ)
    (σ : I → Convexity.StdSimplex ℝ I) :
    IsApprOptSOCPFeasible V g ε u w e e' e'' c σ ↔
      IsSupLinearProgFeasible (apprModel V g ε) (hilbertObs u)
        (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ)) e e' e'' c σ := by
  rw [isApprOptSOCPFeasible_iff, isSupLinearProgFeasible_iff]
  have hfun₁ : ∀ iStar : I,
      (fun f : H ↦ (innerSL ℝ (w iStar) : H →ₗ[ℝ] ℝ) f - ∑ k : Fin m, c iStar k * hilbertObs u f k)
        = innerSL ℝ (w iStar - ∑ k : Fin m, c iStar k • u k) := fun _ ↦ by ext f; simp
  have hfun₂ : ∀ iStar : I,
      (fun f : H ↦ -∑ i : I, (σ iStar).weights i * (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ) f +
        ∑ k : Fin m, c iStar k * hilbertObs u f k) =
      innerSL ℝ (-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k) :=
    fun _ ↦ by ext f; simp
  simp_rw [hfun₁, hfun₂, esupportFun_apprModel_inner_le_iff V g hε, forall_and]; tauto

/-- Every feasible tuple of `IsApprOptSOCPFeasible` yields a sup-affine estimator with worst-case
error at most `e` over `apprModel V g ε`. -/
theorem worstCaseError_le_of_isApprOptSOCPFeasible {I : Type*} [Fintype I] [Nonempty I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    {u : Fin m → H} {w : I → H} {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ)))
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I}
    (hfeas : IsApprOptSOCPFeasible V g ε u w e e' e'' c σ) :
    BddAbove ((fun f ↦ dist (γ f)
        (supAffineFun (fun i ↦ e - e'' i) c (hilbertObs u f))) '' apprModel V g ε) ∧
      worstCaseError (apprModel V g ε) (hilbertObs u) γ (supAffineFun (fun i ↦ e - e'' i) c) ≤ e ∧
      intrinsicError (apprModel V g ε) (hilbertObs u) γ ≤ e :=
  worstCaseError_le_of_isSupLinearProgFeasible (apprModel_nonempty V g hε) hγ
    ((isApprOptSOCPFeasible_iff_isSupLinearProgFeasible V g hε u w e e' e'' c σ).mp hfeas)

/-- Existence of an optimal solution to the SOCP over `apprModel V g ε` for `0 ≤ ε`. -/
theorem exists_optimal_apprOptSOCP {I : Type*} [Fintype I] [Nonempty I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin m → H) (w : I → H) {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ)))
    (hbdd_eb : BddAbove ((fun p : H × H ↦ dist (γ p.1) (γ p.2) / 2) ''
      sameObsPairs (apprModel V g ε) (hilbertObs u))) :
    (∃ (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I),
      IsApprOptSOCPFeasible V g ε u w
        (intrinsicError (apprModel V g ε) (hilbertObs u) γ) e' e'' c σ) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ, IsApprOptSOCPFeasible V g ε u w e e' e'' c σ}
      (intrinsicError (apprModel V g ε) (hilbertObs u) γ) ∧
    sInf {e : ℝ | ∃ e' e'' c σ, IsApprOptSOCPFeasible V g ε u w e e' e'' c σ} =
      intrinsicError (apprModel V g ε) (hilbertObs u) γ := by
  simp_rw [isApprOptSOCPFeasible_iff_isSupLinearProgFeasible V g hε u w]
  exact exists_optimal_supLinearProg_linear (convex_apprModel V g ε)
    (apprModel_nonempty V g hε) hγ hbdd_eb

/-- Specialization of `exists_optimal_apprOptSOCP` under `dist(g, V) < ε`, guaranteeing both
`(0 : H) ∈ apprModel V g ε` and optimal SOCP attainment. -/
theorem exists_optimal_apprOptSOCP_of_infDist_lt {I : Type*} [Fintype I] [Nonempty I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] {g : H} {ε : ℝ}
    (hdist : Metric.infDist g (V : Set H) < ε) (u : Fin m → H) (w : I → H) {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ)))
    (hbdd_eb : BddAbove ((fun p : H × H ↦ dist (γ p.1) (γ p.2) / 2) ''
      sameObsPairs (apprModel V g ε) (hilbertObs u))) :
    (0 : H) ∈ apprModel V g ε ∧
      (∃ (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I),
        IsApprOptSOCPFeasible V g ε u w
          (intrinsicError (apprModel V g ε) (hilbertObs u) γ) e' e'' c σ) ∧
      IsLeast {e : ℝ | ∃ e' e'' c σ, IsApprOptSOCPFeasible V g ε u w e e' e'' c σ}
        (intrinsicError (apprModel V g ε) (hilbertObs u) γ) :=
  have hopt := exists_optimal_apprOptSOCP V g (Metric.infDist_nonneg.trans_lt hdist).le u w hγ
    hbdd_eb
  ⟨zero_mem_apprModel_of_infDist_lt hdist, hopt.1, hopt.2.1⟩

/-- Every minimizer of the optimal-estimation SOCP achieves `intrinsicError` and yields an optimal
sup-affine estimator `supAffineFun (fun i ↦ eHat - eHat'' i) cHat`. -/
theorem optimal_supAffine_of_isLeast_apprOptSOCP {I : Type*} [Fintype I] [Nonempty I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    {u : Fin m → H} {w : I → H} {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ)))
    (hbdd_eb : BddAbove ((fun p : H × H ↦ dist (γ p.1) (γ p.2) / 2) ''
      sameObsPairs (apprModel V g ε) (hilbertObs u)))
    {eHat : ℝ} {eHat' eHat'' : I → ℝ} {cHat : I → Fin m → ℝ}
    {σHat : I → Convexity.StdSimplex ℝ I}
    (hfeas : IsApprOptSOCPFeasible V g ε u w eHat eHat' eHat'' cHat σHat)
    (hmin : IsLeast {e : ℝ | ∃ e' e'' c σ, IsApprOptSOCPFeasible V g ε u w e e' e'' c σ} eHat) :
    eHat = intrinsicError (apprModel V g ε) (hilbertObs u) γ ∧
      BddAbove ((fun f ↦ dist (γ f)
        (supAffineFun (fun i ↦ eHat - eHat'' i) cHat (hilbertObs u f))) '' apprModel V g ε) ∧
      worstCaseError (apprModel V g ε) (hilbertObs u) γ
        (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
        intrinsicError (apprModel V g ε) (hilbertObs u) γ := by
  have hfeas' :=
    (isApprOptSOCPFeasible_iff_isSupLinearProgFeasible V g hε u w eHat eHat' eHat'' cHat σHat).mp
      hfeas
  have hset : {e : ℝ | ∃ e' e'' c σ, IsApprOptSOCPFeasible V g ε u w e e' e'' c σ} =
      {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible (apprModel V g ε) (hilbertObs u)
        (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ)) e e' e'' c σ} := by
    ext e; simp_rw [Set.mem_ofPred_eq, isApprOptSOCPFeasible_iff_isSupLinearProgFeasible V g hε u w]
  exact optimal_supAffine_of_isLeast_supLinearProg (convex_apprModel V g ε)
    (apprModel_nonempty V g hε) hγ hbdd_eb hfeas' (hset ▸ hmin)

/-- RKHS specialization of `exists_optimal_apprOptSOCP` for `γ(f) = sup_{i ∈ I} f(x_i)` using
kernel representers `w_i = RKHS.kerFun H (x i) 1`. -/
theorem exists_optimal_apprOptSOCP_rkhs {X I : Type*} [CompleteSpace H] [RKHS ℝ H X ℝ]
    [Fintype I] [Nonempty I] {m : ℕ} (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (g : H) {ε : ℝ} (hε : 0 ≤ ε) (u : Fin m → H) (x : I → X) {γ : H → ℝ}
    (hγ : ∀ f : H, γ f = ⨆ i : I, f (x i))
    (hbdd_eb : BddAbove ((fun p : H × H ↦ dist (γ p.1) (γ p.2) / 2) ''
      sameObsPairs (apprModel V g ε) (hilbertObs u))) :
    (∃ (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I),
      IsApprOptSOCPFeasible V g ε u (fun i ↦ RKHS.kerFun H (x i) 1)
        (intrinsicError (apprModel V g ε) (hilbertObs u) γ) e' e'' c σ) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ,
        IsApprOptSOCPFeasible V g ε u (fun i ↦ RKHS.kerFun H (x i) 1) e e' e'' c σ}
      (intrinsicError (apprModel V g ε) (hilbertObs u) γ) ∧
    sInf {e : ℝ | ∃ e' e'' c σ,
        IsApprOptSOCPFeasible V g ε u (fun i ↦ RKHS.kerFun H (x i) 1) e e' e'' c σ} =
      intrinsicError (apprModel V g ε) (hilbertObs u) γ := by
  have hγ' : IsSupLinear γ (fun i ↦ (innerSL ℝ (RKHS.kerFun H (x i) 1) : H →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun f ↦ (hγ f).trans (iSup_congr fun i ↦ (inner_kerFun_one (x i) f).symm)
  exact exists_optimal_apprOptSOCP V g hε u (fun i ↦ RKHS.kerFun H (x i) 1) hγ' hbdd_eb

end ApprOptSOCP

/-! ### 5. Second-order cone program for fixed sup-affine error on `K^{appr}` -/

section ApprFixedSOCP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adjoint map `Λ^* : (Fin m → ℝ) →ₗ[ℝ] H` of `hilbertObs u`, mapping `z` to `∑ k, z k • u k`. -/
def hilbertObsAdjoint {m : ℕ} (u : Fin m → H) : (Fin m → ℝ) →ₗ[ℝ] H where
  toFun z := ∑ k : Fin m, z k • u k
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

/-- Definitional expansion of `Papers.«arxiv-2512.20826».hilbertObsAdjoint`. -/
theorem hilbertObsAdjoint_def {m : ℕ} (u : Fin m → H) :
    ⇑(hilbertObsAdjoint u) = fun z ↦ ∑ k : Fin m, z k • u k := by rfl

@[simp, grind =]
theorem hilbertObsAdjoint_apply {m : ℕ} (u : Fin m → H) (z : Fin m → ℝ) :
    hilbertObsAdjoint u z = ∑ k : Fin m, z k • u k := by rfl

/-- Adjoint identity `⟪hilbertObsAdjoint u z, f⟫_ℝ = ∑ k, z k * hilbertObs u f k`. -/
theorem inner_hilbertObsAdjoint {m : ℕ} (u : Fin m → H) (z : Fin m → ℝ) (f : H) :
    ⟪hilbertObsAdjoint u z, f⟫_ℝ = ∑ k : Fin m, z k * hilbertObs u f k := by
  simp [sum_inner, inner_smul_left]

/-- Feasibility predicate for the SOCP computing the worst-case error of `supAffineFun b z`. -/
def IsApprFixedSOCPFeasible {I : Type*} [Fintype I] {m : ℕ} (V : Submodule ℝ H) (g : H) (ε : ℝ)
    (u : Fin m → H) (w : I → H) (b : I → ℝ) (z : I → Fin m → ℝ) (e : ℝ)
    (σ τ : I → Convexity.StdSimplex ℝ I) : Prop :=
  (∀ iStar, w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i) ∈ Vᗮ) ∧
  (∀ iStar, hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i ∈ Vᗮ) ∧
  (∀ iStar, ε * ‖w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i)‖ ≤
    e + ∑ i : I, (σ iStar).weights i * b i -
      ⟪w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i), g⟫_ℝ) ∧
  (∀ iStar, ε * ‖hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i‖ ≤
    e - b iStar -
      ⟪hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i, g⟫_ℝ)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsApprFixedSOCPFeasible`. -/
theorem isApprFixedSOCPFeasible_def {I : Type*} [Fintype I] {m : ℕ} (V : Submodule ℝ H) (g : H)
    (ε : ℝ) (u : Fin m → H) (w : I → H) (b : I → ℝ) (z : I → Fin m → ℝ) (e : ℝ)
    (σ τ : I → Convexity.StdSimplex ℝ I) :
    IsApprFixedSOCPFeasible V g ε u w b z e σ τ =
      ((∀ iStar, w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i) ∈ Vᗮ) ∧
       (∀ iStar, hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i ∈ Vᗮ) ∧
       (∀ iStar, ε * ‖w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i)‖ ≤
         e + ∑ i : I, (σ iStar).weights i * b i -
           ⟪w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i), g⟫_ℝ) ∧
       (∀ iStar, ε * ‖hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i‖ ≤
         e - b iStar -
           ⟪hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i, g⟫_ℝ)) := by rfl

@[simp, grind =]
theorem isApprFixedSOCPFeasible_iff {I : Type*} [Fintype I] {m : ℕ} {V : Submodule ℝ H} {g : H}
    {ε : ℝ} {u : Fin m → H} {w : I → H} {b : I → ℝ} {z : I → Fin m → ℝ} {e : ℝ}
    {σ τ : I → Convexity.StdSimplex ℝ I} :
    IsApprFixedSOCPFeasible V g ε u w b z e σ τ ↔
      (∀ iStar, w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i) ∈ Vᗮ) ∧
      (∀ iStar, hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i ∈ Vᗮ) ∧
      (∀ iStar, ε * ‖w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i)‖ ≤
        e + ∑ i : I, (σ iStar).weights i * b i -
          ⟪w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i), g⟫_ℝ) ∧
      (∀ iStar, ε * ‖hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i‖ ≤
        e - b iStar -
          ⟪hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i, g⟫_ℝ) := Iff.rfl

/-- Equivalence between `IsApprFixedSOCPFeasible` and `IsFixedErrorProgFeasible` over
`K^{appr}`. -/
theorem isApprFixedSOCPFeasible_iff_isFixedErrorProgFeasible {I : Type*} [Fintype I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin m → H) (w : I → H) (b : I → ℝ) (z : I → Fin m → ℝ) (e : ℝ)
    (σ τ : I → Convexity.StdSimplex ℝ I) :
    IsApprFixedSOCPFeasible V g ε u w b z e σ τ ↔
      IsFixedErrorProgFeasible (apprModel V g ε) (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ))
        (fun i ↦ ∑ k : Fin m, z i k • (LinearMap.proj k).comp (hilbertObs u)) b e σ τ := by
  rw [isApprFixedSOCPFeasible_iff, isFixedErrorProgFeasible_iff]
  have hfun₁ : ∀ iStar : I,
      (fun f : H ↦ (innerSL ℝ (w iStar) : H →ₗ[ℝ] ℝ) f -
        ∑ i : I, (σ iStar).weights i *
          (∑ k : Fin m, z i k • (LinearMap.proj k).comp (hilbertObs u)) f) =
      innerSL ℝ (w iStar - ∑ i : I, (σ iStar).weights i • hilbertObsAdjoint u (z i)) :=
    fun _ ↦ by ext f; simp
  have hfun₂ : ∀ iStar : I,
      (fun f : H ↦ (∑ k : Fin m, z iStar k • (LinearMap.proj k).comp (hilbertObs u)) f -
        ∑ i : I, (τ iStar).weights i * (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ) f) =
      innerSL ℝ (hilbertObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i) :=
    fun _ ↦ by ext f; simp
  simp_rw [hfun₁, hfun₂, esupportFun_apprModel_inner_le_iff V g hε, forall_and]; tauto

/-- Attainment of the fixed-estimator SOCP at `worstCaseError ... (supAffineFun b z)`. -/
theorem isLeast_apprFixedSOCP {I : Type*} [Fintype I] [Nonempty I] {m : ℕ}
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin m → H) (w : I → H) {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ))) (b : I → ℝ) (z : I → Fin m → ℝ)
    (hbdd : BddAbove ((fun f ↦ dist (γ f) (supAffineFun b z (hilbertObs u f))) ''
      apprModel V g ε)) :
    IsLeast {e : ℝ | ∃ σ τ, IsApprFixedSOCPFeasible V g ε u w b z e σ τ}
      (worstCaseError (apprModel V g ε) (hilbertObs u) γ (supAffineFun b z)) := by
  have himg : ((fun f ↦ dist (γ f) (supAffineFun b z (hilbertObs u f))) '' apprModel V g ε) =
      ((fun f ↦ |γ f - supAffineFun b z (hilbertObs u f)|) '' apprModel V g ε) := by
    ext r; simp [Real.dist_eq]
  have hν : ∀ f ∈ apprModel V g ε, supAffineFun b z (hilbertObs u f) =
      ⨆ i : I, ((∑ k : Fin m, z i k • (LinearMap.proj k).comp (hilbertObs u)) f + b i) := by
    intro f _; rw [supAffineFun_def]; refine iSup_congr fun i ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul]; ring
  have hset : {e : ℝ | ∃ σ τ, IsApprFixedSOCPFeasible V g ε u w b z e σ τ} =
      {e : ℝ | ∃ σ τ, IsFixedErrorProgFeasible (apprModel V g ε)
        (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ))
        (fun i ↦ ∑ k : Fin m, z i k • (LinearMap.proj k).comp (hilbertObs u)) b e σ τ} := by
    ext e
    simp_rw [Set.mem_ofPred_eq, isApprFixedSOCPFeasible_iff_isFixedErrorProgFeasible V g hε u w b z]
  rw [worstCaseError_def, himg, hset]
  exact isLeast_fixedErrorProg (convex_apprModel V g ε) (apprModel_nonempty V g hε)
    (fun f _ ↦ isSupLinear_iff.mp hγ f) hν (himg ▸ hbdd)

/-- Worst-case estimation error of `supAffineFun b z` over `apprModel V g ε` as the SOCP
infimum. -/
theorem worstCaseError_apprModel_supAffineFun_eq_sInf {I : Type*} [Fintype I] [Nonempty I]
    {m : ℕ} (V : Submodule ℝ H) [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin m → H) (w : I → H) {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ))) (b : I → ℝ) (z : I → Fin m → ℝ)
    (hbdd : BddAbove ((fun f ↦ dist (γ f) (supAffineFun b z (hilbertObs u f))) ''
      apprModel V g ε)) :
    worstCaseError (apprModel V g ε) (hilbertObs u) γ (supAffineFun b z) =
      sInf {e : ℝ | ∃ σ τ, IsApprFixedSOCPFeasible V g ε u w b z e σ τ} :=
  (isLeast_apprFixedSOCP V g hε u w hγ b z hbdd).csInf_eq.symm

end ApprFixedSOCP

end Papers.arxiv_2512_20826

end
