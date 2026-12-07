module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.GlobalConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Symmetric Eigenvalue Bounds and Local Forward-Backward Envelope Geometry

Formalization of symmetric operator minimum-eigenvalue estimates (`Eq. (12)`),
local FBE minimality, projection attainment onto `𝒳*`, `Eq. (23)`, and
`Eq. (22)` from Section 5 of Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan,
and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular Optimization Problems*
(`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `minEigenval`, `minEigenval_mul_norm_sq_le_inner`, `nonneg_minEigenval_of_psd`,
  `abs_minEigenval_sub_le_norm`, `negPart_minEigenval_le_norm_of_psd`, `isSymmetric_hessianShift`,
  `hessianShift_minEigenval_ge`, `norm_le_one_add_div_mul_norm_hessianShift`: minimum eigenvalue
  Rayleigh/Weyl bounds and curvature coercivity `Eq. (12)`.
- `isBounded_range_of_tendsto`, `seqClusterSet_eq_singleton_of_tendsto`,
  `isClusterProxModulusBounded_iff_hasProxModulusLtAt_of_tendsto`,
  `toReal_compositeObj_eq_toReal_fbeStar_of_mem_stationarySetStar`,
  `isLocalMin_fbeStar_of_isLocalMin_compositeObj`, `exists_metricProj_stationarySetStar_closedBall`,
  `toReal_fbeStar_sub_le_lTilde_mul_infDist_sq`, `exists_quadGrowth_fbeStar_of_localRegime`:
  local FBE minimality, projection onto `𝒳*`, `Eq. (23)`, and `Eq. (22)`.

## Source correspondence

- Curvature eigenvalue coercivity `Eq. (12)` (`Final_version.tex:403, 753-755`).
- Local FBE minimality and quadratic growth `Eq. (23)` and `Eq. (22)`
  (`Final_version.tex:757-766, 829-883`).
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Minimum Eigenvalue and Curvature Operator Bounds (`Eq. (12)`) -/

section EigenvalueBounds

/-- Minimum eigenvalue `λ_min(T)` of a symmetric continuous linear operator on `ℝⁿ`
(defaulting to `0` when `n = 0`). -/
noncomputable def minEigenval {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) : ℝ :=
  if hn : 0 < n then
    hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, by omega⟩
  else 0

private lemma minEigenval_pos_eq {n : ℕ} (hn : 0 < n)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    minEigenval T hT =
      hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, by omega⟩ := by
  simp [minEigenval, hn]

private lemma exists_unit_inner_le_minEigenval {n : ℕ} (hn : 0 < n)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ⟪T v, v⟫ ≤ minEigenval T hT := by
  have hV : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
      ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 := by
    rw [finrank_top, finrank_euclideanSpace_fin]; dsimp; omega
  obtain ⟨v, _, hv, hle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, by omega⟩ ⊤ hV
  exact ⟨v, hv, by rw [minEigenval_pos_eq hn]; exact hle⟩

/-- Rayleigh lower bound `λ_min(T) ‖v‖² ≤ ⟪v, T v⟫` for symmetric operators on `ℝⁿ`. -/
theorem minEigenval_mul_norm_sq_le_inner {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    minEigenval T hT * ‖v‖ ^ 2 ≤ ⟪v, T v⟫ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim v 0]
  · rw [minEigenval_pos_eq hn]
    by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨V, hV_fin, hV_lb⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, by omega⟩
      have hV_top : V = ⊤ := Submodule.eq_top_of_finrank_eq
        (hV_fin.trans (by rw [finrank_euclideanSpace_fin]; dsimp; omega))
      let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      have hu_ge : hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, _⟩ ≤
          ⟪T u, u⟫ := hV_lb u (hV_top ▸ Submodule.mem_top) hu_norm
      have hray : ⟪T u, u⟫ = (‖v‖ ^ 2)⁻¹ * ⟪v, T v⟫ := by
        dsimp only [u]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm (T v) v]
        field_simp [norm_ne_zero_iff.2 hv]
      have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
      calc hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, _⟩ * ‖v‖ ^ 2
          ≤ (‖v‖ ^ 2)⁻¹ * ⟪v, T v⟫ * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hray ▸ hu_ge) hsq_pos.le
        _ = ⟪v, T v⟫ := by rw [mul_right_comm, inv_mul_cancel₀ hsq_pos.ne', one_mul]

/-- Positive semidefiniteness `∀ v, 0 ≤ ⟪v, T v⟫` implies `0 ≤ λ_min(T)`. -/
theorem nonneg_minEigenval_of_psd {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hpsd : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, T v⟫) : 0 ≤ minEigenval T hT := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [minEigenval]
  · obtain ⟨x, _, hx_le⟩ := exists_unit_inner_le_minEigenval hn T hT
    exact (hpsd x).trans (real_inner_comm (T x) x ▸ hx_le)

/-- Weyl's inequality `|λ_min(T) - λ_min(S)| ≤ ‖T - S‖` for symmetric operators on `ℝⁿ`. -/
theorem abs_minEigenval_sub_le_norm {n : ℕ}
    (T S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hS : LinearMap.IsSymmetric
      (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    |minEigenval T hT - minEigenval S hS| ≤ ‖T - S‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [minEigenval]
  · rw [minEigenval_pos_eq hn, minEigenval_pos_eq hn]
    exact LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm hT hS
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨n - 1, by omega⟩

/-- Negative-part minimum-eigenvalue bound `max (-λ_min(T)) 0 ≤ ‖T - S‖` when `S ⪰ 0`. -/
theorem negPart_minEigenval_le_norm_of_psd {n : ℕ}
    (T S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hS : LinearMap.IsSymmetric
      (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hpsd : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, S v⟫) :
    max (-minEigenval T hT) 0 ≤ ‖T - S‖ := by
  have h1 := (abs_le.1 (abs_minEigenval_sub_le_norm T S hT hS)).1
  have h2 := nonneg_minEigenval_of_psd S hS hpsd
  exact max_le (by linarith) (norm_nonneg _)

/-- Symmetry of `hessianShift f γ x` packaged as `LinearMap.IsSymmetric`. -/
theorem isSymmetric_hessianShift {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O) (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) :
    LinearMap.IsSymmetric
      ((hessianShift f γ x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  fun u v ↦ hessianShift_symm hO hf γ hx u v

/-- Lower bound `2 α / (L + 2 α) ≤ λ_min(Q_*(x))` (`Eq. (12)`) for `0 < n` and
`x ∈ O`. -/
theorem hessianShift_minEigenval_ge {n : ℕ} (hn : 0 < n)
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ α lTilde : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hα : 0 < α) (hlTilde : lTilde = L + 2 * α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) :
    2 * α / (L + 2 * α) ≤
      minEigenval (hessianShift f lTilde⁻¹ x)
        (isSymmetric_hessianShift hreg.isOpen hreg.contDiffOn lTilde⁻¹ hx) := by
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, _, hL, _, hfc2, hlip, _, _, _, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hsym := isSymmetric_hessianShift hO hfc2 lTilde⁻¹ hx
  obtain ⟨v, hv_norm, hv_le⟩ := exists_unit_inner_le_minEigenval hn _ hsym
  have hnorm_H := norm_fderiv_gradient_le hO hL.le hlip hx
  have hcs : ⟪fderiv ℝ (gradient f) x v, v⟫ ≤ L :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient f) x).le_opNorm v) (norm_nonneg v)).trans
      (by rw [hv_norm]; nlinarith)
  have hinner_v : ⟪hessianShift f lTilde⁻¹ x v, v⟫ =
      1 - lTilde⁻¹ * ⟪fderiv ℝ (gradient f) x v, v⟫ := by
    rw [hessianShift_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hv_norm, one_pow]
  have h_eq : 1 - lTilde⁻¹ * L = 2 * α / (L + 2 * α) := by
    rw [hlTilde]; field_simp [show L + 2 * α ≠ 0 by linarith]; ring
  have h_mul := mul_le_mul_of_nonneg_left hcs (inv_pos.2 hlTilde_pos).le
  linarith

/-- Norm coercivity bound `‖v‖ ≤ (L / (2 α) + 1) ‖Q_*(x) v‖` (`Eq. (12)`). -/
theorem norm_le_one_add_div_mul_norm_hessianShift {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ α lTilde : ℝ}
    (hreg : IsCompositeRegular O f g L L₂) (hα : 0 < α) (hlTilde : lTilde = L + 2 * α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ (L / (2 * α) + 1) * ‖hessianShift f lTilde⁻¹ x v‖ := by
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, _, hL, _, _, hlip, _, _, _, _⟩
  have hcoerc := one_sub_mul_norm_le_norm_hessianShift_apply hO hL.le
    (inv_pos.2 (show 0 < lTilde by linarith)).le hlip hx v
  have hcoef : (L / (2 * α) + 1) * (1 - lTilde⁻¹ * L) = 1 := by
    rw [hlTilde]; field_simp [hα.ne', show L + 2 * α ≠ 0 by linarith]; ring
  calc ‖v‖ = (L / (2 * α) + 1) * ((1 - lTilde⁻¹ * L) * ‖v‖) := by rw [← mul_assoc, hcoef, one_mul]
    _ ≤ (L / (2 * α) + 1) * ‖hessianShift f lTilde⁻¹ x v‖ :=
        mul_le_mul_of_nonneg_left hcoerc (by positivity)

end EigenvalueBounds

/-! ### Local FBE Geometry, Projection Attainment, and Quadratic Growth -/

section LocalFBEGeometry

variable {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EReal}
  {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
  {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ}

private lemma run_const
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) :
    IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh :=
  (isPGSSNRun_iff.1 hrun).1

private lemma inv_lTilde_facts (hL : 0 < L) (hα : 0 < α) (hlTilde : lTilde = L + 2 * α)
    (hprox : IsProxRegularObjective g L) :
    0 < lTilde ∧ 0 < lTilde⁻¹ ∧ lTilde⁻¹ < 1 / L ∧ lTilde⁻¹ * L < 1 ∧
      ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 := by
  have h1 : 0 < lTilde := by linarith
  have h2 : 0 < lTilde⁻¹ := inv_pos.2 h1
  have h3 : lTilde⁻¹ < 1 / L := by rw [one_div]; exact inv_strictAnti₀ hL (by linarith)
  have h4 : lTilde⁻¹ * L < 1 := (mul_lt_mul_of_pos_right h3 hL).trans_eq (one_div_mul_cancel hL.ne')
  have h5 : ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 h3).trans_le
      (isProxRegularObjective_iff.1 hprox).2
  exact ⟨h1, h2, h3, h4, h5⟩

/-- A convergent sequence in a pseudometric space has bounded range. -/
theorem isBounded_range_of_tendsto {E : Type*} [PseudoMetricSpace E]
    {u : ℕ → E} {uStar : E} (hu : Tendsto u atTop (𝓝 uStar)) :
    Bornology.IsBounded (Set.range u) :=
  hu.cauchySeq.isBounded_range

/-- The cluster set of a convergent sequence in a `T2Space` is the singleton `{uStar}`. -/
theorem seqClusterSet_eq_singleton_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    {u : ℕ → E} {uStar : E} (hu : Tendsto u atTop (𝓝 uStar)) :
    seqClusterSet u = {uStar} := by
  ext z
  rw [mem_seqClusterSet_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ mem_seqClusterSet_iff.1
    (mem_seqClusterSet_of_tendsto_subseq strictMono_id hu)⟩
  by_contra hne
  obtain ⟨U, V, hU_op, hV_op, hzU, huV, hUV⟩ := t2_separation hne
  obtain ⟨k, hkU, hkV⟩ := (((mapClusterPt_iff_frequently.1 hz) U
    (hU_op.mem_nhds hzU)).and_eventually (hu.eventually (hV_op.mem_nhds huV))).exists
  exact hUV.le_bot ⟨hkU, hkV⟩

/-- Equivalence between `IsClusterProxModulusBounded` and `HasProxModulusLtAt` when `x^k → x*`. -/
theorem isClusterProxModulusBounded_iff_hasProxModulusLtAt_of_tendsto
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : Tendsto x atTop (𝓝 xStar)) :
    IsClusterProxModulusBounded f g lTilde x ↔ HasProxModulusLtAt f g lTilde xStar := by
  rw [isClusterProxModulusBounded_iff, seqClusterSet_eq_singleton_of_tendsto hx]; simp

/-- At any asymptotic stationary point `xBar ∈ 𝒳*`, `F(xBar)` and `F_*(xBar)` are finite and
equal. -/
theorem toReal_compositeObj_eq_toReal_fbeStar_of_mem_stationarySetStar
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hα : 0 < α) (hlTilde : lTilde = L + 2 * α)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ stationarySetStar f g lTilde) :
    xBar ∈ effDom g ∧ xBar ∈ O ∧
      (compositeObj f g xBar).toReal = (fbeStar f g lTilde xBar).toReal := by
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, hconv, hdom, hL, _, hfc2, hlip, _, hg_prop, _, _⟩
  obtain ⟨_, hinv_pos, _, _, hinv_thresh⟩ := inv_lTilde_facts hL hα hlTilde hprox
  have hxBar_pg : xBar ∈ pgMap f g lTilde⁻¹ xBar :=
    (zero_mem_pgResidualSet_iff hinv_pos.ne').1 (by simpa [mem_stationarySetStar_iff] using hxBar)
  have hxBar_dom : xBar ∈ effDom g :=
    mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp (mem_pgMap_iff.1 hxBar_pg))
  have hxBar_O : xBar ∈ O := hdom hxBar_dom
  have hle₁ : (fbeStar f g lTilde xBar).toReal ≤ (compositeObj f g xBar).toReal := by
    rw [fbeStar_apply]
    exact toReal_forwardBackwardEnvelope_le_compositeObj f hg_prop hinv_pos hinv_thresh hxBar_dom
  have hle₂ : (compositeObj f g xBar).toReal ≤ (fbeStar f g lTilde xBar).toReal := by
    simpa [fbeStar_apply] using compositeObj_le_forwardBackwardEnvelope_sub hconv hO hdom
      (hfc2.of_le one_le_two) hlip hg_prop hinv_pos hxBar_O hxBar_pg
  exact ⟨hxBar_dom, hxBar_O, le_antisymm hle₂ hle₁⟩

/-- Under Assumption 4, a local minimum `x* ∈ 𝒳*` of `F` is also a local minimum of `F_*`. -/
theorem isLocalMin_fbeStar_of_isLocalMin_compositeObj
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlocal : IsLocalConvergenceRegime O f g lTilde x xStar) :
    IsLocalMin (fbeStar f g lTilde) xStar := by
  have hreg_copy := hreg
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, hconv, hdom, hL, _, hfc2, hlip, _, hg_prop, _, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  rcases isLocalConvergenceRegime_iff.1 hlocal with ⟨hx_lim, hxStar_stat, hF_min, _⟩
  obtain ⟨_, hinv_pos, _, hinvL, hinv_thresh⟩ := inv_lTilde_facts hL hα hlTilde hprox
  obtain ⟨ε₀, hε₀, _, _, hball_O, hsingle, hsel_lip, _, _, _, hpg_star, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg_copy hprox hrun (isBounded_range_of_tendsto hx_lim) hmod
      (mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim)
  have hsel_xStar : pgSelectionStar f g lTilde xStar = xStar := by
    rw [pgSelectionStar_apply]
    exact pgSelection_eq_of_eq_singleton (by simpa [pgMapStar_apply] using hpg_star)
  have hsel_tendsto : Tendsto (pgSelectionStar f g lTilde) (𝓝 xStar) (𝓝 xStar) :=
    ((hsel_lip.continuousOn.continuousWithinAt (Metric.mem_ball_self hε₀)).continuousAt
      (Metric.ball_mem_nhds xStar hε₀)).tendsto.mono_right (le_of_eq (congrArg 𝓝 hsel_xStar))
  obtain ⟨_, _, hF_eq_fbe⟩ :=
    toReal_compositeObj_eq_toReal_fbeStar_of_mem_stationarySetStar hreg_copy hprox hα hlTilde
      hxStar_stat
  filter_upwards [Metric.ball_mem_nhds xStar hε₀, hsel_tendsto.eventually hF_min] with z hzb hzm
  have hsel_mem : pgSelectionStar f g lTilde z ∈ pgMap f g lTilde⁻¹ z := by
    have hmem : pgSelectionStar f g lTilde z ∈ pgMapStar f g lTilde z :=
      (hsingle z hzb).symm ▸ Set.mem_singleton _
    simpa [pgMapStar_apply] using hmem
  have hsel_dom : pgSelectionStar f g lTilde z ∈ effDom g :=
    mem_effDom_iff.2 (apply_ne_top_of_mem_highOrderProxOp (mem_pgMap_iff.1 hsel_mem))
  have hdesc := compositeObj_le_forwardBackwardEnvelope_sub hconv hO hdom
    (hfc2.of_le one_le_two) hlip hg_prop hinv_pos (hball_O hzb) hsel_mem
  rw [← fbeStar_apply] at hdesc
  have hcoef_nn : 0 ≤ (1 - lTilde⁻¹ * L) / (2 * lTilde⁻¹) *
      ‖pgSelectionStar f g lTilde z - z‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hinvL.le) (by positivity)) (sq_nonneg _)
  have hF_real_le : (compositeObj f g xStar).toReal ≤
      (compositeObj f g (pgSelectionStar f g lTilde z)).toReal :=
    EReal.toReal_le_toReal hzm (compositeObj_ne_bot f hg_prop xStar)
      (compositeObj_ne_top_iff.2 hsel_dom)
  change fbeStar f g lTilde xStar ≤ fbeStar f g lTilde z
  rw [fbeStar_apply, fbeStar_apply,
    ← EReal.coe_toReal (forwardBackwardEnvelope_ne_top f hg_prop hinv_pos xStar)
      (forwardBackwardEnvelope_ne_bot f hg_prop hinv_pos hinv_thresh xStar),
    ← EReal.coe_toReal (forwardBackwardEnvelope_ne_top f hg_prop hinv_pos z)
      (forwardBackwardEnvelope_ne_bot f hg_prop hinv_pos hinv_thresh z),
    EReal.coe_le_coe_iff]
  simpa [fbeStar_apply] using show (fbeStar f g lTilde xStar).toReal ≤
    (fbeStar f g lTilde z).toReal by rw [← hF_eq_fbe]; linarith

/-- Local metric projection attainment onto `𝒳*` inside `Metric.ball xStar (ε₀ / 6)` whenever
`ℛ_*` is single-valued and continuous on `Metric.ball xStar ε₀`. -/
theorem exists_metricProj_stationarySetStar_closedBall
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ stationarySetStar f g lTilde)
    (hsingle : ∀ w ∈ Metric.ball xStar ε₀,
      pgResidualSetStar f g lTilde w = {pgResidualStar f g lTilde w})
    (hcont : ContinuousOn (pgResidualStar f g lTilde) (Metric.ball xStar ε₀))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.ball xStar (ε₀ / 6)) :
    (metricProjSet (stationarySetStar f g lTilde) z).Nonempty ∧
      ∀ xBar ∈ metricProjSet (stationarySetStar f g lTilde) z,
        ‖xBar - xStar‖ ≤ 2 * ‖z - xStar‖ := by
  let S := stationarySetStar f g lTilde
  let B := Metric.closedBall xStar (ε₀ / 3)
  have hB_sub : B ⊆ Metric.ball xStar ε₀ := Metric.closedBall_subset_ball (by linarith)
  have hS_loc_eq : S ∩ B = B ∩ (pgResidualStar f g lTilde) ⁻¹' {0} := by
    ext w
    simp only [B, S, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_stationarySetStar_iff]
    exact ⟨fun ⟨hwS, hwB⟩ ↦ ⟨hwB, by
        rw [hsingle w (hB_sub hwB), mem_singleton_iff] at hwS; exact hwS.symm⟩,
      fun ⟨hwB, hw0⟩ ↦ ⟨by rw [hsingle w (hB_sub hwB), mem_singleton_iff]; exact hw0.symm, hwB⟩⟩
  have hS_loc_closed : IsClosed (S ∩ B) :=
    hS_loc_eq ▸ (hcont.mono hB_sub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      isClosed_singleton
  have hS_loc_comp : IsCompact (S ∩ B) :=
    (isCompact_closedBall xStar (ε₀ / 3)).of_isClosed_subset hS_loc_closed Set.inter_subset_right
  have hxStar_loc : xStar ∈ S ∩ B := ⟨hxStar, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨xBar, hxBar_loc, hxBar_min⟩ := hS_loc_comp.exists_isMinOn ⟨xStar, hxStar_loc⟩
    (continuous_const.dist continuous_id).continuousOn
  have hz_lt : dist z xStar < ε₀ / 6 := Metric.mem_ball.1 hz
  have hxBar_le_star : dist z xBar ≤ dist z xStar := (isMinOn_iff.1 hxBar_min) xStar hxStar_loc
  have hle_all : ∀ w ∈ S, dist z xBar ≤ dist z w := fun w hw ↦ by
    by_cases hwB : w ∈ B
    · exact (isMinOn_iff.1 hxBar_min) w ⟨hw, hwB⟩
    · have hgt : ε₀ / 3 < dist w xStar := not_le.1 (mt Metric.mem_closedBall.2 hwB)
      have htri := dist_triangle w z xStar; rw [dist_comm w z] at htri; linarith
  have hxBar_proj : xBar ∈ metricProjSet S z :=
    mem_metricProjSet_iff.2 ⟨hxBar_loc.1, le_antisymm
      ((Metric.le_infDist ⟨xStar, hxStar⟩).2 hle_all) (Metric.infDist_le_dist_of_mem hxBar_loc.1)⟩
  refine ⟨⟨xBar, hxBar_proj⟩, fun xBar' hxBar' ↦ ?_⟩
  rw [mem_metricProjSet_iff] at hxBar'
  have hdist_le : dist z xBar' ≤ dist z xStar := hxBar'.2 ▸ Metric.infDist_le_dist_of_mem hxStar
  rw [← dist_eq_norm, ← dist_eq_norm]
  calc dist xBar' xStar ≤ dist xBar' z + dist z xStar := dist_triangle xBar' z xStar
    _ = dist z xBar' + dist z xStar := by rw [dist_comm]
    _ ≤ 2 * dist z xStar := by linarith

private lemma smooth_reverse_descent_on_convex
    {O : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ O) (hopen : IsOpen O)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiffOn ℝ 1 f O)
    (hlip : ∀ u ∈ O, ∀ v ∈ O, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {z xBar : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O) (hxBar : xBar ∈ O) :
    f z - f xBar + ⟪gradient f z, xBar - z⟫ ≤ (L / 2) * ‖xBar - z‖ ^ 2 := by
  let seg : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z + t • (xBar - z)
  let φ : ℝ → ℝ := fun t ↦ f z - f (seg t) + t * ⟪gradient f z, xBar - z⟫
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖xBar - z‖ ^ 2 * t ^ 2
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ O := fun t ht ↦ hconv.add_smul_sub_mem hz hxBar ht
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪gradient f z - gradient f (seg t), xBar - z⟫ t := fun t ht ↦ by
    have hdiff := (hf.contDiffAt (hopen.mem_nhds (hseg_mem t ht))).differentiableAt one_ne_zero
    have hfderiv := (hasGradientAt_iff_hasFDerivAt.1 hdiff.hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hseg : HasDerivAt seg (xBar - z) t := by
      simpa [seg, one_smul] using ((hasDerivAt_id' t).smul_const (xBar - z)).const_add z
    have hlin : HasDerivAt (fun s ↦ s * ⟪gradient f z, xBar - z⟫) ⟪gradient f z, xBar - z⟫ t := by
      simpa using (hasDerivAt_id' t).mul_const ⟪gradient f z, xBar - z⟫
    refine (((hasDerivAt_const t (f z)).sub (hfderiv.comp_hasDerivAt t hseg)).add hlin).congr_deriv
      ?_
    rw [zero_sub, inner_sub_left]; change -⟪gradient f (seg t), xBar - z⟫ + _ = _; ring
  have hB : ∀ t : ℝ, HasDerivAt B (L * ‖xBar - z‖ ^ 2 * t) t := fun t ↦
    (((hasDerivAt_id' t).pow 2).const_mul ((L / 2) * ‖xBar - z‖ ^ 2)).congr_deriv (by simp; ring)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient f z - gradient f (seg t), xBar - z⟫ ≤ L * ‖xBar - z‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (gradient f z - gradient f (seg t)) (xBar - z)
    have hl := hlip z hz (seg t) (hseg_mem t (Ico_subset_Icc_self ht))
    rw [show z - seg t = -(t • (xBar - z)) by simp [seg], norm_neg, norm_smul,
      Real.norm_of_nonneg ht.1] at hl
    nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (xBar - z))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, seg, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f z - f xBar + ⟪gradient f z, xBar - z⟫ := by simp [φ, seg]
  have hB1 : B 1 = (L / 2) * ‖xBar - z‖ ^ 2 := by simp [B]
  linarith

/-- FBE quadratic upper bound `(F_*(z)).toReal - (F_*(x*)).toReal ≤ L̃ dist(z, 𝒳*)²`
(`Eq. (23)`). -/
theorem toReal_fbeStar_sub_le_lTilde_mul_infDist_sq
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hα : 0 < α) (hlTilde : lTilde = L + 2 * α)
    {z xBar xStar : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O)
    (hxBar : xBar ∈ metricProjSet (stationarySetStar f g lTilde) z)
    (hfbe_eq : fbeStar f g lTilde xBar = fbeStar f g lTilde xStar) :
    (fbeStar f g lTilde z).toReal - (fbeStar f g lTilde xStar).toReal ≤
      lTilde * Metric.infDist z (stationarySetStar f g lTilde) ^ 2 := by
  have hreg_copy := hreg
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, hconv, _, hL, _, hfc2, hlip, _, hg_prop, _, _⟩
  obtain ⟨hlTilde_pos, hinv_pos, _, _, hinv_thresh⟩ := inv_lTilde_facts hL hα hlTilde hprox
  rw [mem_metricProjSet_iff] at hxBar
  obtain ⟨hxBar_dom, hxBar_O, hF_eq_fbe⟩ :=
    toReal_compositeObj_eq_toReal_fbeStar_of_mem_stationarySetStar hreg_copy hprox hα hlTilde
      hxBar.1
  have htoReal := EReal.toReal_le_toReal (forwardBackwardEnvelope_le f g lTilde⁻¹ z xBar)
    (forwardBackwardEnvelope_ne_bot f hg_prop hinv_pos hinv_thresh z)
    (EReal.add_ne_top (EReal.coe_ne_top _) (mem_effDom_iff.1 hxBar_dom))
  rw [← EReal.coe_toReal (mem_effDom_iff.1 hxBar_dom) (hg_prop.ne_bot xBar), ← EReal.coe_add,
    EReal.toReal_coe] at htoReal
  have hF_xBar := toReal_compositeObj f hg_prop hxBar_dom
  have hdesc := smooth_reverse_descent_on_convex hconv hO (hfc2.of_le one_le_two) hlip hz hxBar_O
  have hpen : ‖xBar - z‖ ^ 2 / (2 * lTilde⁻¹) = (lTilde / 2) * ‖xBar - z‖ ^ 2 := by
    field_simp [hlTilde_pos.ne']
  have hdist_eq : ‖xBar - z‖ = Metric.infDist z (stationarySetStar f g lTilde) := by
    rw [← dist_eq_norm, dist_comm, hxBar.2]
  have hcomb : (fbeStar f g lTilde z).toReal - (fbeStar f g lTilde xStar).toReal ≤
      (lTilde / 2 + L / 2) * ‖xBar - z‖ ^ 2 := by
    rw [← hfbe_eq, ← hF_eq_fbe, hF_xBar, fbeStar_apply]; linarith
  exact hcomb.trans (by
    simpa [hdist_eq] using mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖xBar - z‖))

/-- Quadratic growth of `F_*` around `x*` under Assumption 4 (`Eq. (22)`). -/
theorem exists_quadGrowth_fbeStar_of_localRegime
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlocal : IsLocalConvergenceRegime O f g lTilde x xStar) :
    ∃ δ₀ > (0 : ℝ), ∃ κ₀ > (0 : ℝ),
      ∀ z ∈ Metric.closedBall xStar δ₀,
        κ₀ * Metric.infDist z (stationarySetStar f g lTilde) ^ 2 ≤
          (fbeStar f g lTilde z).toReal - (fbeStar f g lTilde xStar).toReal := by
  have hreg_copy := hreg
  have hL := (isCompositeRegular_iff.1 hreg).2.2.2.1
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  rcases isLocalConvergenceRegime_iff.1 hlocal with
    ⟨hx_lim, hxStar_stat, _, ε, hε, κ, hκ, hsub_loc, _⟩
  obtain ⟨_, hinv_pos, _, _, hinv_thresh⟩ := inv_lTilde_facts hL hα hlTilde hprox
  have hinv_le : lTilde⁻¹ ≤ 1 / (L + 2 * α) := by rw [one_div, hlTilde]
  obtain ⟨ε₀, hε₀, _, _, hball_O, hsingle, _, _, _, _, _, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg_copy hprox hrun (isBounded_range_of_tendsto hx_lim) hmod
      (mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim)
  have hxStar0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g lTilde⁻¹ xStar := by
    simpa [mem_stationarySetStar_iff, pgResidualSetStar_apply] using hxStar_stat
  have hsingle' : ∃ U ∈ 𝓝 xStar, ∀ z ∈ U, pgMap f g lTilde⁻¹ z = {pgSelection f g lTilde⁻¹ z} :=
    ⟨Metric.ball xStar ε₀, Metric.ball_mem_nhds xStar hε₀, fun z hz ↦ by
      simpa [pgMapStar_apply, pgSelectionStar_apply] using hsingle z hz⟩
  have hSet_eq : {z | (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g lTilde⁻¹ z} =
      stationarySetStar f g lTilde := by
    ext z; simp [mem_stationarySetStar_iff, pgResidualSetStar_apply]
  have hsub_pg : IsMetricallySubregularAt (pgResidualSet f g lTilde⁻¹) xStar 0 := by
    rw [isMetricallySubregularAt_iff_exists_pos_closedBall, SetValuedMap.inv_def]
    refine ⟨hxStar0, κ, hκ, min ε (ε₀ / 2), lt_min hε (half_pos hε₀), fun z hz hne ↦ ?_⟩
    change Metric.infDist z {w | (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g lTilde⁻¹ w} ≤
      κ * Metric.infDist 0 (pgResidualSet f g lTilde⁻¹ z)
    rw [hSet_eq]
    have hs := hsub_loc z ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hz,
      hball_O (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hε₀)) hz)⟩
      (by simpa [pgResidualSetStar_apply] using hne)
    simpa [pgResidualSetStar_apply] using hs
  have hsub_fbe := (isMetricallySubregularAt_pgResidual_iff_fbeSubdiff hreg_copy hα hinv_pos
    hinv_le hinv_thresh hxStar0 hsingle').1 hsub_pg
  have hmin_fbe : IsLocalMin (forwardBackwardEnvelope f g lTilde⁻¹) xStar := by
    simpa [fbeStar_def] using
      isLocalMin_fbeStar_of_isLocalMin_compositeObj hreg_copy hprox hrun hmod hlocal
  obtain ⟨δ₀, hδ₀, κ₀, hκ₀, hqg⟩ := exists_quadGrowth_forwardBackwardEnvelope_of_subregular
    hreg_copy hα hinv_pos hinv_le hinv_thresh hxStar0 hsingle' hmin_fbe hsub_fbe
  refine ⟨δ₀, hδ₀, κ₀, hκ₀, fun z hz ↦ ?_⟩
  rw [fbeStar_apply, fbeStar_apply, ← hSet_eq]; exact hqg z hz

end LocalFBEGeometry

end Papers.arxiv_2509_05765
