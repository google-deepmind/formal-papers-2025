module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheraz Ahmed Khan, Ramon Codina, Hauke
   Gravenkamp, "A variational multiscale approach to goal-oriented error estimation in finite
   element analysis of convection-diffusion-reaction equation problems", arXiv:2505.02946v1,
   https://arxiv.org/abs/2505.02946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.DualPrimal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2505_02946.PrimalCDR

/-!
# Orthogonal Subgrid Scale (OSGS) Stabilization of the Primal CDR Problem

Formalization of Section 2.3 and Section 2.4 of Khan, Codina, and Gravenkamp
(`arXiv:2505.02946`):

1. **Variational multiscale (VMS) scale splitting `V = V_h \oplus V'`**: direct-sum
   subspace decomposition `IsDirectSumSubmodule V_h V'`, unique two-scale representation
   `u = u_h + u'`, and exact equivalence between the single-scale variational problem and the
   coupled coarse/fine VMS system.
2. **Stabilization parameter `\tau`**: algebraic definition
   `\tau = (c_1 k / h^2 + c_2 |a| / h + c_3 s)^{-1}`, standard linear-element specialization
   `(c_1, c_2, c_3) = (4, 2, 1)`, positivity, asymptotic regime bounds, and velocity-sign
   invariance.
3. **Measurable element partitions, broken inner products, and orthogonal subgrid projection**:
   cell-wise inner product `\langle f, g \rangle_h = \sum_K \int_K f g d\mu`, additive
   reconstruction of `\int_\Omega f g d\mu`, orthogonal projection `P_h` onto a complete finite
   element subspace `W_h \le L^2(\Omega)`, complementary subgrid projection
   `P^\perp = I - P_h`, symmetry `⟪P^\perp f, g⟫ = ⟪f, P^\perp g⟫`, and broken-inner-product
   projection identity.
4. **Stabilized OSGS primal formulation and consistency**: primal residual
   `\mathcal{R} u_h = f - \mathcal{L} u_h`, modeled subgrid scale
   `u'_h = \tau P^\perp(\mathcal{R} u_h)`, equivalence between the residual-stabilized form and
   `B_{\mathrm{stab}}(u_h, v_h) = L_{\mathrm{stab}}(v_h)`, consistency for strong solutions,
   stabilized Galerkin orthogonality, and cell-wise Green's identity.
5. **Implicit projection system and static condensation**: equivalence between the OSGS
   formulation and the coupled `(u_h, \xi_h)` system, block matrix elimination
   `(K + P_\tau M^{-1} D) u_n = F_\tau + P_\tau M^{-1} F`, and Schur-complement identification
   with `Matrix.dualPrimalSchur`.

## Main declarations

* `Papers.arxiv_2505_02946.IsDirectSumSubmodule`,
  `Papers.arxiv_2505_02946.IsVMSSplitSolution`,
  `Papers.arxiv_2505_02946.isVMSSplitSolution_iff_forall_eq`,
  `Papers.arxiv_2505_02946.isDirectSumSubmodule_orthogonal`.
* `Papers.arxiv_2505_02946.osgsTau`, `Papers.arxiv_2505_02946.osgsTauLinear`,
  `Papers.arxiv_2505_02946.osgsTau_pos`, `Papers.arxiv_2505_02946.osgsTauLinear_pos`.
* `Papers.arxiv_2505_02946.IsMeasurablePartition`, `Papers.arxiv_2505_02946.elemInner`,
  `Papers.arxiv_2505_02946.brokenInner`,
  `Papers.arxiv_2505_02946.brokenInner_eq_setIntegral`,
  `Papers.arxiv_2505_02946.brokenInner_eq_inner_L2`.
* `Papers.arxiv_2505_02946.osgsProj`, `Papers.arxiv_2505_02946.osgsOrthProj`,
  `Papers.arxiv_2505_02946.inner_osgsOrthProj_left`,
  `Papers.arxiv_2505_02946.brokenInner_osgsOrthProj`.
* `Papers.arxiv_2505_02946.cdrResidual`, `Papers.arxiv_2505_02946.osgsSubscale`,
  `Papers.arxiv_2505_02946.osgsStabPairing`,
  `Papers.arxiv_2505_02946.osgsPrimalBilinearForm`,
  `Papers.arxiv_2505_02946.osgsPrimalLinearForm`,
  `Papers.arxiv_2505_02946.IsOSGSPrimalSolution`,
  `Papers.arxiv_2505_02946.isOSGSPrimalSolution_iff_bilinear_eq_linear`,
  `Papers.arxiv_2505_02946.osgsPrimalBilinearForm_sub_eq_zero`,
  `Papers.arxiv_2505_02946.cdrPrimalForm_neg_swap`,
  `Papers.arxiv_2505_02946.elemCDRForm`,
  `Papers.arxiv_2505_02946.elemCDRForm_eq_elemInner_cdrAdjointOp`,
  `Papers.arxiv_2505_02946.elemCDRForm_eq_elemInner_cdrStrongOp`,
  `Papers.arxiv_2505_02946.elemInner_cdrStrongOp_eq_cdrAdjointOp`.
* `Papers.arxiv_2505_02946.IsCoupledOSGSPrimalSystem`,
  `Papers.arxiv_2505_02946.isOSGSPrimalSolution_iff_coupled`,
  `Papers.arxiv_2505_02946.IsCoupledOSGSMatrixSystem`,
  `Papers.arxiv_2505_02946.isCoupledOSGSMatrixSystem_iff_condensed`,
  `Papers.arxiv_2505_02946.condensedMatrix_skew_eq_sub_dualPrimalSchur`.

## Source correspondence

* `main.tex`:
  * Section 2.3 (Eqs. (6), (8)–(10), (12)–(13), (15)–(19)): VMS splitting, `osgsTau`, `osgsProj`,
    `osgsOrthProj`, `osgsSubscale`, `osgsPrimalBilinearForm`, `osgsPrimalLinearForm`,
    `IsOSGSPrimalSolution`, `elemCDRForm_eq_elemInner_cdrAdjointOp`,
    `elemCDRForm_eq_elemInner_cdrStrongOp`, `elemInner_cdrStrongOp_eq_cdrAdjointOp`.
  * Section 2.4 (Eqs. (20)–(22)): `IsCoupledOSGSPrimalSystem`, `IsCoupledOSGSMatrixSystem`,
    `isCoupledOSGSMatrixSystem_iff_condensed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace Laplacian MeasureTheory Matrix Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Variational Multiscale Scale Splitting `V = V_h \oplus V'` -/

section VMSSplitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Direct-sum decomposition predicate `V = V_h \oplus V'` for two linear subspaces of `V`. -/
@[nolint defsWithUnderscore] def IsDirectSumSubmodule (V_h V' : Submodule ℝ V) : Prop :=
  V_h ⊓ V' = ⊥ ∧ V_h ⊔ V' = ⊤

/-- Definitional unfolding of `IsDirectSumSubmodule`. -/
theorem isDirectSumSubmodule_def (V_h V' : Submodule ℝ V) :
    IsDirectSumSubmodule V_h V' ↔ V_h ⊓ V' = ⊥ ∧ V_h ⊔ V' = ⊤ := by rfl

/-- Characterization of `IsDirectSumSubmodule` as Mathlib's `IsCompl V_h V'`. -/
@[simp, grind =]
theorem isDirectSumSubmodule_iff (V_h V' : Submodule ℝ V) :
    IsDirectSumSubmodule V_h V' ↔ IsCompl V_h V' := by
  rw [isDirectSumSubmodule_def, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Every vector `u : V` decomposes uniquely as `u_h + u'` with `u_h \in V_h` and `u' \in V'`
when `V = V_h \oplus V'`. -/
theorem existsUnique_add_of_isDirectSumSubmodule {V_h V' : Submodule ℝ V}
    (hsplit : IsDirectSumSubmodule V_h V') (u : V) :
    ∃! p : V_h × V', u = (p.1 : V) + (p.2 : V) := by
  have hcompl : IsCompl V_h V' := (isDirectSumSubmodule_iff V_h V').mp hsplit
  obtain ⟨u_h, u', hu_eq, huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl u
  refine ⟨(u_h, u'), hu_eq.symm, ?_⟩
  rintro ⟨w_h, w'⟩ hweq
  have h := huniq w_h w' hweq.symm
  exact Prod.ext h.1 h.2

/-- Coupled coarse-scale and fine-scale variational multiscale (VMS) system on `V = V_h \oplus V'`:
find `(u_h, u') \in V_h \times V'` such that `B(u_h, v_h) + B(u', v_h) = L(v_h)` for all
`v_h \in V_h` and `B(u_h, v') + B(u', v') = L(v')` for all `v' \in V'`. -/
@[nolint defsWithUnderscore] def IsVMSSplitSolution (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ)
    (V_h V' : Submodule ℝ V) (u_h u' : V) : Prop :=
  u_h ∈ V_h ∧ u' ∈ V' ∧
    (∀ v_h ∈ V_h, B u_h v_h + B u' v_h = L v_h) ∧
    (∀ v' ∈ V', B u_h v' + B u' v' = L v')

/-- Definitional unfolding of `IsVMSSplitSolution`. -/
theorem isVMSSplitSolution_def (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ)
    (V_h V' : Submodule ℝ V) (u_h u' : V) :
    IsVMSSplitSolution B L V_h V' u_h u' ↔
      u_h ∈ V_h ∧ u' ∈ V' ∧
        (∀ v_h ∈ V_h, B u_h v_h + B u' v_h = L v_h) ∧
        (∀ v' ∈ V', B u_h v' + B u' v' = L v') := by rfl

/-- **Exact equivalence of the coupled coarse/fine VMS system and the global variational problem**:
when `V = V_h \oplus V'`, `(u_h, u')` solves the two-scale VMS equations if and only if
`u_h \in V_h`, `u' \in V'`, and `u = u_h + u'` solves `B(u, v) = L(v)` for all `v \in V`. -/
theorem isVMSSplitSolution_iff_forall_eq (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ)
    {V_h V' : Submodule ℝ V} (hsplit : IsDirectSumSubmodule V_h V') (u_h u' : V) :
    IsVMSSplitSolution B L V_h V' u_h u' ↔
      u_h ∈ V_h ∧ u' ∈ V' ∧ ∀ v : V, B (u_h + u') v = L v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hu_h, hu', hc, hf⟩
    refine ⟨hu_h, hu', fun v ↦ ?_⟩
    obtain ⟨⟨v_h, v'⟩, hv_eq, -⟩ := existsUnique_add_of_isDirectSumSubmodule hsplit v
    rw [hv_eq]
    have h1 := hc v_h.1 v_h.2
    have h2 := hf v'.1 v'.2
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    linarith
  · rintro ⟨hu_h, hu', hvar⟩
    refine ⟨hu_h, hu', fun v_h _ ↦ ?_, fun v' _ ↦ ?_⟩
    · simpa only [map_add, LinearMap.add_apply] using hvar v_h
    · simpa only [map_add, LinearMap.add_apply] using hvar v'

/-- Unique solvability of the coupled coarse/fine VMS system whenever the ambient variational
problem `∀ v, B u v = L v` has a unique solution on `V`. -/
theorem existsUnique_isVMSSplitSolution (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ)
    {V_h V' : Submodule ℝ V} (hsplit : IsDirectSumSubmodule V_h V')
    (huniq : ∃! u : V, ∀ v : V, B u v = L v) :
    ∃! p : V_h × V', IsVMSSplitSolution B L V_h V' p.1 p.2 := by
  obtain ⟨u, hu, hu_uniq⟩ := huniq
  obtain ⟨⟨u_h, u'⟩, hu_eq, hp_uniq⟩ := existsUnique_add_of_isDirectSumSubmodule hsplit u
  refine ⟨(u_h, u'), ?_, ?_⟩
  · dsimp only
    rw [isVMSSplitSolution_iff_forall_eq B L hsplit]
    exact ⟨u_h.2, u'.2, fun v ↦ hu_eq ▸ hu v⟩
  · rintro ⟨w_h, w'⟩ hw
    rw [isVMSSplitSolution_iff_forall_eq B L hsplit] at hw
    have hweq : (w_h : V) + (w' : V) = u := hu_uniq ((w_h : V) + (w' : V)) hw.2.2
    exact hp_uniq (w_h, w') hweq.symm

end VMSSplitting

section HilbertOrthogonalSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every complete linear subspace `W_h` of a real inner product space induces an orthogonal
direct-sum decomposition `H = W_h \oplus W_h^\perp`. -/
theorem isDirectSumSubmodule_orthogonal (W_h : Submodule ℝ H) [CompleteSpace W_h] :
    IsDirectSumSubmodule W_h W_hᗮ :=
  (isDirectSumSubmodule_iff W_h W_hᗮ).mpr W_h.isCompl_orthogonal

end HilbertOrthogonalSplitting

/-! ### 2. Stabilization Parameter `\tau` -/

section StabilizationParameter

/-- Algebraic subgrid-scale stabilization parameter
`\tau = (c_1 k / h^2 + c_2 |a| / h + c_3 s)^{-1}` for diffusion `k`, characteristic velocity
magnitude `|a|`, element diameter `h`, reaction `s`, and algorithmic constants `c_1, c_2, c_3`. -/
@[nolint defsWithUnderscore] def osgsTau (c₁ c₂ c₃ k aNorm h s : ℝ) : ℝ :=
  (c₁ * (k / h ^ 2) + c₂ * (aNorm / h) + c₃ * s)⁻¹

/-- Definitional unfolding of `osgsTau`. -/
theorem osgsTau_def (c₁ c₂ c₃ k aNorm h s : ℝ) :
    osgsTau c₁ c₂ c₃ k aNorm h s = (c₁ * (k / h ^ 2) + c₂ * (aNorm / h) + c₃ * s)⁻¹ := by rfl

/-- Standard linear-element stabilization parameter `osgsTau 4 2 1 k aNorm h s`. -/
@[nolint defsWithUnderscore] def osgsTauLinear (k aNorm h s : ℝ) : ℝ :=
  osgsTau 4 2 1 k aNorm h s

/-- Definitional unfolding of `osgsTauLinear`. -/
theorem osgsTauLinear_def (k aNorm h s : ℝ) :
    osgsTauLinear k aNorm h s = osgsTau 4 2 1 k aNorm h s := by rfl

/-- Expanded reciprocal formula `(4 k / h^2 + 2 |a| / h + s)^{-1}` for `osgsTauLinear`. -/
theorem osgsTauLinear_eq (k aNorm h s : ℝ) :
    osgsTauLinear k aNorm h s = (4 * (k / h ^ 2) + 2 * (aNorm / h) + s)⁻¹ := by
  rw [osgsTauLinear_def, osgsTau_def, one_mul]

/-- Positivity of `osgsTau` in the diffusion-active regime
(`c_1, k, h > 0`, `c_2, aNorm, c_3, s \ge 0`). -/
theorem osgsTau_pos {c₁ c₂ c₃ k aNorm h s : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hk : 0 < k) (ha : 0 ≤ aNorm) (hh : 0 < h) (hs : 0 ≤ s) :
    0 < osgsTau c₁ c₂ c₃ k aNorm h s := by
  rw [osgsTau_def]
  positivity

/-- Positivity of `osgsTauLinear` for any `k > 0`, `aNorm \ge 0`, `h > 0`, and `s \ge 0`. -/
theorem osgsTauLinear_pos {k aNorm h s : ℝ} (hk : 0 < k) (ha : 0 ≤ aNorm) (hh : 0 < h)
    (hs : 0 ≤ s) :
    0 < osgsTauLinear k aNorm h s :=
  osgsTau_pos (by norm_num) (by norm_num) zero_le_one hk ha hh hs

/-- Reaction-dominated upper bound `\tau \le (c_3 s)^{-1}`. -/
theorem osgsTau_le_inv_reaction {c₁ c₂ c₃ k aNorm h s : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 < c₃) (hk : 0 ≤ k) (ha : 0 ≤ aNorm) (hh : 0 < h) (hs : 0 < s) :
    osgsTau c₁ c₂ c₃ k aNorm h s ≤ (c₃ * s)⁻¹ := by
  rw [osgsTau_def]
  exact inv_anti₀ (mul_pos hc₃ hs)
    (le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity)))

/-- Diffusion-dominated upper bound `\tau \le h^2 / (c_1 k)`. -/
theorem osgsTau_le_h_sq_div {c₁ c₂ c₃ k aNorm h s : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hk : 0 < k) (ha : 0 ≤ aNorm) (hh : 0 < h) (hs : 0 ≤ s) :
    osgsTau c₁ c₂ c₃ k aNorm h s ≤ h ^ 2 / (c₁ * k) := by
  rw [osgsTau_def]
  have h23 : c₁ * (k / h ^ 2) ≤ c₁ * (k / h ^ 2) + (c₂ * (aNorm / h) + c₃ * s) :=
    le_add_of_nonneg_right (add_nonneg (by positivity) (by positivity))
  rw [add_assoc]
  refine (inv_anti₀ (show 0 < c₁ * (k / h ^ 2) by positivity) h23).trans_eq ?_
  field_simp [hc₁.ne', hk.ne', hh.ne']

/-- Convection-dominated upper bound `\tau \le h / (c_2 |a|)`. -/
theorem osgsTau_le_h_div {c₁ c₂ c₃ k aNorm h s : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hk : 0 ≤ k) (ha : 0 < aNorm) (hh : 0 < h) (hs : 0 ≤ s) :
    osgsTau c₁ c₂ c₃ k aNorm h s ≤ h / (c₂ * aNorm) := by
  rw [osgsTau_def]
  have h12 : c₂ * (aNorm / h) ≤ c₁ * (k / h ^ 2) + c₂ * (aNorm / h) :=
    le_add_of_nonneg_left (by positivity)
  refine (inv_anti₀ (show 0 < c₂ * (aNorm / h) by positivity)
    (h12.trans (le_add_of_nonneg_right (by positivity)))).trans_eq ?_
  field_simp [hc₂.ne', ha.ne', hh.ne']

/-- Symmetry of `osgsTau` under reversal of velocity `v \mapsto -v` (`\|-v\| = \|v\|`). -/
@[grind =]
theorem osgsTau_norm_neg {E : Type*} [SeminormedAddCommGroup E] (c₁ c₂ c₃ k : ℝ) (v : E)
    (h s : ℝ) :
    osgsTau c₁ c₂ c₃ k ‖-v‖ h s = osgsTau c₁ c₂ c₃ k ‖v‖ h s := by rw [norm_neg]

end StabilizationParameter

/-! ### 3. Measurable Element Partitions, Broken Inner Products, and Projection `P^\perp` -/

section PartitionAndProjections

variable {ι : Type*}

/-- Finite `mu`-measurable partition `\{K\}_{K \in \mathrm{mesh}}` of an open domain
`\Omega \subseteq \mathbb{R}^d`: each cell is a `mu`-measurable subset of `\Omega`, distinct
cells are `mu`-a.e. disjoint, and their union agrees `mu`-a.e. with `\Omega`. -/
structure IsMeasurablePartition (mu : Measure (EuclideanSpace ℝ ι))
    (Omega : Opens (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) : Prop where
  /-- Every cell `cell K` for `K \in mesh` is measurable. -/
  measurableSet_cell : ∀ K ∈ mesh, MeasurableSet (cell K)
  /-- Every cell `cell K` for `K \in mesh` lies inside `\Omega`. -/
  subset_domain : ∀ K ∈ mesh, cell K ⊆ (Omega : Set (EuclideanSpace ℝ ι))
  /-- Distinct cells in `mesh` are `mu`-a.e. disjoint. -/
  aeDisjoint_cell :
    Set.Pairwise (mesh : Set ιK) (fun K₁ K₂ ↦ AEDisjoint mu (cell K₁) (cell K₂))
  /-- The union of all cells in `mesh` agrees `mu`-a.e. with `\Omega`. -/
  iUnion_ae_eq : (⋃ K ∈ mesh, cell K) =ᵐ[mu] (Omega : Set (EuclideanSpace ℝ ι))

/-- Products of `L^2(\Omega)` functions are `mu`-integrable on every cell of a measurable
partition of `\Omega`. -/
theorem IsMeasurablePartition.integrableOn_mul_of_mem_L2
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell)
    (f g : Lp ℝ 2 (mu.restrict Omega)) {K : ιK} (hK : K ∈ mesh) :
    IntegrableOn (fun x ↦ f x * g x) (cell K) mu := by
  have hint : Integrable (fun x ↦ f x * g x) (mu.restrict Omega) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) f g
  have hintK : IntegrableOn (fun x ↦ f x * g x) (cell K) (mu.restrict Omega) := hint.integrableOn
  rwa [IntegrableOn, Measure.restrict_restrict (hpart.measurableSet_cell K hK),
    Set.inter_eq_self_of_subset_left (hpart.subset_domain K hK)] at hintK

/-- Element-wise `L^2` pairing `\langle f, g \rangle_K = \int_K f(x) g(x) d\mu(x)` on a subdomain
`K \subseteq \mathbb{R}^d`. -/
@[nolint defsWithUnderscore]
def elemInner (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (f g : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∫ x in K, f x * g x ∂mu

/-- Definitional unfolding of `elemInner`. -/
theorem elemInner_def (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (f g : EuclideanSpace ℝ ι → ℝ) :
    elemInner mu K f g = ∫ x in K, f x * g x ∂mu := by rfl

/-- Symmetry `elemInner mu K f g = elemInner mu K g f`. -/
theorem elemInner_comm (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (f g : EuclideanSpace ℝ ι → ℝ) :
    elemInner mu K f g = elemInner mu K g f := by
  simp only [elemInner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Zero left argument `elemInner mu K 0 g = 0`. -/
@[simp, grind =]
theorem elemInner_zero_left (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → ℝ) :
    elemInner mu K 0 g = 0 := by simp [elemInner_def]

/-- Zero right argument `elemInner mu K f 0 = 0`. -/
@[simp, grind =]
theorem elemInner_zero_right (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → ℝ) :
    elemInner mu K f 0 = 0 := by simp [elemInner_def]

/-- Scalar multiplication on the left of `elemInner`. -/
theorem elemInner_smul_left (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (c : ℝ) (f g : EuclideanSpace ℝ ι → ℝ) :
    elemInner mu K (fun x ↦ c * f x) g = c * elemInner mu K f g := by
  rw [elemInner_def, elemInner_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ mul_assoc c (f x) (g x))

/-- Scalar multiplication on the right of `elemInner`. -/
theorem elemInner_smul_right (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (c : ℝ) (f g : EuclideanSpace ℝ ι → ℝ) :
    elemInner mu K f (fun x ↦ c * g x) = c * elemInner mu K f g := by
  rw [elemInner_comm, elemInner_smul_left, elemInner_comm]

/-- Left additivity of `elemInner` under integrability on `K`. -/
theorem elemInner_add_left (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    {f₁ f₂ g : EuclideanSpace ℝ ι → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f₁ x * g x) K mu)
    (h₂ : IntegrableOn (fun x ↦ f₂ x * g x) K mu) :
    elemInner mu K (fun x ↦ f₁ x + f₂ x) g = elemInner mu K f₁ g + elemInner mu K f₂ g := by
  rw [elemInner_def, elemInner_def, elemInner_def, ← integral_add h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun x ↦ add_mul (f₁ x) (f₂ x) (g x))

/-- Right additivity of `elemInner` under integrability on `K`. -/
theorem elemInner_add_right (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    {f g₁ g₂ : EuclideanSpace ℝ ι → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f x * g₁ x) K mu)
    (h₂ : IntegrableOn (fun x ↦ f x * g₂ x) K mu) :
    elemInner mu K f (fun x ↦ g₁ x + g₂ x) = elemInner mu K f g₁ + elemInner mu K f g₂ := by
  rw [elemInner_comm, elemInner_add_left mu K (by simpa only [mul_comm] using h₁)
    (by simpa only [mul_comm] using h₂), elemInner_comm mu K g₁ f, elemInner_comm mu K g₂ f]

/-- Left subtractivity of `elemInner` under integrability on `K`. -/
theorem elemInner_sub_left (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    {f₁ f₂ g : EuclideanSpace ℝ ι → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f₁ x * g x) K mu)
    (h₂ : IntegrableOn (fun x ↦ f₂ x * g x) K mu) :
    elemInner mu K (fun x ↦ f₁ x - f₂ x) g = elemInner mu K f₁ g - elemInner mu K f₂ g := by
  rw [elemInner_def, elemInner_def, elemInner_def, ← integral_sub h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun x ↦ sub_mul (f₁ x) (f₂ x) (g x))

/-- Right subtractivity of `elemInner` under integrability on `K`. -/
theorem elemInner_sub_right (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    {f g₁ g₂ : EuclideanSpace ℝ ι → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f x * g₁ x) K mu)
    (h₂ : IntegrableOn (fun x ↦ f x * g₂ x) K mu) :
    elemInner mu K f (fun x ↦ g₁ x - g₂ x) = elemInner mu K f g₁ - elemInner mu K f g₂ := by
  rw [elemInner_comm, elemInner_sub_left mu K (by simpa only [mul_comm] using h₁)
    (by simpa only [mul_comm] using h₂), elemInner_comm mu K g₁ f, elemInner_comm mu K g₂ f]

/-- Broken mesh-wise inner product `\langle f, g \rangle_h = \sum_{K \in \mathrm{mesh}}
\langle f, g \rangle_K`. -/
@[nolint defsWithUnderscore]
def brokenInner (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (f g : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∑ K ∈ mesh, elemInner mu (cell K) f g

/-- Definitional unfolding of `brokenInner`. -/
theorem brokenInner_def (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (f g : EuclideanSpace ℝ ι → ℝ) :
    brokenInner mu mesh cell f g = ∑ K ∈ mesh, elemInner mu (cell K) f g := by rfl

/-- Symmetry `brokenInner mu mesh cell f g = brokenInner mu mesh cell g f`. -/
theorem brokenInner_comm (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (f g : EuclideanSpace ℝ ι → ℝ) :
    brokenInner mu mesh cell f g = brokenInner mu mesh cell g f :=
  Finset.sum_congr rfl fun K _ ↦ elemInner_comm mu (cell K) f g

/-- Zero left argument `brokenInner mu mesh cell 0 g = 0`. -/
@[simp, grind =]
theorem brokenInner_zero_left (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → ℝ) :
    brokenInner mu mesh cell 0 g = 0 := by simp [brokenInner_def]

/-- Zero right argument `brokenInner mu mesh cell f 0 = 0`. -/
@[simp, grind =]
theorem brokenInner_zero_right (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    brokenInner mu mesh cell f 0 = 0 := by simp [brokenInner_def]

/-- Scalar multiplication on the left of `brokenInner`. -/
theorem brokenInner_smul_left (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (c : ℝ) (f g : EuclideanSpace ℝ ι → ℝ) :
    brokenInner mu mesh cell (fun x ↦ c * f x) g = c * brokenInner mu mesh cell f g := by
  simp only [brokenInner_def, elemInner_smul_left, Finset.mul_sum]

/-- Scalar multiplication on the right of `brokenInner`. -/
theorem brokenInner_smul_right (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (c : ℝ) (f g : EuclideanSpace ℝ ι → ℝ) :
    brokenInner mu mesh cell f (fun x ↦ c * g x) = c * brokenInner mu mesh cell f g := by
  simp only [brokenInner_def, elemInner_smul_right, Finset.mul_sum]

/-- Left additivity of `brokenInner` when `f_1 g` and `f_2 g` are integrable on each cell. -/
theorem brokenInner_add_left (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) {f₁ f₂ g : EuclideanSpace ℝ ι → ℝ}
    (h₁ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f₁ x * g x) (cell K) mu)
    (h₂ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f₂ x * g x) (cell K) mu) :
    brokenInner mu mesh cell (fun x ↦ f₁ x + f₂ x) g =
      brokenInner mu mesh cell f₁ g + brokenInner mu mesh cell f₂ g := by
  simp only [brokenInner_def]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K hK ↦ elemInner_add_left mu (cell K) (h₁ K hK) (h₂ K hK)

/-- Right additivity of `brokenInner` when `f g_1` and `f g_2` are integrable on each cell. -/
theorem brokenInner_add_right (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) {f g₁ g₂ : EuclideanSpace ℝ ι → ℝ}
    (h₁ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f x * g₁ x) (cell K) mu)
    (h₂ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f x * g₂ x) (cell K) mu) :
    brokenInner mu mesh cell f (fun x ↦ g₁ x + g₂ x) =
      brokenInner mu mesh cell f g₁ + brokenInner mu mesh cell f g₂ := by
  simp only [brokenInner_def]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K hK ↦ elemInner_add_right mu (cell K) (h₁ K hK) (h₂ K hK)

/-- Left subtractivity of `brokenInner` when `f_1 g` and `f_2 g` are integrable on each cell. -/
theorem brokenInner_sub_left (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) {f₁ f₂ g : EuclideanSpace ℝ ι → ℝ}
    (h₁ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f₁ x * g x) (cell K) mu)
    (h₂ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f₂ x * g x) (cell K) mu) :
    brokenInner mu mesh cell (fun x ↦ f₁ x - f₂ x) g =
      brokenInner mu mesh cell f₁ g - brokenInner mu mesh cell f₂ g := by
  simp only [brokenInner_def]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun K hK ↦ elemInner_sub_left mu (cell K) (h₁ K hK) (h₂ K hK)

/-- Right subtractivity of `brokenInner` when `f g_1` and `f g_2` are integrable on each cell. -/
theorem brokenInner_sub_right (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) {f g₁ g₂ : EuclideanSpace ℝ ι → ℝ}
    (h₁ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f x * g₁ x) (cell K) mu)
    (h₂ : ∀ K ∈ mesh, IntegrableOn (fun x ↦ f x * g₂ x) (cell K) mu) :
    brokenInner mu mesh cell f (fun x ↦ g₁ x - g₂ x) =
      brokenInner mu mesh cell f g₁ - brokenInner mu mesh cell f g₂ := by
  simp only [brokenInner_def]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun K hK ↦ elemInner_sub_right mu (cell K) (h₁ K hK) (h₂ K hK)

private lemma setIntegral_biUnion_finset_ae {X ιK : Type*} [MeasurableSpace X]
    {μ : Measure X} {h : X → ℝ} (mesh : Finset ιK) {cell : ιK → Set X}
    (hm : ∀ K ∈ mesh, MeasurableSet (cell K))
    (hd : Set.Pairwise (mesh : Set ιK) (fun K₁ K₂ ↦ AEDisjoint μ (cell K₁) (cell K₂)))
    (hi : ∀ K ∈ mesh, IntegrableOn h (cell K) μ) :
    ∫ x in ⋃ K ∈ mesh, cell K, h x ∂μ = ∑ K ∈ mesh, ∫ x in cell K, h x ∂μ := by
  classical
  induction mesh using Finset.induction_on with
  | empty => simp
  | insert K t hKt ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hm hd hi ⊢
    have hdisj : AEDisjoint μ (cell K) (⋃ j ∈ t, cell j) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      simp_rw [← Finset.mem_coe]
      rw [measure_biUnion_null_iff t.countable_toSet]
      exact fun j hj ↦ (hd.2 j hj (ne_of_mem_of_not_mem hj hKt).symm).1
    have hnull : NullMeasurableSet (⋃ j ∈ t, cell j) μ :=
      (Finset.measurableSet_biUnion t hm.2).nullMeasurableSet
    rw [setIntegral_union₀ hdisj hnull hi.1 (integrableOn_finset_iUnion.2 hi.2),
      Finset.sum_insert hKt, ih hm.2 hd.1 hi.2]

/-- **Domain integral decomposition over a measurable partition**: when `mesh, cell` partitions
`\Omega` up to `mu`-null sets and `f g` is integrable on `\Omega`,
`\sum_{K \in \mathrm{mesh}} \int_K f g d\mu = \int_\Omega f g d\mu`. -/
theorem brokenInner_eq_setIntegral {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    {f g : EuclideanSpace ℝ ι → ℝ} (hint : IntegrableOn (fun x ↦ f x * g x) Omega mu) :
    brokenInner mu mesh cell f g = ∫ x in Omega, f x * g x ∂mu := by
  have hint_union : IntegrableOn (fun x ↦ f x * g x) (⋃ K ∈ mesh, cell K) mu :=
    hint.congr_set_ae hpart.iUnion_ae_eq
  have hsum := setIntegral_biUnion_finset_ae mesh hpart.measurableSet_cell hpart.aeDisjoint_cell
    (fun K hK ↦ hint_union.mono_set (subset_biUnion_of_mem hK))
  have hcongr : (∫ x in ⋃ K ∈ mesh, cell K, f x * g x ∂mu) = ∫ x in Omega, f x * g x ∂mu := by
    rw [Measure.restrict_congr_set hpart.iUnion_ae_eq]
  exact hsum.symm.trans hcongr

/-- **Broken inner product equals the `L^2(\Omega)` inner product** on a measurable partition of
`\Omega`. -/
theorem brokenInner_eq_inner_L2 {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (f g : Lp ℝ 2 (mu.restrict Omega)) :
    brokenInner mu mesh cell f g = ⟪f, g⟫_ℝ := by
  have hint : IntegrableOn (fun x ↦ f x * g x) Omega mu := by
    have hi : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) (mu.restrict Omega) :=
      L2.integrable_inner (𝕜 := ℝ) f g
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [brokenInner_eq_setIntegral hpart hint, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change f x * g x = ⟪f x, g x⟫_ℝ
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

section OrthogonalProjection

variable {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Orthogonal `L^2(\Omega)` projection `P_h : L^2(\Omega) \to L^2(\Omega)` onto a complete
subspace `W_h \le L^2(\Omega)`. -/
@[nolint defsWithUnderscore]
def osgsProj (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h] :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  W_h.starProjection

/-- Definitional unfolding of `osgsProj`. -/
theorem osgsProj_def (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h] :
    osgsProj W_h = W_h.starProjection := by rfl

/-- Orthogonal subgrid-scale projection `P^\perp = I - P_h : L^2(\Omega) \to L^2(\Omega)` onto the
orthogonal complement `W_h^\perp`. -/
@[nolint defsWithUnderscore]
def osgsOrthProj (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h] :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 (mu.restrict Omega)) - osgsProj W_h

/-- Definitional unfolding of `osgsOrthProj`. -/
theorem osgsOrthProj_def (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h] :
    osgsOrthProj W_h = ContinuousLinearMap.id ℝ (Lp ℝ 2 (mu.restrict Omega)) - osgsProj W_h := by
  rfl

/-- Pointwise evaluation `osgsOrthProj W_h f = f - osgsProj W_h f`. -/
@[simp, grind =]
theorem osgsOrthProj_apply (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    osgsOrthProj W_h f = f - osgsProj W_h f := by rfl

/-- Every value of `osgsProj W_h` lies in `W_h`. -/
@[simp]
theorem osgsProj_mem (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    osgsProj W_h f ∈ W_h := by
  rw [osgsProj_def, W_h.starProjection_apply]
  exact Submodule.coe_mem _

/-- `osgsProj W_h` fixes every element of `W_h`. -/
@[simp]
theorem osgsProj_of_mem (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {w : Lp ℝ 2 (mu.restrict Omega)} (hw : w ∈ W_h) :
    osgsProj W_h w = w :=
  W_h.starProjection_eq_self_iff.mpr hw

/-- `osgsOrthProj W_h` annihilates every element of `W_h`. -/
theorem osgsOrthProj_of_mem (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {w : Lp ℝ 2 (mu.restrict Omega)} (hw : w ∈ W_h) :
    osgsOrthProj W_h w = 0 := by
  rw [osgsOrthProj_apply, osgsProj_of_mem W_h hw, sub_self]

/-- Every value of `osgsOrthProj W_h` is `L^2(\Omega)`-orthogonal to every element of `W_h`. -/
theorem inner_osgsOrthProj_eq_zero_of_mem (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h] (f : Lp ℝ 2 (mu.restrict Omega))
    {w : Lp ℝ 2 (mu.restrict Omega)} (hw : w ∈ W_h) :
    ⟪osgsOrthProj W_h f, w⟫_ℝ = 0 := by
  have h := W_h.starProjection_inner_eq_zero f w hw
  rw [inner_sub_left, sub_eq_zero] at h
  rw [osgsOrthProj_apply, inner_sub_left, osgsProj_def, h, sub_self]

/-- Every value of `osgsOrthProj W_h` belongs to `W_h^\perp`. -/
theorem osgsOrthProj_mem_orthogonal (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h] (f : Lp ℝ 2 (mu.restrict Omega)) :
    osgsOrthProj W_h f ∈ W_hᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [real_inner_comm]
  exact inner_osgsOrthProj_eq_zero_of_mem W_h f hw

/-- `osgsOrthProj W_h` fixes every element of `W_h^\perp`. -/
theorem osgsOrthProj_of_mem_orthogonal (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h] {g : Lp ℝ 2 (mu.restrict Omega)} (hg : g ∈ W_hᗮ) :
    osgsOrthProj W_h g = g := by
  have hp : osgsProj W_h g = 0 := by
    have hmem : osgsProj W_h g ∈ W_h := osgsProj_mem W_h g
    have horth : ⟪osgsProj W_h g, osgsProj W_h g⟫_ℝ = 0 := by
      have hsub := W_h.starProjection_inner_eq_zero g (osgsProj W_h g) hmem
      have hg0 : ⟪g, osgsProj W_h g⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W_h g).mp hg _ hmem
      rw [inner_sub_left, hg0, zero_sub, neg_eq_zero] at hsub
      exact hsub
    exact inner_self_eq_zero.mp horth
  rw [osgsOrthProj_apply, hp, sub_zero]

/-- Idempotence `P^\perp (P^\perp f) = P^\perp f` of the orthogonal subgrid projection. -/
theorem osgsOrthProj_idem (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    osgsOrthProj W_h (osgsOrthProj W_h f) = osgsOrthProj W_h f :=
  osgsOrthProj_of_mem_orthogonal W_h (osgsOrthProj_mem_orthogonal W_h f)

/-- Self-adjointness `⟪P^\perp f, g⟫_{L^2(\Omega)} = ⟪f, P^\perp g⟫_{L^2(\Omega)}`. -/
theorem inner_osgsOrthProj_left (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h] (f g : Lp ℝ 2 (mu.restrict Omega)) :
    ⟪osgsOrthProj W_h f, g⟫_ℝ = ⟪f, osgsOrthProj W_h g⟫_ℝ := by
  have h1 : ⟪osgsOrthProj W_h f, osgsProj W_h g⟫_ℝ = 0 :=
    inner_osgsOrthProj_eq_zero_of_mem W_h f (osgsProj_mem W_h g)
  have h2 : ⟪osgsProj W_h f, osgsOrthProj W_h g⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_osgsOrthProj_eq_zero_of_mem W_h g (osgsProj_mem W_h f)
  have hg_split : osgsOrthProj W_h g + osgsProj W_h g = g := sub_add_cancel g (osgsProj W_h g)
  have hf_split : osgsOrthProj W_h f + osgsProj W_h f = f := sub_add_cancel f (osgsProj W_h f)
  calc
    ⟪osgsOrthProj W_h f, g⟫_ℝ
        = ⟪osgsOrthProj W_h f, osgsOrthProj W_h g + osgsProj W_h g⟫_ℝ := by
          rw [hg_split]
    _ = ⟪osgsOrthProj W_h f, osgsOrthProj W_h g⟫_ℝ := by
          rw [inner_add_right, h1, add_zero]
    _ = ⟪osgsOrthProj W_h f + osgsProj W_h f, osgsOrthProj W_h g⟫_ℝ := by
          rw [inner_add_left, h2, add_zero]
    _ = ⟪f, osgsOrthProj W_h g⟫_ℝ := by
          rw [hf_split]

/-- Projection contraction identity
`⟪P^\perp f, g⟫_{L^2(\Omega)} = ⟪P^\perp f, P^\perp g⟫_{L^2(\Omega)}`. -/
theorem inner_osgsOrthProj_eq_inner_self (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h] (f g : Lp ℝ 2 (mu.restrict Omega)) :
    ⟪osgsOrthProj W_h f, g⟫_ℝ = ⟪osgsOrthProj W_h f, osgsOrthProj W_h g⟫_ℝ := by
  calc
    ⟪osgsOrthProj W_h f, g⟫_ℝ
        = ⟪osgsOrthProj W_h (osgsOrthProj W_h f), g⟫_ℝ := by rw [osgsOrthProj_idem]
    _ = ⟪osgsOrthProj W_h f, osgsOrthProj W_h g⟫_ℝ :=
          inner_osgsOrthProj_left W_h (osgsOrthProj W_h f) g

/-- **Global broken inner-product symmetry of `P^\perp`**: on any measurable partition of `\Omega`,
`\sum_K \langle P^\perp f, g \rangle_K = \sum_K \langle P^\perp f, P^\perp g \rangle_K
= \sum_K \langle f, P^\perp g \rangle_K`. -/
theorem brokenInner_osgsOrthProj {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (f g : Lp ℝ 2 (mu.restrict Omega)) :
    brokenInner mu mesh cell (osgsOrthProj W_h f) g =
        brokenInner mu mesh cell (osgsOrthProj W_h f) (osgsOrthProj W_h g) ∧
      brokenInner mu mesh cell (osgsOrthProj W_h f) (osgsOrthProj W_h g) =
        brokenInner mu mesh cell f (osgsOrthProj W_h g) := by
  rw [brokenInner_eq_inner_L2 hpart, brokenInner_eq_inner_L2 hpart,
    brokenInner_eq_inner_L2 hpart]
  exact ⟨inner_osgsOrthProj_eq_inner_self W_h f g,
    (inner_osgsOrthProj_eq_inner_self W_h f g).symm.trans (inner_osgsOrthProj_left W_h f g)⟩

end OrthogonalProjection

end PartitionAndProjections

/-! ### 4. Stabilized Primal OSGS Formulation, Residual, and Consistency -/

section StabilizedPrimalOSGS

section ResidualAndPairing

section ResidualDef

variable {ι : Type*} [Fintype ι]

/-- Pointwise strong primal CDR finite element residual `\mathcal{R} u = f - \mathcal{L} u`. -/
@[nolint defsWithUnderscore] def cdrResidual (f : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  f x - cdrStrongOp k a s u x

/-- Definitional unfolding of `cdrResidual`. -/
theorem cdrResidual_def (f : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrResidual f k a s u x = f x - cdrStrongOp k a s u x := by rfl

end ResidualDef

section SubscaleAndPairing

variable {ι : Type*}

/-- Modeled element-wise orthogonal subgrid scale `u'_h|_K = \tau_K P^\perp(\mathcal{R} u_h)|_K`.
-/
@[nolint defsWithUnderscore]
def osgsSubscale {ιK : Type*} (τ : ιK → ℝ) (orthRes : EuclideanSpace ℝ ι → ℝ)
    (K : ιK) (x : EuclideanSpace ℝ ι) : ℝ :=
  τ K * orthRes x

/-- Definitional unfolding of `osgsSubscale`. -/
theorem osgsSubscale_def {ιK : Type*} (τ : ιK → ℝ) (orthRes : EuclideanSpace ℝ ι → ℝ)
    (K : ιK) (x : EuclideanSpace ℝ ι) :
    osgsSubscale τ orthRes K x = τ K * orthRes x := by rfl

/-- Element-summed OSGS stabilization pairing
`\sum_{K \in \mathrm{mesh}} \langle \tau_K P^\perp r, w \rangle_K`. -/
@[nolint defsWithUnderscore]
def osgsStabPairing (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w : Lp ℝ 2 (mu.restrict Omega)) : ℝ :=
  ∑ K ∈ mesh, elemInner mu (cell K) (osgsSubscale τ (osgsOrthProj W_h r) K) w

/-- Definitional unfolding of `osgsStabPairing`. -/
theorem osgsStabPairing_def (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell τ W_h r w =
      ∑ K ∈ mesh, elemInner mu (cell K) (osgsSubscale τ (osgsOrthProj W_h r) K) w := by rfl

/-- Factoring the element-wise stabilization constant `\tau_K` out of `osgsStabPairing`. -/
theorem osgsStabPairing_eq_sum_tau_mul (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell τ W_h r w =
      ∑ K ∈ mesh, τ K * elemInner mu (cell K) (osgsOrthProj W_h r) w := by
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  change elemInner mu (cell K) (fun x ↦ τ K * (osgsOrthProj W_h r) x) w = _
  exact elemInner_smul_left mu (cell K) (τ K) (osgsOrthProj W_h r) w

/-- Left additivity of `osgsStabPairing` on a measurable partition of `\Omega`. -/
theorem osgsStabPairing_add_left {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ : ιK → ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r₁ r₂ w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell τ W_h (r₁ + r₂) w =
      osgsStabPairing mu mesh cell τ W_h r₁ w + osgsStabPairing mu mesh cell τ W_h r₂ w := by
  rw [osgsStabPairing_eq_sum_tau_mul, osgsStabPairing_eq_sum_tau_mul,
    osgsStabPairing_eq_sum_tau_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [← mul_add]
  refine congrArg (τ K * ·) ?_
  have hae : (fun x ↦ (osgsOrthProj W_h (r₁ + r₂)) x * w x) =ᵐ[mu.restrict (cell K)]
      fun x ↦ ((osgsOrthProj W_h r₁) x + (osgsOrthProj W_h r₂) x) * w x := by
    have hcoeK : (osgsOrthProj W_h (r₁ + r₂) : Lp ℝ 2 (mu.restrict Omega))
        =ᵐ[mu.restrict (cell K)]
        fun x ↦ (osgsOrthProj W_h r₁) x + (osgsOrthProj W_h r₂) x :=
      (map_add (osgsOrthProj W_h) r₁ r₂ ▸ Lp.coeFn_add _ _).filter_mono
        (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl))
    filter_upwards [hcoeK] with x hx
    rw [hx]
  rw [elemInner_def, integral_congr_ae hae]
  exact elemInner_add_left mu (cell K)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h r₁) w hK)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h r₂) w hK)

/-- Left subtractivity of `osgsStabPairing` on a measurable partition of `\Omega`. -/
theorem osgsStabPairing_sub_left {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ : ιK → ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r₁ r₂ w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell τ W_h (r₁ - r₂) w =
      osgsStabPairing mu mesh cell τ W_h r₁ w - osgsStabPairing mu mesh cell τ W_h r₂ w := by
  rw [osgsStabPairing_eq_sum_tau_mul, osgsStabPairing_eq_sum_tau_mul,
    osgsStabPairing_eq_sum_tau_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [← mul_sub]
  refine congrArg (τ K * ·) ?_
  have hae : (fun x ↦ (osgsOrthProj W_h (r₁ - r₂)) x * w x) =ᵐ[mu.restrict (cell K)]
      fun x ↦ ((osgsOrthProj W_h r₁) x - (osgsOrthProj W_h r₂) x) * w x := by
    have hcoeK : (osgsOrthProj W_h (r₁ - r₂) : Lp ℝ 2 (mu.restrict Omega))
        =ᵐ[mu.restrict (cell K)]
        fun x ↦ (osgsOrthProj W_h r₁) x - (osgsOrthProj W_h r₂) x :=
      (map_sub (osgsOrthProj W_h) r₁ r₂ ▸ Lp.coeFn_sub _ _).filter_mono
        (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl))
    filter_upwards [hcoeK] with x hx
    rw [hx]
  rw [elemInner_def, integral_congr_ae hae]
  exact elemInner_sub_left mu (cell K)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h r₁) w hK)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h r₂) w hK)

/-- Right subtractivity of `osgsStabPairing` on a measurable partition of `\Omega`. -/
theorem osgsStabPairing_sub_right {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ : ιK → ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w₁ w₂ : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell τ W_h r (w₁ - w₂) =
      osgsStabPairing mu mesh cell τ W_h r w₁ - osgsStabPairing mu mesh cell τ W_h r w₂ := by
  rw [osgsStabPairing_eq_sum_tau_mul, osgsStabPairing_eq_sum_tau_mul,
    osgsStabPairing_eq_sum_tau_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [← mul_sub]
  refine congrArg (τ K * ·) ?_
  have hae : (fun x ↦ (osgsOrthProj W_h r) x * (w₁ - w₂) x) =ᵐ[mu.restrict (cell K)]
      fun x ↦ (osgsOrthProj W_h r) x * (w₁ x - w₂ x) := by
    have hcoeK := (Lp.coeFn_sub w₁ w₂).filter_mono
      (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl))
    filter_upwards [hcoeK] with x hx
    rw [hx]
    rfl
  rw [elemInner_def, integral_congr_ae hae]
  exact elemInner_sub_right mu (cell K)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h r) w₁ hK)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h r) w₂ hK)

/-- When `\tau_K = \tau_0` is constant across all elements `K \in \mathrm{mesh}` partitioning
`\Omega`, `osgsStabPairing` collapses to `\tau_0 ⟪P^\perp r, w⟫_{L^2(\Omega)}`. -/
theorem osgsStabPairing_const_eq_inner_L2 {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ₀ : ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h r w = τ₀ * ⟪osgsOrthProj W_h r, w⟫_ℝ := by
  rw [osgsStabPairing_eq_sum_tau_mul, ← Finset.mul_sum, ← brokenInner_def,
    brokenInner_eq_inner_L2 hpart]

/-- Symmetry of `osgsStabPairing` when `\tau_K = \tau_0` is uniform across elements partitioning
`\Omega`. -/
theorem osgsStabPairing_const_symm {mu : Measure (EuclideanSpace ℝ ι)}
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ₀ : ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h r w =
      osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h w r := by
  rw [osgsStabPairing_const_eq_inner_L2 hpart, osgsStabPairing_const_eq_inner_L2 hpart,
    inner_osgsOrthProj_left, real_inner_comm]

end SubscaleAndPairing

end ResidualAndPairing

section LinearFormSection

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Stabilized primal OSGS linear functional
`L_{\mathrm{stab}}(v_h) = L(v_h) - \sum_K \langle \tau_K P^\perp f, \mathcal{L}_h^* v_h
\rangle_K`. -/
@[nolint defsWithUnderscore] def osgsPrimalLinearForm (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrForcing f v_h - osgsStabPairing mu mesh cell τ W_h f (L_h_star v_h)

/-- Definitional unfolding of `osgsPrimalLinearForm`. -/
theorem osgsPrimalLinearForm_def (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) :
    osgsPrimalLinearForm f mesh cell τ W_h L_h_star v_h =
      cdrForcing f v_h - osgsStabPairing mu mesh cell τ W_h f (L_h_star v_h) := by rfl

end LinearFormSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Stabilized primal OSGS bilinear form
`B_{\mathrm{stab}}(u_h, v_h) = B(u_h, v_h) - \sum_K \langle \tau_K P^\perp(\mathcal{L}_h u_h),
\mathcal{L}_h^* v_h \rangle_K`. -/
@[nolint defsWithUnderscore]
def osgsPrimalBilinearForm (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h v_h : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrPrimalForm k a s u_h v_h -
    osgsStabPairing mu mesh cell τ W_h (L_h u_h) (L_h_star v_h)

/-- Definitional unfolding of `osgsPrimalBilinearForm`. -/
theorem osgsPrimalBilinearForm_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h v_h : TauCeti.W1p0 mu Omega 2) :
    osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star u_h v_h =
      cdrPrimalForm k a s u_h v_h -
        osgsStabPairing mu mesh cell τ W_h (L_h u_h) (L_h_star v_h) := by rfl

/-- Residual-stabilized discrete OSGS primal solution predicate: find `u_h \in V_h` such that
`B(u_h, v_h) + \sum_K \langle \tau_K P^\perp(f - \mathcal{L}_h u_h), \mathcal{L}_h^* v_h
\rangle_K = L(v_h)` for all `v_h \in V_h`. -/
@[nolint defsWithUnderscore] def IsOSGSPrimalSolution (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  u_h ∈ V_h ∧ ∀ v_h ∈ V_h,
    cdrPrimalForm k a s u_h v_h +
        osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star v_h) =
      cdrForcing f v_h

/-- Definitional unfolding of `IsOSGSPrimalSolution`. -/
theorem isOSGSPrimalSolution_def (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h ↔
      u_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        cdrPrimalForm k a s u_h v_h +
            osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star v_h) =
          cdrForcing f v_h := by rfl

/-- **Equivalence of residual-stabilized and `B_{\mathrm{stab}} = L_{\mathrm{stab}}` OSGS forms**:
for any measurable partition of `\Omega`, `u_h` solves the residual-stabilized OSGS formulation if
and only if `u_h \in V_h` and `B_{\mathrm{stab}}(u_h, v_h) = L_{\mathrm{stab}}(v_h)` for all
`v_h \in V_h`. -/
theorem isOSGSPrimalSolution_iff_bilinear_eq_linear
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h ↔
      u_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star u_h v_h =
          osgsPrimalLinearForm f mesh cell τ W_h L_h_star v_h := by
  refine and_congr_right fun _ ↦ forall₂_congr fun v_h _ ↦ ?_
  rw [osgsPrimalBilinearForm_def, osgsPrimalLinearForm_def,
    osgsStabPairing_sub_left hpart τ W_h f (L_h u_h) (L_h_star v_h)]
  constructor <;> intro h <;> linarith

/-- Left subtractivity of `osgsPrimalBilinearForm` on a measurable partition of `\Omega`. -/
theorem osgsPrimalBilinearForm_sub_left (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u₁ u₂ v : TauCeti.W1p0 mu Omega 2) :
    osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star (u₁ - u₂) v =
      osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star u₁ v -
        osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star u₂ v := by
  rw [osgsPrimalBilinearForm_def, osgsPrimalBilinearForm_def, osgsPrimalBilinearForm_def]
  have hB : cdrPrimalForm k a s (u₁ - u₂) v =
      cdrPrimalForm k a s u₁ v - cdrPrimalForm k a s u₂ v := by
    have hmap := DFunLike.congr_fun
      ((cdrPrimalFormL k s ha_meas ha_bound).map_sub u₁ u₂) v
    simpa only [sub_apply, cdrPrimalFormL_apply] using hmap
  have hS : osgsStabPairing mu mesh cell τ W_h (L_h (u₁ - u₂)) (L_h_star v) =
      osgsStabPairing mu mesh cell τ W_h (L_h u₁) (L_h_star v) -
        osgsStabPairing mu mesh cell τ W_h (L_h u₂) (L_h_star v) :=
    (congrArg (fun x ↦ osgsStabPairing mu mesh cell τ W_h x (L_h_star v))
      (L_h.map_sub u₁ u₂)).trans
      (osgsStabPairing_sub_left hpart τ W_h (L_h u₁) (L_h u₂) (L_h_star v))
  rw [hB, hS]
  ring

/-- **Consistency of the stabilized primal OSGS formulation**: if `u` solves the weak primal CDR
problem `B(u, v) = L(v)` and satisfies the strong residual identity `L_h u = f` in `L^2(\Omega)`,
then `B_{\mathrm{stab}}(u, v) = L_{\mathrm{stab}}(v)` for every `v \in H^1_0(\Omega)`. -/
theorem osgsPrimalBilinearForm_eq_linear_of_exact
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {u : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakPrimalCDR k a s f u)
    (hstrong : L_h u = f) (v : TauCeti.W1p0 mu Omega 2) :
    osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star u v =
      osgsPrimalLinearForm f mesh cell τ W_h L_h_star v := by
  rw [osgsPrimalBilinearForm_def, osgsPrimalLinearForm_def,
    (isWeakPrimalCDR_def k a s f u).mp hweak v, hstrong]

/-- **Stabilized Galerkin orthogonality**: when `u` is a consistent exact solution (`B(u, ·) = L`
and `L_h u = f`) and `u_h` solves the stabilized OSGS primal formulation,
`B_{\mathrm{stab}}(u - u_h, v_h) = 0` for all `v_h \in V_h`. -/
theorem osgsPrimalBilinearForm_sub_eq_zero
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {u u_h : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakPrimalCDR k a s f u)
    (hstrong : L_h u = f)
    (hosgs : IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    osgsPrimalBilinearForm k a s mesh cell τ W_h L_h L_h_star (u - u_h) v_h = 0 := by
  have hsol :=
    (isOSGSPrimalSolution_iff_bilinear_eq_linear V_h k a s f hpart τ W_h L_h L_h_star u_h).mp
      hosgs |>.2 v_h hv_h
  have hexact := osgsPrimalBilinearForm_eq_linear_of_exact k a s f mesh cell τ W_h
    L_h L_h_star hweak hstrong v_h
  rw [osgsPrimalBilinearForm_sub_left k s ha_meas ha_bound hpart τ W_h L_h L_h_star,
    hexact, hsol, sub_self]

omit [DecidableEq ι] in
private lemma integrableOn_cdrPrimalForm_terms (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v : TauCeti.W1p0 mu Omega 2) :
    IntegrableOn (fun x ↦ k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ) Omega mu ∧
      IntegrableOn (fun x ↦ ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu ∧
      IntegrableOn (fun x ↦ s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu := by
  have hu_g := Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2))
  have hv_g := Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2))
  have hu_v := Lp.memLp (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))
  have hv_v := Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))
  refine ⟨?_, ?_, ?_⟩
  · refine (hu_g.norm.integrable_mul hv_g.norm).const_mul |k| |>.mono'
      (((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)).const_mul k) ?_
    filter_upwards with x
    change |k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ| ≤
      |k| * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x‖)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg k)
  · refine (hu_g.norm.integrable_mul hv_v.norm).const_mul beta |>.mono'
      ((ha_meas.inner (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    change |⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x| ≤
      beta * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖)
    rw [abs_mul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ha_bound x hx) (norm_nonneg _)))
      (abs_nonneg _)
  · exact ((hu_v.integrable_mul hv_v).const_mul s).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, mul_assoc])

/-- **Adjoint skew-symmetry of `cdrPrimalForm` on `H^1_0(\Omega)`**: when `a` is essentially
bounded and weakly divergence-free on `\Omega`, `B_{-a}(v, u) = B_a(u, v)` for all
`u, v \in H^1_0(\Omega)`. -/
theorem cdrPrimalForm_neg_swap (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (u v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k (-a) s v u = cdrPrimalForm k a s u v := by
  have ha_neg_meas : AEStronglyMeasurable (-a) (mu.restrict Omega) := ha_meas.neg
  have ha_neg_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(-a) x‖ ≤ beta := fun x hx ↦ by
    rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx
  obtain ⟨hd1, hc1, hr1⟩ := integrableOn_cdrPrimalForm_terms k s ha_neg_meas ha_neg_bound v u
  obtain ⟨hd2, hc2, hr2⟩ := integrableOn_cdrPrimalForm_terms k s ha_meas ha_bound u v
  have hskew := setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn ha_meas ha_bound hdiv u v
  have hdiff_eq : ∫ x in Omega, k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
      ∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp only; rw [real_inner_comm])
  have hconv_eq : ∫ x in Omega, ⟪(-a) x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [hskew, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply, inner_neg_left]; ring)
  have hreact_eq : ∫ x in Omega, s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hL : (∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ +
        ⟪(-a) x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x) ∂mu) =
      (∫ x in Omega, k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
      (∫ x in Omega, ⟪(-a) x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x ∂mu) :=
    (integral_add (hd1.add hc1) hr1).trans (congrArg (· + _) (integral_add hd1 hc1))
  have hR : (∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
        ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) =
      (∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
      (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) :=
    (integral_add (hd2.add hc2) hr2).trans (congrArg (· + _) (integral_add hd2 hc2))
  rw [cdrPrimalForm_eq_setIntegral, cdrPrimalForm_eq_setIntegral, hL, hR,
    hdiff_eq, hconv_eq, hreact_eq]

end StabilizedPrimalOSGS

section ElementwiseGreensIdentity

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Element-wise primal CDR bilinear form `B_K(u, v)` on `H^1(K)` (no boundary vanishing
assumed on `u` or `v`). -/
@[nolint defsWithUnderscore]
def elemCDRForm [DecidableEq ι] (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p mu K 2) : ℝ :=
  cdrBilinearFormW1p (Omega := K) k a s u v

/-- Definitional unfolding of `elemCDRForm`. -/
theorem elemCDRForm_def [DecidableEq ι] (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p mu K 2) :
    elemCDRForm K k a s u v = cdrBilinearFormW1p (Omega := K) k a s u v := by rfl

/-- **One-sided element-wise Green's identity (`main.tex`, line 207)**: for a subgrid scale
`u' \in H^1_0(K)` vanishing on `\partial K` and an arbitrary coarse function `v_h \in H^1(K)`
(not vanishing on `\partial K`) with `C^2(K)` representative `w_v` (`\Delta w_v \in L^2(K)`),
`B_K(u', v_h) = \langle u', \mathcal{L}^* w_v \rangle_K`. -/
theorem elemCDRForm_eq_elemInner_cdrAdjointOp [DecidableEq ι]
    (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict K))
    {beta : ℝ} (ha_bound : ∀ x ∈ (K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu K a)
    (u' : TauCeti.W1p0 mu K 2) {v_h : TauCeti.W1p mu K 2} {w_v : EuclideanSpace ℝ ι → ℝ}
    (hw_v : ContDiffOn ℝ 2 w_v K) (hv_h : TauCeti.W1p.value v_h =ᵐ[mu.restrict K] w_v)
    (hΔv : MemLp (Δ w_v) 2 (mu.restrict K)) :
    elemCDRForm K k a s (u' : TauCeti.W1p mu K 2) v_h =
      elemInner mu K (TauCeti.W1p.value (u' : TauCeti.W1p mu K 2)) (cdrAdjointOp k a s w_v) := by
  rw [elemCDRForm_def, elemInner_def]
  exact cdrBilinearFormW1p_w1p0_eq_setIntegral_cdrAdjointOp k s ha_meas ha_bound hdiv u'
    hw_v hv_h hΔv

/-- **One-sided element-wise Green's identity (`main.tex`, line 217)**: for a coarse function
`u_h \in H^1(K)` (not vanishing on `\partial K`) with `C^2(K)` representative `w_u`
(`\Delta w_u \in L^2(K)`) and a subgrid test function `v' \in H^1_0(K)` vanishing on
`\partial K`, `B_K(u_h, v') = \langle \mathcal{L} w_u, v' \rangle_K`. -/
theorem elemCDRForm_eq_elemInner_cdrStrongOp [DecidableEq ι]
    (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict K))
    {beta : ℝ} (ha_bound : ∀ x ∈ (K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {u_h : TauCeti.W1p mu K 2} {w_u : EuclideanSpace ℝ ι → ℝ}
    (hw_u : ContDiffOn ℝ 2 w_u K) (hu_h : TauCeti.W1p.value u_h =ᵐ[mu.restrict K] w_u)
    (hΔu : MemLp (Δ w_u) 2 (mu.restrict K)) (v' : TauCeti.W1p0 mu K 2) :
    elemCDRForm K k a s u_h (v' : TauCeti.W1p mu K 2) =
      elemInner mu K (cdrStrongOp k a s w_u) (TauCeti.W1p.value (v' : TauCeti.W1p mu K 2)) := by
  rw [elemCDRForm_def, elemInner_def]
  exact cdrBilinearFormW1p_eq_setIntegral_cdrStrongOp k a s hw_u hu_h hΔu ha_meas ha_bound v'

/-- **Element-wise integration by parts for subgrid functions vanishing on element boundaries**:
for an open element `K`, divergence-free velocity `a` on `K`, and functions `u', v \in H^1_0(K)`
with `C^2(K)` representatives `w_u, w_v` (`\Delta w_u, \Delta w_v \in L^2(K)`),
`\langle \mathcal{L} w_u, w_v \rangle_K = \langle w_u, \mathcal{L}^* w_v \rangle_K`. -/
theorem elemInner_cdrStrongOp_eq_cdrAdjointOp
    (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict K))
    {beta : ℝ} (ha_bound : ∀ x ∈ (K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu K a)
    {u' v : TauCeti.W1p0 mu K 2} {w_u w_v : EuclideanSpace ℝ ι → ℝ}
    (hw_u : ContDiffOn ℝ 2 w_u K)
    (hu' : TauCeti.W1p.value (u' : TauCeti.W1p mu K 2) =ᵐ[mu.restrict K] w_u)
    (hΔu : MemLp (Δ w_u) 2 (mu.restrict K))
    (hw_v : ContDiffOn ℝ 2 w_v K)
    (hv : TauCeti.W1p.value (v : TauCeti.W1p mu K 2) =ᵐ[mu.restrict K] w_v)
    (hΔv : MemLp (Δ w_v) 2 (mu.restrict K)) :
    elemInner mu K (cdrStrongOp k a s w_u) w_v =
      elemInner mu K w_u (cdrAdjointOp k a s w_v) := by
  classical
  have h1 := elemCDRForm_eq_elemInner_cdrStrongOp K k a s ha_meas ha_bound hw_u hu' hΔu v
  have h2 := elemCDRForm_eq_elemInner_cdrAdjointOp K k s ha_meas ha_bound hdiv u' hw_v hv hΔv
  have hL : elemInner mu K (cdrStrongOp k a s w_u) w_v =
      elemCDRForm K k a s (u' : TauCeti.W1p mu K 2) (v : TauCeti.W1p mu K 2) := by
    rw [h1, elemInner_def, elemInner_def]
    exact integral_congr_ae (by filter_upwards [hv] with x hx; rw [hx])
  have hR : elemInner mu K w_u (cdrAdjointOp k a s w_v) =
      elemCDRForm K k a s (u' : TauCeti.W1p mu K 2) (v : TauCeti.W1p mu K 2) := by
    rw [h2, elemInner_def, elemInner_def]
    exact integral_congr_ae (by filter_upwards [hu'] with x hx; rw [hx])
  exact hL.trans hR.symm

end ElementwiseGreensIdentity

/-! ### 5. Implicit Subscale Projection System and Static Condensation -/

section ImplicitProjectionAndCondensation

section CoupledLpSystem

variable {ι : Type*} {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}

private lemma elemInner_sub_lp
    {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (u v w : Lp ℝ 2 (mu.restrict Omega)) {K : ιK} (hK : K ∈ mesh) :
    elemInner mu (cell K) (u - v : Lp ℝ 2 (mu.restrict Omega)) w =
      elemInner mu (cell K) u w - elemInner mu (cell K) v w := by
  have hae : (fun x ↦ (u - v : Lp ℝ 2 (mu.restrict Omega)) x * w x) =ᵐ[mu.restrict (cell K)]
      fun x ↦ u x * w x - v x * w x := by
    have hcoe : (u - v : Lp ℝ 2 (mu.restrict Omega)) =ᵐ[mu.restrict Omega]
        fun x ↦ u x - v x := Lp.coeFn_sub u v
    have hcoeK := hcoe.filter_mono
      (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl))
    filter_upwards [hcoeK] with x hx
    rw [hx, sub_mul]
  rw [elemInner_def, integral_congr_ae hae, integral_sub
    (hpart.integrableOn_mul_of_mem_L2 u w hK)
    (hpart.integrableOn_mul_of_mem_L2 v w hK)]
  rfl

private lemma elemInner_osgsOrthProj_lp
    {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r w : Lp ℝ 2 (mu.restrict Omega)) {K : ιK} (hK : K ∈ mesh) :
    elemInner mu (cell K) (osgsOrthProj W_h r) w =
      elemInner mu (cell K) r w - elemInner mu (cell K) (osgsProj W_h r) w := by
  rw [osgsOrthProj_apply]
  exact elemInner_sub_lp hpart r (osgsProj W_h r) w hK

private lemma eq_osgsProj_iff_forall_brokenInner
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r ξ_h : Lp ℝ 2 (mu.restrict Omega)) :
    (ξ_h ∈ W_h ∧ ∀ ζ_h ∈ W_h,
        brokenInner mu mesh cell ξ_h ζ_h = brokenInner mu mesh cell r ζ_h) ↔
      ξ_h = osgsProj W_h r := by
  constructor
  · rintro ⟨hξ, hfor⟩
    have hdiff_mem : ξ_h - osgsProj W_h r ∈ W_h :=
      W_h.sub_mem hξ (osgsProj_mem W_h r)
    have horth1 : ⟪r - osgsProj W_h r, ξ_h - osgsProj W_h r⟫_ℝ = 0 :=
      W_h.starProjection_inner_eq_zero r _ hdiff_mem
    have horth2 : ⟪r - ξ_h, ξ_h - osgsProj W_h r⟫_ℝ = 0 := by
      rw [inner_sub_left, ← brokenInner_eq_inner_L2 hpart r _,
        ← brokenInner_eq_inner_L2 hpart ξ_h _, hfor _ hdiff_mem, sub_self]
    have hself : ⟪ξ_h - osgsProj W_h r, ξ_h - osgsProj W_h r⟫_ℝ = 0 := by
      have hsub : ξ_h - osgsProj W_h r = (r - osgsProj W_h r) - (r - ξ_h) := by abel
      conv_lhs => lhs; rw [hsub]
      rw [inner_sub_left, horth1, horth2, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  · rintro rfl
    refine ⟨osgsProj_mem W_h r, fun ζ_h hζ ↦ ?_⟩
    rw [brokenInner_eq_inner_L2 hpart, brokenInner_eq_inner_L2 hpart]
    have h := W_h.starProjection_inner_eq_zero r ζ_h hζ
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm

end CoupledLpSystem

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Coupled two-field implicit OSGS primal system for `(u_h, \xi_h) \in V_h \times W_h`, where
`\xi_h = P_h(f - \mathcal{L}_h u_h)` is the `L^2` projection of the primal finite element
residual onto `W_h`. -/
@[nolint defsWithUnderscore]
def IsCoupledOSGSPrimalSystem [DecidableEq ι] (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h : TauCeti.W1p0 mu Omega 2) (ξ_h : Lp ℝ 2 (mu.restrict Omega)) : Prop :=
  u_h ∈ V_h ∧ ξ_h ∈ W_h ∧
    (∀ v_h ∈ V_h,
      cdrPrimalForm k a s u_h v_h -
          (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h u_h) (L_h_star v_h)) -
          (∑ K ∈ mesh, τ K * elemInner mu (cell K) ξ_h (L_h_star v_h)) =
        cdrForcing f v_h - (∑ K ∈ mesh, τ K * elemInner mu (cell K) f (L_h_star v_h))) ∧
    (∀ ζ_h ∈ W_h,
      brokenInner mu mesh cell (L_h u_h) ζ_h + brokenInner mu mesh cell ξ_h ζ_h =
        brokenInner mu mesh cell f ζ_h)

/-- Definitional unfolding of `IsCoupledOSGSPrimalSystem`. -/
theorem isCoupledOSGSPrimalSystem_def [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h : TauCeti.W1p0 mu Omega 2) (ξ_h : Lp ℝ 2 (mu.restrict Omega)) :
    IsCoupledOSGSPrimalSystem V_h k a s f mesh cell τ W_h L_h L_h_star u_h ξ_h ↔
      u_h ∈ V_h ∧ ξ_h ∈ W_h ∧
        (∀ v_h ∈ V_h,
          cdrPrimalForm k a s u_h v_h -
              (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h u_h) (L_h_star v_h)) -
              (∑ K ∈ mesh, τ K * elemInner mu (cell K) ξ_h (L_h_star v_h)) =
            cdrForcing f v_h - (∑ K ∈ mesh, τ K * elemInner mu (cell K) f (L_h_star v_h))) ∧
        (∀ ζ_h ∈ W_h,
          brokenInner mu mesh cell (L_h u_h) ζ_h + brokenInner mu mesh cell ξ_h ζ_h =
            brokenInner mu mesh cell f ζ_h) := by rfl

/-- **Equivalence of the single-field OSGS formulation and the coupled implicit projection system**:
`u_h` solves `IsOSGSPrimalSolution` if and only if there exists (a unique) `\xi_h \in W_h` solving
the coupled projection system `IsCoupledOSGSPrimalSystem`. -/
theorem isOSGSPrimalSolution_iff_coupled [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (u_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h ↔
      ∃ ξ_h : Lp ℝ 2 (mu.restrict Omega),
        IsCoupledOSGSPrimalSystem V_h k a s f mesh cell τ W_h L_h L_h_star u_h ξ_h := by
  have hproj_iff : ∀ ξ_h : Lp ℝ 2 (mu.restrict Omega),
      (ξ_h ∈ W_h ∧ ∀ ζ_h ∈ W_h,
        brokenInner mu mesh cell (L_h u_h) ζ_h + brokenInner mu mesh cell ξ_h ζ_h =
          brokenInner mu mesh cell f ζ_h) ↔
        ξ_h = osgsProj W_h (f - L_h u_h) := by
    intro ξ_h
    rw [← eq_osgsProj_iff_forall_brokenInner hpart W_h (f - L_h u_h) ξ_h]
    refine and_congr_right fun _ ↦ forall₂_congr fun ζ_h _ ↦ ?_
    have hsub : brokenInner mu mesh cell (f - L_h u_h : Lp ℝ 2 (mu.restrict Omega)) ζ_h =
        brokenInner mu mesh cell f ζ_h - brokenInner mu mesh cell (L_h u_h) ζ_h := by
      simp only [brokenInner_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun K hK ↦ elemInner_sub_lp hpart f (L_h u_h) ζ_h hK
    rw [hsub]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hstab_eq : ∀ v_h : TauCeti.W1p0 mu Omega 2,
      osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star v_h) =
        (∑ K ∈ mesh, τ K * elemInner mu (cell K) f (L_h_star v_h)) -
        (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h u_h) (L_h_star v_h)) -
        (∑ K ∈ mesh, τ K * elemInner mu (cell K) (osgsProj W_h (f - L_h u_h)) (L_h_star v_h)) := by
    intro v_h
    rw [osgsStabPairing_eq_sum_tau_mul]
    calc
      (∑ K ∈ mesh, τ K * elemInner mu (cell K) (osgsOrthProj W_h (f - L_h u_h)) (L_h_star v_h))
          = ∑ K ∈ mesh,
              ((τ K * elemInner mu (cell K) f (L_h_star v_h) -
                τ K * elemInner mu (cell K) (L_h u_h) (L_h_star v_h)) -
                τ K * elemInner mu (cell K) (osgsProj W_h (f - L_h u_h)) (L_h_star v_h)) :=
            Finset.sum_congr rfl fun K hK ↦ by
              have h1 := elemInner_osgsOrthProj_lp hpart W_h (f - L_h u_h) (L_h_star v_h) hK
              have h2 := elemInner_sub_lp hpart f (L_h u_h) (L_h_star v_h) hK
              linear_combination τ K * h1 + τ K * h2
      _ = _ := by simp only [Finset.sum_sub_distrib]
  constructor
  · rintro ⟨hu_h, hvar⟩
    refine ⟨osgsProj W_h (f - L_h u_h), hu_h, (hproj_iff _).mpr rfl |>.1, fun v_h hv_h ↦ ?_,
      (hproj_iff _).mpr rfl |>.2⟩
    linear_combination (hvar v_h hv_h) - (hstab_eq v_h)
  · rintro ⟨ξ_h, hu_h, hξ_mem, hvar1, hvar2⟩
    refine ⟨hu_h, fun v_h hv_h ↦ ?_⟩
    have h1 := hvar1 v_h hv_h
    rw [(hproj_iff ξ_h).mp ⟨hξ_mem, hvar2⟩] at h1
    linear_combination h1 + (hstab_eq v_h)

section MatrixStaticCondensation

/-- Block matrix system `[[K, -P_\tau], [D, M]] [u_n, \xi_n]^T = [F_\tau, F]^T` arising from the
implicit OSGS projection discretization. -/
@[nolint defsWithUnderscore] def IsCoupledOSGSMatrixSystem {n m : Type*} [Fintype n] [Fintype m]
    (K : Matrix n n ℝ) (P_τ : Matrix n m ℝ) (D : Matrix m n ℝ)
    (M : Matrix m m ℝ) (F_τ u_n : n → ℝ) (F ξ_n : m → ℝ) : Prop :=
  K *ᵥ u_n - P_τ *ᵥ ξ_n = F_τ ∧ D *ᵥ u_n + M *ᵥ ξ_n = F

/-- Definitional unfolding of `IsCoupledOSGSMatrixSystem`. -/
theorem isCoupledOSGSMatrixSystem_def {n m : Type*} [Fintype n] [Fintype m]
    (K : Matrix n n ℝ) (P_τ : Matrix n m ℝ) (D : Matrix m n ℝ)
    (M : Matrix m m ℝ) (F_τ u_n : n → ℝ) (F ξ_n : m → ℝ) :
    IsCoupledOSGSMatrixSystem K P_τ D M F_τ u_n F ξ_n ↔
      K *ᵥ u_n - P_τ *ᵥ ξ_n = F_τ ∧ D *ᵥ u_n + M *ᵥ ξ_n = F := by rfl

/-- **Static condensation of the implicit projection degrees of freedom**: whenever the mass
matrix `M` has a unit determinant, `(u_n, \xi_n)` solves the coupled block OSGS system if and only
if `u_n` solves the condensed Schur system
`(K + P_\tau M^{-1} D) u_n = F_\tau + P_\tau M^{-1} F` and `\xi_n = M^{-1}(F - D u_n)`. -/
theorem isCoupledOSGSMatrixSystem_iff_condensed {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {K : Matrix n n ℝ} {P_τ : Matrix n m ℝ}
    {D : Matrix m n ℝ} {M : Matrix m m ℝ} (hM : IsUnit M.det)
    (F_τ u_n : n → ℝ) (F ξ_n : m → ℝ) :
    IsCoupledOSGSMatrixSystem K P_τ D M F_τ u_n F ξ_n ↔
      (K + P_τ * M⁻¹ * D) *ᵥ u_n = F_τ + (P_τ * M⁻¹) *ᵥ F ∧
        ξ_n = M⁻¹ *ᵥ (F - D *ᵥ u_n) := by
  rw [isCoupledOSGSMatrixSystem_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hξ : ξ_n = M⁻¹ *ᵥ (F - D *ᵥ u_n) := by
      rw [← eq_sub_of_add_eq' h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec]
    refine ⟨?_, hξ⟩
    rw [Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPξ : P_τ *ᵥ (M⁻¹ *ᵥ (D *ᵥ u_n)) = P_τ *ᵥ (M⁻¹ *ᵥ F) - P_τ *ᵥ ξ_n := by
      rw [hξ, Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
    rw [hPξ, Matrix.mulVec_mulVec, sub_eq_iff_eq_add.mp h1]
    abel
  · rintro ⟨hcond, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at hcond
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      calc K *ᵥ u_n - (P_τ *ᵥ (M⁻¹ *ᵥ F) - P_τ *ᵥ (M⁻¹ *ᵥ (D *ᵥ u_n)))
          = K *ᵥ u_n + P_τ *ᵥ (M⁻¹ *ᵥ (D *ᵥ u_n)) - P_τ *ᵥ (M⁻¹ *ᵥ F) := by abel
        _ = F_τ := by rw [hcond, add_sub_cancel_right]
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, one_mulVec, add_sub_cancel]

/-- When `P_\tau = B` and `D = -B^T`, the static condensation matrix `K + P_\tau M^{-1} D` equals
`K - Matrix.dualPrimalSchur M B`. -/
theorem condensedMatrix_skew_eq_sub_dualPrimalSchur {n m : Type*} [Fintype m]
    [DecidableEq m] (K : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) :
    K + (B * M⁻¹) * (-Bᵀ) = K - Matrix.dualPrimalSchur M B := by
  rw [Matrix.dualPrimalSchur_def, Matrix.mul_neg, ← sub_eq_add_neg]

end MatrixStaticCondensation

end ImplicitProjectionAndCondensation

end Papers.arxiv_2505_02946

end
