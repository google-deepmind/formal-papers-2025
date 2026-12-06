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

public import Papers.arxiv_2505_02946.OSGSPrimal

import TauCeti.Analysis.Calculus.Gradient

/-!
# Element-Wise Broken-`C^2` CDR Differential Operators and OSGS Formulations

Formalization of the element-wise differential operators `\mathcal{L}|_K` and `\mathcal{L}^*|_K`
appearing inside the OSGS stabilization terms in Sections 2.3–4.4 of Khan, Codina, and Gravenkamp
(`arXiv:2505.02946`):

1. **Broken-`C^2` regularity subspace**: `IsBrokenC2On` and `brokenC2Submodule` collect functions in
   `H^1_0(\Omega)` whose restrictions to every open mesh cell `openCell K` agree a.e. with a `C^2`
   function `w_K` having `\Delta w_K \in L^2(openCell K)`.
2. **Realized broken differential operators `brokenCdrStrongOp` and `brokenCdrAdjointOp` (and
   linear maps `brokenCdrStrongOpLM`, `brokenCdrAdjointOpLM`)**: operators from broken-`C^2`
   functions into `L^2(\Omega)` agreeing a.e. on each cell `openCell K` with `\mathcal{L} w_K` and
   `\mathcal{L}^* w_K` independently of the choice of smooth representative.
3. **Differential compatibility & coupled broken OSGS primal formulation**: predicates
   `IsElementwiseStrongCDROp`, `IsElementwiseAdjointCDROp` linking abstract operators `L_h, L_h^*`
   to `\mathcal{L}|_K` and `\mathcal{L}^*|_K`, direct broken-differential forms
   `osgsBrokenPrimalBilinearForm`, `osgsBrokenPrimalLinearForm`, `IsBrokenOSGSPrimalSolution`, and
   exact equivalence with `IsOSGSPrimalSolution` when compatibility holds.

## Main declarations

* `Papers.arxiv_2505_02946.IsBrokenC2On`, `Papers.arxiv_2505_02946.brokenC2Submodule`.
* `Papers.arxiv_2505_02946.brokenCdrStrongOp`,
  `Papers.arxiv_2505_02946.brokenCdrStrongOp_ae_eq_cell`,
  `Papers.arxiv_2505_02946.brokenCdrStrongOpLM`, `Papers.arxiv_2505_02946.brokenCdrAdjointOp`,
  `Papers.arxiv_2505_02946.brokenCdrAdjointOp_ae_eq_cell`,
  `Papers.arxiv_2505_02946.brokenCdrAdjointOpLM`.
* `Papers.arxiv_2505_02946.IsElementwiseStrongCDROp`,
  `Papers.arxiv_2505_02946.IsElementwiseAdjointCDROp`,
  `Papers.arxiv_2505_02946.osgsBrokenPrimalLinearForm`,
  `Papers.arxiv_2505_02946.osgsBrokenPrimalBilinearForm`,
  `Papers.arxiv_2505_02946.IsBrokenOSGSPrimalSolution`,
  `Papers.arxiv_2505_02946.isOSGSPrimalSolution_iff_broken`.

## Source correspondence

* `main.tex`:
  * Section 2.3 (Eqs. (10), (12), (15), (17)–(18)): `IsBrokenC2On`, `brokenCdrStrongOp`,
    `brokenCdrAdjointOp`, `sum_elemCDRForm_eq_sum_elemInner_cdrAdjointOp`,
    `osgsBrokenPrimalBilinearForm`, `osgsBrokenPrimalLinearForm`, `IsBrokenOSGSPrimalSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace Laplacian MeasureTheory Matrix Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Broken-`C^2` Regularity Subspace and Uniqueness on Open Cells -/

section BrokenC2Subspace

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

omit [Fintype ι] in
private lemma eqOn_of_continuousOn_ae_eq_open [Finite ι] {U : Opens (EuclideanSpace ℝ ι)}
    {w₁ w₂ : EuclideanSpace ℝ ι → ℝ} (hw₁ : ContinuousOn w₁ U) (hw₂ : ContinuousOn w₂ U)
    (hae : w₁ =ᵐ[mu.restrict U] w₂) :
    Set.EqOn w₁ w₂ U := by
  intro x hx
  by_contra hne
  have hcont : ContinuousOn (fun y ↦ w₁ y - w₂ y) U := hw₁.sub hw₂
  have hne0 : (fun y ↦ w₁ y - w₂ y) x ≠ 0 := sub_ne_zero.mpr hne
  have hev : ∀ᶠ y in nhdsWithin x U, (fun y ↦ w₁ y - w₂ y) y ≠ 0 :=
    (hcont.continuousWithinAt hx).eventually_ne hne0
  rw [nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hx)] at hev
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := eventually_nhds_iff.mp hev
  let W : Set (EuclideanSpace ℝ ι) := V ∩ U
  have hW_open : IsOpen W := hV_open.inter U.isOpen
  have hW_ne : W.Nonempty := ⟨x, hxV, hx⟩
  have hW_pos : 0 < (mu.restrict U) W := by
    rw [Measure.restrict_apply hW_open.measurableSet,
      Set.inter_eq_self_of_subset_left inter_subset_right]
    exact hW_open.measure_pos mu hW_ne
  have hW_null : (mu.restrict U) W = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
    exact sub_ne_zero.mp (hV_sub y hy.1)
  exact hW_pos.ne' hW_null

private lemma cdrStrongOp_congr_of_ae_eq_open {U : Opens (EuclideanSpace ℝ ι)}
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {w₁ w₂ : EuclideanSpace ℝ ι → ℝ}
    (hw₁ : ContDiffOn ℝ 2 w₁ U) (hw₂ : ContDiffOn ℝ 2 w₂ U)
    (hae : w₁ =ᵐ[mu.restrict U] w₂) :
    Set.EqOn (cdrStrongOp k a s w₁) (cdrStrongOp k a s w₂) U := by
  have heq : Set.EqOn w₁ w₂ U :=
    eqOn_of_continuousOn_ae_eq_open hw₁.continuousOn hw₂.continuousOn hae
  intro x hx
  have hev : w₁ =ᶠ[nhds x] w₂ :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hx) heq
  have hval : w₁ x = w₂ x := heq hx
  have hgrad : ∇ w₁ x = ∇ w₂ x := by simp only [gradient, hev.fderiv_eq]
  have hlap : Δ w₁ x = Δ w₂ x := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
  rw [cdrStrongOp_def, cdrStrongOp_def, hval, hgrad, hlap]

private lemma laplacian_add_of_contDiffOn {U : Opens (EuclideanSpace ℝ ι)}
    {w₁ w₂ : EuclideanSpace ℝ ι → ℝ} (hw₁ : ContDiffOn ℝ 2 w₁ U) (hw₂ : ContDiffOn ℝ 2 w₂ U) :
    Set.EqOn (Δ (w₁ + w₂)) (fun x ↦ Δ w₁ x + Δ w₂ x) U := fun _ hx ↦
  (hw₁.contDiffAt (U.isOpen.mem_nhds hx)).laplacian_add (hw₂.contDiffAt (U.isOpen.mem_nhds hx))

private lemma laplacian_smul_of_contDiffOn {U : Opens (EuclideanSpace ℝ ι)}
    (c : ℝ) {w : EuclideanSpace ℝ ι → ℝ} (hw : ContDiffOn ℝ 2 w U) :
    Set.EqOn (Δ (c • w)) (fun x ↦ c * Δ w x) U := fun _ hx ↦
  InnerProductSpace.laplacian_smul c (hw.contDiffAt (U.isOpen.mem_nhds hx))

private lemma cdrStrongOp_add_of_contDiffOn {U : Opens (EuclideanSpace ℝ ι)}
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {w₁ w₂ : EuclideanSpace ℝ ι → ℝ} (hw₁ : ContDiffOn ℝ 2 w₁ U) (hw₂ : ContDiffOn ℝ 2 w₂ U) :
    Set.EqOn (cdrStrongOp k a s (w₁ + w₂))
      (fun x ↦ cdrStrongOp k a s w₁ x + cdrStrongOp k a s w₂ x) U := by
  intro x hx
  have hd1 : DifferentiableAt ℝ w₁ x :=
    (hw₁.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by decide)
  have hd2 : DifferentiableAt ℝ w₂ x :=
    (hw₂.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by decide)
  have hgrad : ∇ (w₁ + w₂) x = ∇ w₁ x + ∇ w₂ x := by
    simp only [gradient, fderiv_add hd1 hd2, map_add]
  have hlap := laplacian_add_of_contDiffOn hw₁ hw₂ hx
  simp only [cdrStrongOp_def, Pi.add_apply, hgrad, hlap, inner_add_right]
  ring

private lemma cdrStrongOp_smul_of_contDiffOn {U : Opens (EuclideanSpace ℝ ι)}
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s c : ℝ)
    {w : EuclideanSpace ℝ ι → ℝ} (hw : ContDiffOn ℝ 2 w U) :
    Set.EqOn (cdrStrongOp k a s (c • w)) (fun x ↦ c * cdrStrongOp k a s w x) U := by
  intro x hx
  have hd : DifferentiableAt ℝ w x :=
    (hw.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by decide)
  have hgrad : ∇ (c • w) x = c • ∇ w x := by
    simp only [gradient, fderiv_const_smul hd, map_smul]
  have hlap := laplacian_smul_of_contDiffOn c hw hx
  simp only [cdrStrongOp_def, Pi.smul_apply, smul_eq_mul, hgrad, hlap, real_inner_smul_right]
  ring

/-- Predicate asserting that `u \in H^1_0(\Omega)` is piecewise `C^2` with `L^2` Laplacian on every
open cell `openCell K` (`K \in mesh`). -/
@[expose, nolint defsWithUnderscore]
def IsBrokenC2On {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (mesh : Finset ιK) (openCell : ιK → Opens (EuclideanSpace ℝ ι))
    (u : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∀ K ∈ mesh, ∃ w : EuclideanSpace ℝ ι → ℝ,
    ContDiffOn ℝ 2 w (openCell K) ∧
      TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w ∧
      MemLp (Δ w) 2 (mu.restrict (openCell K))

/-- Definitional unfolding of `IsBrokenC2On`. -/
theorem isBrokenC2On_def {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (mesh : Finset ιK) (openCell : ιK → Opens (EuclideanSpace ℝ ι))
    (u : TauCeti.W1p0 mu Omega 2) :
    IsBrokenC2On mu mesh openCell u ↔
      ∀ K ∈ mesh, ∃ w : EuclideanSpace ℝ ι → ℝ,
        ContDiffOn ℝ 2 w (openCell K) ∧
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w ∧
          MemLp (Δ w) 2 (mu.restrict (openCell K)) :=
  Iff.rfl

/-- Zero belongs to `IsBrokenC2On`. -/
theorem isBrokenC2On_zero {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    IsBrokenC2On mu mesh openCell (0 : TauCeti.W1p0 mu Omega 2) := by
  intro K hK
  refine ⟨0, contDiffOn_const, ?_, ?_⟩
  · have h0 : ((0 : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) = 0 := rfl
    have hval : TauCeti.W1p.value (0 : TauCeti.W1p mu Omega 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [h0, hval]
    exact (Lp.coeFn_zero ℝ 2 (mu.restrict Omega)).filter_mono
      (ae_mono (Measure.restrict_mono (hsub K hK) le_rfl))
  · have hlap0 : Δ (0 : EuclideanSpace ℝ ι → ℝ) = 0 := InnerProductSpace.laplacian_const
    rw [hlap0]
    exact MemLp.zero

/-- `IsBrokenC2On` is closed under addition. -/
theorem isBrokenC2On_add {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {u v : TauCeti.W1p0 mu Omega 2}
    (hu : IsBrokenC2On mu mesh openCell u) (hv : IsBrokenC2On mu mesh openCell v) :
    IsBrokenC2On mu mesh openCell (u + v) := by
  intro K hK
  obtain ⟨w₁, hw₁, huv₁, hΔ₁⟩ := hu K hK
  obtain ⟨w₂, hw₂, huv₂, hΔ₂⟩ := hv K hK
  refine ⟨w₁ + w₂, hw₁.add hw₂, ?_, ?_⟩
  · have hcoe : ((u + v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        (u : TauCeti.W1p mu Omega 2) + (v : TauCeti.W1p mu Omega 2) := rfl
    have hval : TauCeti.W1p.value ((u : TauCeti.W1p mu Omega 2) + (v : TauCeti.W1p mu Omega 2)) =
        TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) +
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) := by
      simp only [← TauCeti.W1p.valueL_apply, map_add]
    have hlp := (Lp.coeFn_add (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))).filter_mono
      (ae_mono (Measure.restrict_mono (hsub K hK) le_rfl))
    filter_upwards [hlp, huv₁, huv₂] with x hadd hx₁ hx₂
    rw [hcoe, hval, hadd, Pi.add_apply, hx₁, hx₂, Pi.add_apply]
  · have hae : (fun x ↦ Δ w₁ x + Δ w₂ x) =ᵐ[mu.restrict (openCell K)] Δ (w₁ + w₂) := by
      filter_upwards [ae_restrict_mem (openCell K).isOpen.measurableSet] with x hx
      exact (laplacian_add_of_contDiffOn hw₁ hw₂ hx).symm
    exact MemLp.ae_eq hae (hΔ₁.add hΔ₂)

/-- `IsBrokenC2On` is closed under scalar multiplication. -/
theorem isBrokenC2On_smul {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (c : ℝ) {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u) :
    IsBrokenC2On mu mesh openCell (c • u) := by
  intro K hK
  obtain ⟨w, hw, huw, hΔ⟩ := hu K hK
  refine ⟨c • w, contDiffOn_const.smul hw, ?_, ?_⟩
  · have hcoe : ((c • u : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        c • (u : TauCeti.W1p mu Omega 2) := rfl
    have hval : TauCeti.W1p.value (c • (u : TauCeti.W1p mu Omega 2)) =
        c • TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) := by
      simp only [← TauCeti.W1p.valueL_apply, map_smul]
    have hlp := (Lp.coeFn_smul c (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))).filter_mono
      (ae_mono (Measure.restrict_mono (hsub K hK) le_rfl))
    filter_upwards [hlp, huw] with x hsm hx
    rw [hcoe, hval, hsm, Pi.smul_apply, smul_eq_mul, hx, Pi.smul_apply, smul_eq_mul]
  · have hae : (fun x ↦ c * Δ w x) =ᵐ[mu.restrict (openCell K)] Δ (c • w) := by
      filter_upwards [ae_restrict_mem (openCell K).isOpen.measurableSet] with x hx
      exact (laplacian_smul_of_contDiffOn c hw hx).symm
    exact MemLp.ae_eq hae (hΔ.const_smul c)

/-- `IsBrokenC2On` is closed under negation. -/
theorem isBrokenC2On_neg {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u) :
    IsBrokenC2On mu mesh openCell (-u) := by
  have hneg : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  rw [hneg]
  exact isBrokenC2On_smul hsub (-1) hu

/-- `IsBrokenC2On` is closed under subtraction. -/
theorem isBrokenC2On_sub {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {u v : TauCeti.W1p0 mu Omega 2}
    (hu : IsBrokenC2On mu mesh openCell u) (hv : IsBrokenC2On mu mesh openCell v) :
    IsBrokenC2On mu mesh openCell (u - v) := by
  rw [sub_eq_add_neg]
  exact isBrokenC2On_add hsub hu (isBrokenC2On_neg hsub hv)

/-- Subspace of `H^1_0(\Omega)` consisting of broken-`C^2` functions on `{openCell K}_{K \in mesh}`.
-/
@[expose, nolint defsWithUnderscore]
def brokenC2Submodule {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) (mesh : Finset ιK)
    (openCell : ιK → Opens (EuclideanSpace ℝ ι))
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    Submodule ℝ (TauCeti.W1p0 mu Omega 2) where
  carrier := {u | IsBrokenC2On mu mesh openCell u}
  zero_mem' := isBrokenC2On_zero hsub
  add_mem' := isBrokenC2On_add hsub
  smul_mem' c _ hu := isBrokenC2On_smul hsub c hu

/-- Definitional membership characterization for `brokenC2Submodule`. -/
theorem mem_brokenC2Submodule {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (mesh : Finset ιK)
    (openCell : ιK → Opens (EuclideanSpace ℝ ι))
    (hsub : ∀ K ∈ mesh,
      (openCell K : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (u : TauCeti.W1p0 mu Omega 2) :
    u ∈ brokenC2Submodule mu Omega mesh openCell hsub ↔ IsBrokenC2On mu mesh openCell u :=
  Iff.rfl

end BrokenC2Subspace

/-! ### 2. Element-Wise Strong & Adjoint CDR Linear Operators into `L^2(\Omega)` -/

section BrokenOperators

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

private lemma memLp_cdrStrongOp_cell (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {U : Opens (EuclideanSpace ℝ ι)} (hU : U ≤ Omega)
    {u : TauCeti.W1p0 mu Omega 2} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w U)
    (huw : TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict U] w)
    (hΔ : MemLp (Δ w) 2 (mu.restrict U)) :
    MemLp (cdrStrongOp k a s w) 2 (mu.restrict U) := by
  have hle : mu.restrict U ≤ mu.restrict Omega := Measure.restrict_mono hU le_rfl
  have hweak_u := ((TauCeti.W1p.hasWeakFDerivOn (u : TauCeti.W1p mu Omega 2)).mono hU).congr_ae huw
  have hweak_w : TauCeti.HasWeakFDerivOn mu U w (fun x ↦ innerSL ℝ (∇ w x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hw.of_le one_le_two)
  have hg_ae : TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict U] ∇ w := by
    filter_upwards [hweak_u.ae_eq hweak_w] with x hx
    exact ext_inner_left ℝ fun y ↦ by
      rw [real_inner_comm]
      simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp hx y
  have hm1 : MemLp (fun x ↦ -k * Δ w x) 2 (mu.restrict U) := hΔ.const_mul (-k)
  have hm2 : MemLp (fun x ↦ ⟪a x, ∇ w x⟫_ℝ) 2 (mu.restrict U) := by
    have hgu_mem : MemLp (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)) 2 (mu.restrict U) :=
      (Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2))).mono_measure hle
    have haU : AEStronglyMeasurable a (mu.restrict U) := ha_meas.mono_measure hle
    have hgw_meas : AEStronglyMeasurable (∇ w) (mu.restrict U) :=
      hgu_mem.aestronglyMeasurable.congr hg_ae
    refine (hgu_mem.norm.const_mul beta).mono' (haU.inner hgw_meas) ?_
    filter_upwards [hg_ae, ae_restrict_mem U.isOpen.measurableSet] with x hgx hxU
    rw [Real.norm_eq_abs, ← hgx]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (ha_bound x (hU hxU)) (norm_nonneg _)
  have hm3 : MemLp (fun x ↦ s * w x) 2 (mu.restrict U) := by
    have huv_mem : MemLp (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)) 2 (mu.restrict U) :=
      (Lp.memLp (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))).mono_measure hle
    exact MemLp.ae_eq (by filter_upwards [huw] with x hx; simp [hx]) (huv_mem.const_mul s)
  exact MemLp.ae_eq (ae_of_all _ fun x ↦ by simp [cdrStrongOp_def]) ((hm1.add hm2).add hm3)

omit [Fintype ι] [mu.IsAddHaarMeasure] in
private lemma ae_restrict_biUnion_cell_fix {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    {P : EuclideanSpace ℝ ι → Prop}
    (hP : ∀ K ∈ mesh, ∀ᵐ x ∂mu.restrict (cell K), P x) :
    ∀ᵐ x ∂mu.restrict Omega, P x := by
  rw [Measure.restrict_congr_set hpart.iUnion_ae_eq.symm]
  have h_ae : ∀ᵐ x ∂mu, (x ∈ ⋃ K ∈ mesh, cell K) → P x := by
    have hms := Finset.measurableSet_biUnion mesh hpart.measurableSet_cell
    rw [← MeasureTheory.ae_restrict_iff' hms]
    have hmem : ∀ K ∈ mesh, ∀ᵐ x ∂mu, x ∈ cell K → P x := fun K hK ↦ by
      rw [← ae_restrict_iff' (hpart.measurableSet_cell K hK)]
      exact hP K hK
    have hall : ∀ᵐ x ∂mu, ∀ K ∈ mesh, x ∈ cell K → P x :=
      (ae_ball_iff mesh.countable_toSet).mpr hmem
    rw [ae_restrict_iff' hms]
    filter_upwards [hall] with x hx hxU
    rw [mem_iUnion₂] at hxU
    rcases hxU with ⟨K, hK, hxK⟩
    exact hx K hK hxK
  rw [ae_restrict_iff' (Finset.measurableSet_biUnion mesh hpart.measurableSet_cell)]
  exact h_ae

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- Lifting cell-wise `a.e.` properties across a measurable partition of `\Omega` to
`\mu|_{\Omega}`-a.e. -/
theorem ae_restrict_of_isMeasurablePartition {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    {P : EuclideanSpace ℝ ι → Prop}
    (hP : ∀ K ∈ mesh, ∀ᵐ x ∂mu.restrict (cell K), P x) :
    ∀ᵐ x ∂mu.restrict Omega, P x :=
  ae_restrict_biUnion_cell_fix hpart hP

private noncomputable def brokenCdrStrongOpFun {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u) :
    EuclideanSpace ℝ ι → ℝ :=
  fun x ↦ ∑ K ∈ mesh.attach,
    (openCell K.1 : Set (EuclideanSpace ℝ ι)).indicator
      (cdrStrongOp k a s (hu K.1 K.2).choose) x

omit [Fintype ι] [mu.IsAddHaarMeasure] in
private lemma memLp_finset_sum_fun {β : Type*} {s : Finset β} {g : β → EuclideanSpace ℝ ι → ℝ}
    (hg : ∀ i ∈ s, MemLp (g i) 2 (mu.restrict Omega)) :
    MemLp (fun x ↦ ∑ i ∈ s, g i x) 2 (mu.restrict Omega) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hsplit : (fun x ↦ ∑ j ∈ insert i s, g j x) = fun x ↦ g i x + ∑ j ∈ s, g j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hsplit]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma brokenCdrStrongOpFun_memLp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u) :
    MemLp (brokenCdrStrongOpFun k a s hu) 2 (mu.restrict Omega) := by
  refine memLp_finset_sum_fun fun ⟨K, hK⟩ _ ↦ ?_
  rw [memLp_indicator_iff_restrict (openCell K).isOpen.measurableSet.nullMeasurableSet]
  rw [Measure.restrict_restrict (openCell K).isOpen.measurableSet,
    Set.inter_eq_self_of_subset_left (hpart.subset_domain K hK)]
  obtain ⟨hw, huw, hΔ⟩ := (hu K hK).choose_spec
  exact memLp_cdrStrongOp_cell k s ha_meas ha_bound (hpart.subset_domain K hK) hw huw hΔ

private lemma brokenCdrStrongOpFun_ae_eq_cell {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u)
    {K : ιK} (hK : K ∈ mesh) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w (openCell K))
    (huw : TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w) :
    brokenCdrStrongOpFun k a s hu =ᵐ[mu.restrict (openCell K)] cdrStrongOp k a s w := by
  classical
  let g : ιK → EuclideanSpace ℝ ι → ℝ := fun J x ↦
    if hJ : J ∈ mesh then (openCell J : Set (EuclideanSpace ℝ ι)).indicator
      (cdrStrongOp k a s (hu J hJ).choose) x else 0
  have hsum_eq : ∀ x, brokenCdrStrongOpFun k a s hu x = ∑ J ∈ mesh, g J x := fun x ↦ by
    rw [brokenCdrStrongOpFun, ← Finset.sum_coe_sort mesh]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp [g, J.2]
  have hterm_zero : ∀ J ∈ mesh, J ≠ K →
      (fun x ↦ g J x) =ᵐ[mu.restrict (openCell K)] 0 := fun J hJ hne ↦ by
    have hdisj : AEDisjoint mu (openCell J : Set (EuclideanSpace ℝ ι)) (openCell K) :=
      hpart.aeDisjoint_cell hJ hK hne
    have hnull : (mu.restrict (openCell K)) (openCell J : Set (EuclideanSpace ℝ ι)) = 0 := by
      rw [Measure.restrict_apply (openCell J).isOpen.measurableSet]
      exact hdisj
    have hnotmem : ∀ᵐ x ∂mu.restrict (openCell K),
        x ∉ (openCell J : Set (EuclideanSpace ℝ ι)) :=
      ae_iff.mpr (by simpa using hnull)
    filter_upwards [hnotmem] with x hx
    simp [g, hJ, Set.indicator_of_notMem hx]
  have hall_zero : ∀ᵐ x ∂mu.restrict (openCell K), ∀ J ∈ mesh, J ≠ K → g J x = 0 := by
    refine (ae_ball_iff mesh.countable_toSet).mpr fun J hJ ↦ ?_
    by_cases hne : J = K
    · subst hne; exact ae_of_all _ fun _ hbad ↦ False.elim (hbad rfl)
    · filter_upwards [hterm_zero J hJ hne] with x hx _; exact hx
  have hw0 := (hu K hK).choose_spec
  have hcongr_w := cdrStrongOp_congr_of_ae_eq_open (mu := mu) k a s hw0.1 hw
    (hw0.2.1.symm.trans huw)
  filter_upwards [ae_restrict_mem (openCell K).isOpen.measurableSet, hall_zero] with x hxK h0
  rw [hsum_eq x, Finset.sum_eq_single_of_mem K hK (fun J hJ hne ↦ h0 J hJ hne)]
  simp only [g, dite_eq_left_of_eq_true (eq_true hK), Set.indicator_of_mem hxK]
  exact hcongr_w hxK

/-- Realized broken-`C^2` strong CDR differential operator `\mathcal{L}_{\mathrm{br}}` mapping
any `u \in H^1_0(\Omega)` satisfying `IsBrokenC2On` into `L^2(\Omega)`. -/
@[nolint defsWithUnderscore] def brokenCdrStrongOp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    Lp ℝ 2 (mu.restrict Omega) :=
  (brokenCdrStrongOpFun_memLp hpart k s ha_meas ha_bound hu).toLp
    (brokenCdrStrongOpFun k a s hu)

/-- On each cell `openCell K`, `brokenCdrStrongOp hpart k s ha_meas ha_bound u hu` agrees a.e.
with `\mathcal{L} w` for any `C^2(openCell K)` representative `w` of `u`. -/
theorem brokenCdrStrongOp_ae_eq_cell {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u)
    {K : ιK} (hK : K ∈ mesh) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w (openCell K))
    (huw : TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w) :
    (brokenCdrStrongOp hpart k s ha_meas ha_bound u hu : EuclideanSpace ℝ ι → ℝ) =ᵐ[
        mu.restrict (openCell K)]
      cdrStrongOp k a s w := by
  have hm : mu.restrict (openCell K) ≤ mu.restrict Omega :=
    Measure.restrict_mono (hpart.subset_domain K hK) le_rfl
  have hcoe :=
    ((brokenCdrStrongOpFun_memLp hpart k s ha_meas ha_bound hu).coeFn_toLp).filter_mono
      (ae_mono hm)
  exact hcoe.trans (brokenCdrStrongOpFun_ae_eq_cell hpart k a s hu hK hw huw)

/-- Additivity of `brokenCdrStrongOp`. -/
theorem brokenCdrStrongOp_add {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u₁ u₂ : TauCeti.W1p0 mu Omega 2)
    (hu₁ : IsBrokenC2On mu mesh openCell u₁) (hu₂ : IsBrokenC2On mu mesh openCell u₂) :
    brokenCdrStrongOp hpart k s ha_meas ha_bound (u₁ + u₂)
        (isBrokenC2On_add (fun K hK ↦ hpart.subset_domain K hK) hu₁ hu₂) =
      brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁ +
        brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂ := by
  refine Lp.ext (ae_restrict_biUnion_cell_fix hpart fun K hK ↦ ?_)
  obtain ⟨w₁, hw₁, huw₁, _⟩ := hu₁ K hK
  obtain ⟨w₂, hw₂, huw₂, _⟩ := hu₂ K hK
  have hm : mu.restrict (openCell K) ≤ mu.restrict Omega :=
    Measure.restrict_mono (hpart.subset_domain K hK) le_rfl
  have huw₁₂ : TauCeti.W1p.value ((u₁ + u₂ : TauCeti.W1p0 mu Omega 2) :
        TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w₁ + w₂ := by
    have hcoe : ((u₁ + u₂ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        (u₁ : TauCeti.W1p mu Omega 2) + (u₂ : TauCeti.W1p mu Omega 2) := rfl
    have hval : TauCeti.W1p.value ((u₁ : TauCeti.W1p mu Omega 2) +
          (u₂ : TauCeti.W1p mu Omega 2)) =
        TauCeti.W1p.value (u₁ : TauCeti.W1p mu Omega 2) +
          TauCeti.W1p.value (u₂ : TauCeti.W1p mu Omega 2) := by
      simp only [← TauCeti.W1p.valueL_apply, map_add]
    have hlp := (Lp.coeFn_add (TauCeti.W1p.value (u₁ : TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.value (u₂ : TauCeti.W1p mu Omega 2))).filter_mono (ae_mono hm)
    filter_upwards [hlp, huw₁, huw₂] with x hx hx₁ hx₂
    rw [hcoe, hval, hx, Pi.add_apply, hx₁, hx₂, Pi.add_apply]
  have hadd_lp := (Lp.coeFn_add
    (brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁)
    (brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂)).filter_mono (ae_mono hm)
  filter_upwards [hadd_lp,
    brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound (u₁ + u₂)
      (isBrokenC2On_add (fun K hK ↦ hpart.subset_domain K hK) hu₁ hu₂) hK (hw₁.add hw₂) huw₁₂,
    brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u₁ hu₁ hK hw₁ huw₁,
    brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u₂ hu₂ hK hw₂ huw₂,
    ae_restrict_mem (openCell K).isOpen.measurableSet] with x hadd hf12 hf1 hf2 hxK
  rw [hf12, hadd, Pi.add_apply, hf1, hf2]
  exact cdrStrongOp_add_of_contDiffOn k a s hw₁ hw₂ hxK

/-- Scalar homogeneity of `brokenCdrStrongOp`. -/
theorem brokenCdrStrongOp_smul {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (c : ℝ) (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    brokenCdrStrongOp hpart k s ha_meas ha_bound (c • u)
        (isBrokenC2On_smul (fun K hK ↦ hpart.subset_domain K hK) c hu) =
      c • brokenCdrStrongOp hpart k s ha_meas ha_bound u hu := by
  refine Lp.ext (ae_restrict_biUnion_cell_fix hpart fun K hK ↦ ?_)
  obtain ⟨w, hw, huw, _⟩ := hu K hK
  have hm : mu.restrict (openCell K) ≤ mu.restrict Omega :=
    Measure.restrict_mono (hpart.subset_domain K hK) le_rfl
  have hcu : TauCeti.W1p.value ((c • u : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =ᵐ[
      mu.restrict (openCell K)] c • w := by
    have hcoe : ((c • u : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        c • (u : TauCeti.W1p mu Omega 2) := rfl
    have hval : TauCeti.W1p.value (c • (u : TauCeti.W1p mu Omega 2)) =
        c • TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) := by
      simp only [← TauCeti.W1p.valueL_apply, map_smul]
    have hlp := (Lp.coeFn_smul c
      (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))).filter_mono (ae_mono hm)
    filter_upwards [hlp, huw] with x hx hxw
    rw [hcoe, hval, hx, Pi.smul_apply, smul_eq_mul, hxw, Pi.smul_apply, smul_eq_mul]
  have hsm := (Lp.coeFn_smul c
    (brokenCdrStrongOp hpart k s ha_meas ha_bound u hu)).filter_mono (ae_mono hm)
  filter_upwards [hsm,
    brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound (c • u)
      (isBrokenC2On_smul (fun K hK ↦ hpart.subset_domain K hK) c hu) hK
      (contDiffOn_const.smul hw) hcu,
    brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u hu hK hw huw,
    ae_restrict_mem (openCell K).isOpen.measurableSet] with x hxsm hfc hfu hxK
  rw [hfc, hxsm, Pi.smul_apply, smul_eq_mul, hfu]
  exact cdrStrongOp_smul_of_contDiffOn k a s c hw hxK

/-- Negation equivariance of `brokenCdrStrongOp`. -/
theorem brokenCdrStrongOp_neg {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    brokenCdrStrongOp hpart k s ha_meas ha_bound (-u)
        (isBrokenC2On_neg hpart.subset_domain hu) =
      -(brokenCdrStrongOp hpart k s ha_meas ha_bound u hu) := by
  have hneg : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  have hs := brokenCdrStrongOp_smul hpart k s ha_meas ha_bound (-1) u hu
  calc
    brokenCdrStrongOp hpart k s ha_meas ha_bound (-u)
        (isBrokenC2On_neg hpart.subset_domain hu)
      = brokenCdrStrongOp hpart k s ha_meas ha_bound ((-1 : ℝ) • u)
          (isBrokenC2On_smul hpart.subset_domain (-1) hu) := by
          simp only [hneg]
    _ = (-1 : ℝ) • brokenCdrStrongOp hpart k s ha_meas ha_bound u hu := hs
    _ = -(brokenCdrStrongOp hpart k s ha_meas ha_bound u hu) := neg_one_smul ℝ _

/-- Subtractivity of `brokenCdrStrongOp`. -/
theorem brokenCdrStrongOp_sub {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u₁ u₂ : TauCeti.W1p0 mu Omega 2)
    (hu₁ : IsBrokenC2On mu mesh openCell u₁) (hu₂ : IsBrokenC2On mu mesh openCell u₂) :
    brokenCdrStrongOp hpart k s ha_meas ha_bound (u₁ - u₂)
        (isBrokenC2On_sub hpart.subset_domain hu₁ hu₂) =
      brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁ -
        brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂ := by
  have hsub : u₁ - u₂ = u₁ + -u₂ := sub_eq_add_neg u₁ u₂
  have h1 := brokenCdrStrongOp_add hpart k s ha_meas ha_bound u₁ (-u₂) hu₁
    (isBrokenC2On_neg hpart.subset_domain hu₂)
  have h2 := brokenCdrStrongOp_neg hpart k s ha_meas ha_bound u₂ hu₂
  calc
    brokenCdrStrongOp hpart k s ha_meas ha_bound (u₁ - u₂)
        (isBrokenC2On_sub hpart.subset_domain hu₁ hu₂)
      = brokenCdrStrongOp hpart k s ha_meas ha_bound (u₁ + -u₂)
          (isBrokenC2On_add hpart.subset_domain hu₁
            (isBrokenC2On_neg hpart.subset_domain hu₂)) := by
          simp only [hsub]
    _ = brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁ +
          -(brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂) := by rw [h1, h2]
    _ = brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁ -
          brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂ := (sub_eq_add_neg _ _).symm

/-- Realized broken-`C^2` strong CDR differential operator `\mathcal{L}_{\mathrm{br}}` mapping
`brokenC2Submodule` linearly into `L^2(\Omega)`. -/
@[expose, nolint defsWithUnderscore]
def brokenCdrStrongOpLM {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    brokenC2Submodule mu Omega mesh openCell (fun K hK ↦ hpart.subset_domain K hK) →ₗ[ℝ]
      Lp ℝ 2 (mu.restrict Omega) where
  toFun u := brokenCdrStrongOp hpart k s ha_meas ha_bound u.1 u.2
  map_add' u₁ u₂ := brokenCdrStrongOp_add hpart k s ha_meas ha_bound u₁.1 u₂.1 u₁.2 u₂.2
  map_smul' c u := brokenCdrStrongOp_smul hpart k s ha_meas ha_bound c u.1 u.2

/-- Application of `brokenCdrStrongOpLM` equals `brokenCdrStrongOp`. -/
theorem brokenCdrStrongOpLM_apply {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : brokenC2Submodule mu Omega mesh openCell (fun K hK ↦ hpart.subset_domain K hK)) :
    brokenCdrStrongOpLM hpart k s ha_meas ha_bound u =
      brokenCdrStrongOp hpart k s ha_meas ha_bound u.1 u.2 :=
  rfl

/-- On each cell `openCell K`, `brokenCdrStrongOpLM u` agrees a.e. with `\mathcal{L} w` for any
`C^2(openCell K)` representative `w` of `u`. -/
theorem brokenCdrStrongOpLM_ae_eq_cell {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : brokenC2Submodule mu Omega mesh openCell (fun K hK ↦ hpart.subset_domain K hK))
    {K : ιK} (hK : K ∈ mesh) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w (openCell K))
    (huw : TauCeti.W1p.value (u.1 : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w) :
    (brokenCdrStrongOpLM hpart k s ha_meas ha_bound u : EuclideanSpace ℝ ι → ℝ) =ᵐ[
        mu.restrict (openCell K)]
      cdrStrongOp k a s w :=
  brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u.1 u.2 hK hw huw

/-- Realized broken-`C^2` formal adjoint CDR operator `\mathcal{L}^*_{\mathrm{br}}` mapping
any `u \in H^1_0(\Omega)` satisfying `IsBrokenC2On` into `L^2(\Omega)`. -/
@[expose, nolint defsWithUnderscore]
def brokenCdrAdjointOp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    Lp ℝ 2 (mu.restrict Omega) :=
  brokenCdrStrongOp hpart k s ha_meas.neg (beta := beta)
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u hu

/-- Definitional unfolding of `brokenCdrAdjointOp`. -/
theorem brokenCdrAdjointOp_def {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    brokenCdrAdjointOp hpart k s ha_meas ha_bound u hu =
      brokenCdrStrongOp hpart k s ha_meas.neg
        (show ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(-a) x‖ ≤ beta from
          fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx)
        u hu := by rfl

/-- On each cell `openCell K`, `brokenCdrAdjointOp hpart k s ha_meas ha_bound u hu` agrees a.e.
with `\mathcal{L}^* w` for any `C^2(openCell K)` representative `w` of `u`. -/
theorem brokenCdrAdjointOp_ae_eq_cell {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u)
    {K : ιK} (hK : K ∈ mesh) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w (openCell K))
    (huw : TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w) :
    (brokenCdrAdjointOp hpart k s ha_meas ha_bound u hu : EuclideanSpace ℝ ι → ℝ) =ᵐ[
        mu.restrict (openCell K)]
      cdrAdjointOp k a s w := by
  have h := brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas.neg (beta := beta)
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u hu hK hw huw
  filter_upwards [h] with x hx
  rw [brokenCdrAdjointOp_def, hx, cdrAdjointOp_eq_cdrStrongOp_neg]

/-- Additivity of `brokenCdrAdjointOp`. -/
theorem brokenCdrAdjointOp_add {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u₁ u₂ : TauCeti.W1p0 mu Omega 2)
    (hu₁ : IsBrokenC2On mu mesh openCell u₁) (hu₂ : IsBrokenC2On mu mesh openCell u₂) :
    brokenCdrAdjointOp hpart k s ha_meas ha_bound (u₁ + u₂)
        (isBrokenC2On_add (fun K hK ↦ hpart.subset_domain K hK) hu₁ hu₂) =
      brokenCdrAdjointOp hpart k s ha_meas ha_bound u₁ hu₁ +
        brokenCdrAdjointOp hpart k s ha_meas ha_bound u₂ hu₂ :=
  brokenCdrStrongOp_add hpart k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u₁ u₂ hu₁ hu₂

/-- Scalar homogeneity of `brokenCdrAdjointOp`. -/
theorem brokenCdrAdjointOp_smul {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (c : ℝ) (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    brokenCdrAdjointOp hpart k s ha_meas ha_bound (c • u)
        (isBrokenC2On_smul (fun K hK ↦ hpart.subset_domain K hK) c hu) =
      c • brokenCdrAdjointOp hpart k s ha_meas ha_bound u hu :=
  brokenCdrStrongOp_smul hpart k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) c u hu

/-- Subtractivity of `brokenCdrAdjointOp`. -/
theorem brokenCdrAdjointOp_sub {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u₁ u₂ : TauCeti.W1p0 mu Omega 2)
    (hu₁ : IsBrokenC2On mu mesh openCell u₁) (hu₂ : IsBrokenC2On mu mesh openCell u₂) :
    brokenCdrAdjointOp hpart k s ha_meas ha_bound (u₁ - u₂)
        (isBrokenC2On_sub hpart.subset_domain hu₁ hu₂) =
      brokenCdrAdjointOp hpart k s ha_meas ha_bound u₁ hu₁ -
        brokenCdrAdjointOp hpart k s ha_meas ha_bound u₂ hu₂ :=
  brokenCdrStrongOp_sub hpart k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u₁ u₂ hu₁ hu₂

/-- Double-negated velocity in `brokenCdrAdjointOp` recovers `brokenCdrStrongOp`. -/
theorem brokenCdrAdjointOp_neg {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p0 mu Omega 2) (hu : IsBrokenC2On mu mesh openCell u) :
    brokenCdrAdjointOp hpart k s ha_meas.neg (beta := beta)
        (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u hu =
      brokenCdrStrongOp hpart k s ha_meas ha_bound u hu := by
  refine Lp.ext (ae_restrict_biUnion_cell_fix hpart fun K hK ↦ ?_)
  obtain ⟨w, hw, huw, _⟩ := hu K hK
  refine (brokenCdrAdjointOp_ae_eq_cell hpart k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u hu hK hw huw).trans ?_
  filter_upwards [brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u hu hK hw huw] with x hx
  rw [hx, cdrAdjointOp_eq_cdrStrongOp_neg, neg_neg]

/-- Realized broken-`C^2` formal adjoint CDR operator `\mathcal{L}^*_{\mathrm{br}}` mapping
`brokenC2Submodule` linearly into `L^2(\Omega)`. -/
@[expose, nolint defsWithUnderscore]
def brokenCdrAdjointOpLM {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    brokenC2Submodule mu Omega mesh openCell (fun K hK ↦ hpart.subset_domain K hK) →ₗ[ℝ]
      Lp ℝ 2 (mu.restrict Omega) :=
  brokenCdrStrongOpLM hpart k s ha_meas.neg (beta := beta)
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx)

/-- Definitional unfolding of `brokenCdrAdjointOpLM`. -/
theorem brokenCdrAdjointOpLM_def {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    brokenCdrAdjointOpLM hpart k s ha_meas ha_bound =
      brokenCdrStrongOpLM hpart k s ha_meas.neg
        (show ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(-a) x‖ ≤ beta from
          fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) := by rfl

/-- Application of `brokenCdrAdjointOpLM` equals `brokenCdrAdjointOp`. -/
theorem brokenCdrAdjointOpLM_apply {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : brokenC2Submodule mu Omega mesh openCell (fun K hK ↦ hpart.subset_domain K hK)) :
    brokenCdrAdjointOpLM hpart k s ha_meas ha_bound u =
      brokenCdrAdjointOp hpart k s ha_meas ha_bound u.1 u.2 :=
  rfl

/-- On each cell `openCell K`, `brokenCdrAdjointOpLM u` agrees a.e. with `\mathcal{L}^* w` for any
`C^2(openCell K)` representative `w` of `u`. -/
theorem brokenCdrAdjointOpLM_ae_eq_cell {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : brokenC2Submodule mu Omega mesh openCell (fun K hK ↦ hpart.subset_domain K hK))
    {K : ιK} (hK : K ∈ mesh) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w (openCell K))
    (huw : TauCeti.W1p.value (u.1 : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w) :
    (brokenCdrAdjointOpLM hpart k s ha_meas ha_bound u : EuclideanSpace ℝ ι → ℝ) =ᵐ[
        mu.restrict (openCell K)]
      cdrAdjointOp k a s w :=
  brokenCdrAdjointOp_ae_eq_cell hpart k s ha_meas ha_bound u.1 u.2 hK hw huw

end BrokenOperators

/-! ### 3. Operator Compatibility Predicates and Coupled Broken-`C^2` OSGS Primal Forms -/

section BrokenOSGSPrimal

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Compatibility predicate tying a discrete operator `L_h : H^1_0(\Omega) \to L^2(\Omega)` to
the element-wise strong CDR differential operator `\mathcal{L}|_K` on every cell `openCell K` for
all `u \in V_h`. -/
@[expose, nolint defsWithUnderscore]
def IsElementwiseStrongCDROp {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) (mesh : Finset ιK)
    (openCell : ιK → Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)) : Prop :=
  ∀ u ∈ V_h, ∀ K ∈ mesh, ∀ w : EuclideanSpace ℝ ι → ℝ,
    ContDiffOn ℝ 2 w (openCell K) →
      TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w →
      MemLp (Δ w) 2 (mu.restrict (openCell K)) →
      (L_h u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (openCell K)] cdrStrongOp k a s w

/-- Definitional unfolding of `IsElementwiseStrongCDROp`. -/
theorem isElementwiseStrongCDROp_def {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) (mesh : Finset ιK)
    (openCell : ιK → Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)) :
    IsElementwiseStrongCDROp mu Omega mesh openCell k a s V_h L_h ↔
      ∀ u ∈ V_h, ∀ K ∈ mesh, ∀ w : EuclideanSpace ℝ ι → ℝ,
        ContDiffOn ℝ 2 w (openCell K) →
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w →
          MemLp (Δ w) 2 (mu.restrict (openCell K)) →
          (L_h u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (openCell K)] cdrStrongOp k a s w :=
  Iff.rfl

/-- Compatibility predicate tying a discrete operator `L_h^* : H^1_0(\Omega) \to L^2(\Omega)` to
the element-wise adjoint CDR differential operator `\mathcal{L}^*|_K` on every cell `openCell K`
for all `u \in V_h`. -/
@[expose, nolint defsWithUnderscore]
def IsElementwiseAdjointCDROp {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) (mesh : Finset ιK)
    (openCell : ιK → Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)) : Prop :=
  ∀ u ∈ V_h, ∀ K ∈ mesh, ∀ w : EuclideanSpace ℝ ι → ℝ,
    ContDiffOn ℝ 2 w (openCell K) →
      TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w →
      MemLp (Δ w) 2 (mu.restrict (openCell K)) →
      (L_h_star u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (openCell K)] cdrAdjointOp k a s w

/-- Definitional unfolding of `IsElementwiseAdjointCDROp`. -/
theorem isElementwiseAdjointCDROp_def {ιK : Type*} (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) (mesh : Finset ιK)
    (openCell : ιK → Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)) :
    IsElementwiseAdjointCDROp mu Omega mesh openCell k a s V_h L_h_star ↔
      ∀ u ∈ V_h, ∀ K ∈ mesh, ∀ w : EuclideanSpace ℝ ι → ℝ,
        ContDiffOn ℝ 2 w (openCell K) →
          TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict (openCell K)] w →
          MemLp (Δ w) 2 (mu.restrict (openCell K)) →
          (L_h_star u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (openCell K)]
            cdrAdjointOp k a s w :=
  Iff.rfl

/-- An operator satisfying `IsElementwiseStrongCDROp` agrees with `brokenCdrStrongOp` in
`L^2(\Omega)` on every `u \in V_h` with `IsBrokenC2On`. -/
theorem eq_brokenCdrStrongOp_of_isElementwiseStrongCDROp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)}
    {L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hL : IsElementwiseStrongCDROp mu Omega mesh openCell k a s V_h L_h)
    {u : TauCeti.W1p0 mu Omega 2} (hu : u ∈ V_h) (huc2 : IsBrokenC2On mu mesh openCell u) :
    L_h u = brokenCdrStrongOp hpart k s ha_meas ha_bound u huc2 := by
  refine Lp.ext (ae_restrict_biUnion_cell_fix hpart fun K hK ↦ ?_)
  obtain ⟨w, hw, huw, hΔ⟩ := huc2 K hK
  exact (hL u hu K hK w hw huw hΔ).trans
    (brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u huc2 hK hw huw).symm

/-- An operator satisfying `IsElementwiseStrongCDROp` agrees with `brokenCdrStrongOpLM` in
`L^2(\Omega)` on every `u \in V_h` with `IsBrokenC2On`. -/
theorem eq_brokenCdrStrongOpLM_of_isElementwiseStrongCDROp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)}
    {L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hL : IsElementwiseStrongCDROp mu Omega mesh openCell k a s V_h L_h)
    {u : TauCeti.W1p0 mu Omega 2} (hu : u ∈ V_h) (huc2 : IsBrokenC2On mu mesh openCell u) :
    L_h u = brokenCdrStrongOpLM hpart k s ha_meas ha_bound ⟨u, huc2⟩ :=
  eq_brokenCdrStrongOp_of_isElementwiseStrongCDROp hpart k s ha_meas ha_bound hL hu huc2

/-- An operator satisfying `IsElementwiseAdjointCDROp` agrees with `brokenCdrAdjointOp` in
`L^2(\Omega)` on every `u \in V_h` with `IsBrokenC2On`. -/
theorem eq_brokenCdrAdjointOp_of_isElementwiseAdjointCDROp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)}
    {L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hLstar : IsElementwiseAdjointCDROp mu Omega mesh openCell k a s V_h L_h_star)
    {u : TauCeti.W1p0 mu Omega 2} (hu : u ∈ V_h) (huc2 : IsBrokenC2On mu mesh openCell u) :
    L_h_star u = brokenCdrAdjointOp hpart k s ha_meas ha_bound u huc2 := by
  refine Lp.ext (ae_restrict_biUnion_cell_fix hpart fun K hK ↦ ?_)
  obtain ⟨w, hw, huw, hΔ⟩ := huc2 K hK
  exact (hLstar u hu K hK w hw huw hΔ).trans
    (brokenCdrAdjointOp_ae_eq_cell hpart k s ha_meas ha_bound u huc2 hK hw huw).symm

/-- An operator satisfying `IsElementwiseAdjointCDROp` agrees with `brokenCdrAdjointOpLM` in
`L^2(\Omega)` on every `u \in V_h` with `IsBrokenC2On`. -/
theorem eq_brokenCdrAdjointOpLM_of_isElementwiseAdjointCDROp {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)}
    {L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hLstar : IsElementwiseAdjointCDROp mu Omega mesh openCell k a s V_h L_h_star)
    {u : TauCeti.W1p0 mu Omega 2} (hu : u ∈ V_h) (huc2 : IsBrokenC2On mu mesh openCell u) :
    L_h_star u = brokenCdrAdjointOpLM hpart k s ha_meas ha_bound ⟨u, huc2⟩ :=
  eq_brokenCdrAdjointOp_of_isElementwiseAdjointCDROp hpart k s ha_meas ha_bound hLstar hu huc2

/-- Direct broken-`C^2` OSGS primal linear form
`L_{\mathrm{stab}}(v_h) = L(v_h) - \sum_K \langle \tau_K P^\perp f, \mathcal{L}^*_{\mathrm{br}}
v_h \rangle_K`. -/
@[expose, nolint defsWithUnderscore]
def osgsBrokenPrimalLinearForm {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (v_h : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v_h) : ℝ :=
  cdrForcing f v_h -
    osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h f
      (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h hv)

/-- Definitional unfolding of `osgsBrokenPrimalLinearForm`. -/
theorem osgsBrokenPrimalLinearForm_def {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (v_h : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenPrimalLinearForm hpart k s ha_meas ha_bound f τ W_h v_h hv =
      cdrForcing f v_h -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h f
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h hv) :=
  rfl

/-- Direct broken-`C^2` OSGS primal bilinear form
`B_{\mathrm{stab}}(u_h, v_h) = B(u_h, v_h) - \sum_K \langle \tau_K
P^\perp(\mathcal{L}_{\mathrm{br}} u_h), \mathcal{L}^*_{\mathrm{br}} v_h \rangle_K`. -/
@[expose, nolint defsWithUnderscore]
def osgsBrokenPrimalBilinearForm [DecidableEq ι] {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u_h v_h : TauCeti.W1p0 mu Omega 2)
    (hu : IsBrokenC2On mu mesh openCell u_h) (hv : IsBrokenC2On mu mesh openCell v_h) :
    ℝ :=
  cdrPrimalForm k a s u_h v_h -
    osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
      (brokenCdrStrongOp hpart k s ha_meas ha_bound u_h hu)
      (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h hv)

/-- Definitional unfolding of `osgsBrokenPrimalBilinearForm`. -/
theorem osgsBrokenPrimalBilinearForm_def [DecidableEq ι] {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u_h v_h : TauCeti.W1p0 mu Omega 2)
    (hu : IsBrokenC2On mu mesh openCell u_h) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h u_h v_h hu hv =
      cdrPrimalForm k a s u_h v_h -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (brokenCdrStrongOp hpart k s ha_meas ha_bound u_h hu)
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h hv) :=
  rfl

/-- Direct broken-`C^2` OSGS primal solution predicate using the realized element-wise CDR
differential operators `\mathcal{L}_{\mathrm{br}}` and `\mathcal{L}^*_{\mathrm{br}}` (without
external operator parameters). -/
@[expose, nolint defsWithUnderscore]
def IsBrokenOSGSPrimalSolution [DecidableEq ι] {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∃ hu : u_h ∈ V_h, ∀ v_h : TauCeti.W1p0 mu Omega 2, ∀ hv : v_h ∈ V_h,
    cdrPrimalForm k a s u_h v_h +
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (f - brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu))
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h (hVc2 hv)) =
      cdrForcing f v_h

/-- Definitional unfolding of `IsBrokenOSGSPrimalSolution`. -/
theorem isBrokenOSGSPrimalSolution_def [DecidableEq ι] {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u_h : TauCeti.W1p0 mu Omega 2) :
    IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas ha_bound f τ W_h u_h ↔
      ∃ hu : u_h ∈ V_h, ∀ v_h : TauCeti.W1p0 mu Omega 2, ∀ hv : v_h ∈ V_h,
        cdrPrimalForm k a s u_h v_h +
            osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
              (f - brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu))
              (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h (hVc2 hv)) =
          cdrForcing f v_h := by rfl

/-- Equivalence between `IsOSGSPrimalSolution` (with element-wise differential operators `L_h,
L_h_star`) and `IsBrokenOSGSPrimalSolution`. -/
theorem isOSGSPrimalSolution_iff_broken [DecidableEq ι] {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hL : IsElementwiseStrongCDROp mu Omega mesh openCell k a s V_h L_h)
    (hLstar : IsElementwiseAdjointCDROp mu Omega mesh openCell k a s V_h L_h_star)
    (u_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSPrimalSolution V_h k a s f mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
        τ W_h L_h L_h_star u_h ↔
      IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas ha_bound f τ W_h u_h := by
  rw [isOSGSPrimalSolution_def]
  constructor
  · rintro ⟨hu, hvar⟩
    refine ⟨hu, fun v_h hv ↦ ?_⟩
    have heq1 := eq_brokenCdrStrongOp_of_isElementwiseStrongCDROp hpart k s ha_meas ha_bound
      hL hu (hVc2 hu)
    have heq2 := eq_brokenCdrAdjointOp_of_isElementwiseAdjointCDROp hpart k s ha_meas ha_bound
      hLstar hv (hVc2 hv)
    rw [← heq1, ← heq2]
    exact hvar v_h hv
  · rintro ⟨hu, hvar⟩
    refine ⟨hu, fun v_h hv ↦ ?_⟩
    have heq1 := eq_brokenCdrStrongOp_of_isElementwiseStrongCDROp hpart k s ha_meas ha_bound
      hL hu (hVc2 hu)
    have heq2 := eq_brokenCdrAdjointOp_of_isElementwiseAdjointCDROp hpart k s ha_meas ha_bound
      hLstar hv (hVc2 hv)
    rw [heq1, heq2]
    exact hvar v_h hv

private lemma real_add_sub_eq_iff (B S_f S_L F : ℝ) :
    B + (S_f - S_L) = F ↔ B - S_L = F - S_f := by
  constructor <;> intro h <;> linarith

/-- Equivalence of `IsBrokenOSGSPrimalSolution` and the bilinear equation
`B_{\mathrm{stab}}(u_h, v_h) = L_{\mathrm{stab}}(v_h)`. -/
theorem isBrokenOSGSPrimalSolution_iff_bilinear_eq_linear [DecidableEq ι] {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u_h : TauCeti.W1p0 mu Omega 2) :
    IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas ha_bound f τ W_h u_h ↔
      ∃ hu : u_h ∈ V_h, ∀ v_h : TauCeti.W1p0 mu Omega 2, ∀ hv : v_h ∈ V_h,
        osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h u_h v_h
            (hVc2 hu) (hVc2 hv) =
          osgsBrokenPrimalLinearForm hpart k s ha_meas ha_bound f τ W_h v_h (hVc2 hv) := by
  refine exists_congr fun hu ↦ forall₂_congr fun v_h hv ↦ ?_
  have hS := osgsStabPairing_sub_left hpart τ W_h f
    (brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu))
    (brokenCdrAdjointOp hpart k s ha_meas ha_bound v_h (hVc2 hv))
  exact (congrArg (fun x ↦ cdrPrimalForm k a s u_h v_h + x = cdrForcing f v_h) hS).to_iff.trans
    (real_add_sub_eq_iff _ _ _ _)

private lemma cdrPrimalForm_sub_left_local [DecidableEq ι] (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u₁ u₂ v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s (u₁ - u₂) v = cdrPrimalForm k a s u₁ v - cdrPrimalForm k a s u₂ v := by
  have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by
    rw [sub_eq_add_neg]
    exact congrArg (u₁ + ·) (neg_one_smul ℝ u₂).symm
  let L := cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound
  have h1 := ContinuousLinearMap.ext_iff.mp (L.map_add u₁ ((-1 : ℝ) • u₂)) v
  have h2 := ContinuousLinearMap.ext_iff.mp (L.map_smul (-1 : ℝ) u₂) v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, L, cdrPrimalFormL_apply] at h1 h2
  rw [hsub, h1, h2]
  ring

/-- Left subtractivity of `osgsBrokenPrimalBilinearForm`. -/
theorem osgsBrokenPrimalBilinearForm_sub_left [DecidableEq ι] {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u₁ u₂ v : TauCeti.W1p0 mu Omega 2)
    (hu₁ : IsBrokenC2On mu mesh openCell u₁) (hu₂ : IsBrokenC2On mu mesh openCell u₂)
    (hv : IsBrokenC2On mu mesh openCell v) :
    osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h (u₁ - u₂) v
        (isBrokenC2On_sub hpart.subset_domain hu₁ hu₂) hv =
      osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h u₁ v hu₁ hv -
        osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h u₂ v hu₂ hv := by
  have hB : cdrPrimalForm k a s (u₁ - u₂) v =
      cdrPrimalForm k a s u₁ v - cdrPrimalForm k a s u₂ v :=
    cdrPrimalForm_sub_left_local k s ha_meas ha_bound u₁ u₂ v
  have hS : osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
        (brokenCdrStrongOp hpart k s ha_meas ha_bound (u₁ - u₂)
          (isBrokenC2On_sub hpart.subset_domain hu₁ hu₂))
        (brokenCdrAdjointOp hpart k s ha_meas ha_bound v hv) =
      osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁)
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound v hv) -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂)
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound v hv) := by
    rw [brokenCdrStrongOp_sub hpart k s ha_meas ha_bound u₁ u₂ hu₁ hu₂]
    exact osgsStabPairing_sub_left hpart τ W_h
      (brokenCdrStrongOp hpart k s ha_meas ha_bound u₁ hu₁)
      (brokenCdrStrongOp hpart k s ha_meas ha_bound u₂ hu₂)
      (brokenCdrAdjointOp hpart k s ha_meas ha_bound v hv)
  simp only [osgsBrokenPrimalBilinearForm_def]
  rw [hB, hS]
  ring

/-- Consistency of `osgsBrokenPrimalBilinearForm`: if `u` solves the weak primal CDR problem and
satisfies `\mathcal{L}_{\mathrm{br}} u = f`, then `B_{\mathrm{stab}}(u, v) = L_{\mathrm{stab}}(v)`
for every broken-`C^2` test function `v`. -/
theorem osgsBrokenPrimalBilinearForm_eq_linear_of_exact [DecidableEq ι] {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u)
    (hweak : IsWeakPrimalCDR k a s f u)
    (hstrong : brokenCdrStrongOp hpart k s ha_meas ha_bound u hu = f)
    (v : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v) :
    osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h u v hu hv =
      osgsBrokenPrimalLinearForm hpart k s ha_meas ha_bound f τ W_h v hv :=
  congrArg₂ (· - ·) ((isWeakPrimalCDR_def k a s f u).mp hweak v)
    (congrArg (fun x ↦ osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
      τ W_h x (brokenCdrAdjointOp hpart k s ha_meas ha_bound v hv)) hstrong)

/-- Stabilized primal Galerkin orthogonality for `osgsBrokenPrimalBilinearForm`. -/
theorem osgsBrokenPrimalBilinearForm_sub_eq_zero [DecidableEq ι] {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (f : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {u : TauCeti.W1p0 mu Omega 2} (hu : IsBrokenC2On mu mesh openCell u)
    {u_h : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakPrimalCDR k a s f u)
    (hstrong : brokenCdrStrongOp hpart k s ha_meas ha_bound u hu = f)
    (hosgs : IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas ha_bound f τ W_h u_h)
    (hu_mem : u_h ∈ V_h)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound τ W_h
        (u - u_h) v_h (isBrokenC2On_sub hpart.subset_domain hu (hVc2 hu_mem))
        (hVc2 hv_h) = 0 := by
  have h1 := osgsBrokenPrimalBilinearForm_sub_left hpart k s ha_meas ha_bound τ W_h u u_h v_h
    hu (hVc2 hu_mem) (hVc2 hv_h)
  have h2 := osgsBrokenPrimalBilinearForm_eq_linear_of_exact hpart k s ha_meas ha_bound f τ W_h hu
    hweak hstrong v_h (hVc2 hv_h)
  have h3 := ((isBrokenOSGSPrimalSolution_iff_bilinear_eq_linear hpart V_h hVc2 k s ha_meas ha_bound
    f τ W_h u_h).mp hosgs).2 v_h hv_h
  linarith

/-- **Mesh-summed one-sided coarse-scale identity (`main.tex`, line 207)**: summing element-wise
`B_K(u'_K, v_{h,K})` over open mesh cells gives
`\sum_{K \in \mathrm{mesh}} \langle u'_K, \mathcal{L}^* w_{v,K} \rangle_K`. -/
theorem sum_elemCDRForm_eq_sum_elemInner_cdrAdjointOp [DecidableEq ι] {ιK : Type*}
    (mesh : Finset ιK) (openCell : ιK → Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : ∀ K ∈ mesh, AEStronglyMeasurable a (mu.restrict (openCell K)))
    {beta : ℝ}
    (ha_bound : ∀ K ∈ mesh, ∀ x ∈ (openCell K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : ∀ K ∈ mesh, IsWeakDivFreeOn mu (openCell K) a)
    (u' : ∀ K, TauCeti.W1p0 mu (openCell K) 2) (v_h : ∀ K, TauCeti.W1p mu (openCell K) 2)
    (w_v : ιK → EuclideanSpace ℝ ι → ℝ)
    (hw_v : ∀ K ∈ mesh, ContDiffOn ℝ 2 (w_v K) (openCell K))
    (hv_h : ∀ K ∈ mesh, TauCeti.W1p.value (v_h K) =ᵐ[mu.restrict (openCell K)] w_v K)
    (hΔv : ∀ K ∈ mesh, MemLp (Δ (w_v K)) 2 (mu.restrict (openCell K))) :
    (∑ K ∈ mesh, elemCDRForm (openCell K) k a s (u' K : TauCeti.W1p mu (openCell K) 2) (v_h K)) =
      ∑ K ∈ mesh, elemInner mu (openCell K)
        (TauCeti.W1p.value (u' K : TauCeti.W1p mu (openCell K) 2))
        (cdrAdjointOp k a s (w_v K)) :=
  Finset.sum_congr rfl fun K hK ↦
    elemCDRForm_eq_elemInner_cdrAdjointOp (openCell K) k s (ha_meas K hK) (ha_bound K hK)
      (hdiv K hK) (u' K) (hw_v K hK) (hv_h K hK) (hΔv K hK)

end BrokenOSGSPrimal

end Papers.arxiv_2505_02946

end
