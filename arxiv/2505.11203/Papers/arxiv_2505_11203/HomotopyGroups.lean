module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Banecki, "Homotopy properties of
   regular mappings into real retract rational varieties", arXiv:2505.11203 (arXiv:2505.11203v1),
   https://arxiv.org/abs/2505.11203, DOI: https://doi.org/10.1112/blms.70335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RetractRational.AnalyticChart
public import PaperLib.Geometry.RetractRational.TubularRetraction
public import Papers.arxiv_2505_11203.RationalHSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

/-!
# Algebraic Homotopy Subgroups, Basepoint Independence, and Whitehead Products

Formalization of Section 1 (Theorem 1.4, Observation 1.5, and Theorem 1.6) and Section 3 (their
proofs and Remark 3.1) of Juliusz Banecki, *Homotopy properties of regular mappings into real
retract rational varieties* (`arXiv:2505.11203v1`), proved under standard Lean axioms (with
explicit `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` and
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` binders where those external
preprint results are invoked, paired with results free of `UniformRetractRationalProperty` for
uniformly retract rational varieties and unconditional topological/analytic theorems where no
external preprint input is needed):

1. **Algebraic homotopy subgroups**: multiplication closure of `algebraicHomotopyClassSet n Y y₀`
   via rational H-space partial multiplication and pointed relative regular approximation, bundled
   as `Papers.arxiv_2505_11203.algebraicHomotopySubgroup` and
   `Papers.arxiv_2505_11203.algebraicHomotopySubgroupOfUniformlyRetractRational`.
2. **Basepoint independence and compact connectedness**: unconditional Euclidean connectedness and
   path-connectedness of nonempty compact nonsingular retract rational varieties
   (`Papers.arxiv_2505_11203.isConnected_of_isCompact_retractRational`), sharpness on `S⁰`
   (`Papers.arxiv_2505_11203.not_connectedSpace_unitSphereLocus_zero`), invariance of
   `algebraicHomotopyClassSet` under `TauCeti.homotopyGroupMulEquivOfPath`, and induced group
   isomorphisms on both full and algebraic homotopy groups across connected targets.
3. **Whitehead products and exotic algebraic spheres**: regular realizability of all Whitehead
   products on any real affine variety homeomorphic to a sphere
   (`Papers.arxiv_2505_11203.exists_regular_whiteheadProduct_on_homeomorphic_sphere`), with
   specialization to `TauCeti.unitSphereLocus`
   (`Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopyClassSet` and
   `Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopyClassSet_of_one_le`).

## Main declarations

- `Papers.arxiv_2505_11203.mul_mem_algebraicHomotopyClassSet_of_isRationalHSpace`,
  `Papers.arxiv_2505_11203.mul_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.mul_mem_algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.algebraicHomotopySubgroupOfUniformlyRetractRational`,
  `Papers.arxiv_2505_11203.algebraicHomotopySubgroup`,
  `Papers.arxiv_2505_11203.coe_algebraicHomotopySubgroup`,
  `Papers.arxiv_2505_11203.mem_algebraicHomotopySubgroup_iff`
- `Papers.arxiv_2505_11203.connectedSpace_of_isCompact_retractRational`,
  `Papers.arxiv_2505_11203.pathConnectedSpace_of_isCompact_retractRational`,
  `Papers.arxiv_2505_11203.isConnected_of_isCompact_retractRational`,
  `Papers.arxiv_2505_11203.not_connectedSpace_unitSphereLocus_zero`,
  `Papers.arxiv_2505_11203.homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff`,
  `Papers.arxiv_2505_11203.image_homotopyGroupMulEquivOfPath_algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.nonempty_homotopyGroup_mulEquiv`,
  `Papers.arxiv_2505_11203.algebraicHomotopySubgroupMulEquivOfPath`,
  `Papers.arxiv_2505_11203.nonempty_algebraicHomotopySubgroup_mulEquiv`,
  `Papers.arxiv_2505_11203.nonempty_algebraicHomotopySubgroup_mulEquiv_of_isCompact`
- `Papers.arxiv_2505_11203.exists_regular_whiteheadProduct_on_homeomorphic_sphere`,
  `Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopySubgroup`,
  `Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopyClassSet_of_one_le`

## Source correspondence

Structured against Banecki, `arXiv:2505.11203v1` (`v1.1.tex`):
- Thm 1.4 (`\label{thm_groups}`, `v1.1.tex:125-127, 271-275`):
  `Papers.arxiv_2505_11203.mul_mem_algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.algebraicHomotopySubgroupOfUniformlyRetractRational`,
  `Papers.arxiv_2505_11203.algebraicHomotopySubgroup`.
- Obs 1.5 (`v1.1.tex:131-136`):
  `Papers.arxiv_2505_11203.isConnected_of_isCompact_retractRational`,
  `Papers.arxiv_2505_11203.homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff`,
  `Papers.arxiv_2505_11203.nonempty_homotopyGroup_mulEquiv`,
  `Papers.arxiv_2505_11203.algebraicHomotopySubgroupMulEquivOfPath`,
  `Papers.arxiv_2505_11203.nonempty_algebraicHomotopySubgroup_mulEquiv`.
- Thm 1.6 (`\label{thm_products}`, `v1.1.tex:139-141, 277-298`) & Rem 3.1 (`v1.1.tex:299-301`):
  `Papers.arxiv_2505_11203.exists_regular_whiteheadProduct_on_homeomorphic_sphere`,
  `Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopyClassSet`,
  `Papers.arxiv_2505_11203.whiteheadProduct_mem_algebraicHomotopyClassSet_of_one_le`.

## Formalization notes

None. (At `v1.1.tex:130, 132`, Observation 1.5 writes $\pi_n(Y, y_0)$ and $\pi_n(Y, y_1)$ whereas
its proof at `v1.1.tex:133-135` establishes $\varphi_*(\pi_n^{\mathrm{alg}}(Y, y_0)) =
\pi_n^{\mathrm{alg}}(Y, y_1)$; the literal $\pi_n$ statement also holds unconditionally, and both
results are formalized below.)
-/

public section

noncomputable section

namespace Papers.arxiv_2505_11203

open MvPolynomial Metric PaperLib.Geometry.RetractRational Set Topology Topology.Homotopy

/-! ### 1. Pointed relative regular approximation and partial multiplication perturbation -/

section PerturbationHelpers

private lemma exists_pointed_regular_approx_of_isCompact {σ τ : Type*} [Finite σ] [Fintype τ]
    (hRSW : RelativeRegularApproxProperty) {S : Set (σ → ℝ)} (hS : IsAlgebraicSet ℝ S)
    (hScomp : IsCompact S) (s₀ : S) {Y : Set (τ → ℝ)} (hY : IsUniformlyRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ : Y} (f : C(S, Y)) (hf₀ : f s₀ = y₀)
    (hhom : ∃ (g : S → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : S → Y, IsRegularMap f' ∧ f' s₀ = y₀ ∧ ∀ x : S, dist (f' x) (f x) < ε := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  let Z : Set (σ → ℝ) := {s₀.1}
  have hZ : IsZariskiClosedIn Z S :=
    hS.isZariskiClosedIn_iff.mpr ⟨singleton_subset_iff.mpr s₀.2, isAlgebraicSet_singleton s₀.1⟩
  have hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z)) :=
    (isRegularMap_restrict_singleton s₀ f).congr fun _ ↦ rfl
  obtain ⟨f', hf', heq, hdist⟩ := exists_isRegularMap_eqOn_dist_lt_of_property hRSW hS hZ
    isCompact_singleton hY hYns f hhom hfZ isCompact_univ hε
  refine ⟨f', hf', ?_, fun x ↦ hdist x (mem_univ x)⟩
  have hs₀ : Set.inclusion hZ.subset ⟨s₀.1, mem_singleton s₀.1⟩ = s₀ := Subtype.ext rfl
  have hval := heq ⟨s₀.1, mem_singleton s₀.1⟩
  rwa [hs₀, hf₀] at hval

private lemma exists_uniform_radius_partialMulComp {S : Type*} [TopologicalSpace S]
    [CompactSpace S] (s₀ : S) {τ : Type*} [Fintype τ] {Y : Set (τ → ℝ)} {y₀ : Y}
    {A_prod : Set (Y × Y)} (hA_open : IsOpen A_prod)
    (hA_axes : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A_prod) (μ_cont : C(A_prod, Y))
    (f₁ f₂ : C(S, Y)) (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ f₁' f₂' : S → Y,
      (∀ x : S, dist (f₁' x) (f₁ x) < η) → (∀ x : S, dist (f₂' x) (f₂ x) < η) →
      ∃ hmem : ∀ x : S, (f₁' x, f₂' x) ∈ A_prod,
        ∀ x : S, dist (μ_cont ⟨(f₁' x, f₂' x), hmem x⟩)
          (partialMulComp hA_axes μ_cont f₁ f₂ hdisj x) < δ := by
  let M : C(S, Y) := partialMulComp hA_axes μ_cont f₁ f₂ hdisj
  let p : C(S, Y × Y) := f₁.prodMk f₂
  have hp_mem : ∀ z : S, p z ∈ A_prod := fun z ↦
    (hdisj z).elim (fun h₁ ↦ hA_axes (Or.inr ⟨by simp [p, h₁], mem_univ _⟩))
      (fun h₂ ↦ hA_axes (Or.inl ⟨mem_univ _, by simp [p, h₂]⟩))
  have hloc : ∀ z : S, ∃ r : ℝ, 0 < r ∧ Metric.ball (p z) (2 * r) ⊆ A_prod ∧
      ∀ q : A_prod, dist q.1 (p z) < 2 * r → dist (μ_cont q) (M z) < δ / 2 := fun z ↦ by
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hA_open (p z) (hp_mem z)
    obtain ⟨r₂, hr₂, hcont₂⟩ :=
      Metric.continuousAt_iff.mp (μ_cont.continuous.continuousAt (x := ⟨p z, hp_mem z⟩))
        (δ / 2) (half_pos hδ)
    refine ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂), fun w hw ↦ hball₁ ?_, fun q hq ↦ ?_⟩
    · rw [Metric.mem_ball] at hw ⊢
      exact hw.trans_le (by linarith [min_le_left r₁ r₂])
    · have hq' : dist q ⟨p z, hp_mem z⟩ < r₂ := by
        rw [Subtype.dist_eq]; exact hq.trans_le (by linarith [min_le_right r₁ r₂])
      have hMz : μ_cont ⟨p z, hp_mem z⟩ = M z := by
        rw [show M z = partialMulComp hA_axes μ_cont f₁ f₂ hdisj z from rfl, partialMulComp_apply]
        congr 1
      simpa [hMz] using hcont₂ hq'
  choose r hr_pos hr_ball hr_μ using hloc
  let U : S → Set S := fun z ↦ p ⁻¹' Metric.ball (p z) (r z) ∩ M ⁻¹' Metric.ball (M z) (δ / 2)
  have hU_open : ∀ z : S, IsOpen (U z) := fun z ↦
    (Metric.isOpen_ball.preimage p.continuous).inter (Metric.isOpen_ball.preimage M.continuous)
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
    mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x), Metric.mem_ball_self (half_pos hδ)⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hF_cov (mem_univ s₀))
    exact ⟨z, (mem_iUnion.mp hz).1⟩
  refine ⟨F.inf' hF_ne r, (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hr_pos z,
    fun f₁' f₂' hd₁ hd₂ ↦ ?_⟩
  have hclose : ∀ x : S, ∃ z ∈ F, dist (f₁' x, f₂' x) (p z) < 2 * r z ∧
      dist (M x) (M z) < δ / 2 := fun x ↦ by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hF_cov (mem_univ x))
    obtain ⟨hzF, hx_pz, hx_Mz⟩ := mem_iUnion.mp hz
    have hdp : dist (f₁' x, f₂' x) (p x) < r z :=
      (Prod.dist_eq.trans_lt (max_lt (hd₁ x) (hd₂ x))).trans_le (Finset.inf'_le r hzF)
    refine ⟨z, hzF, ?_, hx_Mz⟩
    calc dist (f₁' x, f₂' x) (p z) ≤ dist (f₁' x, f₂' x) (p x) + dist (p x) (p z) :=
          dist_triangle _ _ _
      _ < r z + r z := add_lt_add hdp hx_pz
      _ = 2 * r z := (two_mul (r z)).symm
  have hmem : ∀ x : S, (f₁' x, f₂' x) ∈ A_prod := fun x ↦
    let ⟨z, _, hdz, _⟩ := hclose x; hr_ball z hdz
  refine ⟨hmem, fun x ↦ ?_⟩
  obtain ⟨z, _, hdz, hMz⟩ := hclose x
  calc dist (μ_cont ⟨(f₁' x, f₂' x), hmem x⟩) (M x)
      ≤ dist (μ_cont ⟨(f₁' x, f₂' x), hmem x⟩) (M z) + dist (M z) (M x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hr_μ z ⟨(f₁' x, f₂' x), hmem x⟩ hdz) (dist_comm (M z) _ ▸ hMz)
    _ = δ := add_halves δ

private lemma exists_pointed_regular_homotopicRel_partialMulComp {σ τ : Type*} [Finite σ]
    [Finite τ] (hRSW : RelativeRegularApproxProperty) {S : Set (σ → ℝ)}
    (hS : IsAlgebraicSet ℝ S) (hScomp : IsCompact S) (s₀ : S) {Y : Set (τ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y) {y₀ : Y}
    (hH : IsRationalHSpace Y y₀) (f₁ f₂ : C(S, Y)) (hf₁₀ : f₁ s₀ = y₀) (hf₂₀ : f₂ s₀ = y₀)
    (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀)
    (hhom₁ : ∃ (g₁ : S → Y) (hg₁ : IsRegularMap g₁), f₁.Homotopic ⟨g₁, hg₁.continuous⟩)
    (hhom₂ : ∃ (g₂ : S → Y) (hg₂ : IsRegularMap g₂), f₂.Homotopic ⟨g₂, hg₂.continuous⟩) :
    ∃ (A_prod : Set (Y × Y)) (_ : IsOpen A_prod)
      (hA_axes : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A_prod) (μ_cont : C(A_prod, Y)),
      (partialMulLeft hA_axes μ_cont).HomotopicRel (ContinuousMap.id Y) {y₀} ∧
      (partialMulRight hA_axes μ_cont).HomotopicRel (ContinuousMap.id Y) {y₀} ∧
      ∃ (f_reg : S → Y) (hf_reg : IsRegularMap f_reg),
        f_reg s₀ = y₀ ∧
        (⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).HomotopicRel
          (partialMulComp hA_axes μ_cont f₁ f₂ hdisj) {s₀} := by
  cases nonempty_fintype τ
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  obtain ⟨A_prod, hA_open, hA_axes, μ_cont, hL, hR, hμ_reg⟩ := hH.exists_product_open_mul
  let M : C(S, Y) := partialMulComp hA_axes μ_cont f₁ f₂ hdisj
  obtain ⟨δ, hδ, hδ_hom⟩ :=
    IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace hY.isAlgebraicSet hYns {s₀} M
  obtain ⟨η, hη, hη_approx⟩ :=
    exists_uniform_radius_partialMulComp s₀ hA_open hA_axes μ_cont f₁ f₂ hdisj hδ
  obtain ⟨f₁', hf₁', hf₁'₀, hd₁⟩ := exists_pointed_regular_approx_of_isCompact hRSW hS hScomp s₀
    hY hYns f₁ hf₁₀ hhom₁ hη
  obtain ⟨f₂', hf₂', hf₂'₀, hd₂⟩ := exists_pointed_regular_approx_of_isCompact hRSW hS hScomp s₀
    hY hYns f₂ hf₂₀ hhom₂ hη
  obtain ⟨hmem, hdist⟩ := hη_approx f₁' f₂' hd₁ hd₂
  let f_reg : S → Y := fun x ↦ μ_cont ⟨(f₁' x, f₂' x), hmem x⟩
  have hf_reg : IsRegularMap f_reg := hμ_reg hf₁' hf₂' hmem
  have hf_reg_eq_M : f_reg s₀ = M s₀ := by
    change μ_cont ⟨(f₁' s₀, f₂' s₀), hmem s₀⟩ = partialMulComp hA_axes μ_cont f₁ f₂ hdisj s₀
    rw [partialMulComp_apply]
    congr 1; apply Subtype.ext; exact Prod.ext (hf₁'₀.trans hf₁₀.symm) (hf₂'₀.trans hf₂₀.symm)
  have hMs₀ : M s₀ = y₀ := by
    change partialMulComp hA_axes μ_cont f₁ f₂ hdisj s₀ = y₀
    rw [partialMulComp_apply]
    exact (congrArg μ_cont (Subtype.ext (Prod.ext hf₁₀ hf₂₀))).trans
      (partialMul_basepoint hA_axes μ_cont hL)
  refine ⟨A_prod, hA_open, hA_axes, μ_cont, hL, hR, f_reg, hf_reg, hf_reg_eq_M.trans hMs₀, ?_⟩
  exact (hδ_hom ⟨f_reg, hf_reg.continuous⟩ hdist fun x hx ↦
    (mem_singleton_iff.mp hx).symm ▸ hf_reg_eq_M).symm

end PerturbationHelpers

/-! ### 2. Algebraic homotopy subgroups -/

section AlgebraicHomotopySubgroup

private lemma exists_regular_homotopic_of_mem_algebraicHomotopyClassSet {n : ℕ} [NeZero n]
    {σ : Type*} {Y : Set (σ → ℝ)} {y₀ : Y} {f : C(TauCeti.unitSphereLocus n, Y)}
    (hf₀ : f (unitSphereNorthPole n) = y₀) {α : HomotopyGroup (Fin n) Y y₀}
    (hrep : (⟦(genLoopEquivUnitSphereMap n Y y₀).symm ⟨f, hf₀⟩⟧ :
      HomotopyGroup (Fin n) Y y₀) = α)
    (hα : α ∈ algebraicHomotopyClassSet n Y y₀) :
    ∃ (g : TauCeti.unitSphereLocus n → Y) (hg : IsRegularMap g),
      f.Homotopic ⟨g, hg.continuous⟩ := by
  obtain ⟨g, hg, hg₀, hgeq⟩ := mem_algebraicHomotopyClassSet_iff.mp hα
  have hhom : GenLoop.Homotopic ((genLoopEquivUnitSphereMap n Y y₀).symm ⟨f, hf₀⟩)
      ((genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨g, hg.continuous⟩, hg₀⟩) :=
    Quotient.exact (hrep.trans hgeq.symm)
  rw [genLoop_homotopic_iff_toUnitSphereMap_homotopicRel,
    toUnitSphereMap_genLoopEquivUnitSphereMap_symm,
    toUnitSphereMap_genLoopEquivUnitSphereMap_symm] at hhom
  exact ⟨g, hg, hhom.homotopic⟩

/-- **Multiplication closure for rational H-spaces**: if `Y` is a nonsingular uniformly retract
rational variety equipped with a rational H-space structure at `y₀`, then under
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`,
`algebraicHomotopyClassSet n Y y₀` is closed under group multiplication for every `n ≥ 1`. -/
theorem mul_mem_algebraicHomotopyClassSet_of_isRationalHSpace {n : ℕ} [NeZero n] {σ : Type*}
    [Finite σ] (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y) {y₀ : Y}
    (hH : IsRationalHSpace Y y₀) {α₁ α₂ : HomotopyGroup (Fin n) Y y₀}
    (hα₁ : α₁ ∈ algebraicHomotopyClassSet n Y y₀)
    (hα₂ : α₂ ∈ algebraicHomotopyClassSet n Y y₀) :
    α₁ * α₂ ∈ algebraicHomotopyClassSet n Y y₀ := by
  obtain ⟨f₁, f₂, hf₁₀, hf₂₀, hdisj, hrep₁, hrep₂, hsplit⟩ := exists_unitSphereMap_mul_split α₁ α₂
  obtain ⟨A_prod, _, hA_axes, μ_cont, hL, hR, f_reg, hf_reg, hf_reg₀, hhom_reg⟩ :=
    exists_pointed_regular_homotopicRel_partialMulComp hRSW
      (TauCeti.isAlgebraicSet_unitSphereLocus n) (TauCeti.isCompact_unitSphereLocus n)
      (unitSphereNorthPole n) hY hYns hH f₁ f₂ hf₁₀ hf₂₀ hdisj
      (exists_regular_homotopic_of_mem_algebraicHomotopyClassSet hf₁₀ hrep₁ hα₁)
      (exists_regular_homotopic_of_mem_algebraicHomotopyClassSet hf₂₀ hrep₂ hα₂)
  obtain ⟨hM₀, hM_eq⟩ := hsplit A_prod hA_axes μ_cont hL hR
  rw [← hM_eq]
  refine (mk_mem_algebraicHomotopyClassSet_iff _).mpr ⟨f_reg, hf_reg, hf_reg₀, ?_⟩
  rwa [toUnitSphereMap_genLoopEquivUnitSphereMap_symm]

/-- **Multiplication closure for uniformly retract rational varieties**: for any Zariski-irreducible
nonsingular uniformly retract rational variety `Y`, `algebraicHomotopyClassSet n Y y₀` is closed
under multiplication assuming `PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`
alone. -/
theorem mul_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational {n : ℕ} [NeZero n]
    {σ : Type*} [Finite σ] (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) {y₀ : Y} {α₁ α₂ : HomotopyGroup (Fin n) Y y₀}
    (hα₁ : α₁ ∈ algebraicHomotopyClassSet n Y y₀)
    (hα₂ : α₂ ∈ algebraicHomotopyClassSet n Y y₀) :
    α₁ * α₂ ∈ algebraicHomotopyClassSet n Y y₀ :=
  mul_mem_algebraicHomotopyClassSet_of_isRationalHSpace hRSW hY hYns
    (isRationalHSpace_of_uniformlyRetractRational hY hYirr y₀) hα₁ hα₂

/-- **Multiplication closure of algebraic homotopy classes**: for any nonsingular retract rational
real affine variety `Y` with basepoint `y₀`, `algebraicHomotopyClassSet n Y y₀` is closed under
group multiplication for every `n ≥ 1` under both Banecki preprint hypotheses. -/
theorem mul_mem_algebraicHomotopyClassSet {n : ℕ} [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ : Y} {α₁ α₂ : HomotopyGroup (Fin n) Y y₀}
    (hα₁ : α₁ ∈ algebraicHomotopyClassSet n Y y₀)
    (hα₂ : α₂ ∈ algebraicHomotopyClassSet n Y y₀) :
    α₁ * α₂ ∈ algebraicHomotopyClassSet n Y y₀ :=
  mul_mem_algebraicHomotopyClassSet_of_isRationalHSpace hRSW
    (isUniformlyRetractRational_of_property hURR hY hYns) hYns
    (isRationalHSpace_of_retractRational hURR hY hYns y₀) hα₁ hα₂

/-- The subgroup $\pi_n^{\mathrm{alg}}(Y, y_0) \le \pi_n(Y, y_0)$ of algebraic homotopy classes for
a Zariski-irreducible nonsingular uniformly retract rational real affine variety `Y`, requiring
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` without
`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`. -/
def algebraicHomotopySubgroupOfUniformlyRetractRational (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) : Subgroup (HomotopyGroup (Fin n) Y y₀) where
  carrier := algebraicHomotopyClassSet n Y y₀
  mul_mem' := mul_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational hRSW hY hYirr hYns
  one_mem' := one_mem_algebraicHomotopyClassSet n Y y₀
  inv_mem' := inv_mem_algebraicHomotopyClassSet

/-- Definitional equality for `algebraicHomotopySubgroupOfUniformlyRetractRational`. -/
theorem algebraicHomotopySubgroupOfUniformlyRetractRational_def (n : ℕ) [NeZero n] {σ : Type*}
    [Finite σ] (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    algebraicHomotopySubgroupOfUniformlyRetractRational n hRSW hY hYirr hYns y₀ =
      { carrier := algebraicHomotopyClassSet n Y y₀
        mul_mem' := mul_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational hRSW hY hYirr hYns
        one_mem' := one_mem_algebraicHomotopyClassSet n Y y₀
        inv_mem' := inv_mem_algebraicHomotopyClassSet } := by rfl

/-- Underlying carrier set of `algebraicHomotopySubgroupOfUniformlyRetractRational`. -/
@[simp, grind =]
theorem coe_algebraicHomotopySubgroupOfUniformlyRetractRational (n : ℕ) [NeZero n] {σ : Type*}
    [Finite σ] (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    (algebraicHomotopySubgroupOfUniformlyRetractRational n hRSW hY hYirr hYns y₀ :
      Set (HomotopyGroup (Fin n) Y y₀)) = algebraicHomotopyClassSet n Y y₀ := by rfl

/-- Membership characterization for `algebraicHomotopySubgroupOfUniformlyRetractRational`. -/
@[simp, grind =]
theorem mem_algebraicHomotopySubgroupOfUniformlyRetractRational_iff {n : ℕ} [NeZero n] {σ : Type*}
    [Finite σ] (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) {y₀ : Y} {α : HomotopyGroup (Fin n) Y y₀} :
    α ∈ algebraicHomotopySubgroupOfUniformlyRetractRational n hRSW hY hYirr hYns y₀ ↔
      α ∈ algebraicHomotopyClassSet n Y y₀ := Iff.rfl

/-- **Algebraic homotopy subgroup**: for every nonsingular retract rational real affine variety
`Y ⊆ σ → ℝ` (`[Finite σ]`), basepoint `y₀ : Y`, and dimension `n ≥ 1`, the set
`algebraicHomotopyClassSet n Y y₀` forms a subgroup of `HomotopyGroup (Fin n) Y y₀`. -/
def algebraicHomotopySubgroup (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) : Subgroup (HomotopyGroup (Fin n) Y y₀) where
  carrier := algebraicHomotopyClassSet n Y y₀
  mul_mem' := mul_mem_algebraicHomotopyClassSet hURR hRSW hY hYns
  one_mem' := one_mem_algebraicHomotopyClassSet n Y y₀
  inv_mem' := inv_mem_algebraicHomotopyClassSet

/-- Definitional equality for `algebraicHomotopySubgroup`. -/
theorem algebraicHomotopySubgroup_def (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    algebraicHomotopySubgroup n hURR hRSW hY hYns y₀ =
      { carrier := algebraicHomotopyClassSet n Y y₀
        mul_mem' := mul_mem_algebraicHomotopyClassSet hURR hRSW hY hYns
        one_mem' := one_mem_algebraicHomotopyClassSet n Y y₀
        inv_mem' := inv_mem_algebraicHomotopyClassSet } := by rfl

/-- Underlying carrier set of `algebraicHomotopySubgroup`. -/
@[simp, grind =]
theorem coe_algebraicHomotopySubgroup (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    (algebraicHomotopySubgroup n hURR hRSW hY hYns y₀ : Set (HomotopyGroup (Fin n) Y y₀)) =
      algebraicHomotopyClassSet n Y y₀ := by rfl

/-- Membership characterization for `algebraicHomotopySubgroup`. -/
@[simp, grind =]
theorem mem_algebraicHomotopySubgroup_iff {n : ℕ} [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ : Y} {α : HomotopyGroup (Fin n) Y y₀} :
    α ∈ algebraicHomotopySubgroup n hURR hRSW hY hYns y₀ ↔
      α ∈ algebraicHomotopyClassSet n Y y₀ := Iff.rfl

/-- Concrete nontriviality witness on `TauCeti.unitSphereLocus n` (`n ≥ 1`): the algebraic homotopy
subgroup at `unitSphereNorthPole n` (requiring only
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`) is nontrivial. -/
theorem nontrivial_algebraicHomotopySubgroupOfUniformlyRetractRational_unitSphereLocus
    (n : ℕ) [NeZero n] (hRSW : RelativeRegularApproxProperty) :
    Nontrivial (algebraicHomotopySubgroupOfUniformlyRetractRational n hRSW
      (isUniformlyRetractRational_unitSphereLocus n)
      (isZariskiIrreducible_unitSphereLocus (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)))
      (isNonsingular_unitSphereLocus n) (unitSphereNorthPole n)) := by
  obtain ⟨α, hα_ne, hα_mem⟩ := exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus n
  exact ⟨⟨⟨α, hα_mem⟩, 1, fun h ↦ hα_ne (congrArg Subtype.val h)⟩⟩

end AlgebraicHomotopySubgroup

/-! ### 3. Basepoint independence and compact connectedness -/

section BasepointIndependence

/-- Every nonempty compact nonsingular retract rational real affine variety `Y ⊆ σ → ℝ`
(`[Finite σ]`) is Euclidean path-connected under standard Lean axioms. -/
theorem pathConnectedSpace_of_isCompact_retractRational {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty) (hYcomp : IsCompact Y)
    (hYns : IsNonsingular ℝ Y) : PathConnectedSpace Y :=
  hY.pathConnectedSpace_of_isCompact hYne hYcomp hYns

/-- Every nonempty compact nonsingular retract rational real affine variety `Y ⊆ σ → ℝ`
(`[Finite σ]`) is Euclidean connected as a topological space under standard Lean axioms. -/
theorem connectedSpace_of_isCompact_retractRational {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty) (hYcomp : IsCompact Y)
    (hYns : IsNonsingular ℝ Y) : ConnectedSpace Y :=
  hY.connectedSpace_of_isCompact hYne hYcomp hYns

/-- Set-level connectedness of every nonempty compact nonsingular retract rational real affine
variety `Y ⊆ σ → ℝ` (`[Finite σ]`) under standard Lean axioms. -/
theorem isConnected_of_isCompact_retractRational {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty) (hYcomp : IsCompact Y)
    (hYns : IsNonsingular ℝ Y) : IsConnected Y :=
  (hY.isPathConnected_of_isCompact hYne hYcomp hYns).isConnected

/-- Sharpness of `IsRetractRational` in `connectedSpace_of_isCompact_retractRational`: the
zero-sphere `TauCeti.unitSphereLocus 0` is nonempty, compact, nonsingular, and uniformly retract
rational, yet is not Euclidean connected because it is not Zariski-irreducible. -/
theorem not_connectedSpace_unitSphereLocus_zero :
    IsUniformlyRetractRational (TauCeti.unitSphereLocus 0) ∧
      (TauCeti.unitSphereLocus 0).Nonempty ∧ IsCompact (TauCeti.unitSphereLocus 0) ∧
      IsNonsingular ℝ (TauCeti.unitSphereLocus 0) ∧
      ¬ ConnectedSpace (TauCeti.unitSphereLocus 0) := by
  refine ⟨isUniformlyRetractRational_unitSphereLocus_zero, TauCeti.unitSphereLocus_nonempty 0,
    TauCeti.isCompact_unitSphereLocus 0, isNonsingular_unitSphereLocus 0, fun _ ↦ ?_⟩
  let f : TauCeti.unitSphereLocus 0 → ℝ := fun x ↦ x.1 0
  have hf : Continuous f := (continuous_apply 0).comp continuous_subtype_val
  let p_pos : TauCeti.unitSphereLocus 0 := unitSphereNorthPole 0
  let p_neg : TauCeti.unitSphereLocus 0 :=
    ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩
  have hmem : (0 : ℝ) ∈ Icc (f p_neg) (f p_pos) := by
    change 0 ∈ Icc ((-TauCeti.northPoleVec 0) 0) ((unitSphereNorthPole 0 : Fin 1 → ℝ) 0)
    rw [Pi.neg_apply, unitSphereNorthPole_zero, TauCeti.northPoleVec_zero]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨u, _, hu0⟩ := (isPreconnected_univ.image f hf.continuousOn).Icc_subset
    (mem_image_of_mem f (mem_univ p_neg)) (mem_image_of_mem f (mem_univ p_pos)) hmem
  have hu_sq : u.1 0 ^ 2 = 1 := by simpa using TauCeti.mem_unitSphereLocus_iff.mp u.2
  change u.1 0 = 0 at hu0
  norm_num [hu0] at hu_sq

/-- Forward path-transport invariance of algebraic homotopy classes for nonsingular uniformly
retract rational varieties under
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`. -/
theorem homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational
    {n : ℕ} [NeZero n] {σ : Type*} [Finite σ] (hRSW : RelativeRegularApproxProperty)
    {Y : Set (σ → ℝ)} (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y)
    {y₀ y₁ : Y} (γ : Path y₀ y₁) {α : HomotopyGroup (Fin n) Y y₀}
    (hα : α ∈ algebraicHomotopyClassSet n Y y₀) :
    TauCeti.homotopyGroupMulEquivOfPath γ α ∈ algebraicHomotopyClassSet n Y y₁ := by
  cases nonempty_fintype σ
  obtain ⟨f, hf, hf₀, hfeq⟩ := mem_algebraicHomotopyClassSet_iff.mp hα
  let p : Ω^ (Fin n) Y y₀ := (genLoopEquivUnitSphereMap n Y y₀).symm ⟨⟨f, hf.continuous⟩, hf₀⟩
  have hp_eq : (⟦p⟧ : HomotopyGroup (Fin n) Y y₀) = α := hfeq
  let q : Ω^ (Fin n) Y y₁ := TauCeti.GenLoop.transport γ p
  have hq_eq : (⟦q⟧ : HomotopyGroup (Fin n) Y y₁) = TauCeti.homotopyGroupEquivOfPath γ ⟦p⟧ :=
    (TauCeti.homotopyGroupEquivOfPath_mk γ p).symm
  have hmul_eq : TauCeti.homotopyGroupMulEquivOfPath γ α = (⟦q⟧ : HomotopyGroup (Fin n) Y y₁) :=
    (TauCeti.homotopyGroupMulEquivOfPath_apply γ α).trans
      ((TauCeti.homotopyGroupEquivOfPath_apply γ α).symm.trans
        ((congrArg (TauCeti.homotopyGroupEquivOfPath γ) hp_eq.symm).trans hq_eq.symm))
  rw [hmul_eq]
  have hhom_pq : (toUnitSphereMap q).Homotopic ⟨f, hf.continuous⟩ := by
    have h := (homotopic_toUnitSphereMap_homotopyGroupEquivOfPath γ p q hq_eq).symm
    rwa [show toUnitSphereMap p = ⟨f, hf.continuous⟩ from
      toUnitSphereMap_genLoopEquivUnitSphereMap_symm _] at h
  obtain ⟨δ, hδ, hδ_hom⟩ := IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace
    hY.isAlgebraicSet hYns {unitSphereNorthPole n} (toUnitSphereMap q)
  obtain ⟨g', hg', hg'₀, hdist⟩ := exists_pointed_regular_approx_of_isCompact hRSW
    (TauCeti.isAlgebraicSet_unitSphereLocus n) (TauCeti.isCompact_unitSphereLocus n)
    (unitSphereNorthPole n) hY hYns (toUnitSphereMap q) (toUnitSphereMap_northPole q)
    ⟨f, hf, hhom_pq⟩ hδ
  refine (mk_mem_algebraicHomotopyClassSet_iff q).mpr ⟨g', hg', hg'₀, ?_⟩
  exact (hδ_hom ⟨g', hg'.continuous⟩ hdist fun x hx ↦
    (mem_singleton_iff.mp hx).symm ▸ (hg'₀.trans (toUnitSphereMap_northPole q).symm)).symm

/-- Two-sided invariance of `algebraicHomotopyClassSet` under path transport on a nonsingular
uniformly retract rational variety. -/
theorem homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff_of_uniformlyRetractRational
    {n : ℕ} [NeZero n] {σ : Type*} [Finite σ] (hRSW : RelativeRegularApproxProperty)
    {Y : Set (σ → ℝ)} (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y)
    {y₀ y₁ : Y} (γ : Path y₀ y₁) {α : HomotopyGroup (Fin n) Y y₀} :
    TauCeti.homotopyGroupMulEquivOfPath γ α ∈ algebraicHomotopyClassSet n Y y₁ ↔
      α ∈ algebraicHomotopyClassSet n Y y₀ := by
  refine ⟨fun h ↦ ?_,
    homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational
      hRSW hY hYns γ⟩
  have h' := homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational
    hRSW hY hYns γ.symm h
  rwa [← TauCeti.homotopyGroupMulEquivOfPath_symm, MulEquiv.symm_apply_apply] at h'

/-- Two-sided invariance of `algebraicHomotopyClassSet` under path transport on a nonsingular
retract rational variety under both Banecki preprint hypotheses. -/
theorem homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff {n : ℕ} [NeZero n]
    {σ : Type*} [Finite σ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ y₁ : Y} (γ : Path y₀ y₁) {α : HomotopyGroup (Fin n) Y y₀} :
    TauCeti.homotopyGroupMulEquivOfPath γ α ∈ algebraicHomotopyClassSet n Y y₁ ↔
      α ∈ algebraicHomotopyClassSet n Y y₀ :=
  homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff_of_uniformlyRetractRational
    hRSW (isUniformlyRetractRational_of_property hURR hY hYns) hYns γ

/-- Path transport maps `algebraicHomotopyClassSet n Y y₀` onto
`algebraicHomotopyClassSet n Y y₁`. -/
theorem image_homotopyGroupMulEquivOfPath_algebraicHomotopyClassSet {n : ℕ} [NeZero n]
    {σ : Type*} [Finite σ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ y₁ : Y} (γ : Path y₀ y₁) :
    TauCeti.homotopyGroupMulEquivOfPath γ '' algebraicHomotopyClassSet n Y y₀ =
      algebraicHomotopyClassSet n Y y₁ := by
  ext β; constructor
  · rintro ⟨α, hα, rfl⟩
    exact (homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff
      hURR hRSW hY hYns γ).mpr hα
  · intro hβ
    refine ⟨(TauCeti.homotopyGroupMulEquivOfPath γ).symm β, ?_,
      (TauCeti.homotopyGroupMulEquivOfPath γ).apply_symm_apply β⟩
    rw [← homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff hURR hRSW hY hYns γ,
      MulEquiv.apply_symm_apply]
    exact hβ

/-- **Full homotopy group basepoint independence**: on any connected nonsingular retract rational
real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`), the groups `HomotopyGroup (Fin n) Y y₀` and
`HomotopyGroup (Fin n) Y y₁` (`n ≥ 1`) are isomorphic under standard Lean axioms. -/
theorem nonempty_homotopyGroup_mulEquiv (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    {Y : Set (σ → ℝ)} (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) [ConnectedSpace Y]
    (y₀ y₁ : Y) : Nonempty (HomotopyGroup (Fin n) Y y₀ ≃* HomotopyGroup (Fin n) Y y₁) := by
  have : PathConnectedSpace Y :=
    (hYns.pathConnectedSpace_iff_connectedSpace hY.isAlgebraicSet).mpr inferInstance
  exact TauCeti.nonempty_homotopyGroupMulEquiv

/-- Canonical isomorphism between `algebraicHomotopySubgroup n hURR hRSW hY hYns y₀` and
`algebraicHomotopySubgroup n hURR hRSW hY hYns y₁` induced by a path `γ : Path y₀ y₁` in a
nonsingular retract rational real affine variety `Y`. -/
def algebraicHomotopySubgroupMulEquivOfPath (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ y₁ : Y} (γ : Path y₀ y₁) :
    algebraicHomotopySubgroup n hURR hRSW hY hYns y₀ ≃*
      algebraicHomotopySubgroup n hURR hRSW hY hYns y₁ where
  toFun α := ⟨TauCeti.homotopyGroupMulEquivOfPath γ α.1,
    (homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff hURR hRSW hY hYns γ).mpr α.2⟩
  invFun β := ⟨(TauCeti.homotopyGroupMulEquivOfPath γ).symm β.1, by
    rw [mem_algebraicHomotopySubgroup_iff,
      ← homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff hURR hRSW hY hYns γ,
      MulEquiv.apply_symm_apply]
    exact β.2⟩
  left_inv α := Subtype.ext ((TauCeti.homotopyGroupMulEquivOfPath γ).symm_apply_apply α.1)
  right_inv β := Subtype.ext ((TauCeti.homotopyGroupMulEquivOfPath γ).apply_symm_apply β.1)
  map_mul' α₁ α₂ := Subtype.ext (map_mul (TauCeti.homotopyGroupMulEquivOfPath γ) α₁.1 α₂.1)

/-- Definitional formula for the forward map of `algebraicHomotopySubgroupMulEquivOfPath`. -/
theorem algebraicHomotopySubgroupMulEquivOfPath_def (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ y₁ : Y} (γ : Path y₀ y₁)
    (α : algebraicHomotopySubgroup n hURR hRSW hY hYns y₀) :
    algebraicHomotopySubgroupMulEquivOfPath n hURR hRSW hY hYns γ α =
      ⟨TauCeti.homotopyGroupMulEquivOfPath γ α.1,
        (mem_algebraicHomotopySubgroup_iff hURR hRSW hY hYns).mpr
          ((homotopyGroupMulEquivOfPath_mem_algebraicHomotopyClassSet_iff
            hURR hRSW hY hYns γ).mpr
            ((mem_algebraicHomotopySubgroup_iff hURR hRSW hY hYns).mp α.2))⟩ :=
  Subtype.ext rfl

/-- Coercion evaluation of `algebraicHomotopySubgroupMulEquivOfPath`. -/
@[simp, grind =]
theorem coe_algebraicHomotopySubgroupMulEquivOfPath_apply (n : ℕ) [NeZero n] {σ : Type*}
    [Finite σ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ y₁ : Y} (γ : Path y₀ y₁)
    (α : algebraicHomotopySubgroup n hURR hRSW hY hYns y₀) :
    (algebraicHomotopySubgroupMulEquivOfPath n hURR hRSW hY hYns γ α :
      HomotopyGroup (Fin n) Y y₁) = TauCeti.homotopyGroupMulEquivOfPath γ α.1 := by rfl

/-- Coercion evaluation of `(algebraicHomotopySubgroupMulEquivOfPath ...).symm`. -/
@[simp, grind =]
theorem coe_algebraicHomotopySubgroupMulEquivOfPath_symm_apply (n : ℕ) [NeZero n] {σ : Type*}
    [Finite σ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) {y₀ y₁ : Y} (γ : Path y₀ y₁)
    (β : algebraicHomotopySubgroup n hURR hRSW hY hYns y₁) :
    ((algebraicHomotopySubgroupMulEquivOfPath n hURR hRSW hY hYns γ).symm β :
      HomotopyGroup (Fin n) Y y₀) = (TauCeti.homotopyGroupMulEquivOfPath γ).symm β.1 := by rfl

/-- **Basepoint independence of algebraic homotopy subgroups**: on any connected nonsingular
retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`), the algebraic homotopy subgroups at
any two points `y₀, y₁ : Y` are isomorphic for every `n ≥ 1`. -/
theorem nonempty_algebraicHomotopySubgroup_mulEquiv (n : ℕ) [NeZero n] {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) [ConnectedSpace Y] (y₀ y₁ : Y) :
    Nonempty (algebraicHomotopySubgroup n hURR hRSW hY hYns y₀ ≃*
      algebraicHomotopySubgroup n hURR hRSW hY hYns y₁) := by
  have : PathConnectedSpace Y :=
    (hYns.pathConnectedSpace_iff_connectedSpace hY.isAlgebraicSet).mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined y₀ y₁
  exact ⟨algebraicHomotopySubgroupMulEquivOfPath n hURR hRSW hY hYns γ⟩

/-- **Basepoint independence on compact nonsingular retract rational varieties**: when `Y` is
compact, connectedness holds automatically, so the algebraic homotopy subgroups at any two points
`y₀, y₁ : Y` are isomorphic without an external `[ConnectedSpace Y]` assumption. -/
theorem nonempty_algebraicHomotopySubgroup_mulEquiv_of_isCompact (n : ℕ) [NeZero n] {σ : Type*}
    [Finite σ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y) (y₀ y₁ : Y) :
    Nonempty (algebraicHomotopySubgroup n hURR hRSW hY hYns y₀ ≃*
      algebraicHomotopySubgroup n hURR hRSW hY hYns y₁) := by
  have := connectedSpace_of_isCompact_retractRational hY ⟨y₀.1, y₀.2⟩ hYcomp hYns
  exact nonempty_algebraicHomotopySubgroup_mulEquiv n hURR hRSW hY hYns y₀ y₁

end BasepointIndependence

/-! ### 4. Whitehead products and exotic algebraic sphere models -/

section WhiteheadProducts

/-- **Regular Whitehead products on arbitrary algebraic spheres for rational H-spaces**: for any
real algebraic set `S ⊆ σ → ℝ` (`[Finite σ]`) pointed-homeomorphic via `(eS, heS)` to
`(TauCeti.unitSphereLocus (p + q + 1), unitSphereNorthPole (p + q + 1))` and any nonsingular
uniformly retract rational variety `Y ⊆ τ → ℝ` (`[Finite τ]`) with rational H-space structure at
`y₀`, every Whitehead product `HomotopyGroup.whiteheadProduct p q α β` is represented along `eS` by
a pointed regular map `f_reg : S → Y`. -/
theorem exists_regular_whiteheadProduct_on_homeomorphic_sphere_of_isRationalHSpace {p q : ℕ}
    {σ τ : Type*} [Finite σ] [Finite τ] (hRSW : RelativeRegularApproxProperty)
    {S : Set (σ → ℝ)} (hS : IsAlgebraicSet ℝ S) (s₀ : S)
    (eS : S ≃ₜ TauCeti.unitSphereLocus (p + q + 1))
    (heS : eS s₀ = unitSphereNorthPole (p + q + 1)) {Y : Set (τ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y) {y₀ : Y}
    (hH : IsRationalHSpace Y y₀) (α : HomotopyGroup (Fin (p + 1)) Y y₀)
    (β : HomotopyGroup (Fin (q + 1)) Y y₀) :
    ∃ (f_reg : S → Y) (hf_reg : IsRegularMap f_reg) (hf₀ : f_reg s₀ = y₀),
      (⟦(genLoopEquivUnitSphereMap (p + q + 1) Y y₀).symm
        ⟨(⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).comp ⟨eS.symm, eS.symm.continuous⟩,
          by simpa [eS.symm_apply_eq.mpr heS.symm] using hf₀⟩⟧ :
        HomotopyGroup (Fin (p + q + 1)) Y y₀) = HomotopyGroup.whiteheadProduct p q α β ∧
      ∀ p_wh : Ω^ (Fin (p + q + 1)) Y y₀,
        (⟦p_wh⟧ : HomotopyGroup (Fin (p + q + 1)) Y y₀) =
          HomotopyGroup.whiteheadProduct p q α β →
        (⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).HomotopicRel
          ((toUnitSphereMap p_wh).comp ⟨eS, eS.continuous⟩) {s₀} := by
  have hScomp : IsCompact S := isCompact_iff_compactSpace.mpr eS.symm.compactSpace
  obtain ⟨ψ, ξ, h, hsplit, hψ₀, hξ₀, _, ⟨_, hh_wh⟩, hψ_null, hξ_null, hwh_mul⟩ :=
    exists_whitehead_split α β eS heS
  let hdisj : ∀ x : S, ψ x = y₀ ∨ ξ x = y₀ :=
    fun x ↦ (hsplit x).elim (fun hx ↦ Or.inr hx.2) (fun hx ↦ Or.inl hx.1)
  obtain ⟨A_prod, _, hA_axes, μ_cont, hL, hR, f_reg, hf_reg, hf₀, hhom_M⟩ :=
    exists_pointed_regular_homotopicRel_partialMulComp hRSW hS hScomp s₀ hY hYns hH ψ ξ hψ₀ hξ₀
      hdisj ⟨fun _ ↦ y₀, IsRegularMap.const y₀, hψ_null⟩
      ⟨fun _ ↦ y₀, IsRegularMap.const y₀, hξ_null⟩
  have hhom_h : (⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).HomotopicRel h {s₀} :=
    hhom_M.trans (hwh_mul A_prod hA_axes μ_cont hL hR).2
  let f_sph : C(TauCeti.unitSphereLocus (p + q + 1), Y) :=
    (⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).comp ⟨eS.symm, eS.symm.continuous⟩
  have hf_sph₀ : f_sph (unitSphereNorthPole (p + q + 1)) = y₀ := by
    simpa [f_sph, eS.symm_apply_eq.mpr heS.symm] using hf₀
  have hf_comp : f_sph.comp ⟨eS, eS.continuous⟩ = ⟨f_reg, hf_reg.continuous⟩ :=
    ContinuousMap.ext fun x ↦ congrArg f_reg (eS.symm_apply_apply x)
  have hh_comp : (h.comp ⟨eS.symm, eS.symm.continuous⟩).comp ⟨eS, eS.continuous⟩ = h :=
    ContinuousMap.ext fun x ↦ congrArg h (eS.symm_apply_apply x)
  have hhom_sph : f_sph.HomotopicRel (h.comp ⟨eS.symm, eS.symm.continuous⟩)
      {unitSphereNorthPole (p + q + 1)} :=
    (homotopicRel_comp_homeomorph_iff eS heS).mpr (hf_comp.symm ▸ hh_comp.symm ▸ hhom_h)
  have hclass_eq : (⟦(genLoopEquivUnitSphereMap (p + q + 1) Y y₀).symm ⟨f_sph, hf_sph₀⟩⟧ :
      HomotopyGroup (Fin (p + q + 1)) Y y₀) = HomotopyGroup.whiteheadProduct p q α β := by
    rw [← hh_wh]; refine Quotient.sound ?_
    change GenLoop.Homotopic ((genLoopEquivUnitSphereMap (p + q + 1) Y y₀).symm ⟨f_sph, hf_sph₀⟩) _
    rwa [genLoop_homotopic_iff_toUnitSphereMap_homotopicRel,
      toUnitSphereMap_genLoopEquivUnitSphereMap_symm,
      toUnitSphereMap_genLoopEquivUnitSphereMap_symm]
  refine ⟨f_reg, hf_reg, hf₀, hclass_eq, fun p_wh hp_wh ↦ ?_⟩
  have hhom_pwh : GenLoop.Homotopic
      ((genLoopEquivUnitSphereMap (p + q + 1) Y y₀).symm ⟨f_sph, hf_sph₀⟩) p_wh :=
    Quotient.exact (hclass_eq.trans hp_wh.symm)
  rw [genLoop_homotopic_iff_toUnitSphereMap_homotopicRel,
    toUnitSphereMap_genLoopEquivUnitSphereMap_symm] at hhom_pwh
  exact hf_comp ▸ (homotopicRel_comp_homeomorph_iff eS heS).mp hhom_pwh

/-- **Exotic algebraic sphere invariance for Whitehead products**: for any real affine variety
`S ⊆ σ → ℝ` (`[Finite σ]`) pointed-homeomorphic to
`(TauCeti.unitSphereLocus (p + q + 1), unitSphereNorthPole (p + q + 1))` and any nonsingular retract
rational real affine variety `Y ⊆ τ → ℝ` (`[Finite τ]`) with basepoint `y₀`, every Whitehead product
`HomotopyGroup.whiteheadProduct p q α β` admits a pointed regular representative `f_reg : S → Y`. -/
theorem exists_regular_whiteheadProduct_on_homeomorphic_sphere {p q : ℕ} {σ τ : Type*} [Finite σ]
    [Finite τ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {S : Set (σ → ℝ)} (hS : IsAlgebraicSet ℝ S)
    (s₀ : S) (eS : S ≃ₜ TauCeti.unitSphereLocus (p + q + 1))
    (heS : eS s₀ = unitSphereNorthPole (p + q + 1)) {Y : Set (τ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) (α : HomotopyGroup (Fin (p + 1)) Y y₀)
    (β : HomotopyGroup (Fin (q + 1)) Y y₀) :
    ∃ (f_reg : S → Y) (hf_reg : IsRegularMap f_reg) (hf₀ : f_reg s₀ = y₀),
      (⟦(genLoopEquivUnitSphereMap (p + q + 1) Y y₀).symm
        ⟨(⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).comp ⟨eS.symm, eS.symm.continuous⟩,
          by simpa [eS.symm_apply_eq.mpr heS.symm] using hf₀⟩⟧ :
        HomotopyGroup (Fin (p + q + 1)) Y y₀) = HomotopyGroup.whiteheadProduct p q α β ∧
      ∀ p_wh : Ω^ (Fin (p + q + 1)) Y y₀,
        (⟦p_wh⟧ : HomotopyGroup (Fin (p + q + 1)) Y y₀) =
          HomotopyGroup.whiteheadProduct p q α β →
        (⟨f_reg, hf_reg.continuous⟩ : C(S, Y)).HomotopicRel
          ((toUnitSphereMap p_wh).comp ⟨eS, eS.continuous⟩) {s₀} :=
  exists_regular_whiteheadProduct_on_homeomorphic_sphere_of_isRationalHSpace hRSW hS s₀ eS heS
    (isUniformlyRetractRational_of_property hURR hY hYns) hYns
    (isRationalHSpace_of_retractRational hURR hY hYns y₀) α β

/-- **Algebraicity of Whitehead products for uniformly retract rational varieties**: requires
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` without
`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`. -/
theorem whiteheadProduct_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational (p q : ℕ)
    {σ : Type*} [Finite σ] (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) (α : HomotopyGroup (Fin (p + 1)) Y y₀)
    (β : HomotopyGroup (Fin (q + 1)) Y y₀) :
    HomotopyGroup.whiteheadProduct p q α β ∈ algebraicHomotopyClassSet (p + q + 1) Y y₀ := by
  obtain ⟨f_reg, hf_reg, hf₀, hclass, _⟩ :=
    exists_regular_whiteheadProduct_on_homeomorphic_sphere_of_isRationalHSpace hRSW
      (TauCeti.isAlgebraicSet_unitSphereLocus (p + q + 1)) (unitSphereNorthPole (p + q + 1))
      (Homeomorph.refl _) rfl hY hYns (isRationalHSpace_of_uniformlyRetractRational hY hYirr y₀) α β
  refine mem_algebraicHomotopyClassSet_iff.mpr ⟨f_reg, hf_reg, hf₀, ?_⟩
  rwa [show (⟨(⟨f_reg, hf_reg.continuous⟩ : C(_, Y)).comp
        ⟨(Homeomorph.refl _).symm, (Homeomorph.refl _).symm.continuous⟩, hf₀⟩ :
      {k : C(TauCeti.unitSphereLocus (p + q + 1), Y) //
        k (unitSphereNorthPole (p + q + 1)) = y₀}) = ⟨⟨f_reg, hf_reg.continuous⟩, hf₀⟩ from
    Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)] at hclass

/-- **Algebraicity of all Whitehead products**: for any nonsingular retract rational real affine
variety `Y ⊆ σ → ℝ` (`[Finite σ]`), basepoint `y₀ : Y`, and classes
`α : HomotopyGroup (Fin (p + 1)) Y y₀` and `β : HomotopyGroup (Fin (q + 1)) Y y₀`, their Whitehead
product belongs to `algebraicHomotopyClassSet (p + q + 1) Y y₀`. -/
theorem whiteheadProduct_mem_algebraicHomotopyClassSet (p q : ℕ) {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) (α : HomotopyGroup (Fin (p + 1)) Y y₀)
    (β : HomotopyGroup (Fin (q + 1)) Y y₀) :
    HomotopyGroup.whiteheadProduct p q α β ∈ algebraicHomotopyClassSet (p + q + 1) Y y₀ :=
  whiteheadProduct_mem_algebraicHomotopyClassSet_of_uniformlyRetractRational p q hRSW
    (isUniformlyRetractRational_of_property hURR hY hYns)
    (hY.isZariskiIrreducible ⟨y₀.1, y₀.2⟩) hYns y₀ α β

/-- Subgroup-membership form of `whiteheadProduct_mem_algebraicHomotopyClassSet`. -/
theorem whiteheadProduct_mem_algebraicHomotopySubgroup (p q : ℕ) {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) (α : HomotopyGroup (Fin (p + 1)) Y y₀)
    (β : HomotopyGroup (Fin (q + 1)) Y y₀) :
    HomotopyGroup.whiteheadProduct p q α β ∈
      algebraicHomotopySubgroup (p + q + 1) hURR hRSW hY hYns y₀ :=
  whiteheadProduct_mem_algebraicHomotopyClassSet p q hURR hRSW hY hYns y₀ α β

/-- Positive-degree `(n, m ≥ 1)` indexing of `whiteheadProduct_mem_algebraicHomotopyClassSet`: for
any `n, m ≥ 1`, `α : HomotopyGroup (Fin n) Y y₀`, and `β : HomotopyGroup (Fin m) Y y₀`, their
Whitehead product in `HomotopyGroup (Fin (n + m - 1)) Y y₀` belongs to
`algebraicHomotopyClassSet (n + m - 1) Y y₀`. -/
theorem whiteheadProduct_mem_algebraicHomotopyClassSet_of_one_le (n m : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) {σ : Type*} [Finite σ] (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty) {Y : Set (σ → ℝ)} (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) (α : HomotopyGroup (Fin n) Y y₀)
    (β : HomotopyGroup (Fin m) Y y₀) :
    have : NeZero (n + m - 1) := ⟨by omega⟩
    let hn_eq : n = (n - 1) + 1 := by omega
    let hm_eq : m = (m - 1) + 1 := by omega
    let hnm_eq : (n - 1) + (m - 1) + 1 = n + m - 1 := by omega
    (hnm_eq ▸ HomotopyGroup.whiteheadProduct (n - 1) (m - 1) (hn_eq ▸ α) (hm_eq ▸ β)) ∈
      algebraicHomotopyClassSet (n + m - 1) Y y₀ := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn; obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have haux : ∀ (k : ℕ) (inst : NeZero k) (hk : p + q + 1 = k)
      (hp : p + 1 = p + 1) (hq : q + 1 = q + 1),
      (hk ▸ HomotopyGroup.whiteheadProduct p q (hp ▸ α) (hq ▸ β)) ∈
        @algebraicHomotopyClassSet k inst _ Y y₀ := by
    rintro k inst rfl hp hq; cases hp; cases hq
    convert whiteheadProduct_mem_algebraicHomotopyClassSet p q hURR hRSW hY hYns y₀ α β
  exact haux ((p + 1) + (q + 1) - 1) ⟨by omega⟩ (by omega) rfl rfl

end WhiteheadProducts

end Papers.arxiv_2505_11203
