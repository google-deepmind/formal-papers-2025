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
public import PaperLib.Geometry.RetractRational.ApproximationPillars
public import PaperLib.Geometry.RetractRational.CurveIndeterminacy
public import PaperLib.Geometry.RetractRational.TubularRetraction
public import Papers.arxiv_2505_11203.RationalHSpace

/-!
# Regular Approximation on Curves and Algebraic Fundamental Groups

Formalization of Theorem 1.7 (`\label{thm_curves}`, proved in Section 3) and Corollary 1.8 on
algebraic classes in the fundamental group of a nonsingular retract rational real affine
variety, from Juliusz Banecki, *Homotopy properties of regular mappings into real retract
rational varieties* (`arXiv:2505.11203v1`, `v1.1.tex`), proved under standard Lean axioms
together with the allowlisted published megatheorem
`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution` (Hironaka 1964,
*Ann. of Math.* (2) 79; used through the proved real-algebraic consequences
`MvPolynomial.hironaka_realSmoothCompactification` and
`MvPolynomial.hironaka_realRegularMapResolution`). The Bochnak–Kucharz rational curve approximation
theorem (`MvPolynomial.bochnakKucharz_rationalCurveApprox`) is proved under standard Lean axioms.

Theorem 1.7 is completely independent of the external preprint hypotheses
`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` and
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`. Corollary 1.8 combines
Theorem 1.7 with Theorem 1.3 (`Papers.arxiv_2505_11203.relative_regular_approximation`) and
therefore carries explicit `UniformRetractRationalProperty` and `RelativeRegularApproxProperty`
binders (paired with a `UniformRetractRationalProperty`-free variant for uniformly retract rational
targets).

## Main declarations

- `Papers.arxiv_2505_11203.exists_regular_curve_approx`,
  `Papers.arxiv_2505_11203.mem_closure_regularMap_curve`,
  `Papers.arxiv_2505_11203.exists_regular_curve_homotopic`,
  `Papers.arxiv_2505_11203.mem_closure_regularMap_curve_of_isCompact_of_kucharzConjecture`
- `Papers.arxiv_2505_11203.mem_algebraicHomotopyClassSet_one_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.algebraicHomotopyClassSet_one_eq_univ_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.mem_algebraicHomotopyClassSet_one`,
  `Papers.arxiv_2505_11203.algebraicHomotopyClassSet_one_eq_univ`
- `Papers.arxiv_2505_11203.nontrivial_homotopyGroup_one_unitSphereLocus_one`,
  `Papers.arxiv_2505_11203.unitSphereFoldMap`,
  `Papers.arxiv_2505_11203.not_isRegularMap_unitSphereFoldMap`,
  `Papers.arxiv_2505_11203.unitSphereFoldMap_mem_closure_regularMap`,
  `Papers.arxiv_2505_11203.joint_nonvacuity_curveApprox_unitSphereLocus`,
  `Papers.arxiv_2505_11203.sharpness_retractRational_curveApprox_twoOvalQuartic`

## Source correspondence

Structured against Banecki, `arXiv:2505.11203v1` (`v1.1.tex`):
- Thm 1.7 (`\label{thm_curves}`, `v1.1.tex:144-146`, proved at `v1.1.tex:305-313`):
  `Papers.arxiv_2505_11203.exists_regular_curve_approx`,
  `Papers.arxiv_2505_11203.mem_closure_regularMap_curve`,
  `Papers.arxiv_2505_11203.exists_regular_curve_homotopic`.
- Discussion after Thm 1.7 (`v1.1.tex:149-151`, Kucharz's rational-connectedness question):
  `Papers.arxiv_2505_11203.mem_closure_regularMap_curve_of_isCompact_of_kucharzConjecture`.
- Cor 1.8 (`v1.1.tex:153-158`, $\pi_1^{\mathrm{alg}}(Y, y_0) = \pi_1(Y, y_0)$):
  `Papers.arxiv_2505_11203.mem_algebraicHomotopyClassSet_one`,
  `Papers.arxiv_2505_11203.algebraicHomotopyClassSet_one_eq_univ`,
  `Papers.arxiv_2505_11203.mem_algebraicHomotopyClassSet_one_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.algebraicHomotopyClassSet_one_eq_univ_of_uniformlyRetractRational`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_11203

open MvPolynomial Metric PaperLib.Geometry.RetractRational Set Topology Topology.Homotopy

/-! ### 1. Compactification margin, clopen component perturbation, and analytic curve lifting -/

section CompactificationAndPerturbation

private lemma exists_uniform_ball_subset_open {α : Type*} [PseudoMetricSpace α]
    {K W_amb : Set α} (hK : IsCompact K) (hW : IsOpen W_amb) (hKW : K ⊆ W_amb) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ z : α, dist z y < δ → z ∈ W_amb := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, one_pos, fun _ hy ↦ hy.elim⟩
  choose r hr_pos hr_sub using fun y : K ↦ Metric.isOpen_iff.mp hW y.1 (hKW y.2)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : K ↦ Subtype.val ⁻¹' Metric.ball y.1 (r y / 2))
    (fun y ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos (hr_pos y))⟩)
  have hs_ne : s.Nonempty :=
    let ⟨i, hi_s, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (⟨y₀, hy₀⟩ : K))); ⟨i, hi_s⟩
  let halfR : K → ℝ := fun i ↦ r i / 2
  let δ : ℝ := (s.image halfR).min' (hs_ne.image halfR)
  have hδ_pos : 0 < δ := by
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs_ne.image halfR))
    exact lt_of_lt_of_eq (half_pos (hr_pos i)) hi_eq
  refine ⟨δ, hδ_pos, fun y hy z hzy ↦ ?_⟩
  obtain ⟨i, hi_s, hy_i⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (⟨y, hy⟩ : K)))
  have hδ_le : δ ≤ r i / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem halfR hi_s)
  refine hr_sub i (Metric.mem_ball.mpr ?_)
  have hyi : dist y i.1 < r i / 2 := Metric.mem_ball.mp hy_i
  have htri := dist_triangle z y i.1; linarith

private lemma exists_open_compactification_margin
    {σ τ : Type*} [Fintype τ] {m : ℕ}
    {X : Set (σ → ℝ)} (hXne : X.Nonempty) (hXcomp : IsCompact X)
    {Y : Set (τ → ℝ)} {Ybar U_Y : Set (Fin m → ℝ)}
    (hYbar_comp : IsCompact Ybar) (hUY_open : IsZariskiOpenIn U_Y Ybar)
    {ι_Y : Y → U_Y} {ι_inv : U_Y → Y}
    (hι_reg : IsRegularMap ι_Y) (hι_inv_reg : IsRegularMap ι_inv) (hleft : ι_inv ∘ ι_Y = id)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    let f₀ : C(X, Ybar) :=
      ⟨fun x ↦ Set.inclusion hUY_open.subset (ι_Y (f x)),
        (continuous_inclusion hUY_open.subset).comp (hι_reg.continuous.comp f.continuous)⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ f_hat : X → Ybar,
      (∀ x : X, dist (f_hat x) (f₀ x) < δ) →
        ∃ hf_UY : ∀ x : X, (f_hat x).1 ∈ U_Y,
          ∀ x : X, dist (ι_inv ⟨(f_hat x).1, hf_UY x⟩) (f x) < ε := by
  classical
  intro f₀
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  have : CompactSpace Ybar := isCompact_iff_compactSpace.mp hYbar_comp
  choose rx hrx_pos hrx_sub using fun x : X ↦
    Metric.isOpen_iff.mp hUY_open.isOpen_preimage_val (f₀ x) (ι_Y (f x)).2
  have hrx_closed : ∀ x : X, Metric.closedBall (f₀ x) (rx x / 2) ⊆ Subtype.val ⁻¹' U_Y :=
    fun x _ hy ↦ hrx_sub x (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self (hrx_pos x))))
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun i : X ↦ f₀ ⁻¹' Metric.ball (f₀ i) (rx i / 4))
    (fun i ↦ Metric.isOpen_ball.preimage f₀.continuous)
    (fun i _ ↦ mem_iUnion.mpr ⟨i, Metric.mem_ball_self (by linarith [hrx_pos i])⟩)
  obtain ⟨x₀, hx₀⟩ := hXne
  have hs_ne : s.Nonempty :=
    let ⟨i, hi_s, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ ⟨x₀, hx₀⟩)); ⟨i, hi_s⟩
  let qtrRx : X → ℝ := fun i ↦ rx i / 4
  let δ₁ : ℝ := (s.image qtrRx).min' (hs_ne.image qtrRx)
  have hδ₁_pos : 0 < δ₁ := by
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs_ne.image qtrRx))
    exact lt_of_lt_of_eq (div_pos (hrx_pos i) four_pos) hi_eq
  let L : Set Ybar := ⋃ i ∈ s, Metric.closedBall (f₀ i) (rx i / 2)
  have hL_closed : IsClosed L :=
    s.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL_closed.isCompact
  have hL_O : L ⊆ Subtype.val ⁻¹' U_Y := iUnion₂_subset fun i _ ↦ hrx_closed i
  have hmem_L : ∀ (x : X) (y : Ybar), dist y (f₀ x) < δ₁ → y ∈ L := fun x y hy ↦ by
    obtain ⟨i, hi_s, hx_i⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
    have hδ₁_le : δ₁ ≤ rx i / 4 := Finset.min'_le _ _ (Finset.mem_image_of_mem qtrRx hi_s)
    refine mem_biUnion hi_s (Metric.mem_closedBall.mpr ?_)
    have hxi : dist (f₀ x) (f₀ i) < rx i / 4 := Metric.mem_ball.mp hx_i
    have htri := dist_triangle y (f₀ x) (f₀ i)
    linarith
  let ψ_L : L → Y := fun y ↦ ι_inv ⟨y.1.1, hL_O y.2⟩
  have hψ_cont : Continuous ψ_L := hι_inv_reg.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_uc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hψ_cont) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun f_hat hf_hat ↦ ?_⟩
  have hf_L : ∀ x : X, f_hat x ∈ L :=
    fun x ↦ hmem_L x (f_hat x) ((hf_hat x).trans_le (min_le_left _ _))
  have hf₀_L : ∀ x : X, f₀ x ∈ L := fun x ↦ hmem_L x (f₀ x) (by simpa using hδ₁_pos)
  refine ⟨fun x ↦ hL_O (hf_L x), fun x ↦ ?_⟩
  have huc := hδ₂_uc (a := ⟨f_hat x, hf_L x⟩) (b := ⟨f₀ x, hf₀_L x⟩)
    ((hf_hat x).trans_le (min_le_right _ _))
  have hψ_f₀ : ψ_L ⟨f₀ x, hf₀_L x⟩ = f x := congrFun hleft (f x)
  rwa [hψ_f₀] at huc

private lemma exists_clopen_component_perturbation_into_open
    {σ : Type*} [Finite σ] {m : ℕ}
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXne : X.Nonempty)
    (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    {Ybar U : Set (Fin m → ℝ)} (hYalg : IsAlgebraicSet ℝ Ybar)
    (hYirr : IsZariskiIrreducible Ybar) (hYcomp : IsCompact Ybar) (hYns : IsNonsingular ℝ Ybar)
    (hU_open : IsZariskiOpenIn U Ybar) (hU_ne : U.Nonempty)
    (f₀ : C(X, Ybar)) {η : ℝ} (hη : 0 < η) :
    ∃ (f₁ : C(X, Ybar)) (reps : Finset X),
      reps.Nonempty ∧
      (∀ x : X, ∃ q ∈ reps, connectedComponent q = connectedComponent x) ∧
      (∀ q ∈ reps, (f₁ q).1 ∈ U) ∧ ∀ x : X, dist (f₁ x) (f₀ x) < η := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  have : LocallyConnectedSpace X := IsNonsingular.locallyConnectedSpace hX hXns
  obtain ⟨W_tube, πY, hW_open, hYW, hπY_an, hπY_mem, hπY_id⟩ :=
    IsNonsingular.exists_analytic_tubular_retraction hYalg hYns hYcomp Subset.rfl
  obtain ⟨δ₀, hδ₀_pos, hδ₀_tube⟩ := exists_uniform_ball_subset_open hYcomp hW_open hYW
  let r : ℝ := δ₀ / 2
  have hr_pos : 0 < r := half_pos hδ₀_pos
  let T : Set (Fin m → ℝ) :=
    (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2) '' (Ybar ×ˢ Metric.closedBall 0 r)
  have hT_comp : IsCompact T :=
    (hYcomp.prod (ProperSpace.isCompact_closedBall (0 : Fin m → ℝ) r)).image
      (continuous_fst.add continuous_snd)
  have hT_W : T ⊆ W_tube := by
    rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
    refine hδ₀_tube y hy (y + v) ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hv).trans_lt (half_lt_self hδ₀_pos)
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT_comp
  have hπT_cont : Continuous (fun z : T ↦ πY z.1) :=
    (hπY_an.continuousOn.mono hT_W).comp_continuous continuous_subtype_val fun z ↦ z.2
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hπT_cont) η hη
  let η_vec : ℝ := min r η_uc
  have hη_vec_pos : 0 < η_vec := lt_min hr_pos hη_uc_pos
  have hU_dense : Dense (Subtype.val ⁻¹' U : Set Ybar) :=
    IsNonsingular.dense_of_isZariskiOpenIn hYalg hYirr hYns hU_open hU_ne
  let compRep : Set X → X :=
    fun C ↦ if hC : C.Nonempty then hC.some else ⟨hXne.some, hXne.some_mem⟩
  have hcompRep_mem : ∀ x : X, compRep (connectedComponent x) ∈ connectedComponent x :=
    fun x ↦ by
      have hne : (connectedComponent x).Nonempty := ⟨x, mem_connectedComponent⟩
      simp only [compRep, hne, ↓reduceDIte]; exact hne.some_mem
  have hcompRep_cc : ∀ x : X,
      connectedComponent (compRep (connectedComponent x)) = connectedComponent x :=
    fun x ↦ (connectedComponent_eq (hcompRep_mem x)).symm
  choose u_near hu_near_ball hu_near_U using fun q : X ↦
    Metric.dense_iff.mp hU_dense (f₀ q) η_vec hη_vec_pos
  let shiftOf : X → (Fin m → ℝ) := fun x ↦
    let q := compRep (connectedComponent x); (u_near q).1 - (f₀ q).1
  have hshift_cont : Continuous shiftOf := by
    rw [continuous_iff_continuousAt]; intro x
    refine Filter.EventuallyEq.continuousAt (y := shiftOf x) ?_
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy
    simp only [shiftOf, connectedComponent_eq hy]
  have hshift_norm : ∀ x : X, ‖shiftOf x‖ < η_vec := fun x ↦ by
    change ‖(u_near (compRep (connectedComponent x))).1 -
      (f₀ (compRep (connectedComponent x))).1‖ < η_vec
    rw [← dist_eq_norm, ← Subtype.dist_eq]
    exact Metric.mem_ball.mp (hu_near_ball _)
  have hadd_T : ∀ x : X, (f₀ x).1 + shiftOf x ∈ T := fun x ↦
    ⟨((f₀ x).1, shiftOf x),
      ⟨(f₀ x).2, mem_closedBall_zero_iff.mpr ((hshift_norm x).le.trans (min_le_left _ _))⟩, rfl⟩
  have hf₀_T : ∀ x : X, (f₀ x).1 ∈ T := fun x ↦
    ⟨((f₀ x).1, 0), ⟨(f₀ x).2, mem_closedBall_zero_iff.mpr (by simpa using hr_pos.le)⟩,
      add_zero _⟩
  have hraw_cont : Continuous (fun x : X ↦ (f₀ x).1 + shiftOf x) :=
    (continuous_subtype_val.comp f₀.continuous).add hshift_cont
  let f₁ : C(X, Ybar) :=
    ⟨fun x ↦ ⟨πY ((f₀ x).1 + shiftOf x), hπY_mem _ (hT_W (hadd_T x))⟩,
      Continuous.subtype_mk
        (hπY_an.continuousOn.comp_continuous hraw_cont fun x ↦ hT_W (hadd_T x)) _⟩
  obtain ⟨s₀, hs₀_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ connectedComponent c) (fun _ ↦ isOpen_connectedComponent)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  let reps : Finset X := s₀.image fun c ↦ compRep (connectedComponent c)
  obtain ⟨x₀, hx₀⟩ := hXne
  have hreps_ne : reps.Nonempty := by
    obtain ⟨c, hc_s₀, _⟩ := mem_iUnion₂.mp (hs₀_cov (mem_univ ⟨x₀, hx₀⟩))
    exact ⟨compRep (connectedComponent c), Finset.mem_image_of_mem _ hc_s₀⟩
  refine ⟨f₁, reps, hreps_ne, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨c, hc_s₀, hxc⟩ := mem_iUnion₂.mp (hs₀_cov (mem_univ x))
    exact ⟨compRep (connectedComponent c), Finset.mem_image_of_mem _ hc_s₀,
      (hcompRep_cc c).trans (connectedComponent_eq hxc)⟩
  · intro q hq
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    let q₀ := compRep (connectedComponent c)
    have hq₀_id : compRep (connectedComponent q₀) = q₀ := by simp only [q₀, hcompRep_cc c]
    have hsum_eq : (f₀ q₀).1 + shiftOf q₀ = (u_near q₀).1 := by
      simp only [shiftOf, hq₀_id, add_sub_cancel]
    change πY ((f₀ q₀).1 + shiftOf q₀) ∈ U
    rw [hsum_eq, hπY_id (u_near q₀).1 ⟨hYW (u_near q₀).2, (u_near q₀).2⟩]
    exact hu_near_U q₀
  · intro x
    have hlt_uc : dist (⟨(f₀ x).1 + shiftOf x, hadd_T x⟩ : T) ⟨(f₀ x).1, hf₀_T x⟩ < η_uc := by
      change dist ((f₀ x).1 + shiftOf x) (f₀ x).1 < η_uc
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (hshift_norm x).trans_le (min_le_right _ _)
    have hdist := hη_uc (a := ⟨(f₀ x).1 + shiftOf x, hadd_T x⟩)
      (b := ⟨(f₀ x).1, hf₀_T x⟩) hlt_uc
    have hid_x : πY (f₀ x).1 = (f₀ x).1 := hπY_id (f₀ x).1 ⟨hYW (f₀ x).2, (f₀ x).2⟩
    change dist (πY ((f₀ x).1 + shiftOf x)) (f₀ x).1 < η
    simpa [hid_x] using hdist

private lemma exists_analytic_curve_approx_meeting_open
    {σ : Type*} [Fintype σ] {m : ℕ}
    {X : Set (σ → ℝ)} (hXcomp : IsCompact X)
    {Ybar U : Set (Fin m → ℝ)} (hYalg : IsAlgebraicSet ℝ Ybar)
    (hYcomp : IsCompact Ybar) (hYns : IsNonsingular ℝ Ybar)
    (hU_open : IsZariskiOpenIn U Ybar)
    (f₁ : C(X, Ybar)) {reps : Finset X} (hreps_ne : reps.Nonempty)
    (hreps_cov : ∀ x : X, ∃ q ∈ reps, connectedComponent q = connectedComponent x)
    (hreps_U : ∀ q ∈ reps, (f₁ q).1 ∈ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ (W_X : Set (σ → ℝ)) (h : (σ → ℝ) → (Fin m → ℝ)),
      IsOpen W_X ∧ X ⊆ W_X ∧ AnalyticOnNhd ℝ h W_X ∧
      (∀ w ∈ W_X, h w ∈ Ybar) ∧
      (∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.1 ∈ U) ∧
      ∀ x : X, dist (h x.1) (f₁ x).1 < η := by
  classical
  let O_U : Set Ybar := Subtype.val ⁻¹' U
  have hOU_open : IsOpen O_U := hU_open.isOpen_preimage_val
  choose rU hrU_pos hrU_sub using fun q : {q : X // q ∈ reps} ↦
    Metric.isOpen_iff.mp hOU_open (f₁ q.1) (hreps_U q.1 q.2)
  have hsub_ne : (Finset.univ : Finset {q : X // q ∈ reps}).Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hreps_ne; exact ⟨⟨q₀, hq₀⟩, Finset.mem_univ _⟩
  set η_an : ℝ := min η ((Finset.univ.image rU).min' (hsub_ne.image rU))
  have hη_an_pos : 0 < η_an := by
    refine lt_min hη ?_
    obtain ⟨q, _, hq_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hsub_ne.image rU))
    rw [← hq_eq]; exact hrU_pos q
  obtain ⟨W_X, h, hWX_open, hXW, hh_an, hh_mem, hh_dist⟩ :=
    IsNonsingular.exists_analyticOnNhd_approx hXcomp hYalg hYcomp hYns f₁ hη_an_pos
  refine ⟨W_X, h, hWX_open, hXW, hh_an, hh_mem, ?_,
    fun x ↦ (hh_dist x).trans_le (min_le_left _ _)⟩
  intro x
  obtain ⟨q, hq_reps, hq_cc⟩ := hreps_cov x
  have hη_le_q : η_an ≤ rU ⟨q, hq_reps⟩ := (min_le_right _ _).trans
    (Finset.min'_le _ _ (Finset.mem_image_of_mem rU (Finset.mem_univ ⟨q, hq_reps⟩)))
  have hhq_ball : (⟨h q.1, hh_mem q.1 (hXW q.2)⟩ : Ybar) ∈
      Metric.ball (f₁ q) (rU ⟨q, hq_reps⟩) :=
    Metric.mem_ball.mpr ((hh_dist q).trans_le hη_le_q)
  exact ⟨q, hq_cc, hrU_sub ⟨q, hq_reps⟩ hhq_ball⟩

end CompactificationAndPerturbation

/-! ### 2. Regular approximation of maps from nonsingular compact curves -/

section CurveApproximationTheorem

private lemma exists_regular_curve_approx_of_isCompact_fin
    {σ : Type*} [Finite σ] {m : ℕ}
    {X : Set (σ → ℝ)} {Ybar : Set (Fin m → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXne : X.Nonempty) (hXcomp : IsCompact X)
    (hXns : IsNonsingular ℝ X) (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYbar : IsRetractRational Ybar) (hYcomp : IsCompact Ybar) (hYns : IsNonsingular ℝ Ybar)
    (f₀ : C(X, Ybar)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f_hat : X → Ybar, IsRegularMap f_hat ∧ ∀ x : X, dist (f_hat x) (f₀ x) < δ := by
  cases nonempty_fintype σ
  obtain ⟨x₀, hx₀⟩ := hXne
  have hYne : Ybar.Nonempty := ⟨(f₀ ⟨x₀, hx₀⟩).1, (f₀ ⟨x₀, hx₀⟩).2⟩
  have hYalg : IsAlgebraicSet ℝ Ybar := hYbar.isAlgebraicSet
  have hYirr : IsZariskiIrreducible Ybar := hYbar.isZariskiIrreducible hYne
  obtain ⟨_, n, U, V, i, r, hU_open, hU_dense, hV_open, hi_reg, hr_reg, hri⟩ :=
    isRetractRational_iff.mp hYbar
  obtain ⟨u₀, hu₀⟩ := hU_dense.nonempty_iff.mpr hYne
  have hV_ne : V.Nonempty := ⟨(i ⟨u₀, hu₀⟩).1, (i ⟨u₀, hu₀⟩).2⟩
  let r' : V → Ybar := Set.inclusion hU_open.subset ∘ r
  obtain ⟨ρ_dim, Z, W_Z, hWZ_open, φ, _, R, hZ_rat, hZ_comp, hZ_ns, _, hφ_reg, _, _, _,
      hR_reg, hR_comm⟩ :=
    hironaka_exists_rational_compactification_extension hV_open hV_ne hYalg hYcomp hYns
      (hr_reg.comp_inclusion hU_open.subset)
  let ψ : U → Z := Set.inclusion hWZ_open.subset ∘ φ ∘ i
  have hψ_reg : IsRegularMap ψ := (hφ_reg.comp hi_reg).comp_inclusion hWZ_open.subset
  have hR_ψ : ∀ u : U, R (ψ u) = Set.inclusion hU_open.subset u := fun u ↦ by
    change R (Set.inclusion hWZ_open.subset (φ (i u))) = Set.inclusion hU_open.subset u
    rw [hR_comm (i u)]
    exact congrArg (Set.inclusion hU_open.subset) (congrFun hri u)
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨f₁, reps, hreps_ne, hreps_cov, hreps_U, hf₁_dist⟩ :=
    exists_clopen_component_perturbation_into_open
      hX ⟨x₀, hx₀⟩ hXcomp hXns hYalg hYirr hYcomp hYns hU_open ⟨u₀, hu₀⟩ f₀ hδ3
  obtain ⟨W_X, h, hWX_open, hXW, hh_an, hh_mem, hmeet, hh_dist⟩ :=
    exists_analytic_curve_approx_meeting_open
      hXcomp hYalg hYcomp hYns hU_open f₁ hreps_ne hreps_cov hreps_U hδ3
  have hh_Ybar : ∀ x : X, h x.1 ∈ Ybar := fun x ↦ hh_mem x.1 (hXW x.2)
  obtain ⟨hUX_dense, _, g, hg_eq, -⟩ :=
    existsUnique_continuous_extension_regular_comp_analytic_curve
      hX hXcomp hXns hXdim hYalg hU_open hZ_rat.isAlgebraicSet hZ_comp hψ_reg
      hWX_open hXW hh_an hh_Ybar hmeet
  let h_map : X → Ybar := fun x ↦ ⟨h x.1, hh_Ybar x⟩
  have hh_map_cont : Continuous h_map := Continuous.subtype_mk
    (hh_an.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hXW x.2) _
  have hRg_on_U : Set.EqOn (R ∘ g) h_map {x : X | h x.1 ∈ U} := fun x hxU ↦ by
    change R (g x) = h_map x; rw [hg_eq x hxU, hR_ψ ⟨h x.1, hxU⟩]
  have hRg_all : ∀ x : X, R (g x) = h_map x := fun x ↦
    (hRg_on_U.closure (hR_reg.continuous.comp g.continuous) hh_map_cont) (hUX_dense x)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_comp
  obtain ⟨η_Z, hη_Z_pos, hη_Z_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hR_reg.continuous) (δ / 3) hδ3
  obtain ⟨g', hg'_reg, hg'_dist⟩ :=
    bochnakKucharz_rationalCurveApprox hX hXcomp hXns hXdim hZ_rat hZ_comp hZ_ns g hη_Z_pos
  refine ⟨R ∘ g', hR_reg.comp hg'_reg, fun x ↦ ?_⟩
  have hd₁ : dist (R (g' x)) (h_map x) < δ / 3 := by
    rw [← hRg_all x]; exact hη_Z_uc (hg'_dist x)
  have hd₂ : dist (h_map x) (f₁ x) < δ / 3 := hh_dist x
  have hd₃ : dist (f₁ x) (f₀ x) < δ / 3 := hf₁_dist x
  have htri₁ := dist_triangle (R (g' x)) (h_map x) (f₁ x)
  have htri₂ := dist_triangle (R (g' x)) (f₁ x) (f₀ x)
  change dist (R (g' x)) (f₀ x) < δ
  linarith

/-- **Uniform regular approximation of continuous maps from nonsingular compact curves into
nonsingular retract rational varieties**: let `X ⊆ σ → ℝ` be a nonsingular compact real affine
curve (`localKrullDim ℝ X x ≤ 1` at every `x : X`), and let `Y ⊆ τ → ℝ` be a nonsingular retract
rational real affine variety. Every continuous map `f : C(X, Y)` can be uniformly
`ε`-approximated on `X` by regular maps `f' : X → Y`, without assuming any external preprint
hypotheses. -/
theorem exists_regular_curve_approx
    {σ τ : Type*} [Finite σ] [Fintype τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : X → Y, IsRegularMap f' ∧ ∀ x : X, dist (f' x) (f x) < ε := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨f, isRegularMap_iff.mpr fun j ↦ isRegularFunction_iff_exists_eval_div.mpr
      ⟨0, 1, fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩, fun x ↦ x.2.elim⟩
  have hYne : Y.Nonempty := ⟨(f ⟨x₀, hx₀⟩).1, (f ⟨x₀, hx₀⟩).2⟩
  obtain ⟨m, Ybar, U_Y, hYbar_rr, hYbar_comp, hYbar_ns, _, hUY_open, _, hiso⟩ :=
    hY.exists_compact_nonsingular_compactification hYne hYns
  obtain ⟨ι_Y, ι_inv, hι_reg, hι_inv_reg, hleft, -⟩ := areBiregularlyIsomorphic_iff.mp hiso
  obtain ⟨δ, hδ_pos, hmargin⟩ :=
    exists_open_compactification_margin ⟨x₀, hx₀⟩ hXcomp hYbar_comp hUY_open
      hι_reg hι_inv_reg hleft f hε
  let f₀ : C(X, Ybar) :=
    ⟨fun x ↦ Set.inclusion hUY_open.subset (ι_Y (f x)),
      (continuous_inclusion hUY_open.subset).comp (hι_reg.continuous.comp f.continuous)⟩
  obtain ⟨f_hat, hf_hat_reg, hf_hat_dist⟩ :=
    exists_regular_curve_approx_of_isCompact_fin
      hX ⟨x₀, hx₀⟩ hXcomp hXns hXdim hYbar_rr hYbar_comp hYbar_ns f₀ hδ_pos
  obtain ⟨hf_UY, hf_eps⟩ := hmargin f_hat hf_hat_dist
  exact ⟨fun x ↦ ι_inv ⟨(f_hat x).1, hf_UY x⟩,
    hι_inv_reg.comp (hf_hat_reg.codRestrict hf_UY), hf_eps⟩

/-- **Compact-open regular approximation of continuous maps from nonsingular compact curves into
nonsingular retract rational varieties**: every continuous map `f : C(X, Y)` from a nonsingular
compact real affine curve `X` (`localKrullDim ℝ X x ≤ 1` everywhere) into a nonsingular retract
rational real affine variety `Y` belongs to the compact-open closure of the set of regular maps
`X → Y`. -/
theorem mem_closure_regularMap_curve
    {σ τ : Type*} [Finite σ] [Finite τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f'} := by
  cases nonempty_fintype τ
  exact (mem_closure_regularMap_iff_of_isCompact hXcomp).mpr fun _ hε ↦
    exists_regular_curve_approx hX hXcomp hXns hXdim hY hYns f hε

/-- Every continuous map `f : C(X, Y)` from a nonsingular compact real affine curve `X` into a
nonsingular retract rational real affine variety `Y` is freely homotopic to a regular map
`f' : X → Y`. -/
theorem exists_regular_curve_homotopic
    {σ τ : Type*} [Finite σ] [Finite τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) :
    ∃ (f' : X → Y) (hf' : IsRegularMap f'), f.Homotopic ⟨f', hf'.continuous⟩ := by
  cases nonempty_fintype τ
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  obtain ⟨δ, hδ_pos, hhom⟩ :=
    IsNonsingular.exists_dist_lt_homotopic_of_compactSpace hY.isAlgebraicSet hYns f
  obtain ⟨f', hf'_reg, hf'_dist⟩ :=
    exists_regular_curve_approx hX hXcomp hXns hXdim hY hYns f hδ_pos
  exact ⟨f', hf'_reg, hhom ⟨f', hf'_reg.continuous⟩ hf'_dist⟩

/-- Conditional implication from Kucharz's rational-connectedness curve approximation conjecture
(`PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`) to regular curve
approximation into compact nonsingular retract rational varieties under standard Lean axioms
alone. -/
theorem mem_closure_regularMap_curve_of_isCompact_of_kucharzConjecture
    {σ τ : Type*} [Finite σ] [Finite τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture)
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hY : IsRetractRational Y) (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f'} :=
  kucharz_mem_closure_regularMap_retractRational_of_isCompact_of_conjecture
    hKuch hX hXcomp hXns hXdim hY hYcomp hYns f

end CurveApproximationTheorem

/-! ### 3. Algebraic homotopy classes in the fundamental group -/

section FundamentalGroupAlgebraicity

/-- Every homotopy class `α : HomotopyGroup (Fin 1) Y y₀` of a nonsingular uniformly retract
rational and retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) is algebraic under
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` alone. -/
theorem mem_algebraicHomotopyClassSet_one_of_uniformlyRetractRational
    {σ : Type*} [Finite σ]
    (hRSW : RelativeRegularApproxProperty)
    {Y : Set (σ → ℝ)} (hYurr : IsUniformlyRetractRational Y)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y)
    (α : HomotopyGroup (Fin 1) Y y₀) :
    α ∈ algebraicHomotopyClassSet 1 Y y₀ := by
  cases nonempty_fintype σ
  refine Quotient.inductionOn α fun p ↦ (mk_mem_algebraicHomotopyClassSet_iff p).mpr ?_
  let S1 : Set (Fin 2 → ℝ) := TauCeti.unitSphereLocus 1
  let e : S1 := unitSphereNorthPole 1
  let f : C(S1, Y) := toUnitSphereMap p
  have hS1_alg : IsAlgebraicSet ℝ S1 := TauCeti.isAlgebraicSet_unitSphereLocus 1
  have hS1_comp : IsCompact S1 := TauCeti.isCompact_unitSphereLocus 1
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp hS1_comp
  have hS1_ns : IsNonsingular ℝ S1 := isNonsingular_unitSphereLocus 1
  have hS1_dim : ∀ x : S1, localKrullDim ℝ S1 x ≤ 1 :=
    fun x ↦ le_of_eq (localKrullDim_unitSphereLocus 1 x)
  obtain ⟨f_tilde, hf_tilde_reg, hf_hom⟩ :=
    exists_regular_curve_homotopic hS1_alg hS1_comp hS1_ns hS1_dim hY hYns f
  let Z : Set (Fin 2 → ℝ) := {e.1}
  have hZ_closed : IsZariskiClosedIn Z S1 := hS1_alg.isZariskiClosedIn_iff.mpr
    ⟨singleton_subset_iff.mpr e.2, isAlgebraicSet_singleton e.1⟩
  have hf_Z : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ_closed.subset z)) :=
    (IsRegularMap.const y₀).congr fun z ↦ by
      rw [show Set.inclusion hZ_closed.subset z = e from Subtype.ext (mem_singleton_iff.mp z.2)]
      exact (toUnitSphereMap_northPole p).symm
  have hf_cl :=
    relative_regular_approximation_of_uniformlyRetractRational
      hRSW hS1_alg hZ_closed isCompact_singleton hYurr hYns f
      ⟨f_tilde, hf_tilde_reg, hf_hom⟩ hf_Z
  obtain ⟨δ₂, hδ₂_pos, hhom_rel⟩ :=
    IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace hY.isAlgebraicSet hYns {e} f
  obtain ⟨f_hat, hf_hat_reg, hf_hat_Z, hf_hat_dist⟩ :=
    (mem_closure_regularMap_eqOn_iff_of_isCompact hS1_comp hZ_closed.subset).mp hf_cl δ₂ hδ₂_pos
  have hf_hat_e : f_hat e = y₀ := by
    have heq := hf_hat_Z ⟨e.1, rfl⟩
    change f_hat e = f e at heq
    exact heq.trans (toUnitSphereMap_northPole p)
  refine ⟨f_hat, hf_hat_reg, hf_hat_e, ?_⟩
  exact (hhom_rel ⟨f_hat, hf_hat_reg.continuous⟩ hf_hat_dist fun x hx ↦ by
    rw [mem_singleton_iff.mp hx]
    change f_hat e = f e
    rw [hf_hat_e, toUnitSphereMap_northPole]).symm

/-- For every nonsingular uniformly retract rational and retract rational real affine variety
`Y ⊆ σ → ℝ` (`[Finite σ]`) and every `y₀ : Y`, `algebraicHomotopyClassSet 1 Y y₀ = Set.univ`
under `PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` alone. -/
theorem algebraicHomotopyClassSet_one_eq_univ_of_uniformlyRetractRational
    {σ : Type*} [Finite σ]
    (hRSW : RelativeRegularApproxProperty)
    {Y : Set (σ → ℝ)} (hYurr : IsUniformlyRetractRational Y)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    algebraicHomotopyClassSet 1 Y y₀ = Set.univ :=
  eq_univ_of_forall
    (mem_algebraicHomotopyClassSet_one_of_uniformlyRetractRational hRSW hYurr hY hYns y₀)

/-- **Algebraicity of every fundamental-group class of a nonsingular retract rational variety**:
assuming `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` and
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`, every element
`α : HomotopyGroup (Fin 1) Y y₀` of a nonsingular retract rational real affine variety
`Y ⊆ σ → ℝ` (`[Finite σ]`) is represented by a pointed regular map `(S¹, e) → (Y, y₀)`. -/
theorem mem_algebraicHomotopyClassSet_one
    {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty)
    {Y : Set (σ → ℝ)} (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y)
    (α : HomotopyGroup (Fin 1) Y y₀) :
    α ∈ algebraicHomotopyClassSet 1 Y y₀ :=
  mem_algebraicHomotopyClassSet_one_of_uniformlyRetractRational
    hRSW (uniformlyRetractRational_of_retractRational hURR hY hYns) hY hYns y₀ α

/-- **Equality $\pi_1^{\mathrm{alg}}(Y, y_0) = \pi_1(Y, y_0)$ for nonsingular retract rational
varieties**: assuming `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` and
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`, every homotopy class in the
fundamental group of a nonsingular retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`)
is algebraic. -/
theorem algebraicHomotopyClassSet_one_eq_univ
    {σ : Type*} [Finite σ]
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty)
    {Y : Set (σ → ℝ)} (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    algebraicHomotopyClassSet 1 Y y₀ = Set.univ :=
  eq_univ_of_forall (mem_algebraicHomotopyClassSet_one hURR hRSW hY hYns y₀)

end FundamentalGroupAlgebraicity

/-! ### 4. Joint intended-domain non-vacuity and sharpness witnesses -/

section IntendedDomainWitnesses

/-- The fundamental group
`HomotopyGroup (Fin 1) (TauCeti.unitSphereLocus 1) (unitSphereNorthPole 1)` of the real
algebraic unit circle is nontrivial. -/
theorem nontrivial_homotopyGroup_one_unitSphereLocus_one :
    Nontrivial (HomotopyGroup (Fin 1) (TauCeti.unitSphereLocus 1) (unitSphereNorthPole 1)) := by
  obtain ⟨α, hα, -⟩ := exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus_one
  exact ⟨⟨α, 1, hα⟩⟩

/-- Continuous hemisphere-folding self-map `(u₀, u₁) ↦ (|u₀|, u₁)` on
`TauCeti.unitSphereLocus 1`, used as an explicit non-regular curve map approximated by regular
maps. -/
def unitSphereFoldMap : C(TauCeti.unitSphereLocus 1, TauCeti.unitSphereLocus 1) where
  toFun u := ⟨![|u.1 0|, u.1 1], by
    have hu := u.2; rw [TauCeti.mem_unitSphereLocus_iff, Fin.sum_univ_two] at hu ⊢
    simpa [sq_abs] using hu⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · dsimp; exact ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).abs
    · dsimp; exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val

/-- Definitional formula for the underlying function of `unitSphereFoldMap`. -/
theorem unitSphereFoldMap_def :
    ⇑unitSphereFoldMap = fun u : TauCeti.unitSphereLocus 1 ↦ ⟨![|u.1 0|, u.1 1], by
      have hu := u.2; rw [TauCeti.mem_unitSphereLocus_iff, Fin.sum_univ_two] at hu ⊢
      simpa [sq_abs] using hu⟩ := by rfl

/-- Coordinate evaluation of `unitSphereFoldMap`. -/
@[simp, grind =]
theorem unitSphereFoldMap_apply_coord (u : TauCeti.unitSphereLocus 1) (i : Fin 2) :
    (unitSphereFoldMap u : Fin 2 → ℝ) i = (![|u.1 0|, u.1 1] : Fin 2 → ℝ) i := by rfl

/-- `unitSphereFoldMap` is continuous on `TauCeti.unitSphereLocus 1` but is not regular. -/
theorem not_isRegularMap_unitSphereFoldMap : ¬ IsRegularMap unitSphereFoldMap := fun hreg ↦
  not_isRegularFunction_abs_zero_unitSphereLocus_one <|
    (isRegularMap_iff.mp hreg 0).congr fun u ↦ by simp [unitSphereFoldMap_apply_coord]

/-- Although `unitSphereFoldMap` is not regular, it lies in the compact-open closure of regular
self-maps of `TauCeti.unitSphereLocus 1`. -/
theorem unitSphereFoldMap_mem_closure_regularMap :
    unitSphereFoldMap ∈ closure
      {f' : C(TauCeti.unitSphereLocus 1, TauCeti.unitSphereLocus 1) | IsRegularMap f'} :=
  mem_closure_regularMap_curve (TauCeti.isAlgebraicSet_unitSphereLocus 1)
    (TauCeti.isCompact_unitSphereLocus 1) (isNonsingular_unitSphereLocus 1)
    (fun x ↦ le_of_eq (localKrullDim_unitSphereLocus 1 x))
    (isRetractRational_unitSphereLocus le_rfl) (isNonsingular_unitSphereLocus 1)
    unitSphereFoldMap

/-- **Joint intended-domain non-vacuity witness on `(S¹, e₁)` and `(S², e₂)`**: all hypotheses
of `exists_regular_curve_approx` and
`algebraicHomotopyClassSet_one_eq_univ_of_uniformlyRetractRational` hold simultaneously on the
positive-dimensional nonsingular retract rational unit spheres `TauCeti.unitSphereLocus 1`
(local Krull dimension `1`, nontrivial fundamental group, supporting the explicit non-regular
continuous map `unitSphereFoldMap` uniformly approximable by regular maps) and
`TauCeti.unitSphereLocus 2` (local Krull dimension `2`). -/
theorem joint_nonvacuity_curveApprox_unitSphereLocus :
    IsAlgebraicSet ℝ (TauCeti.unitSphereLocus 1) ∧
    IsCompact (TauCeti.unitSphereLocus 1) ∧ IsNonsingular ℝ (TauCeti.unitSphereLocus 1) ∧
    (∀ x : TauCeti.unitSphereLocus 1, localKrullDim ℝ (TauCeti.unitSphereLocus 1) x = 1) ∧
    IsRetractRational (TauCeti.unitSphereLocus 1) ∧
    IsUniformlyRetractRational (TauCeti.unitSphereLocus 1) ∧
    Nontrivial (HomotopyGroup (Fin 1) (TauCeti.unitSphereLocus 1) (unitSphereNorthPole 1)) ∧
    ¬ IsRegularMap unitSphereFoldMap ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ f' : TauCeti.unitSphereLocus 1 → TauCeti.unitSphereLocus 1,
        IsRegularMap f' ∧
          ∀ x : TauCeti.unitSphereLocus 1, dist (f' x) (unitSphereFoldMap x) < ε) ∧
    IsRetractRational (TauCeti.unitSphereLocus 2) ∧
    IsNonsingular ℝ (TauCeti.unitSphereLocus 2) ∧
    (∀ y : TauCeti.unitSphereLocus 2, localKrullDim ℝ (TauCeti.unitSphereLocus 2) y = 2) ∧
    (RelativeRegularApproxProperty →
      algebraicHomotopyClassSet 1 (TauCeti.unitSphereLocus 1) (unitSphereNorthPole 1) =
        Set.univ ∧
      algebraicHomotopyClassSet 1 (TauCeti.unitSphereLocus 2) (unitSphereNorthPole 2) =
        Set.univ) :=
  ⟨TauCeti.isAlgebraicSet_unitSphereLocus 1, TauCeti.isCompact_unitSphereLocus 1,
    isNonsingular_unitSphereLocus 1, localKrullDim_unitSphereLocus 1,
    isRetractRational_unitSphereLocus le_rfl, isUniformlyRetractRational_unitSphereLocus 1,
    nontrivial_homotopyGroup_one_unitSphereLocus_one, not_isRegularMap_unitSphereFoldMap,
    fun _ hε ↦ exists_regular_curve_approx (TauCeti.isAlgebraicSet_unitSphereLocus 1)
      (TauCeti.isCompact_unitSphereLocus 1) (isNonsingular_unitSphereLocus 1)
      (fun x ↦ le_of_eq (localKrullDim_unitSphereLocus 1 x))
      (isRetractRational_unitSphereLocus le_rfl) (isNonsingular_unitSphereLocus 1)
      unitSphereFoldMap hε,
    isRetractRational_unitSphereLocus (by decide), isNonsingular_unitSphereLocus 2,
    localKrullDim_unitSphereLocus 2, fun hRSW ↦
      ⟨algebraicHomotopyClassSet_one_eq_univ_of_uniformlyRetractRational hRSW
        (isUniformlyRetractRational_unitSphereLocus 1)
        (isRetractRational_unitSphereLocus le_rfl)
        (isNonsingular_unitSphereLocus 1) (unitSphereNorthPole 1),
       algebraicHomotopyClassSet_one_eq_univ_of_uniformlyRetractRational hRSW
        (isUniformlyRetractRational_unitSphereLocus 2)
        (isRetractRational_unitSphereLocus (by decide))
        (isNonsingular_unitSphereLocus 2) (unitSphereNorthPole 2)⟩⟩

/-- **Sharpness of retract rationality in curve approximation**: on the compact nonsingular
Zariski-irreducible two-oval quartic curve `twoOvalQuartic` (`localKrullDim = 1`) into the
compact nonsingular uniformly retract rational target `TauCeti.unitSphereLocus 0` (which is not
retract rational), `twoOvalQuarticSignMap` cannot be approximated within `ε = 1` by any regular
map. -/
theorem sharpness_retractRational_curveApprox_twoOvalQuartic :
    IsAlgebraicSet ℝ twoOvalQuartic ∧ IsCompact twoOvalQuartic ∧
    IsNonsingular ℝ twoOvalQuartic ∧ IsZariskiIrreducible twoOvalQuartic ∧
    (∀ x : twoOvalQuartic, localKrullDim ℝ twoOvalQuartic x = 1) ∧
    IsUniformlyRetractRational (TauCeti.unitSphereLocus 0) ∧
    IsNonsingular ℝ (TauCeti.unitSphereLocus 0) ∧
    ¬ IsRetractRational (TauCeti.unitSphereLocus 0) ∧
    twoOvalQuarticSignMap ∉
      closure {f' : C(twoOvalQuartic, TauCeti.unitSphereLocus 0) | IsRegularMap f'} :=
  ⟨isAlgebraicSet_twoOvalQuartic, isCompact_twoOvalQuartic, isNonsingular_twoOvalQuartic,
    isZariskiIrreducible_twoOvalQuartic, localKrullDim_twoOvalQuartic_eq_one,
    isUniformlyRetractRational_unitSphereLocus_zero, isNonsingular_unitSphereLocus 0,
    not_isRetractRational_unitSphereLocus_zero, not_mem_closure_regularMap_twoOvalQuartic⟩

end IntendedDomainWitnesses

end Papers.arxiv_2505_11203
