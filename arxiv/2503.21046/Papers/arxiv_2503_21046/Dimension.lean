module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fletcher Gates, Scott Rodney, "Geometric
   Structure in Weighted Alpert Wavelets", arXiv:2503.21046, https://arxiv.org/abs/2503.21046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2503_21046.Defs
/-!
# Dimensions of Alpert Spaces (`arXiv:2503.21046`, Section 3)
This module formalizes Section 3 ("Dimensions of Alpert Spaces") and the orthogonal direct-sum
decomposition (`main.tex` line 137) of Fletcher Gates and Scott Rodney, *Geometric Structure in
Weighted Alpert Wavelets* (`arXiv:2503.21046`).
-/
public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Papers.arxiv_2503_21046
/-! ## 1. Direct-Sum Decomposition of $L^2_{Q,U,\varnothing}(\mu)$ (`main.tex` line 137) -/
/-- Functions in $L^2_{S_1}(\mu)$ and $L^2_{S_2}(\mu)$ on disjoint sets are orthogonal. -/
theorem inner_eq_zero_of_mem_L2Cube_of_disjoint {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {S₁ S₂ : Set (Fin n → ℝ)} (hdisj : Disjoint S₁ S₂)
    {f g : Lp ℝ 2 μ} (hf : f ∈ L2Cube μ S₁) (hg : g ∈ L2Cube μ S₂) : inner ℝ f g = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [mem_L2Cube_iff.mp hf, mem_L2Cube_iff.mp hg] with x hfx hgx
  by_cases hx₁ : x ∈ S₁
  · simp [hgx (hdisj.notMem_of_mem_left hx₁)]
  · simp [hfx hx₁]
/-- Component spaces on disjoint sets are orthogonal in $L^2(\mu)$. -/
theorem inner_eq_zero_of_mem_componentSpace_of_disjoint {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {S₁ S₂ : Set (Fin n → ℝ)} (hdisj : Disjoint S₁ S₂) {U₁ U₂ : Set ((Fin n → ℝ) → ℝ)}
    {f g : Lp ℝ 2 μ} (hf : f ∈ componentSpace μ S₁ U₁) (hg : g ∈ componentSpace μ S₂ U₂) :
    inner ℝ f g = 0 :=
  inner_eq_zero_of_mem_L2Cube_of_disjoint hdisj
    (componentSpace_le_L2Cube hf) (componentSpace_le_L2Cube hg)
private theorem finrank_sup_finset_componentSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (s : Finset (Set (Fin n → ℝ)))
    (hs : (s : Set (Set (Fin n → ℝ))).PairwiseDisjoint id) :
    Module.finrank ℝ ↥(s.sup fun Q' => componentSpace μ Q' U) =
      ∑ Q' ∈ s, Module.finrank ℝ (componentSpace μ Q' U) := by
  classical
  have hcomp : ∀ Q' : Set (Fin n → ℝ), FiniteDimensional ℝ (componentSpace μ Q' U) :=
    fun Q' => finiteDimensional_componentSpace μ Q' hU
  have hsup_fd : ∀ t : Finset (Set (Fin n → ℝ)),
      FiniteDimensional ℝ ↥(t.sup fun Q' => componentSpace μ Q' U) := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; infer_instance
    | @insert a t _ iht =>
      rw [Finset.sup_insert]; have : FiniteDimensional ℝ (componentSpace μ a U) := hcomp a
      exact Submodule.finiteDimensional_sup (componentSpace μ a U) _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih (hs.subset (by simp))]
    have : FiniteDimensional ℝ (componentSpace μ a U) := hcomp a
    have : FiniteDimensional ℝ ↥(s.sup fun Q' => componentSpace μ Q' U) := hsup_fd s
    have horth : (s.sup fun Q' => componentSpace μ Q' U) ≤ (componentSpace μ a U)ᗮ := by
      rw [Finset.sup_le_iff]; intro b hb g hg f hf
      have hab : Disjoint a b := hs (by simp) (by simp [hb]) (by rintro rfl; exact ha hb)
      exact inner_eq_zero_of_mem_componentSpace_of_disjoint hab hf hg
    have hdisj : Disjoint (componentSpace μ a U) (s.sup fun Q' => componentSpace μ Q' U) :=
      (Submodule.orthogonal_disjoint (componentSpace μ a U)).mono_right horth
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (componentSpace μ a U) (s.sup fun Q' => componentSpace μ Q' U)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim; exact hdim
/-- Dimension of $L^2_{Q,U,\varnothing}(\mu)$ (`main.tex` line 137). -/
theorem finrank_alpertAmbientSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) :
    Module.finrank ℝ (alpertAmbientSpace μ D Q U) =
      ∑ Q' ∈ (hD.finite_children hQ).toFinset, Module.finrank ℝ (componentSpace μ Q' U) := by
  have hfin := hD.finite_children hQ
  have heq : alpertAmbientSpace μ D Q U = hfin.toFinset.sup (fun Q' => componentSpace μ Q' U) := by
    rw [alpertAmbientSpace_def, Finset.sup_eq_iSup]; simp
  rw [heq]; refine finrank_sup_finset_componentSpace μ hU hfin.toFinset ?_
  rw [Set.Finite.coe_toFinset]; exact hD.pairwiseDisjoint_children hQ
private theorem indicator_eq_sum_children_indicator {n : ℕ}
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    (p : (Fin n → ℝ) → ℝ) :
    Q.indicator p = ∑ Q' ∈ (hD.finite_children hQ).toFinset, Q'.indicator p := by
  have hfin := hD.finite_children hQ; ext x; rw [Finset.sum_apply]
  by_cases hx : x ∈ Q
  · have hxU : x ∈ ⋃ Q' ∈ children D Q, Q' := by rwa [hD.biUnion_children hQ]
    rcases mem_iUnion₂.mp hxU with ⟨Q₀, hQ₀, hxQ₀⟩
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single Q₀]
    · exact (Set.indicator_of_mem hxQ₀ p).symm
    · intro Q' hQ' hne
      have hdisj := hD.pairwiseDisjoint_children hQ (hfin.mem_toFinset.mp hQ') hQ₀ hne
      exact Set.indicator_of_notMem (hdisj.notMem_of_mem_right hxQ₀) p
    · intro hnot; exact (hnot (hfin.mem_toFinset.mpr hQ₀)).elim
  · rw [Set.indicator_of_notMem hx]; symm; refine Finset.sum_eq_zero fun Q' hQ' => ?_
    have hsub : Q' ⊆ Q := (mem_children_iff.mp (hfin.mem_toFinset.mp hQ')).2.1
    exact Set.indicator_of_notMem (fun hxQ' => hx (hsub hxQ')) p
private theorem memLp_sum_indicator {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (s : Finset (Set (Fin n → ℝ))) (p : (Fin n → ℝ) → ℝ)
    (hf : ∀ Q' ∈ s, MemLp (Q'.indicator p) 2 μ) : MemLp (∑ Q' ∈ s, Q'.indicator p) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun Q' hQ' => hf Q' (Finset.mem_insert_of_mem hQ'))
private theorem toLp_sum_restrictToLp {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (s : Finset (Set (Fin n → ℝ))) (p : (Fin n → ℝ) → ℝ)
    (hf : ∀ Q' ∈ s, MemLp (Q'.indicator p) 2 μ) (hsum : MemLp (∑ Q' ∈ s, Q'.indicator p) 2 μ) :
    hsum.toLp (∑ Q' ∈ s, Q'.indicator p) = ∑ Q' ∈ s, restrictToLp μ Q' p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : MemLp (a.indicator p) 2 μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ Q' ∈ s, MemLp (Q'.indicator p) 2 μ :=
      fun Q' hQ' => hf Q' (Finset.mem_insert_of_mem hQ')
    have hsums : MemLp (∑ Q' ∈ s, Q'.indicator p) 2 μ := memLp_sum_indicator s p hfs
    have h_eq : hsum.toLp (∑ Q' ∈ insert a s, Q'.indicator p) =
        hfa.toLp (a.indicator p) + hsums.toLp (∑ Q' ∈ s, Q'.indicator p) := by
      rw [← MemLp.toLp_add hfa hsums]
      exact MemLp.toLp_congr hsum (hfa.add hsums)
        (Filter.EventuallyEq.of_eq (Finset.sum_insert ha))
    rw [h_eq, Finset.sum_insert ha, restrictToLp_of_memLp hfa, ih hfs hsums]
/-- Inclusion $P_{Q,U}(\mu) \le L^2_{Q,U,\varnothing}(\mu)$ (`main.tex` line 137). -/
theorem componentSpace_le_alpertAmbientSpace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} : componentSpace μ Q U ≤ alpertAmbientSpace μ D Q U := by
  intro g hg; rcases mem_componentSpace_iff.mp hg with ⟨p, hp, hLp, rfl⟩
  have hfin := hD.finite_children hQ
  have hLp_child : ∀ Q' ∈ hfin.toFinset, MemLp (Q'.indicator p) 2 μ := by
    intro Q' hQ'; have hQ'c := mem_children_iff.mp (hfin.mem_toFinset.mp hQ')
    have hQ'meas : MeasurableSet Q' := (hD.isCube Q' hQ'c.1).measurableSet
    have h_ind : Q'.indicator p = Q'.indicator (Q.indicator p) := by
      ext x; by_cases hx : x ∈ Q'
      · simp [hx, hQ'c.2.1 hx]
      · simp [hx]
    rw [h_ind, memLp_indicator_iff_restrict hQ'meas.nullMeasurableSet]; exact hLp.restrict Q'
  have h_sum_ind := indicator_eq_sum_children_indicator hD hQ p
  have hLp_sum : MemLp (∑ Q' ∈ hfin.toFinset, Q'.indicator p) 2 μ := h_sum_ind ▸ hLp
  have h_toLp_eq : hLp.toLp (Q.indicator p) = ∑ Q' ∈ hfin.toFinset, restrictToLp μ Q' p := by
    rw [← toLp_sum_restrictToLp hfin.toFinset p hLp_child hLp_sum]
    exact MemLp.toLp_congr hLp hLp_sum (Filter.EventuallyEq.of_eq h_sum_ind)
  rw [h_toLp_eq, alpertAmbientSpace_def]; refine Submodule.sum_mem _ fun Q' hQ' => ?_
  have hmem : restrictToLp μ Q' p ∈ componentSpace μ Q' U := by
    rw [restrictToLp_of_memLp (hLp_child Q' hQ'), mem_componentSpace_iff]
    exact ⟨p, hp, hLp_child Q' hQ', rfl⟩
  exact (le_biSup (fun R => componentSpace μ R U) (hfin.mem_toFinset.mp hQ')) hmem
/-- Disjointness of $L^2_{Q,U,V}(\mu)$ and $P_{Q,V}(\mu)$ (`main.tex` line 137). -/
theorem disjoint_alpertSpace_componentSpace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hVloc : V ⊆ l2Loc μ) :
    Disjoint (alpertSpace μ D Q U V) (componentSpace μ Q V) := by
  rw [alpertSpace_eq_inf_orthogonal hQ hVloc]
  exact (Submodule.orthogonal_disjoint (componentSpace μ Q V)).symm.mono_left inf_le_right
/-- Direct-sum decomposition of $L^2_{Q,U,\varnothing}(\mu)$ (`main.tex` line 137). -/
theorem alpertSpace_sup_componentSpace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hV : V.Finite) (hVloc : V ⊆ l2Loc μ) (hVU : V ⊆ U) :
    alpertSpace μ D Q U V ⊔ componentSpace μ Q V = alpertAmbientSpace μ D Q U := by
  have : FiniteDimensional ℝ (componentSpace μ Q V) := finiteDimensional_componentSpace μ Q hV
  have hle : componentSpace μ Q V ≤ alpertAmbientSpace μ D Q U :=
    (componentSpace_mono hVU).trans (componentSpace_le_alpertAmbientSpace hD hQ)
  rw [alpertSpace_eq_inf_orthogonal (hD.isCube Q hQ) hVloc, sup_comm, inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
/-- Direct-sum decomposition in the standard $V = U$ case (`main.tex` lines 137, 343):
$L^2_{Q,U,U}(\mu) \oplus P_{Q,U}(\mu) = L^2_{Q,U,\varnothing}(\mu)$. -/
theorem alpertSpace_sup_componentSpace_self {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (hUloc : U ⊆ l2Loc μ) :
    alpertSpace μ D Q U U ⊔ componentSpace μ Q U = alpertAmbientSpace μ D Q U :=
  alpertSpace_sup_componentSpace hD hQ hU hUloc Subset.rfl
/-! ## 2. Stepwise Dimension Lemma (Lemma 1, `main.tex` lines 183–200) -/
/-- Monotonicity of Alpert spaces with respect to the orthogonality set $V$. -/
theorem alpertSpace_anti {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set (Fin n → ℝ))}
    {Q : Set (Fin n → ℝ)} {U V₁ V₂ : Set ((Fin n → ℝ) → ℝ)} (hV : V₁ ⊆ V₂) :
    alpertSpace μ D Q U V₂ ≤ alpertSpace μ D Q U V₁ := by
  intro f hf; rw [mem_alpertSpace_iff_inner] at hf ⊢; exact ⟨hf.1, fun q hq => hf.2 q (hV hq)⟩
/-- First case of Lemma 1 (`main.tex` line 189). -/
theorem alpertSpace_insert_eq_self_of_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} {U V : Set ((Fin n → ℝ) → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (horth : ∀ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) = 0) :
    alpertSpace μ D Q U (insert f V) = alpertSpace μ D Q U V := by
  ext g; simp only [mem_alpertSpace_iff_inner, mem_insert_iff, forall_eq_or_imp]
  exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, horth g (mem_alpertSpace_iff_inner.mpr ⟨h1, h2⟩), h2⟩⟩
/-- Integral formulation of `alpertSpace_insert_eq_self_of_orthogonal` on a cube $Q$. -/
theorem alpertSpace_insert_eq_self_of_integral_eq_zero {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    {U V : Set ((Fin n → ℝ) → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ l2Loc μ)
    (horth : ∀ g ∈ alpertSpace μ D Q U V, ∫ x in Q, g x * f x ∂μ = 0) :
    alpertSpace μ D Q U (insert f V) = alpertSpace μ D Q U V := by
  refine alpertSpace_insert_eq_self_of_orthogonal fun g hg => ?_
  rw [inner_restrictToLp g hQ.measurableSet ((mem_l2Loc_iff.mp hf).memLp_indicator_cube hQ)]
  exact horth g hg
/-- Explicit basis-modification step from the proof of Lemma 1 (`main.tex` lines 191–195). -/
theorem sub_div_inner_smul_mem_alpertSpace_insert {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} {U V : Set ((Fin n → ℝ) → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {b₁ bᵢ : Lp ℝ 2 μ} (hb₁ : b₁ ∈ alpertSpace μ D Q U V)
    (hbᵢ : bᵢ ∈ alpertSpace μ D Q U V) (hb₁f : inner ℝ b₁ (restrictToLp μ Q f) ≠ 0) :
    bᵢ + (-(inner ℝ bᵢ (restrictToLp μ Q f) / inner ℝ b₁ (restrictToLp μ Q f))) • b₁ ∈
      alpertSpace μ D Q U (insert f V) := by
  have hmem : bᵢ + (-(inner ℝ bᵢ (restrictToLp μ Q f) / inner ℝ b₁ (restrictToLp μ Q f))) • b₁ ∈
      alpertSpace μ D Q U V :=
    (alpertSpace μ D Q U V).add_mem hbᵢ ((alpertSpace μ D Q U V).smul_mem _ hb₁)
  rw [mem_alpertSpace_iff_inner] at hmem ⊢; refine ⟨hmem.1, fun q hq => ?_⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hqV
  · rw [inner_add_left, inner_smul_left]; simp [div_mul_cancel₀ _ hb₁f]
  · exact hmem.2 q hqV
private noncomputable def alpertInnerFunctional {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ))
    (f : (Fin n → ℝ) → ℝ) : alpertSpace μ D Q U V →ₗ[ℝ] ℝ where
  toFun g := inner ℝ (g : Lp ℝ 2 μ) (restrictToLp μ Q f)
  map_add' g₁ g₂ := inner_add_left (g₁ : Lp ℝ 2 μ) (g₂ : Lp ℝ 2 μ) (restrictToLp μ Q f)
  map_smul' c g := by simp [inner_smul_left]
private noncomputable def alpertSpaceInsertEquivKer {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    alpertSpace μ D Q U (insert f V) ≃ₗ[ℝ] LinearMap.ker (alpertInnerFunctional μ D Q U V f) where
  toFun g := ⟨⟨g.1, alpertSpace_anti (Set.subset_insert f V) g.2⟩,
    (mem_alpertSpace_iff_inner.mp g.2).2 f (Set.mem_insert f V)⟩
  invFun g := ⟨g.1.1, mem_alpertSpace_iff_inner.mpr ⟨(mem_alpertSpace_iff_inner.mp g.1.2).1,
    fun q hq => by
      rcases Set.mem_insert_iff.mp hq with rfl | hqV
      · exact g.2
      · exact (mem_alpertSpace_iff_inner.mp g.1.2).2 q hqV⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
/-- First dimension case of Lemma 1 (`main.tex` lines 183–200). -/
theorem finrank_alpertSpace_insert_of_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} {U V : Set ((Fin n → ℝ) → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (horth : ∀ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) = 0) :
    Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
      Module.finrank ℝ (alpertSpace μ D Q U V) := by
  rw [alpertSpace_insert_eq_self_of_orthogonal horth]
/-- Second dimension case of Lemma 1 (`main.tex` lines 183–200). -/
theorem finrank_alpertSpace_insert_add_one_of_not_orthogonal {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) {V : Set ((Fin n → ℝ) → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hnot : ∃ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) ≠ 0) :
    Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) + 1 =
      Module.finrank ℝ (alpertSpace μ D Q U V) := by
  have : FiniteDimensional ℝ (alpertSpace μ D Q U V) :=
    finiteDimensional_alpertSpace μ hD hQ hU V
  let φ := alpertInnerFunctional μ D Q U V f
  have hker : Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
      Module.finrank ℝ (LinearMap.ker φ) :=
    LinearEquiv.finrank_eq (alpertSpaceInsertEquivKer μ D Q U V f)
  have hrange_top : LinearMap.range φ = ⊤ := by
    rcases hnot with ⟨g, hg, hgf⟩; rw [eq_top_iff]; intro r _
    refine ⟨(r / φ ⟨g, hg⟩) • ⟨g, hg⟩, ?_⟩
    rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ r hgf
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_top, finrank_top, Module.finrank_self, ← hker, add_comm] at hrn; exact hrn
/-- Subtraction form of the second case of Lemma 1 (`main.tex` lines 183–200). -/
theorem finrank_alpertSpace_insert_of_not_orthogonal {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) {V : Set ((Fin n → ℝ) → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hnot : ∃ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) ≠ 0) :
    Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
      Module.finrank ℝ (alpertSpace μ D Q U V) - 1 := by
  have h := finrank_alpertSpace_insert_add_one_of_not_orthogonal μ hD hQ hU hnot; omega
/-- Lemma 1 (`main.tex` lines 183–200): adjoining a single function
$f$ to $V$ either leaves $L^2_{Q,U,V}(\mu)$ unchanged or decreases its dimension by $1$. -/
theorem finrank_alpertSpace_insert {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (V : Set ((Fin n → ℝ) → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    ((∀ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) = 0) ∧
      alpertSpace μ D Q U (insert f V) = alpertSpace μ D Q U V ∧
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
        Module.finrank ℝ (alpertSpace μ D Q U V)) ∨
    ((∃ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) ≠ 0) ∧
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) + 1 =
        Module.finrank ℝ (alpertSpace μ D Q U V) ∧
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
        Module.finrank ℝ (alpertSpace μ D Q U V) - 1) := by
  by_cases horth : ∀ g ∈ alpertSpace μ D Q U V, inner ℝ g (restrictToLp μ Q f) = 0
  · exact Or.inl ⟨horth, alpertSpace_insert_eq_self_of_orthogonal horth,
      finrank_alpertSpace_insert_of_orthogonal horth⟩
  · push Not at horth
    exact Or.inr ⟨horth, finrank_alpertSpace_insert_add_one_of_not_orthogonal μ hD hQ hU horth,
      finrank_alpertSpace_insert_of_not_orthogonal μ hD hQ hU horth⟩
/-- Integral formulation of Lemma 1 (`main.tex` lines 183–200):
for $f \in L^2_{\mathrm{loc}}(\mu)$, adjoining $f$ to $V$ leaves $L^2_{Q,U,V}(\mu)$ unchanged if
$\int_Q g(x) f(x)\,d\mu(x) = 0$ for all $g \in L^2_{Q,U,V}(\mu)$, and decreases its dimension by
$1$ otherwise. -/
theorem finrank_alpertSpace_insert_integral {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (V : Set ((Fin n → ℝ) → ℝ))
    {f : (Fin n → ℝ) → ℝ} (hf : f ∈ l2Loc μ) :
    ((∀ g ∈ alpertSpace μ D Q U V, ∫ x in Q, g x * f x ∂μ = 0) ∧
      alpertSpace μ D Q U (insert f V) = alpertSpace μ D Q U V ∧
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
        Module.finrank ℝ (alpertSpace μ D Q U V)) ∨
    ((∃ g ∈ alpertSpace μ D Q U V, ∫ x in Q, g x * f x ∂μ ≠ 0) ∧
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) + 1 =
        Module.finrank ℝ (alpertSpace μ D Q U V) ∧
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) =
        Module.finrank ℝ (alpertSpace μ D Q U V) - 1) := by
  have h_inner : ∀ g : Lp ℝ 2 μ,
      inner ℝ g (restrictToLp μ Q f) = ∫ x in Q, g x * f x ∂μ := fun g =>
    inner_restrictToLp g (hD.isCube Q hQ).measurableSet
      ((mem_l2Loc_iff.mp hf).memLp_indicator_cube (hD.isCube Q hQ))
  have h := finrank_alpertSpace_insert μ hD hQ hU V f
  simp_rw [h_inner] at h
  exact h
/-- Adjoining a single function $f$ decreases the dimension of $L^2_{Q,U,V}(\mu)$ by at most $1$. -/
theorem finrank_alpertSpace_le_insert_add_one {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (V : Set ((Fin n → ℝ) → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    Module.finrank ℝ (alpertSpace μ D Q U V) ≤
      Module.finrank ℝ (alpertSpace μ D Q U (insert f V)) + 1 := by
  rcases finrank_alpertSpace_insert μ hD hQ hU V f with ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> omega
/-! ## 3. Hyperplane Intersection Formula (`main.tex` lines 202–204) -/
/-- Hyperplane intersection formula (`main.tex` lines 202–204):
$L^2_{Q,U,V}(\mu) = L^2_{Q,U,\varnothing}(\mu) \cap \bigcap_{v \in V} L^2_{Q,U,\{v\}}(\mu)$. -/
theorem alpertSpace_eq_biInf_singleton {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ)) :
    alpertSpace μ D Q U V = alpertAmbientSpace μ D Q U ⊓ ⨅ v ∈ V, alpertSpace μ D Q U {v} := by
  ext f; simp only [mem_alpertSpace_iff_inner, Submodule.mem_inf, Submodule.mem_iInf,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨fun ⟨hf, hV⟩ => ⟨hf, fun v hv => ⟨hf, hV v hv⟩⟩,
    fun ⟨hf, hV⟩ => ⟨hf, fun v hv => (hV v hv).2⟩⟩
/-- Hyperplane intersection formula for nonempty $V$ (`main.tex` line 203). -/
theorem alpertSpace_eq_biInf_singleton_of_nonempty {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ))
    (U : Set ((Fin n → ℝ) → ℝ)) {V : Set ((Fin n → ℝ) → ℝ)} (hV : V.Nonempty) :
    alpertSpace μ D Q U V = ⨅ v ∈ V, alpertSpace μ D Q U {v} := by
  rw [alpertSpace_eq_biInf_singleton]; rcases hV with ⟨v₀, hv₀⟩
  refine inf_eq_right.mpr ((biInf_le (fun v => alpertSpace μ D Q U {v}) hv₀).trans ?_)
  exact fun _ hf => (mem_alpertSpace_iff_inner.mp hf).1
/-- Codimension-1 hyperplane property of $L^2_{Q,U,\{v\}}(\mu)$ (`main.tex` lines 202–203). -/
theorem finrank_alpertSpace_singleton_add_one {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) {v : (Fin n → ℝ) → ℝ}
    (hnot : ∃ g ∈ alpertAmbientSpace μ D Q U, inner ℝ g (restrictToLp μ Q v) ≠ 0) :
    Module.finrank ℝ (alpertSpace μ D Q U {v}) + 1 =
      Module.finrank ℝ (alpertAmbientSpace μ D Q U) := by
  have heq : ({v} : Set ((Fin n → ℝ) → ℝ)) = insert v ∅ := by simp
  rw [heq, ← alpertSpace_empty μ D Q U]
  refine finrank_alpertSpace_insert_add_one_of_not_orthogonal μ hD hQ hU ?_
  rwa [alpertSpace_empty]
/-! ## 4. Dimension Inequality (Theorem 1, `main.tex` lines 207–221) -/
/-- If $P_{Q,V_1}(\mu) = P_{Q,V_2}(\mu)$ (`main.tex` line 214), then
$L^2_{Q,U,V_1}(\mu) = L^2_{Q,U,V_2}(\mu)$. -/
theorem alpertSpace_eq_of_componentSpace_eq {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    {U V₁ V₂ : Set ((Fin n → ℝ) → ℝ)} (hV₁ : V₁ ⊆ l2Loc μ) (hV₂ : V₂ ⊆ l2Loc μ)
    (hcomp : componentSpace μ Q V₁ = componentSpace μ Q V₂) :
    alpertSpace μ D Q U V₁ = alpertSpace μ D Q U V₂ := by
  rw [alpertSpace_eq_inf_orthogonal hQ hV₁, alpertSpace_eq_inf_orthogonal hQ hV₂, hcomp]
/-- If $\mathbf{1}_Q f \in P_{Q,V}(\mu)$ (`main.tex` line 214), adjoining $f$ to $V$ leaves
$L^2_{Q,U,V}(\mu)$ unchanged. -/
theorem alpertSpace_insert_eq_self_of_mem_componentSpace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hVloc : V ⊆ l2Loc μ) {f : (Fin n → ℝ) → ℝ}
    (hf : restrictToLp μ Q f ∈ componentSpace μ Q V) :
    alpertSpace μ D Q U (insert f V) = alpertSpace μ D Q U V := by
  refine alpertSpace_insert_eq_self_of_orthogonal fun g hg => ?_
  rw [alpertSpace_eq_inf_orthogonal hQ hVloc] at hg; rw [real_inner_comm]; exact hg.2 _ hf
private theorem finrank_alpertAmbientSpace_le_finrank_alpertSpace_finset {n : ℕ}
    (μ : Measure (Fin n → ℝ)) {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite)
    (s : Finset ((Fin n → ℝ) → ℝ)) :
    Module.finrank ℝ (alpertAmbientSpace μ D Q U) ≤
      Module.finrank ℝ (alpertSpace μ D Q U (s : Set ((Fin n → ℝ) → ℝ))) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Finset.card_empty, alpertSpace_empty, add_zero]
  | @insert f s hf ih =>
    rw [Finset.coe_insert, Finset.card_insert_of_notMem hf]
    have hstep := finrank_alpertSpace_le_insert_add_one μ hD hQ hU (s : Set ((Fin n → ℝ) → ℝ)) f
    omega
/-- Iterated Lemma 1 bound (`main.tex` lines 216–217). -/
theorem finrank_alpertAmbientSpace_le_finrank_alpertSpace_add_ncard {n : ℕ}
    (μ : Measure (Fin n → ℝ)) {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {U V : Set ((Fin n → ℝ) → ℝ)}
    (hU : U.Finite) (hV : V.Finite) :
    Module.finrank ℝ (alpertAmbientSpace μ D Q U) ≤
      Module.finrank ℝ (alpertSpace μ D Q U V) + V.ncard := by
  have h := finrank_alpertAmbientSpace_le_finrank_alpertSpace_finset μ hD hQ hU hV.toFinset
  rwa [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card V hV] at h
/-- Upper bound of Theorem 1 (`main.tex` line 210):
$\dim_{\mathbb{R}} L^2_{Q,U,V}(\mu) \le \sum_{Q' \in C(Q)} \dim_{\mathbb{R}} P_{Q',U}(\mu)$. -/
theorem finrank_alpertSpace_le_sum_children {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (V : Set ((Fin n → ℝ) → ℝ)) :
    Module.finrank ℝ (alpertSpace μ D Q U V) ≤
      ∑ Q' ∈ (hD.finite_children hQ).toFinset, Module.finrank ℝ (componentSpace μ Q' U) := by
  have : FiniteDimensional ℝ (alpertAmbientSpace μ D Q U) :=
    finiteDimensional_alpertAmbientSpace μ hD hQ hU
  rw [← finrank_alpertAmbientSpace μ hD hQ hU]
  exact Submodule.finrank_mono fun _ hf => (mem_alpertSpace_iff_inner.mp hf).1
/-- Non-truncated additive lower bound of Theorem 1 (`main.tex` lines 207–221). -/
theorem sum_children_le_finrank_alpertSpace_add {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (hV : V.Finite) (hVloc : V ⊆ l2Loc μ) :
    ∑ Q' ∈ (hD.finite_children hQ).toFinset, Module.finrank ℝ (componentSpace μ Q' U) ≤
      Module.finrank ℝ (alpertSpace μ D Q U V) + Module.finrank ℝ (componentSpace μ Q V) := by
  rw [← finrank_alpertAmbientSpace μ hD hQ hU]
  have : FiniteDimensional ℝ (alpertAmbientSpace μ D Q U) :=
    finiteDimensional_alpertAmbientSpace μ hD hQ hU
  have : FiniteDimensional ℝ (componentSpace μ Q V) := finiteDimensional_componentSpace μ Q hV
  have : FiniteDimensional ℝ ↥(alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V) :=
    Submodule.finiteDimensional_sup (alpertAmbientSpace μ D Q U) (componentSpace μ Q V)
  have : FiniteDimensional ℝ
      ↥((componentSpace μ Q V)ᗮ ⊓ (alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V)) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have horth := Submodule.finrank_add_inf_finrank_orthogonal
    (le_sup_right : componentSpace μ Q V ≤ alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (alpertAmbientSpace μ D Q U)
    ((componentSpace μ Q V)ᗮ ⊓ (alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V))
  have hle : Module.finrank ℝ
      ↥(alpertAmbientSpace μ D Q U ⊔
        ((componentSpace μ Q V)ᗮ ⊓ (alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V))) ≤
      Module.finrank ℝ ↥(alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V) :=
    Submodule.finrank_mono (sup_le le_sup_left inf_le_right)
  have hinf : alpertAmbientSpace μ D Q U ⊓
      ((componentSpace μ Q V)ᗮ ⊓ (alpertAmbientSpace μ D Q U ⊔ componentSpace μ Q V)) =
      alpertSpace μ D Q U V := by
    rw [alpertSpace_eq_inf_orthogonal (hD.isCube Q hQ) hVloc, ← inf_assoc, inf_eq_left]
    exact inf_le_left.trans le_sup_left
  rw [hinf] at hsup; omega
/-- Theorem 1 (`main.tex` lines 207–221). -/
theorem dimension_inequality {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (hV : V.Finite) (hVloc : V ⊆ l2Loc μ) :
    (∑ Q' ∈ (hD.finite_children hQ).toFinset,
        (Module.finrank ℝ (componentSpace μ Q' U) : ℤ)) -
      (Module.finrank ℝ (componentSpace μ Q V) : ℤ) ≤
        (Module.finrank ℝ (alpertSpace μ D Q U V) : ℤ) ∧
    (Module.finrank ℝ (alpertSpace μ D Q U V) : ℤ) ≤
      ∑ Q' ∈ (hD.finite_children hQ).toFinset,
        (Module.finrank ℝ (componentSpace μ Q' U) : ℤ) := by
  have h1 := sum_children_le_finrank_alpertSpace_add μ hD hQ hU hV hVloc
  have h2 := finrank_alpertSpace_le_sum_children μ hD hQ hU V
  have h1z : (∑ Q' ∈ (hD.finite_children hQ).toFinset,
      (Module.finrank ℝ (componentSpace μ Q' U) : ℤ)) ≤
      (Module.finrank ℝ (alpertSpace μ D Q U V) : ℤ) +
        (Module.finrank ℝ (componentSpace μ Q V) : ℤ) := by exact_mod_cast h1
  have h2z : (Module.finrank ℝ (alpertSpace μ D Q U V) : ℤ) ≤
      ∑ Q' ∈ (hD.finite_children hQ).toFinset,
        (Module.finrank ℝ (componentSpace μ Q' U) : ℤ) := by exact_mod_cast h2
  exact ⟨by omega, h2z⟩
/-! ## 5. Achievability of Dimension Bounds (Example 1, `main.tex` lines 225–230) -/
/-- The interval $I = [-1, 1) \subseteq \mathbb{R}^1$ in Example 1 (`main.tex` line 227). -/
def exampleInterval : Set (Fin 1 → ℝ) := cube (fun _ => -1) 2
/-- The left subinterval $I_l = [-1, 0)$ in Example 1 (`main.tex` line 227). -/
def exampleLeftChild : Set (Fin 1 → ℝ) := cube (fun _ => -1) 1
/-- The right subinterval $I_r = [0, 1)$ in Example 1 (`main.tex` line 227). -/
def exampleRightChild : Set (Fin 1 → ℝ) := cube (fun _ => 0) 1
/-- Shifted 1D dyadic grid containing $I = [-1, 1)$ at scale $m = 1$ with children
$I_l = [-1, 0)$ and $I_r = [0, 1)$ at scale $m = 0$ (`main.tex` line 227). -/
def exampleDyadicGrid : Set (Set (Fin 1 → ℝ)) :=
  {Q | ∃ (m : ℤ) (k : Fin 1 → ℤ),
    Q = cube (fun i => (k i : ℝ) * (2 : ℝ) ^ m - 1) ((2 : ℝ) ^ m)}
private theorem cube_shift_eq_preimage_dyadicCube (m : ℤ) (k : Fin 1 → ℤ) :
    cube (fun i : Fin 1 => (k i : ℝ) * (2 : ℝ) ^ m - 1) ((2 : ℝ) ^ m) =
      (fun x : Fin 1 → ℝ => fun i => x i + 1) ⁻¹' TauCeti.dyadicCube m k := by
  ext x; simp only [mem_preimage, dyadicCube_eq_cube, mem_cube_iff]
  exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
/-- `exampleDyadicGrid` is a dyadic grid on $\mathbb{R}^1$. -/
theorem isDyadicGrid_exampleDyadicGrid : IsDyadicGrid exampleDyadicGrid where
  isCube := by rintro Q ⟨m, k, rfl⟩; exact isCube_cube _ (by positivity)
  exists_scale := by rintro Q ⟨m, k, rfl⟩; exact ⟨m, sideLength_cube _ (by positivity)⟩
  exists_parent := by
    rintro Q ⟨m, k, rfl⟩ m' hm'; rw [sideLength_cube _ (by positivity)] at hm'
    have hm : m = m' := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hm'
    subst hm; rcases TauCeti.dyadicCube_nonempty m k with ⟨x, hx⟩
    let k' := TauCeti.dyadicIndex (m + 1) x
    refine ⟨cube (fun i => (k' i : ℝ) * (2 : ℝ) ^ (m + 1) - 1) ((2 : ℝ) ^ (m + 1)),
      ⟨m + 1, k', rfl⟩, ?_, sideLength_cube _ (by positivity)⟩
    rw [cube_shift_eq_preimage_dyadicCube m k, cube_shift_eq_preimage_dyadicCube (m + 1) k']
    exact preimage_mono (TauCeti.dyadicCube_subset_dyadicCube (by omega) hx)
  iUnion_scale := by
    intro m; ext x; simp only [mem_iUnion, mem_univ, iff_true]
    let y : Fin 1 → ℝ := fun i => x i + 1; let k := TauCeti.dyadicIndex m y
    refine ⟨cube (fun i => (k i : ℝ) * (2 : ℝ) ^ m - 1) ((2 : ℝ) ^ m),
      ⟨⟨m, k, rfl⟩, sideLength_cube _ (by positivity)⟩, ?_⟩
    rw [cube_shift_eq_preimage_dyadicCube]; exact TauCeti.mem_dyadicCube_dyadicIndex m y
  pairwiseDisjoint_scale := by
    rintro m Q₁ ⟨⟨m₁, k₁, rfl⟩, hlen₁⟩ Q₂ ⟨⟨m₂, k₂, rfl⟩, hlen₂⟩ hne
    rw [sideLength_cube _ (by positivity)] at hlen₁ hlen₂
    have hm₁ : m₁ = m := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hlen₁
    have hm₂ : m₂ = m := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hlen₂
    subst hm₁; subst hm₂
    rw [Function.onFun, id, id, cube_shift_eq_preimage_dyadicCube m₂ k₁,
      cube_shift_eq_preimage_dyadicCube m₂ k₂]
    exact Disjoint.preimage _ (TauCeti.disjoint_dyadicCube.mpr fun hk => hne (hk ▸ rfl))
theorem exampleInterval_mem_exampleDyadicGrid : exampleInterval ∈ exampleDyadicGrid :=
  ⟨1, fun _ => 0, by simp [exampleInterval]⟩
theorem exampleLeftChild_mem_exampleDyadicGrid : exampleLeftChild ∈ exampleDyadicGrid :=
  ⟨0, fun _ => 0, by simp [exampleLeftChild]⟩
theorem exampleRightChild_mem_exampleDyadicGrid : exampleRightChild ∈ exampleDyadicGrid :=
  ⟨0, fun _ => 1, by simp [exampleRightChild]⟩
theorem isCube_exampleInterval : IsCube exampleInterval := isCube_cube (fun _ => -1) (by norm_num)
theorem isCube_exampleLeftChild : IsCube exampleLeftChild := isCube_cube (fun _ => -1) (by norm_num)
theorem isCube_exampleRightChild : IsCube exampleRightChild := isCube_cube _ (by norm_num)
theorem exampleLeftChild_subset_exampleInterval : exampleLeftChild ⊆ exampleInterval := by
  intro x hx; rw [exampleLeftChild, mem_cube_iff] at hx; rw [exampleInterval, mem_cube_iff]
  exact fun i => ⟨(hx i).1, by linarith [(hx i).2]⟩
theorem exampleRightChild_subset_exampleInterval : exampleRightChild ⊆ exampleInterval := by
  intro x hx; rw [exampleRightChild, mem_cube_iff] at hx; rw [exampleInterval, mem_cube_iff]
  exact fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
theorem disjoint_exampleLeftChild_exampleRightChild :
    Disjoint exampleLeftChild exampleRightChild := by
  rw [Set.disjoint_iff]; intro x ⟨hxl, hxr⟩
  rw [exampleLeftChild, mem_cube_iff] at hxl; rw [exampleRightChild, mem_cube_iff] at hxr
  linarith [(hxl 0).2, (hxr 0).1]
/-- In any dyadic grid $D$ containing $I = [-1, 1)$, $I_l = [-1, 0)$, and $I_r = [0, 1)$, the
children of $I$ are $C(I) = \{I_l, I_r\}$. -/
theorem children_exampleInterval {D : Set (Set (Fin 1 → ℝ))} (hD : IsDyadicGrid D)
    (hI : exampleInterval ∈ D) (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    children D exampleInterval = {exampleLeftChild, exampleRightChild} := by
  have hIl_mem : exampleLeftChild ∈ children D exampleInterval :=
    mem_children_iff.mpr ⟨hIl, exampleLeftChild_subset_exampleInterval,
      by simp [exampleLeftChild, exampleInterval]⟩
  have hIr_mem : exampleRightChild ∈ children D exampleInterval :=
    mem_children_iff.mpr ⟨hIr, exampleRightChild_subset_exampleInterval,
      by simp [exampleRightChild, exampleInterval]⟩
  apply Subset.antisymm
  · intro Q' hQ'; have hQ'c := mem_children_iff.mp hQ'
    rcases (hD.isCube Q' hQ'c.1).nonempty with ⟨x, hxQ'⟩
    have hxI := hQ'c.2.1 hxQ'; rw [exampleInterval, mem_cube_iff] at hxI
    by_cases hlt : x 0 < 0
    · have hxIl : x ∈ exampleLeftChild := mem_cube_iff.mpr fun i => by
        rw [Subsingleton.elim i 0]; exact ⟨(hxI 0).1, by linarith⟩
      left; by_contra hne
      exact Set.disjoint_left.mp (hD.pairwiseDisjoint_children hI hQ' hIl_mem hne) hxQ' hxIl
    · have hxIr : x ∈ exampleRightChild := mem_cube_iff.mpr fun i => by
        rw [Subsingleton.elim i 0]; exact ⟨by linarith, by linarith [(hxI 0).2]⟩
      right; by_contra hne
      exact Set.disjoint_left.mp (hD.pairwiseDisjoint_children hI hQ' hIr_mem hne) hxQ' hxIr
  · rintro Q' (rfl | rfl) <;> assumption
/-- The generator set $U = \{1\}$ in Example 1 (`main.tex` line 227). -/
def exampleU : Set ((Fin 1 → ℝ) → ℝ) := {(1 : (Fin 1 → ℝ) → ℝ)}
/-- The orthogonality set $V_0 = \{1\}$ in Example 1 (`main.tex` line 227). -/
def exampleV0 : Set ((Fin 1 → ℝ) → ℝ) := {(1 : (Fin 1 → ℝ) → ℝ)}
/-- The orthogonality set $V_1 = \{1, x\}$ in Example 1 (`main.tex` line 227). -/
def exampleV1 : Set ((Fin 1 → ℝ) → ℝ) := insert (fun x : Fin 1 → ℝ => x 0) exampleV0
/-- The orthogonality set $V_2 = \{1, x^2\}$ in Example 1 (`main.tex` line 229). -/
def exampleV2 : Set ((Fin 1 → ℝ) → ℝ) := insert (fun x : Fin 1 → ℝ => (x 0) ^ 2) exampleV0
/-- The Haar wavelet $\mathbf{1}_{I_l} - \mathbf{1}_{I_r} \in L^2(\mathrm{volume})$ on
$I = [-1, 1)$ (`main.tex` line 227). -/
noncomputable def haarWavelet : Lp ℝ 2 (volume : Measure (Fin 1 → ℝ)) :=
  restrictToLp volume exampleLeftChild 1 - restrictToLp volume exampleRightChild 1
private theorem inner_restrictToLp_exampleChild_one {Q' : Set (Fin 1 → ℝ)}
    (hQ' : IsCube Q') (hsub : Q' ⊆ exampleInterval)
    {f : (Fin 1 → ℝ) → ℝ} (hf : MemL2Loc volume f) :
    inner ℝ (restrictToLp (volume : Measure (Fin 1 → ℝ)) Q' 1)
      (restrictToLp volume exampleInterval f) = ∫ x in Q', f x ∂volume := by
  have h1 := (memL2Loc_one volume).memLp_indicator_cube hQ'
  have hfI := hf.memLp_indicator_cube isCube_exampleInterval
  rw [real_inner_comm, inner_restrictToLp _ hQ'.measurableSet h1]
  refine setIntegral_congr_ae hQ'.measurableSet ?_
  filter_upwards [coeFn_restrictToLp hfI] with x hx hxQ'
  rw [hx, Set.indicator_of_mem (hsub hxQ'), Pi.one_apply, mul_one]
private theorem inner_haarWavelet_restrictToLp {f : (Fin 1 → ℝ) → ℝ}
    (hf : MemL2Loc volume f) :
    inner ℝ haarWavelet (restrictToLp volume exampleInterval f) =
      (∫ x in exampleLeftChild, f x ∂volume) - (∫ x in exampleRightChild, f x ∂volume) := by
  rw [haarWavelet, inner_sub_left,
    inner_restrictToLp_exampleChild_one isCube_exampleLeftChild
      exampleLeftChild_subset_exampleInterval hf,
    inner_restrictToLp_exampleChild_one isCube_exampleRightChild
      exampleRightChild_subset_exampleInterval hf]
private theorem integral_unitCube_one (a : Fin 1 → ℝ) :
    (∫ _x in cube a 1, (1 : ℝ) ∂(volume : Measure (Fin 1 → ℝ))) = 1 := by
  rw [setIntegral_const, Measure.real, volume_cube a (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
private theorem inner_haarWavelet_coord_ne_zero :
    inner ℝ haarWavelet (restrictToLp volume exampleInterval (fun x : Fin 1 → ℝ => x 0)) ≠ 0 := by
  have hcont : Continuous (fun x : Fin 1 → ℝ => x 0) := continuous_apply 0
  have hloc := memL2Loc_of_continuous (volume : Measure (Fin 1 → ℝ)) hcont
  rw [inner_haarWavelet_restrictToLp hloc]
  have hleft : (∫ x in exampleLeftChild, x 0 ∂(volume : Measure (Fin 1 → ℝ))) ≤ 0 := by
    refine setIntegral_nonpos isCube_exampleLeftChild.measurableSet fun x hx => ?_
    rw [exampleLeftChild, mem_cube_iff] at hx; linarith [(hx 0).2]
  let J : Set (Fin 1 → ℝ) := cube (fun _ => 1 / 2) (1 / 2)
  have hJ_sub : J ⊆ exampleRightChild := by
    intro x hx; rw [mem_cube_iff] at hx; rw [exampleRightChild, mem_cube_iff]
    exact fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hint_r : IntegrableOn (fun x : Fin 1 → ℝ => x 0) exampleRightChild volume :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_closedCube (fun _ => 0) 1)).mono_set (cube_subset_compact (fun _ => 0) 1)
  have hJ_le_r : (∫ x in J, x 0 ∂(volume : Measure (Fin 1 → ℝ))) ≤
      ∫ x in exampleRightChild, x 0 ∂(volume : Measure (Fin 1 → ℝ)) := by
    refine setIntegral_mono_set hint_r
      (ae_restrict_of_forall_mem isCube_exampleRightChild.measurableSet fun x hx => ?_)
      (Eventually.of_forall hJ_sub)
    rw [exampleRightChild, mem_cube_iff] at hx; exact (hx 0).1
  have hconst_le_J : (∫ _x in J, (1 / 2 : ℝ) ∂(volume : Measure (Fin 1 → ℝ))) ≤
      ∫ x in J, x 0 ∂(volume : Measure (Fin 1 → ℝ)) := by
    refine setIntegral_mono_on (integrableOn_const (measure_cube_lt_top volume _ _).ne)
      (hint_r.mono_set hJ_sub) (measurableSet_cube _ _) fun x hx => ?_
    rw [mem_cube_iff] at hx; exact (hx 0).1
  have hconst_J : (∫ _x in J, (1 / 2 : ℝ) ∂(volume : Measure (Fin 1 → ℝ))) = 1 / 4 := by
    rw [setIntegral_const, Measure.real,
      volume_cube (fun _ => 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  linarith
private theorem haarWavelet_ne_zero : haarWavelet ≠ 0 := by
  intro hzero; apply inner_haarWavelet_coord_ne_zero; rw [hzero, inner_zero_left]
/-- Example 1 (`main.tex` lines 225–230): Haar wavelet spans $L^2_{I,U,V_0}$. -/
theorem alpertSpace_exampleV0_eq_span_haarWavelet {D : Set (Set (Fin 1 → ℝ))}
    (hD : IsDyadicGrid D) (hI : exampleInterval ∈ D)
    (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    alpertSpace volume D exampleInterval exampleU exampleV0 =
      Submodule.span ℝ {haarWavelet} := by
  have hchildren := children_exampleInterval hD hI hIl hIr
  have h1l : ∀ p ∈ exampleU, MemLp (exampleLeftChild.indicator p) 2
      (volume : Measure (Fin 1 → ℝ)) := by
    rintro p rfl; exact (memL2Loc_one volume).memLp_indicator_cube isCube_exampleLeftChild
  have h1r : ∀ p ∈ exampleU, MemLp (exampleRightChild.indicator p) 2
      (volume : Measure (Fin 1 → ℝ)) := by
    rintro p rfl; exact (memL2Loc_one volume).memLp_indicator_cube isCube_exampleRightChild
  have hamb : alpertAmbientSpace volume D exampleInterval exampleU =
      Submodule.span ℝ {restrictToLp volume exampleLeftChild 1} ⊔
        Submodule.span ℝ {restrictToLp volume exampleRightChild 1} := by
    rw [alpertAmbientSpace_def, hchildren, iSup_insert, iSup_singleton,
      componentSpace_eq_span_image h1l, componentSpace_eq_span_image h1r]; simp [exampleU]
  apply le_antisymm
  · intro g hg; rcases mem_alpertSpace_iff_inner.mp hg with ⟨hg_amb, hg_orth⟩
    rw [hamb, Submodule.mem_sup] at hg_amb; rcases hg_amb with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    have horth1 := hg_orth 1 (Set.mem_singleton 1)
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      inner_restrictToLp_exampleChild_one isCube_exampleLeftChild
        exampleLeftChild_subset_exampleInterval (memL2Loc_one volume),
      inner_restrictToLp_exampleChild_one isCube_exampleRightChild
        exampleRightChild_subset_exampleInterval (memL2Loc_one volume),
      Pi.one_def, exampleLeftChild, exampleRightChild,
      integral_unitCube_one (fun _ => -1), integral_unitCube_one (fun _ => 0)] at horth1
    have hb : b = -a := by simp only [conj_trivial, mul_one] at horth1; linarith
    rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_alpertSpace_iff_inner, hamb]
    have hmem_l : restrictToLp (volume : Measure (Fin 1 → ℝ)) exampleLeftChild 1 ∈
        Submodule.span ℝ {restrictToLp volume exampleLeftChild 1} ⊔
          Submodule.span ℝ {restrictToLp volume exampleRightChild 1} :=
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    have hmem_r : restrictToLp (volume : Measure (Fin 1 → ℝ)) exampleRightChild 1 ∈
        Submodule.span ℝ {restrictToLp volume exampleLeftChild 1} ⊔
          Submodule.span ℝ {restrictToLp volume exampleRightChild 1} :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨Submodule.sub_mem _ hmem_l hmem_r, ?_⟩; rintro q rfl
    rw [inner_haarWavelet_restrictToLp (memL2Loc_one volume), Pi.one_def, exampleLeftChild,
      exampleRightChild, integral_unitCube_one (fun _ => -1),
      integral_unitCube_one (fun _ => 0), sub_self]
/-- In Example 1 (`main.tex` line 227),
$\dim_{\mathbb{R}} L^2_{I,U,V_0}(\mathrm{volume}) = 1$. -/
theorem finrank_alpertSpace_exampleV0 {D : Set (Set (Fin 1 → ℝ))} (hD : IsDyadicGrid D)
    (hI : exampleInterval ∈ D) (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    Module.finrank ℝ (alpertSpace volume D exampleInterval exampleU exampleV0) = 1 := by
  rw [alpertSpace_exampleV0_eq_span_haarWavelet hD hI hIl hIr]
  exact finrank_span_singleton haarWavelet_ne_zero
/-- In Example 1 (`main.tex` lines 227–228),
$\dim_{\mathbb{R}} L^2_{I,U,V_1}(\mathrm{volume}) = 0$. -/
theorem finrank_alpertSpace_exampleV1 {D : Set (Set (Fin 1 → ℝ))} (hD : IsDyadicGrid D)
    (hI : exampleInterval ∈ D) (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    Module.finrank ℝ (alpertSpace volume D exampleInterval exampleU exampleV1) = 0 := by
  have hUfin : exampleU.Finite := Set.finite_singleton _
  have hmem : haarWavelet ∈ alpertSpace volume D exampleInterval exampleU exampleV0 := by
    rw [alpertSpace_exampleV0_eq_span_haarWavelet hD hI hIl hIr]
    exact Submodule.subset_span (Set.mem_singleton _)
  have h := finrank_alpertSpace_insert_of_not_orthogonal volume hD hI hUfin
    ⟨haarWavelet, hmem, inner_haarWavelet_coord_ne_zero⟩
  rw [exampleV1, h, finrank_alpertSpace_exampleV0 hD hI hIl hIr]
/-- In Example 1 (`main.tex` lines 227–228),
$L^2_{I,U,V_1}(\mathrm{volume}) = \{0\}$. -/
theorem alpertSpace_exampleV1_eq_bot {D : Set (Set (Fin 1 → ℝ))} (hD : IsDyadicGrid D)
    (hI : exampleInterval ∈ D) (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    alpertSpace volume D exampleInterval exampleU exampleV1 = ⊥ := by
  have hUfin : exampleU.Finite := Set.finite_singleton _
  have : FiniteDimensional ℝ (alpertSpace volume D exampleInterval exampleU exampleV1) :=
    finiteDimensional_alpertSpace volume hD hI hUfin exampleV1
  exact Submodule.finrank_eq_zero.mp (finrank_alpertSpace_exampleV1 hD hI hIl hIr)
private theorem volume_singleton_fin1 (c : ℝ) :
    (volume : Measure (Fin 1 → ℝ)) {fun _ => c} = 0 := by
  have hsub : ({fun _ : Fin 1 => c} : Set (Fin 1 → ℝ)) ⊆
      Set.pi Set.univ (fun _ : Fin 1 => Set.Icc c c) := by
    intro x hx i _; rw [Set.mem_singleton_iff.mp hx]; exact ⟨le_rfl, le_rfl⟩
  refine measure_mono_null hsub ?_; rw [MeasureTheory.volume_pi_pi]; simp
private theorem measurePreserving_neg_real :
    MeasurePreserving (fun x : ℝ => -x) volume volume where
  measurable := measurable_neg
  map_eq := by
    have h := Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    have hfun : (fun x : ℝ => (-1 : ℝ) * x) = (fun x : ℝ => -x) := by ext x; ring
    rw [hfun] at h; simpa using h
private theorem measurePreserving_neg_fin1 :
    MeasurePreserving (fun x : Fin 1 → ℝ => -x) volume volume :=
  measurePreserving_pi (fun _ : Fin 1 => (volume : Measure ℝ))
    (fun _ : Fin 1 => (volume : Measure ℝ)) (fun _ => measurePreserving_neg_real)
/-- Example 1 (`main.tex` lines 225–230): Haar wavelet is orthogonal to even functions. -/
theorem inner_haarWavelet_of_even {f : (Fin 1 → ℝ) → ℝ}
    (hf : MemL2Loc volume f) (heven : ∀ x : Fin 1 → ℝ, f (-x) = f x) :
    inner ℝ haarWavelet (restrictToLp volume exampleInterval f) = 0 := by
  rw [inner_haarWavelet_restrictToLp hf, ← integral_indicator isCube_exampleLeftChild.measurableSet,
    ← integral_indicator isCube_exampleRightChild.measurableSet]
  have hnull : (volume : Measure (Fin 1 → ℝ))
      ({fun _ => (-1 : ℝ)} ∪ {fun _ => (0 : ℝ)} ∪ {fun _ => (1 : ℝ)}) = 0 :=
    measure_union_null (measure_union_null (volume_singleton_fin1 (-1)) (volume_singleton_fin1 0))
      (volume_singleton_fin1 1)
  have hae : exampleLeftChild.indicator f =ᵐ[volume]
      fun x : Fin 1 → ℝ => exampleRightChild.indicator f (-x) := by
    rw [EventuallyEq, eventually_iff_exists_mem]
    refine ⟨({fun _ => (-1 : ℝ)} ∪ {fun _ => (0 : ℝ)} ∪ {fun _ => (1 : ℝ)})ᶜ,
      compl_mem_ae_iff.mpr hnull, fun x hx => ?_⟩
    have hne_m1 : x 0 ≠ -1 := fun h =>
      hx (Or.inl (Or.inl (funext fun i => by rw [Subsingleton.elim i 0]; exact h)))
    have hne_0 : x 0 ≠ 0 := fun h =>
      hx (Or.inl (Or.inr (funext fun i => by rw [Subsingleton.elim i 0]; exact h)))
    by_cases hxl : x ∈ exampleLeftChild
    · have hxr : -x ∈ exampleRightChild := by
        rw [exampleLeftChild, mem_cube_iff] at hxl; rw [exampleRightChild, mem_cube_iff]
        intro i; rw [Subsingleton.elim i 0, Pi.neg_apply]
        have hgt : -1 < x 0 := lt_of_le_of_ne (hxl 0).1 hne_m1.symm
        exact ⟨by linarith [(hxl 0).2], by linarith⟩
      rw [Set.indicator_of_mem hxl, Set.indicator_of_mem hxr, heven]
    · have hxr : -x ∉ exampleRightChild := by
        intro hxr; apply hxl
        rw [exampleRightChild, mem_cube_iff] at hxr; rw [exampleLeftChild, mem_cube_iff]
        intro i; rw [Subsingleton.elim i 0]; have h0 := hxr 0; rw [Pi.neg_apply] at h0
        have hlt : x 0 < 0 := lt_of_le_of_ne (by linarith) hne_0
        exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_notMem hxl, Set.indicator_of_notMem hxr]
  have hcomp : (∫ x : Fin 1 → ℝ, exampleRightChild.indicator f (-x) ∂volume) =
      ∫ x : Fin 1 → ℝ, exampleRightChild.indicator f x ∂volume :=
    measurePreserving_neg_fin1.integral_comp
      (MeasurableEquiv.neg (Fin 1 → ℝ)).measurableEmbedding (exampleRightChild.indicator f)
  rw [integral_congr_ae hae, hcomp, sub_self]
/-- In Example 1 (`main.tex` lines 229–230), for
$V_2 = \{1, x^2\}$, $L^2_{I,U,V_2}(\mathrm{volume}) = L^2_{I,U,V_0}(\mathrm{volume})$. -/
theorem alpertSpace_exampleV2_eq_exampleV0 {D : Set (Set (Fin 1 → ℝ))} (hD : IsDyadicGrid D)
    (hI : exampleInterval ∈ D) (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    alpertSpace volume D exampleInterval exampleU exampleV2 =
      alpertSpace volume D exampleInterval exampleU exampleV0 := by
  have hloc : MemL2Loc (volume : Measure (Fin 1 → ℝ)) (fun x : Fin 1 → ℝ => (x 0) ^ 2) :=
    memL2Loc_of_continuous volume ((continuous_apply 0).pow 2)
  have horth_haar : inner ℝ haarWavelet
      (restrictToLp volume exampleInterval (fun x : Fin 1 → ℝ => (x 0) ^ 2)) = 0 :=
    inner_haarWavelet_of_even hloc fun x => by simp
  refine alpertSpace_insert_eq_self_of_orthogonal fun g hg => ?_
  rw [alpertSpace_exampleV0_eq_span_haarWavelet hD hI hIl hIr,
    Submodule.mem_span_singleton] at hg
  rcases hg with ⟨a, rfl⟩; rw [inner_smul_left, horth_haar, MulZeroClass.mul_zero]
/-- In Example 1 (`main.tex` lines 229–230),
$\dim_{\mathbb{R}} L^2_{I,U,V_2}(\mathrm{volume}) = 1$. -/
theorem finrank_alpertSpace_exampleV2 {D : Set (Set (Fin 1 → ℝ))} (hD : IsDyadicGrid D)
    (hI : exampleInterval ∈ D) (hIl : exampleLeftChild ∈ D) (hIr : exampleRightChild ∈ D) :
    Module.finrank ℝ (alpertSpace volume D exampleInterval exampleU exampleV2) = 1 := by
  rw [alpertSpace_exampleV2_eq_exampleV0 hD hI hIl hIr,
    finrank_alpertSpace_exampleV0 hD hI hIl hIr]
/-- Complete statement of Example 1 (`main.tex` lines 225–230). -/
theorem example1_extra_orthogonality :
    alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV0 =
      Submodule.span ℝ {haarWavelet} ∧
    Module.finrank ℝ (alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV0) = 1 ∧
    alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV1 = ⊥ ∧
    Module.finrank ℝ (alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV1) = 0 ∧
    alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV2 =
      alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV0 ∧
    Module.finrank ℝ
      (alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV2) = 1 := by
  have hD := isDyadicGrid_exampleDyadicGrid
  have hI := exampleInterval_mem_exampleDyadicGrid
  have hIl := exampleLeftChild_mem_exampleDyadicGrid
  have hIr := exampleRightChild_mem_exampleDyadicGrid
  exact ⟨alpertSpace_exampleV0_eq_span_haarWavelet hD hI hIl hIr,
    finrank_alpertSpace_exampleV0 hD hI hIl hIr, alpertSpace_exampleV1_eq_bot hD hI hIl hIr,
    finrank_alpertSpace_exampleV1 hD hI hIl hIr, alpertSpace_exampleV2_eq_exampleV0 hD hI hIl hIr,
    finrank_alpertSpace_exampleV2 hD hI hIl hIr⟩
/-! ## 6. Simple Dimension Equality (Corollary 1, `main.tex` lines 236–244) -/
/-- Additive form of Corollary 1 (`main.tex` lines 236–244). -/
theorem finrank_alpertSpace_add_finrank_componentSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (hUloc : U ⊆ l2Loc μ) (hVU : V ⊆ U) :
    Module.finrank ℝ (alpertSpace μ D Q U V) + Module.finrank ℝ (componentSpace μ Q V) =
      ∑ Q' ∈ (hD.finite_children hQ).toFinset, Module.finrank ℝ (componentSpace μ Q' U) := by
  have : FiniteDimensional ℝ (alpertAmbientSpace μ D Q U) :=
    finiteDimensional_alpertAmbientSpace μ hD hQ hU
  have hle : componentSpace μ Q V ≤ alpertAmbientSpace μ D Q U :=
    (componentSpace_mono hVU).trans (componentSpace_le_alpertAmbientSpace hD hQ)
  have horth := Submodule.finrank_add_inf_finrank_orthogonal hle
  rw [inf_comm, ← alpertSpace_eq_inf_orthogonal (hD.isCube Q hQ) (hVU.trans hUloc),
    add_comm, finrank_alpertAmbientSpace μ hD hQ hU] at horth
  exact horth
/-- Corollary 1 (`main.tex` lines 236–244). -/
theorem simple_dimension_equality {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (hUloc : U ⊆ l2Loc μ) (hVU : V ⊆ U) :
    Module.finrank ℝ (alpertSpace μ D Q U V) =
      (∑ Q' ∈ (hD.finite_children hQ).toFinset, Module.finrank ℝ (componentSpace μ Q' U)) -
        Module.finrank ℝ (componentSpace μ Q V) := by
  have h := finrank_alpertSpace_add_finrank_componentSpace μ hD hQ hU hUloc hVU; omega
/-! ## 7. Erratum Counterexample for Unmatched $V \neq U$ (`main.tex` line 137) -/
/-- Counterexample to the literal identity $L^2_{Q,U,\varnothing}(\mu) = L^2_{Q,U,V}(\mu) \oplus
P_{Q,U}(\mu)$ stated at `main.tex` line 137 when $V \neq U$: on Example 1 (`volume`,
`exampleDyadicGrid`, $I = [-1, 1)$, $U = \{1\}$, $V_1 = \{1, x\}$),
$L^2_{I,U,V_1}(\mathrm{volume}) \oplus P_{I,U}(\mathrm{volume}) \neq
L^2_{I,U,\varnothing}(\mathrm{volume})$. -/
theorem erratum_line137_counterexample :
    alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleV1 ⊔
        componentSpace volume exampleInterval exampleU ≠
      alpertAmbientSpace volume exampleDyadicGrid exampleInterval exampleU := by
  intro h_eq
  have hD := isDyadicGrid_exampleDyadicGrid
  have hI := exampleInterval_mem_exampleDyadicGrid
  have hIl := exampleLeftChild_mem_exampleDyadicGrid
  have hIr := exampleRightChild_mem_exampleDyadicGrid
  have hUfin : exampleU.Finite := Set.finite_singleton _
  have hUloc : exampleU ⊆ l2Loc (volume : Measure (Fin 1 → ℝ)) := by
    rintro p rfl; exact mem_l2Loc_iff.mpr (memL2Loc_one volume)
  have h1 : ∀ p ∈ exampleU, MemLp (exampleInterval.indicator p) 2
      (volume : Measure (Fin 1 → ℝ)) := by
    rintro p rfl; exact (memL2Loc_one volume).memLp_indicator_cube isCube_exampleInterval
  have hcomp_span : componentSpace (volume : Measure (Fin 1 → ℝ)) exampleInterval exampleU =
      Submodule.span ℝ {restrictToLp (volume : Measure (Fin 1 → ℝ)) exampleInterval 1} := by
    rw [componentSpace_eq_span_image h1, exampleU, Set.image_singleton]
  have hne : restrictToLp (volume : Measure (Fin 1 → ℝ)) exampleInterval 1 ≠ 0 := by
    intro h0
    have hi := inner_restrictToLp_exampleChild_one isCube_exampleLeftChild
      exampleLeftChild_subset_exampleInterval (memL2Loc_one volume)
    rw [h0, inner_zero_right, Pi.one_def, exampleLeftChild, integral_unitCube_one] at hi
    norm_num at hi
  have hfin_comp : Module.finrank ℝ
      (componentSpace (volume : Measure (Fin 1 → ℝ)) exampleInterval exampleU) = 1 := by
    rw [hcomp_span]; exact finrank_span_singleton hne
  have hlhs : Module.finrank ℝ ↥(alpertSpace volume exampleDyadicGrid exampleInterval
      exampleU exampleV1 ⊔ componentSpace volume exampleInterval exampleU) = 1 := by
    rw [alpertSpace_exampleV1_eq_bot hD hI hIl hIr, bot_sup_eq, hfin_comp]
  have hfin_v0 : Module.finrank ℝ
      (alpertSpace volume exampleDyadicGrid exampleInterval exampleU exampleU) = 1 :=
    finrank_alpertSpace_exampleV0 hD hI hIl hIr
  have hrhs_add := finrank_alpertSpace_add_finrank_componentSpace volume hD hI hUfin hUloc
    (Subset.refl exampleU)
  rw [← finrank_alpertAmbientSpace volume hD hI hUfin, hfin_v0, hfin_comp] at hrhs_add
  have hfin_eq := congrArg (fun S : Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin 1 → ℝ))) =>
    Module.finrank ℝ S) h_eq
  omega
end Papers.arxiv_2503_21046
