module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12169.CoalescingDuality
public import Papers.arxiv_2506_12169.DegreeAsymptotics

/-!
# Disconnected Voter Consensus, Component Factorization, and Local Degree Functionals

This module formalizes component-local voter consensus, disjoint-union multigraph factorization,
induced strongly and weakly connected components, and component-restricted degree functionals from
Section III.B.1 of Avena, Capannoli, Garlaschelli, and Hazra, *Voter model on heterogeneous
directed networks* (`arXiv:2506.12169v3`), under standard Lean axioms.

## Main declarations

* `DirectedMultigraph.MutuallyReachable`, `DirectedMultigraph.SameWeakComponent`,
  `DirectedMultigraph.IsWeaklyConnected`, `DirectedMultigraph.IsComponentConsensus`,
  `nonLocalConsensusInd`, `localConsensusSurvivalFrom`, `localConsensusSurvival`,
  `expectedLocalConsensusTime`: weak and strong component relations, absorbing states of
  `voterRate G` on possibly disconnected networks, agreement with `expectedConsensusTime` on
  weakly/strongly connected networks, and uniform exponential decay when weak components are
  strongly connected.
* `DirectedMultigraph.disjointSum`, `voterGenerator_disjointSum`,
  `coalescingRate_disjointSum_of_isLeft`, `disconnectedTwoComp`,
  `disconnectedTwoComp_consensus_vs_local`: disjoint-union multigraph factorization and concrete
  two-component benchmark contrasting global and local consensus survival.
* `DirectedMultigraph.induce`, `DirectedMultigraph.IsWeakComponent`,
  `DirectedMultigraph.IsLargestWeakComponent`, `DirectedMultigraph.IsStrongComponent`,
  `DirectedMultigraph.IsLargestStrongComponent`, `localEmpMoment`, `localSoodRednerScale`,
  `localDcmTheta`: induced sub-multigraphs, existence of largest weak and strong components on
  nonempty finite networks, and local Sood--Redner and DCM prefactor functionals.

## Source correspondence

* Section III.B.1 (*Connectivity*, `main.tex` line 1274): redefinition of consensus time on
  disconnected graphs as the first time all connected components reach local consensus, together
  with local degree moments and prefactors on the largest connected component (LCC) and largest
  strongly connected component (LSCC).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics BigOperators ENNReal Topology unitInterval

namespace Papers.arxiv_2506_12169
/-! ### 1. Component Connectivity, Absorbing States, and Local Voter Consensus -/

namespace DirectedMultigraph
section Connectivity
variable {V : Type*}

/-- Mutual directed reachability: `x` and `y` lie in the same strongly connected component of `G`.
-/
def MutuallyReachable (G : DirectedMultigraph V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) x y ∧
    Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) y x
theorem mutuallyReachable_def (G : DirectedMultigraph V) (x y : V) :
    G.MutuallyReachable x y = (Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) x y ∧
      Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) y x) := rfl
@[simp, grind =] theorem mutuallyReachable_iff (G : DirectedMultigraph V) (x y : V) :
    G.MutuallyReachable x y ↔ Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) x y ∧
      Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) y x := Iff.rfl
@[refl] theorem MutuallyReachable.refl (G : DirectedMultigraph V) (x : V) :
    G.MutuallyReachable x x := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
@[symm] theorem MutuallyReachable.symm {G : DirectedMultigraph V} {x y : V}
    (h : G.MutuallyReachable x y) : G.MutuallyReachable y x := ⟨h.2, h.1⟩
theorem MutuallyReachable.trans {G : DirectedMultigraph V} {x y z : V}
    (hxy : G.MutuallyReachable x y) (hyz : G.MutuallyReachable y z) :
    G.MutuallyReachable x z := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- Weak connectivity relation on the underlying undirected support of `G`. -/
def SameWeakComponent (G : DirectedMultigraph V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b ∨ 0 < G.adj b a) x y
theorem sameWeakComponent_def (G : DirectedMultigraph V) (x y : V) : G.SameWeakComponent x y =
    Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b ∨ 0 < G.adj b a) x y := rfl
@[simp, grind =] theorem sameWeakComponent_iff (G : DirectedMultigraph V) (x y : V) :
    G.SameWeakComponent x y ↔
      Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b ∨ 0 < G.adj b a) x y := Iff.rfl
@[refl] theorem SameWeakComponent.refl (G : DirectedMultigraph V) (x : V) :
    G.SameWeakComponent x x := Relation.ReflTransGen.refl
@[symm] theorem SameWeakComponent.symm {G : DirectedMultigraph V} {x y : V}
    (h : G.SameWeakComponent x y) : G.SameWeakComponent y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ huv ih => exact Relation.ReflTransGen.head huv.symm ih
theorem SameWeakComponent.trans {G : DirectedMultigraph V} {x y z : V}
    (hxy : G.SameWeakComponent x y) (hyz : G.SameWeakComponent y z) :
    G.SameWeakComponent x z := Relation.ReflTransGen.trans hxy hyz

theorem MutuallyReachable.sameWeakComponent {G : DirectedMultigraph V} {x y : V}
    (h : G.MutuallyReachable x y) : G.SameWeakComponent x y := by
  have hp := h.1; clear h
  induction hp with
  | refl => exact SameWeakComponent.refl G x
  | @tail _ _ _ huv ih => exact ih.tail (Or.inl huv)

/-- On any symmetric multigraph, weak connectivity coincides with mutual reachability. -/
theorem sameWeakComponent_iff_mutuallyReachable_of_isSymmetric {G : DirectedMultigraph V}
    (hsym : G.IsSymmetric) (x y : V) : G.SameWeakComponent x y ↔ G.MutuallyReachable x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.sameWeakComponent⟩
  have hdir : Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) x y := by
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih => exact ih.tail (huv.elim id fun hvu ↦ hsym u v ▸ hvu)
  clear h
  refine ⟨hdir, ?_⟩
  induction hdir with
  | refl => exact .refl
  | @tail u v _ huv ih => exact Relation.ReflTransGen.head (hsym v u ▸ huv) ih

/-- Global weak connectivity: all vertices belong to a single weak component. -/
def IsWeaklyConnected (G : DirectedMultigraph V) : Prop := ∀ x y : V, G.SameWeakComponent x y
theorem isWeaklyConnected_def (G : DirectedMultigraph V) :
    G.IsWeaklyConnected = ∀ x y : V, G.SameWeakComponent x y := rfl
@[simp, grind =] theorem isWeaklyConnected_iff (G : DirectedMultigraph V) :
    G.IsWeaklyConnected ↔ ∀ x y : V, G.SameWeakComponent x y := Iff.rfl
theorem IsStronglyConnected.isWeaklyConnected {G : DirectedMultigraph V}
    (hsc : G.IsStronglyConnected) : G.IsWeaklyConnected :=
  fun x y ↦ MutuallyReachable.sameWeakComponent ⟨hsc x y, hsc y x⟩

/-- Componentwise local consensus: vertices in the same weak component hold identical opinions. -/
def IsComponentConsensus (G : DirectedMultigraph V) (η : V → Bool) : Prop :=
  ∀ x y : V, G.SameWeakComponent x y → η x = η y
theorem isComponentConsensus_def (G : DirectedMultigraph V) (η : V → Bool) :
    G.IsComponentConsensus η = ∀ x y : V, G.SameWeakComponent x y → η x = η y := rfl
@[simp, grind =] theorem isComponentConsensus_iff (G : DirectedMultigraph V) (η : V → Bool) :
    G.IsComponentConsensus η ↔ ∀ x y : V, G.SameWeakComponent x y → η x = η y := Iff.rfl
theorem isComponentConsensus_allZero (G : DirectedMultigraph V) :
    G.IsComponentConsensus (allZero : V → Bool) := fun _ _ _ ↦ rfl
theorem isComponentConsensus_allOne (G : DirectedMultigraph V) :
    G.IsComponentConsensus (allOne : V → Bool) := fun _ _ _ ↦ rfl
theorem isComponentConsensus_of_isMonochromatic (G : DirectedMultigraph V) {η : V → Bool}
    (h : IsMonochromatic η) : G.IsComponentConsensus η := by
  rcases h with rfl | rfl <;> [exact G.isComponentConsensus_allZero;
    exact G.isComponentConsensus_allOne]
theorem isComponentConsensus_flipConfig (G : DirectedMultigraph V) (η : V → Bool) :
    G.IsComponentConsensus (ProbabilityTheory.flipConfig η) ↔ G.IsComponentConsensus η := by
  simp [IsComponentConsensus]

/-- On a weakly connected network, componentwise consensus coincides with global monochromaticity.
-/
theorem isComponentConsensus_iff_isMonochromatic_of_isWeaklyConnected {G : DirectedMultigraph V}
    (hw : G.IsWeaklyConnected) (η : V → Bool) : G.IsComponentConsensus η ↔ IsMonochromatic η := by
  refine ⟨fun hcc ↦ ?_, G.isComponentConsensus_of_isMonochromatic⟩
  by_cases hV : Nonempty V
  · obtain ⟨x₀⟩ := hV; cases hb : η x₀
    · exact Or.inl (funext fun x ↦ (hcc x x₀ (hw x x₀)).trans hb)
    · exact Or.inr (funext fun x ↦ (hcc x x₀ (hw x x₀)).trans hb)
  · rw [not_nonempty_iff] at hV; exact Or.inl (funext isEmptyElim)

theorem IsComponentConsensus.voterUpdate_eq_self [DecidableEq V] {G : DirectedMultigraph V}
    {η : V → Bool} (hcc : G.IsComponentConsensus η) {x y : V} (hadj : 0 < G.adj x y) :
    voterUpdate η x y = η :=
  voterUpdate_eq_self_of_eq (hcc x y (Relation.ReflTransGen.single (Or.inl hadj)))

/-- Every `IsComponentConsensus` configuration is an absorbing state of `voterRate G`. -/
theorem IsComponentConsensus.voterRate_of_ne [Fintype V] [DecidableEq V] {G : DirectedMultigraph V}
    {η : V → Bool} (hcc : G.IsComponentConsensus η) {ξ : V → Bool} (hξ : η ≠ ξ) :
    voterRate G η ξ = 0 := by
  rw [voterRate_def]; refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rcases Nat.eq_zero_or_pos (G.adj x y) with h0 | hpos
  · simp [G.rwRate_def, h0]
  · rw [hcc.voterUpdate_eq_self hpos, ite_eq_right_iff]; exact fun hEq ↦ absurd hEq hξ

/-- The pull voter generator vanishes at every `IsComponentConsensus` configuration. -/
theorem IsComponentConsensus.voterGenerator_eq_zero [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} {η : V → Bool} (hcc : G.IsComponentConsensus η)
    (f : (V → Bool) → ℝ) : voterGenerator G f η = 0 := by
  rw [voterGenerator_eq_sum]; refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rcases Nat.eq_zero_or_pos (G.adj x y) with h0 | hpos
  · simp [G.rwRate_def, h0]
  · rw [hcc.voterUpdate_eq_self hpos, sub_self, mul_zero]

/-- The continuous-time voter semigroup fixes every `IsComponentConsensus` configuration. -/
theorem IsComponentConsensus.jumpSemigroup_voterRate_eq [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} {η : V → Bool} (hcc : G.IsComponentConsensus η)
    (f : (V → Bool) → ℝ) (t : ℝ) : ProbabilityTheory.jumpSemigroup (voterRate G) t f η = f η :=
  jumpSemigroup_voterRate_eq_self_of_absorbing G (fun _ ↦ hcc.voterRate_of_ne) f t

theorem isComponentConsensus_iff_voterUpdate_eq_self [DecidableEq V] (G : DirectedMultigraph V)
    (η : V → Bool) :
    G.IsComponentConsensus η ↔ ∀ x y : V, 0 < G.adj x y → voterUpdate η x y = η := by
  refine ⟨fun hcc _ _ hadj ↦ hcc.voterUpdate_eq_self hadj, fun hfix x y hxy ↦ ?_⟩
  have hstep : ∀ {a b : V}, (0 < G.adj a b ∨ 0 < G.adj b a) → η a = η b := fun hab ↦
    hab.elim (fun h ↦ (congrFun (hfix _ _ h) _).symm.trans (voterUpdate_same η _ _))
      (fun h ↦ ((congrFun (hfix _ _ h) _).symm.trans (voterUpdate_same η _ _)).symm)
  induction hxy with | refl => rfl | @tail _ _ _ huv ih => exact ih.trans (hstep huv)

/-- On any finite directed multigraph with positive out-degrees, the absorbing configurations of
`voterRate G` are precisely the componentwise consensus configurations `G.IsComponentConsensus η`.
-/
theorem isComponentConsensus_iff_voterRate_eq_zero [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) (η : V → Bool) :
    G.IsComponentConsensus η ↔ ∀ ξ : V → Bool, η ≠ ξ → voterRate G η ξ = 0 := by
  rw [isComponentConsensus_iff_voterUpdate_eq_self]
  refine ⟨fun hfix ξ hξ ↦
      ((G.isComponentConsensus_iff_voterUpdate_eq_self η).mpr hfix).voterRate_of_ne hξ,
    fun habs x y hadj ↦ ?_⟩
  by_contra hne
  exact (voterRate_voterUpdate_pos η ((G.rwRate_pos_iff hpos x y).mpr hadj)).ne'
    (habs (voterUpdate η x y) (Ne.symm hne))

end Connectivity
end DirectedMultigraph

section LocalConsensusTime
variable {V : Type*}

/-- Indicator observable $\mathbf{1}_{\neg \mathrm{IsComponentConsensus}(G, \eta)}$. -/
def nonLocalConsensusInd (G : DirectedMultigraph V) (η : V → Bool) : ℝ :=
  @ite ℝ (G.IsComponentConsensus η) (Classical.propDecidable _) 0 1
theorem nonLocalConsensusInd_def (G : DirectedMultigraph V) (η : V → Bool) :
    nonLocalConsensusInd G η =
      @ite ℝ (G.IsComponentConsensus η) (Classical.propDecidable _) 0 1 := rfl
theorem DirectedMultigraph.IsComponentConsensus.nonLocalConsensusInd_eq_zero
    {G : DirectedMultigraph V} {η : V → Bool} (hcc : G.IsComponentConsensus η) :
    nonLocalConsensusInd G η = 0 := by rw [nonLocalConsensusInd, ite_eq_left hcc]
theorem nonLocalConsensusInd_of_not_isComponentConsensus {G : DirectedMultigraph V} {η : V → Bool}
    (hη : ¬ G.IsComponentConsensus η) : nonLocalConsensusInd G η = 1 := by
  rw [nonLocalConsensusInd, ite_eq_right hη]
theorem nonLocalConsensusInd_nonneg (G : DirectedMultigraph V) (η : V → Bool) :
    0 ≤ nonLocalConsensusInd G η := by rw [nonLocalConsensusInd]; split_ifs <;> norm_num
theorem nonLocalConsensusInd_le_one (G : DirectedMultigraph V) (η : V → Bool) :
    nonLocalConsensusInd G η ≤ 1 := by rw [nonLocalConsensusInd]; split_ifs <;> norm_num
theorem nonLocalConsensusInd_le_nonConsensusInd (G : DirectedMultigraph V) (η : V → Bool) :
    nonLocalConsensusInd G η ≤ nonConsensusInd η := by
  by_cases hm : IsMonochromatic η
  · rw [(G.isComponentConsensus_of_isMonochromatic hm).nonLocalConsensusInd_eq_zero]
    exact nonConsensusInd_nonneg η
  · rw [nonConsensusInd_of_not_isMonochromatic hm]; exact nonLocalConsensusInd_le_one G η
@[simp] theorem nonLocalConsensusInd_flipConfig (G : DirectedMultigraph V) (η : V → Bool) :
    nonLocalConsensusInd G (ProbabilityTheory.flipConfig η) = nonLocalConsensusInd G η := by
  rw [nonLocalConsensusInd, nonLocalConsensusInd]
  have hiff := G.isComponentConsensus_flipConfig η; split_ifs <;> tauto
theorem nonLocalConsensusInd_eq_of_isWeaklyConnected {G : DirectedMultigraph V}
    (hw : G.IsWeaklyConnected) : nonLocalConsensusInd G = nonConsensusInd := by
  ext η; rw [nonLocalConsensusInd, nonConsensusInd_def]
  have hiff := G.isComponentConsensus_iff_isMonochromatic_of_isWeaklyConnected hw η
  rw [isMonochromatic_iff] at hiff; split_ifs <;> tauto

private theorem exists_edge_along_path_into_target {G : DirectedMultigraph V} {A : V → Prop}
    {u v : V} (hp : Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) u v) :
    ¬ A u → A v → ∃ x y : V, ¬ A x ∧ A y ∧ 0 < G.adj x y := by
  induction hp with
  | refl => intro hu hv; exact absurd hv hu
  | @tail w z _ hwz ih =>
    intro hu hz; by_cases hw : A w <;> [exact ih hu hw; exact ⟨w, z, hw, hz, hwz⟩]

section FiniteLocalConsensus
variable [Fintype V] [DecidableEq V]

/-- Pointwise local-consensus survival probability
$\mathbf{P}_\eta(\tau_{\mathrm{cons}}^{\mathrm{loc}} > t)$. -/
def localConsensusSurvivalFrom (G : DirectedMultigraph V) (η : V → Bool) (t : ℝ) : ℝ :=
  ProbabilityTheory.jumpSemigroup (voterRate G) t (nonLocalConsensusInd G) η
theorem localConsensusSurvivalFrom_def (G : DirectedMultigraph V) (η : V → Bool) (t : ℝ) :
    localConsensusSurvivalFrom G η t =
      ProbabilityTheory.jumpSemigroup (voterRate G) t (nonLocalConsensusInd G) η := rfl
@[simp] theorem localConsensusSurvivalFrom_zero (G : DirectedMultigraph V) (η : V → Bool) :
    localConsensusSurvivalFrom G η 0 = nonLocalConsensusInd G η := by
  simp [localConsensusSurvivalFrom]
theorem DirectedMultigraph.IsComponentConsensus.localConsensusSurvivalFrom_eq_zero
    {G : DirectedMultigraph V} {η : V → Bool} (hcc : G.IsComponentConsensus η) (t : ℝ) :
    localConsensusSurvivalFrom G η t = 0 := by
  rw [localConsensusSurvivalFrom_def, hcc.jumpSemigroup_voterRate_eq,
    hcc.nonLocalConsensusInd_eq_zero]
theorem localConsensusSurvivalFrom_nonneg (G : DirectedMultigraph V) (η : V → Bool) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ localConsensusSurvivalFrom G η t :=
  ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_voterRate G) ht
    (nonLocalConsensusInd_nonneg G) η
theorem localConsensusSurvivalFrom_le_consensusSurvivalFrom (G : DirectedMultigraph V)
    (η : V → Bool) {t : ℝ} (ht : 0 ≤ t) :
    localConsensusSurvivalFrom G η t ≤ consensusSurvivalFrom G η t :=
  ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) ht
    (nonLocalConsensusInd_le_nonConsensusInd G) η

theorem voterGenerator_nonLocalConsensusInd_nonpos (G : DirectedMultigraph V) (η : V → Bool) :
    voterGenerator G (nonLocalConsensusInd G) η ≤ 0 := by
  by_cases hcc : G.IsComponentConsensus η
  · exact (hcc.voterGenerator_eq_zero _).le
  · rw [voterGenerator_eq_sum]
    refine Finset.sum_nonpos fun x _ ↦ Finset.sum_nonpos fun y _ ↦
      mul_nonpos_of_nonneg_of_nonpos (G.rwRate_nonneg x y) ?_
    rw [nonLocalConsensusInd_of_not_isComponentConsensus hcc]
    linarith [nonLocalConsensusInd_le_one G (voterUpdate η x y)]

/-- `t ↦ localConsensusSurvivalFrom G η t` is antitone on `[0, ∞)`. -/
theorem localConsensusSurvivalFrom_antitoneOn (G : DirectedMultigraph V) (η : V → Bool) :
    AntitoneOn (localConsensusSurvivalFrom G η) (Set.Ici 0) := by
  intro s hs t ht hst
  have hgen_le : ∀ ξ, ProbabilityTheory.jumpSemigroup (voterRate G) (t - s)
      (nonLocalConsensusInd G) ξ ≤ nonLocalConsensusInd G ξ := fun ξ ↦ by
    have hd := fun u (_ : u ∈ Set.Ici (0 : ℝ)) ↦
      ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (voterRate G) (nonLocalConsensusInd G) ξ u
    have hnp : ∀ u ∈ Set.Ici (0 : ℝ), ProbabilityTheory.jumpSemigroup (voterRate G) u
        (ProbabilityTheory.jumpGenerator (voterRate G) (nonLocalConsensusInd G)) ξ ≤ 0 :=
      fun u hu ↦ by
        rw [← voterGenerator_def]
        simpa using ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) hu
          (g := 0) (fun ζ ↦ voterGenerator_nonLocalConsensusInd_nonpos G ζ) ξ
    simpa using antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).deriv ▸ hnp u (interior_subset hu))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sub_nonneg.mpr hst)) (sub_nonneg.mpr hst)
  rw [localConsensusSurvivalFrom_def, show t = s + (t - s) by ring,
    ProbabilityTheory.jumpSemigroup_apply_add]
  exact ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) hs hgen_le η

/-- Local-consensus survival probability $\mathbf{P}_u(\tau_{\mathrm{cons}}^{u,\mathrm{loc}} > t)$.
-/
def localConsensusSurvival (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) : ℝ :=
  ∫ η, localConsensusSurvivalFrom G η t ∂(ProbabilityTheory.bernoulliHomMeasure V u)
theorem localConsensusSurvival_def (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) :
    localConsensusSurvival G u t =
      ∫ η, localConsensusSurvivalFrom G η t ∂(ProbabilityTheory.bernoulliHomMeasure V u) := rfl

/-- Expected local consensus time $\mathbf{E}_u[\tau_{\mathrm{cons}}^{u,\mathrm{loc}}]$. -/
def expectedLocalConsensusTime (G : DirectedMultigraph V) (u : unitInterval) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), localConsensusSurvival G u t
theorem expectedLocalConsensusTime_def (G : DirectedMultigraph V) (u : unitInterval) :
    expectedLocalConsensusTime G u = ∫ t in Set.Ioi (0 : ℝ), localConsensusSurvival G u t := rfl

@[simp] theorem expectedLocalConsensusTime_symm (G : DirectedMultigraph V) (u : unitInterval) :
    expectedLocalConsensusTime G (unitInterval.symm u) = expectedLocalConsensusTime G u := by
  have hpt : ∀ (t : ℝ) (η : V → Bool),
      localConsensusSurvivalFrom G (ProbabilityTheory.flipConfig η) t =
        localConsensusSurvivalFrom G η t := fun t η ↦ by
    rw [localConsensusSurvivalFrom_def, ← jumpSemigroup_voterRate_comp_flipConfig]
    simp_rw [nonLocalConsensusInd_flipConfig]; rfl
  simp_rw [expectedLocalConsensusTime_def, localConsensusSurvival_def,
    ← ProbabilityTheory.map_flipConfig_bernoulliHomMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [integral_map ProbabilityTheory.measurable_flipConfig.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simp_rw [hpt t]

/-- On a strongly connected network, `expectedLocalConsensusTime` agrees with
`expectedConsensusTime`. -/
theorem expectedLocalConsensusTime_eq_of_isStronglyConnected {G : DirectedMultigraph V}
    (hsc : G.IsStronglyConnected) (u : unitInterval) :
    expectedLocalConsensusTime G u = expectedConsensusTime G u := by
  simp_rw [expectedLocalConsensusTime_def, expectedConsensusTime_def, localConsensusSurvival_def,
    consensusSurvival_def, localConsensusSurvivalFrom_def, consensusSurvivalFrom_def,
    nonLocalConsensusInd_eq_of_isWeaklyConnected hsc.isWeaklyConnected]

theorem reachable_isComponentConsensus_of_weak_eq_strong {G : DirectedMultigraph V}
    (hpos : G.HasPosOutDeg)
    (hcomp : ∀ x y : V, G.SameWeakComponent x y → G.MutuallyReachable x y) (η : V → Bool) :
    ∃ ξ : V → Bool, G.IsComponentConsensus ξ ∧
      Relation.ReflTransGen (fun ζ₁ ζ₂ ↦ ζ₁ ≠ ζ₂ ∧ 0 < voterRate G ζ₁ ζ₂) η ξ := by
  classical
  let nonConsVerts (ζ : V → Bool) : Finset V :=
    Finset.univ.filter fun z ↦ ∃ w : V, G.SameWeakComponent z w ∧ ζ z ≠ ζ w
  have hhomog : ∀ (v₀ : V) (k : ℕ) (ζ : V → Bool),
      #(Finset.univ.filter fun z ↦ G.SameWeakComponent v₀ z ∧ ζ z ≠ ζ v₀) = k →
      ∃ ζ' : V → Bool, (∀ z : V, ¬ G.SameWeakComponent v₀ z → ζ' z = ζ z) ∧
        (∀ z : V, G.SameWeakComponent v₀ z → ζ' z = ζ v₀) ∧
        Relation.ReflTransGen (fun ζ₁ ζ₂ ↦ ζ₁ ≠ ζ₂ ∧ 0 < voterRate G ζ₁ ζ₂) ζ ζ' := by
    intro v₀ k; induction k with
    | zero =>
      intro ζ hk; refine ⟨ζ, fun _ _ ↦ rfl, fun z hz ↦ ?_, .refl⟩; by_contra hne
      exact Finset.card_eq_zero.mp hk ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hne⟩ |> Finset.notMem_empty z
    | succ m ih =>
      intro ζ hk
      obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp (by omega :
        0 < #(Finset.univ.filter fun z ↦ G.SameWeakComponent v₀ z ∧ ζ z ≠ ζ v₀))
      obtain ⟨hw₀_c, hw₀_ne⟩ := (Finset.mem_filter.mp hw₀_mem).2
      obtain ⟨x, y, hxA, hyA, hxy⟩ := exists_edge_along_path_into_target
        (A := fun z ↦ G.SameWeakComponent v₀ z ∧ ζ z = ζ v₀) (hcomp w₀ v₀ hw₀_c.symm).1
        (fun h ↦ hw₀_ne h.2) ⟨DirectedMultigraph.SameWeakComponent.refl G v₀, rfl⟩
      have hx_comp : G.SameWeakComponent v₀ x :=
        hyA.1.trans (Relation.ReflTransGen.single (Or.inr hxy))
      have hx_ne : ζ x ≠ ζ v₀ := fun hEq ↦ hxA ⟨hx_comp, hEq⟩
      let ζ₁ := voterUpdate ζ x y
      have hne_step : ζ ≠ ζ₁ := fun hEq ↦ hx_ne ((congrFun hEq x).trans (by simp [ζ₁, hyA.2]))
      have hrate := voterRate_voterUpdate_pos ζ ((G.rwRate_pos_iff hpos x y).mpr hxy)
      have hv₀_eq : ζ₁ v₀ = ζ v₀ := voterUpdate_of_ne ζ (fun hEq ↦ hx_ne (hEq ▸ rfl))
      have hfilt : (Finset.univ.filter fun z ↦ G.SameWeakComponent v₀ z ∧ ζ₁ z ≠ ζ₁ v₀) =
          (Finset.univ.filter fun z ↦ G.SameWeakComponent v₀ z ∧ ζ z ≠ ζ v₀).erase x := by
        ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [ζ₁, hyA.2, *]
      have hk₁ : #(Finset.univ.filter fun z ↦ G.SameWeakComponent v₀ z ∧ ζ₁ z ≠ ζ₁ v₀) = m := by
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_comp,
          hx_ne⟩), hk, Nat.add_sub_cancel]
      obtain ⟨ζ', hout, hin, hpath⟩ := ih ζ₁ hk₁
      exact ⟨ζ', fun z hz ↦ (hout z hz).trans (voterUpdate_of_ne ζ (fun h ↦ hz (h ▸ hx_comp))),
        fun z hz ↦ (hin z hz).trans hv₀_eq, .head ⟨hne_step, hrate⟩ hpath⟩
  suffices hind : ∀ n : ℕ, ∀ ζ : V → Bool, #(nonConsVerts ζ) = n →
      ∃ ξ : V → Bool, G.IsComponentConsensus ξ ∧
        Relation.ReflTransGen (fun ζ₁ ζ₂ ↦ ζ₁ ≠ ζ₂ ∧ 0 < voterRate G ζ₁ ζ₂) ζ ξ from hind _ η rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ζ hn
    by_cases hcc : G.IsComponentConsensus ζ
    · exact ⟨ζ, hcc, .refl⟩
    · rw [DirectedMultigraph.isComponentConsensus_iff] at hcc; push Not at hcc
      obtain ⟨v₀, w₀, hvw, hne⟩ := hcc
      obtain ⟨ζ', hout, hin, hpath⟩ := hhomog v₀ _ ζ rfl
      have hsub : nonConsVerts ζ' ⊂ nonConsVerts ζ := by
        refine Finset.ssubset_iff_of_subset (fun z hz ↦ ?_) |>.mpr
          ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, w₀, hvw, hne⟩, ?_⟩
        · obtain ⟨w, hzw, hzw_ne⟩ := (Finset.mem_filter.mp hz).2
          by_cases hzv : G.SameWeakComponent v₀ z
          · exact absurd ((hin z hzv).trans (hin w (hzv.trans hzw)).symm) hzw_ne
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, w, hzw,
              by rwa [hout z hzv, hout w (fun hw ↦ hzv (hw.trans hzw.symm))] at hzw_ne⟩
        · simp only [nonConsVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro w hvw'; rw [hin v₀ (DirectedMultigraph.SameWeakComponent.refl G v₀), hin w hvw']
          exact not_not.mpr rfl
      obtain ⟨ξ, hξ, hrest⟩ := ih #(nonConsVerts ζ') (hn ▸ Finset.card_lt_card hsub) ζ' rfl
      exact ⟨ξ, hξ, hpath.trans hrest⟩

private theorem jumpSemigroup_pos_of_reflTransGen_voterRate {G : DirectedMultigraph V}
    {η ξ : V → Bool}
    (hp : Relation.ReflTransGen (fun ζ₁ ζ₂ ↦ ζ₁ ≠ ζ₂ ∧ 0 < voterRate G ζ₁ ζ₂) η ξ)
    {t : ℝ} (ht : 0 < t) {g : (V → Bool) → ℝ} (hg_nn : ∀ ζ, 0 ≤ g ζ) (hgξ : 0 < g ξ) :
    0 < ProbabilityTheory.jumpSemigroup (voterRate G) t g η := by
  have hq := hasNonnegOffDiag_voterRate G
  have hstep_pos : ∀ {u v : V → Bool}, u ≠ v → 0 < voterRate G u v → ∀ {f : (V → Bool) → ℝ},
      (∀ z, 0 ≤ f z) → 0 < f v → 0 < ProbabilityTheory.unifStepCLM (voterRate G) f u := by
    intro u v huv_ne huv f hf hfv; classical
    set r := ProbabilityTheory.unifClockRate (voterRate G)
    set s := ∑ y ∈ Finset.univ.erase u, voterRate G u y
    have hs_bound : s < r := by
      have h1 := (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase u) ↦
        le_abs_self (voterRate G u y)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
      have h2 := Finset.single_le_sum (f := fun w : V → Bool ↦ ∑ y, |voterRate G w y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      rw [show r = ProbabilityTheory.unifClockRate (voterRate G) from rfl,
        ProbabilityTheory.unifClockRate_def]; linarith
    have hcoef : 0 < 1 - r⁻¹ * s := by
      rwa [sub_pos, inv_mul_eq_div, div_lt_one (ProbabilityTheory.unifClockRate_pos _)]
    rw [ProbabilityTheory.unifStepCLM_apply, ProbabilityTheory.jumpGenerator_eq_sum_erase,
      show f u + r⁻¹ * ∑ y ∈ Finset.univ.erase u, voterRate G u y * (f y - f u) =
        (1 - r⁻¹ * s) * f u + r⁻¹ * ∑ y ∈ Finset.univ.erase u, voterRate G u y * f y by
        simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring]
    have hterm : 0 < r⁻¹ * ∑ y ∈ Finset.univ.erase u, voterRate G u y * f y :=
      mul_pos (inv_pos.mpr (ProbabilityTheory.unifClockRate_pos _))
        (Finset.sum_pos' (fun y hy ↦ mul_nonneg (hq (Finset.ne_of_mem_erase hy).symm) (hf y))
          ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv_ne, Finset.mem_univ v⟩, mul_pos huv hfv⟩)
    linarith [mul_nonneg hcoef.le (hf u)]
  have hex_pow : ∃ n : ℕ, 0 < (ProbabilityTheory.unifStepCLM (voterRate G) ^ n) g η := by
    induction hp generalizing g with
    | refl => exact ⟨0, hgξ⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih (ProbabilityTheory.unifStepCLM_nonneg hq hg_nn)
        (hstep_pos huv.1 huv.2 hg_nn hgξ)
      exact ⟨n + 1, by rwa [pow_succ, mul_apply_eq_comp]⟩
  obtain ⟨n, hn⟩ := hex_pow
  have hhas := ProbabilityTheory.hasSum_jumpSemigroup_unif (voterRate G) t g η
  have hr_pos := ProbabilityTheory.unifClockRate_pos (voterRate G)
  exact (mul_pos (mul_pos (Real.exp_pos _)
    (div_pos (pow_pos (mul_pos hr_pos ht) n) (Nat.cast_pos.mpr (Nat.factorial_pos n)))) hn).trans_le
    (by simpa using sum_le_hasSum ({n} : Finset ℕ) (fun m _ ↦ mul_nonneg (mul_nonneg
      (Real.exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg hr_pos.le ht.le) m)
        (Nat.cast_nonneg _))) (ProbabilityTheory.unifStepCLM_pow_nonneg hq m hg_nn η)) hhas)

/-- Uniform exponential decay of `localConsensusSurvivalFrom` on any finite multigraph whose weak
components are strongly connected with positive out-degrees. -/
theorem exists_localConsensusSurvivalFrom_le_exp {G : DirectedMultigraph V}
    (hpos : G.HasPosOutDeg)
    (hcomp : ∀ x y : V, G.SameWeakComponent x y → G.MutuallyReachable x y) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ η : V → Bool,
      localConsensusSurvivalFrom G η t ≤ C * Real.exp (-c * t) := by
  classical
  have hlt1 : ∀ η : V → Bool, localConsensusSurvivalFrom G η 1 < 1 := fun η ↦ by
    by_cases hcc : G.IsComponentConsensus η
    · rw [hcc.localConsensusSurvivalFrom_eq_zero]; exact zero_lt_one
    · let hit : (V → Bool) → ℝ := fun ζ ↦ if G.IsComponentConsensus ζ then 1 else 0
      have hpart : nonLocalConsensusInd G + hit = fun _ ↦ (1 : ℝ) := by
        ext ζ; dsimp only [Pi.add_apply, nonLocalConsensusInd, hit]; split_ifs <;> norm_num
      have h1 := congrFun (map_add (ProbabilityTheory.jumpSemigroup (voterRate G) 1)
        (nonLocalConsensusInd G) hit) η
      rw [hpart, ProbabilityTheory.jumpSemigroup_const, Pi.add_apply,
        ← localConsensusSurvivalFrom_def] at h1
      obtain ⟨ξ, hξ, hp⟩ := reachable_isComponentConsensus_of_weak_eq_strong hpos hcomp η
      have hpos_hit := jumpSemigroup_pos_of_reflTransGen_voterRate hp one_pos (g := hit)
        (fun ζ ↦ by dsimp only [hit]; split_ifs <;> norm_num)
        (by dsimp only [hit]; rw [ite_eq_left hξ]; exact zero_lt_one)
      dsimp only at h1; linarith
  let α : ℝ := max (Finset.univ.sup' Finset.univ_nonempty
    (fun η ↦ localConsensusSurvivalFrom G η 1)) (1 / 2)
  have hα_pos : 0 < α := by positivity
  have hα1 : α < 1 := max_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun η _ ↦ hlt1 η)
    (by norm_num)
  have hstep1 : ∀ η : V → Bool, localConsensusSurvivalFrom G η 1 ≤ α := fun η ↦
    (Finset.le_sup' (f := fun ζ ↦ localConsensusSurvivalFrom G ζ 1) (Finset.mem_univ η)).trans
      (le_max_left _ _)
  have hpow : ∀ (n : ℕ) (η : V → Bool), localConsensusSurvivalFrom G η n ≤ α ^ n := fun n ↦ by
    induction n with
    | zero => intro η; simp [nonLocalConsensusInd_le_one G η]
    | succ m ih =>
      intro η
      rw [localConsensusSurvivalFrom_def, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
        ProbabilityTheory.jumpSemigroup_apply_add]
      calc ProbabilityTheory.jumpSemigroup (voterRate G) (m : ℝ)
            (ProbabilityTheory.jumpSemigroup (voterRate G) 1 (nonLocalConsensusInd G)) η
          ≤ ProbabilityTheory.jumpSemigroup (voterRate G) (m : ℝ)
              (fun ζ ↦ α * nonLocalConsensusInd G ζ) η := by
            refine ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G)
              (Nat.cast_nonneg m) (fun ζ ↦ ?_) η
            by_cases hcc : G.IsComponentConsensus ζ
            · rw [← localConsensusSurvivalFrom_def, hcc.localConsensusSurvivalFrom_eq_zero,
                hcc.nonLocalConsensusInd_eq_zero, mul_zero]
            · rw [nonLocalConsensusInd_of_not_isComponentConsensus hcc, mul_one]; exact hstep1 ζ
        _ = α * localConsensusSurvivalFrom G η m := congrFun (ContinuousLinearMap.map_smul
            (ProbabilityTheory.jumpSemigroup (voterRate G) (m : ℝ)) α (nonLocalConsensusInd G)) η
        _ ≤ α ^ (m + 1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih η) hα_pos.le
  let c : ℝ := -Real.log α
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hα_pos hα1)
  refine ⟨α⁻¹, inv_pos.mpr hα_pos, c, hc_pos, fun t ht η ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  have htn1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  calc localConsensusSurvivalFrom G η t
      ≤ α ^ n := (localConsensusSurvivalFrom_antitoneOn G η (Nat.cast_nonneg n) ht
          (Nat.floor_le ht)).trans (hpow n η)
    _ = α⁻¹ * Real.exp (-c * ((n : ℝ) + 1)) := by
        have hexp : Real.exp (-c) = α := by simp [c, Real.exp_log hα_pos]
        rw [show -c * ((n : ℝ) + 1) = -c * (n : ℝ) + (-c) by ring, Real.exp_add,
          mul_comm (-c) (n : ℝ), Real.exp_nat_mul, hexp]; field_simp [hα_pos.ne']
    _ ≤ α⁻¹ * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hα_pos.le)

theorem exists_localConsensusSurvivalFrom_le_exp_of_isSymmetric {G : DirectedMultigraph V}
    (hsym : G.IsSymmetric) (hpos : G.HasPosOutDeg) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ η : V → Bool,
      localConsensusSurvivalFrom G η t ≤ C * Real.exp (-c * t) :=
  exists_localConsensusSurvivalFrom_le_exp hpos fun x y hxy ↦
    (G.sameWeakComponent_iff_mutuallyReachable_of_isSymmetric hsym x y).mp hxy

end FiniteLocalConsensus
end LocalConsensusTime

/-! ### 2. Disjoint-Union Factorization and Disconnected Consensus Benchmark -/

section DisjointSum
namespace DirectedMultigraph

/-- Disjoint union $G_1 \sqcup G_2$ of two directed multigraphs on `V₁ ⊕ V₂` with zero cross-edges.
-/
def disjointSum {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) :
    DirectedMultigraph (V₁ ⊕ V₂) where
  adj
    | Sum.inl x₁, Sum.inl y₁ => G₁.adj x₁ y₁
    | Sum.inr x₂, Sum.inr y₂ => G₂.adj x₂ y₂
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0

@[simp, grind =] theorem disjointSum_adj_inl_inl {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁)
    (G₂ : DirectedMultigraph V₂) (x₁ y₁ : V₁) :
    (G₁.disjointSum G₂).adj (Sum.inl x₁) (Sum.inl y₁) = G₁.adj x₁ y₁ := rfl
@[simp, grind =] theorem disjointSum_adj_inr_inr {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁)
    (G₂ : DirectedMultigraph V₂) (x₂ y₂ : V₂) :
    (G₁.disjointSum G₂).adj (Sum.inr x₂) (Sum.inr y₂) = G₂.adj x₂ y₂ := rfl
@[simp, grind =] theorem disjointSum_adj_inl_inr {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁)
    (G₂ : DirectedMultigraph V₂) (x₁ : V₁) (y₂ : V₂) :
    (G₁.disjointSum G₂).adj (Sum.inl x₁) (Sum.inr y₂) = 0 := rfl
@[simp, grind =] theorem disjointSum_adj_inr_inl {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁)
    (G₂ : DirectedMultigraph V₂) (x₂ : V₂) (y₁ : V₁) :
    (G₁.disjointSum G₂).adj (Sum.inr x₂) (Sum.inl y₁) = 0 := rfl
@[simp] theorem rwRate_disjointSum_inl_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) (x₁ y₁ : V₁) :
    (G₁.disjointSum G₂).rwRate (Sum.inl x₁) (Sum.inl y₁) = G₁.rwRate x₁ y₁ := by
  simp [rwRate_def, outDeg_def, Fintype.sum_sum_type]
@[simp] theorem rwRate_disjointSum_inr_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) (x₂ y₂ : V₂) :
    (G₁.disjointSum G₂).rwRate (Sum.inr x₂) (Sum.inr y₂) = G₂.rwRate x₂ y₂ := by
  simp [rwRate_def, outDeg_def, Fintype.sum_sum_type]
@[simp] theorem rwRate_disjointSum_inl_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) (x₁ : V₁) (y₂ : V₂) :
    (G₁.disjointSum G₂).rwRate (Sum.inl x₁) (Sum.inr y₂) = 0 := by simp [rwRate_def]
@[simp] theorem rwRate_disjointSum_inr_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) (x₂ : V₂) (y₁ : V₁) :
    (G₁.disjointSum G₂).rwRate (Sum.inr x₂) (Sum.inl y₁) = 0 := by simp [rwRate_def]

theorem isSymmetric_disjointSum_iff {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁)
    (G₂ : DirectedMultigraph V₂) :
    (G₁.disjointSum G₂).IsSymmetric ↔ G₁.IsSymmetric ∧ G₂.IsSymmetric := by
  refine ⟨fun h ↦ ⟨fun x y ↦ h (.inl x) (.inl y), fun x y ↦ h (.inr x) (.inr y)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ (x₁ | x₂) (y₁ | y₂) <;> simp [h₁ _, h₂ _]

theorem isLoopless_disjointSum_iff {V₁ V₂ : Type*} (G₁ : DirectedMultigraph V₁)
    (G₂ : DirectedMultigraph V₂) :
    (G₁.disjointSum G₂).IsLoopless ↔ G₁.IsLoopless ∧ G₂.IsLoopless := by
  refine ⟨fun h ↦ ⟨fun x ↦ h (.inl x), fun x ↦ h (.inr x)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ (x₁ | x₂) <;> simp [h₁ _, h₂ _]

theorem isBiRegular_disjointSum_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) (d : ℕ) :
    (G₁.disjointSum G₂).IsBiRegular d ↔ G₁.IsBiRegular d ∧ G₂.IsBiRegular d := by
  refine ⟨fun h ↦ ⟨fun x ↦ by simpa [outDeg_def, inDeg_def, Fintype.sum_sum_type] using h (.inl x),
    fun x ↦ by simpa [outDeg_def, inDeg_def, Fintype.sum_sum_type] using h (.inr x)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ (x₁ | x₂) <;>
    [simpa [outDeg_def, inDeg_def, Fintype.sum_sum_type] using h₁ x₁;
     simpa [outDeg_def, inDeg_def, Fintype.sum_sum_type] using h₂ x₂]

private theorem sameWeakComponent_disjointSum_decomp {V₁ V₂ : Type*}
    {G₁ : DirectedMultigraph V₁} {G₂ : DirectedMultigraph V₂} {u v : V₁ ⊕ V₂}
    (h : (G₁.disjointSum G₂).SameWeakComponent u v) :
    (∃ x₁ y₁ : V₁, u = .inl x₁ ∧ v = .inl y₁ ∧ G₁.SameWeakComponent x₁ y₁) ∨
      ∃ x₂ y₂ : V₂, u = .inr x₂ ∧ v = .inr y₂ ∧ G₂.SameWeakComponent x₂ y₂ := by
  induction h with
  | refl => rcases u with x₁ | x₂ <;> [exact Or.inl ⟨x₁, x₁, rfl, rfl, Relation.ReflTransGen.refl⟩;
      exact Or.inr ⟨x₂, x₂, rfl, rfl, Relation.ReflTransGen.refl⟩]
  | @tail w z _ hstep ih =>
    rcases ih with ⟨x₁, y₁, rfl, rfl, hp⟩ | ⟨x₂, y₂, rfl, rfl, hp⟩ <;> rcases z with z₁ | z₂
    · exact Or.inl ⟨x₁, z₁, rfl, rfl, hp.tail (by simpa using hstep)⟩
    · simp at hstep
    · simp at hstep
    · exact Or.inr ⟨x₂, z₂, rfl, rfl, hp.tail (by simpa using hstep)⟩

/-- Componentwise consensus on `G₁.disjointSum G₂` holds iff it holds on `G₁` and on `G₂`. -/
theorem isComponentConsensus_disjointSum_iff {V₁ V₂ : Type*}
    (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂) (η : V₁ ⊕ V₂ → Bool) :
    (G₁.disjointSum G₂).IsComponentConsensus η ↔
      G₁.IsComponentConsensus (η ∘ Sum.inl) ∧ G₂.IsComponentConsensus (η ∘ Sum.inr) := by
  have hinl : ∀ {x y : V₁}, G₁.SameWeakComponent x y →
      (G₁.disjointSum G₂).SameWeakComponent (.inl x) (.inl y) := fun h ↦ by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ _ _ huv ih => exact ih.tail (by simpa using huv)
  have hinr : ∀ {x y : V₂}, G₂.SameWeakComponent x y →
      (G₁.disjointSum G₂).SameWeakComponent (.inr x) (.inr y) := fun h ↦ by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ _ _ huv ih => exact ih.tail (by simpa using huv)
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ h (.inl x) (.inl y) (hinl hxy),
    fun x y hxy ↦ h (.inr x) (.inr y) (hinr hxy)⟩, fun ⟨h₁, h₂⟩ u v huv ↦ ?_⟩
  rcases sameWeakComponent_disjointSum_decomp huv with ⟨x₁, y₁, rfl, rfl, hp⟩ |
    ⟨x₂, y₂, rfl, rfl, hp⟩ <;> [exact h₁ x₁ y₁ hp; exact h₂ x₂ y₂ hp]

end DirectedMultigraph

/-- Additive splitting of `voterGenerator` across a disjoint union `G₁.disjointSum G₂`. -/
theorem voterGenerator_disjointSum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂)
    (f : (V₁ ⊕ V₂ → Bool) → ℝ) (η : V₁ ⊕ V₂ → Bool) :
    voterGenerator (G₁.disjointSum G₂) f η =
      voterGenerator G₁ (fun η₁ ↦ f (Sum.elim η₁ (η ∘ Sum.inr))) (η ∘ Sum.inl) +
      voterGenerator G₂ (fun η₂ ↦ f (Sum.elim (η ∘ Sum.inl) η₂)) (η ∘ Sum.inr) := by
  have helim : Sum.elim (η ∘ Sum.inl) (η ∘ Sum.inr) = η := by ext (x | y) <;> rfl
  have hupd_inl : ∀ x₁ y₁ : V₁, voterUpdate η (Sum.inl x₁) (Sum.inl y₁) =
      Sum.elim (voterUpdate (η ∘ Sum.inl) x₁ y₁) (η ∘ Sum.inr) := fun x₁ y₁ ↦ by
    ext (z₁ | z₂); · by_cases h : z₁ = x₁ <;> [subst h; skip] <;> simp [voterUpdate_def, *]
    · simp [voterUpdate_def]
  have hupd_inr : ∀ x₂ y₂ : V₂, voterUpdate η (Sum.inr x₂) (Sum.inr y₂) =
      Sum.elim (η ∘ Sum.inl) (voterUpdate (η ∘ Sum.inr) x₂ y₂) := fun x₂ y₂ ↦ by
    ext (z₁ | z₂); · simp [voterUpdate_def]
    · by_cases h : z₂ = x₂ <;> [subst h; skip] <;> simp [voterUpdate_def, *]
  rw [voterGenerator_eq_sum, voterGenerator_eq_sum, voterGenerator_eq_sum]
  simp only [Fintype.sum_sum_type, DirectedMultigraph.rwRate_disjointSum_inl_inl,
    DirectedMultigraph.rwRate_disjointSum_inr_inr, DirectedMultigraph.rwRate_disjointSum_inl_inr,
    DirectedMultigraph.rwRate_disjointSum_inr_inl, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, hupd_inl, hupd_inr, helim]

/-- Coalescing walk component invariance on `G₁.disjointSum G₂`. -/
theorem coalescingRate_disjointSum_of_isLeft {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : DirectedMultigraph V₁) (G₂ : DirectedMultigraph V₂)
    {A B : Finset (V₁ ⊕ V₂)} (hA : ∀ z ∈ A, Sum.isLeft z = true)
    (hB : ∃ w ∈ B, Sum.isLeft w = false) :
    coalescingRate (G₁.disjointSum G₂) A B = 0 := by
  rw [coalescingRate_def]
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  obtain ⟨x₁, rfl⟩ := Sum.isLeft_iff.mp (hA x hx)
  rcases y with y₁ | y₂
  · refine ite_eq_right_iff.mpr fun hEq ↦ ?_
    obtain ⟨w, hwB, hwR⟩ := hB; rw [← hEq, mem_coalescingStep] at hwB
    rcases hwB with rfl | ⟨_, hwA⟩ <;>
      [simp at hwR; exact (Bool.false_ne_true (hwR.symm.trans (hA w hwA))).elim]
  · simp

/-- Disconnected 4-vertex loopless symmetric 2-regular multigraph. -/
def disconnectedTwoComp : DirectedMultigraph (Fin 2 ⊕ Fin 2) :=
  doubleEdgeFinTwo.disjointSum doubleEdgeFinTwo

/-- Mixed-component absorbing opinion profile (`false` on `inl`, `true` on `inr`). -/
def mixedCompConfig : Fin 2 ⊕ Fin 2 → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- **Disconnected Consensus Benchmark**: `disconnectedTwoComp` is loopless, symmetric, and
2-regular; global `consensusSurvivalFrom` stays `1` on `mixedCompConfig`, whereas
`localConsensusSurvivalFrom` vanishes on `mixedCompConfig` and decays exponentially from all `η`. -/
theorem disconnectedTwoComp_consensus_vs_local :
    disconnectedTwoComp.IsLoopless ∧ disconnectedTwoComp.IsSymmetric ∧
    disconnectedTwoComp.IsBiRegular 2 ∧ disconnectedTwoComp.IsComponentConsensus mixedCompConfig ∧
    ¬ IsMonochromatic mixedCompConfig ∧
    (∀ t : ℝ, consensusSurvivalFrom disconnectedTwoComp mixedCompConfig t = 1) ∧
    (∀ t : ℝ, localConsensusSurvivalFrom disconnectedTwoComp mixedCompConfig t = 0) ∧
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ η : Fin 2 ⊕ Fin 2 → Bool,
      localConsensusSurvivalFrom disconnectedTwoComp η t ≤ C * Real.exp (-c * t) := by
  have hl₂ : doubleEdgeFinTwo.IsLoopless := isLoopless_doubleEdgeFinTwo
  have hs₂ : doubleEdgeFinTwo.IsSymmetric := isSymmetric_doubleEdgeFinTwo
  have hb₂ : doubleEdgeFinTwo.IsBiRegular 2 := isBiRegular_doubleEdgeFinTwo
  have hl := (DirectedMultigraph.isLoopless_disjointSum_iff _ _).mpr ⟨hl₂, hl₂⟩
  have hs := (DirectedMultigraph.isSymmetric_disjointSum_iff _ _).mpr ⟨hs₂, hs₂⟩
  have hb := (DirectedMultigraph.isBiRegular_disjointSum_iff _ _ 2).mpr ⟨hb₂, hb₂⟩
  have hpos : disconnectedTwoComp.HasPosOutDeg := fun x ↦ by
    change 0 < (doubleEdgeFinTwo.disjointSum doubleEdgeFinTwo).outDeg x; rw [(hb x).1]; decide
  have hcc : disconnectedTwoComp.IsComponentConsensus mixedCompConfig :=
    (DirectedMultigraph.isComponentConsensus_disjointSum_iff _ _ _).mpr
      ⟨doubleEdgeFinTwo.isComponentConsensus_allZero, doubleEdgeFinTwo.isComponentConsensus_allOne⟩
  have hnmono : ¬ IsMonochromatic mixedCompConfig := by
    rw [isMonochromatic_iff, not_or]
    exact ⟨fun h ↦ by simpa [mixedCompConfig] using congrFun h (Sum.inr 0),
      fun h ↦ by simpa [mixedCompConfig] using congrFun h (Sum.inl 0)⟩
  refine ⟨hl, hs, hb, hcc, hnmono, fun t ↦ ?_, fun t ↦ hcc.localConsensusSurvivalFrom_eq_zero t,
    exists_localConsensusSurvivalFrom_le_exp_of_isSymmetric hs hpos⟩
  rw [consensusSurvivalFrom_def, hcc.jumpSemigroup_voterRate_eq,
    nonConsensusInd_of_not_isMonochromatic hnmono]

end DisjointSum

/-! ### 3. Induced Sub-Multigraphs, Largest Components, and Local Degree Functionals -/

section ComponentFunctionals
namespace DirectedMultigraph
variable {V : Type*}

/-- Induced sub-multigraph of `G` on a vertex subset `S : Finset V`. -/
def induce (G : DirectedMultigraph V) (S : Finset V) : DirectedMultigraph S where
  adj u v := G.adj u.1 v.1
theorem induce_def (G : DirectedMultigraph V) (S : Finset V) :
    G.induce S = { adj := fun u v ↦ G.adj u.1 v.1 } := rfl
@[simp, grind =] theorem induce_adj (G : DirectedMultigraph V) (S : Finset V) (u v : S) :
    (G.induce S).adj u v = G.adj u.1 v.1 := rfl
theorem IsLoopless.induce {G : DirectedMultigraph V} (h : G.IsLoopless) (S : Finset V) :
    (G.induce S).IsLoopless := fun u ↦ h u.1
theorem IsSymmetric.induce {G : DirectedMultigraph V} (h : G.IsSymmetric) (S : Finset V) :
    (G.induce S).IsSymmetric := fun u v ↦ h u.1 v.1

/-- `S` is a (weakly) connected component of `G`. -/
def IsWeakComponent (G : DirectedMultigraph V) (S : Finset V) : Prop :=
  ∃ v ∈ S, ∀ x : V, x ∈ S ↔ G.SameWeakComponent v x
theorem isWeakComponent_def (G : DirectedMultigraph V) (S : Finset V) :
    G.IsWeakComponent S = ∃ v ∈ S, ∀ x : V, x ∈ S ↔ G.SameWeakComponent v x := rfl

/-- `S` is a largest connected component (LCC) of `G`. -/
def IsLargestWeakComponent (G : DirectedMultigraph V) (S : Finset V) : Prop :=
  G.IsWeakComponent S ∧ ∀ T : Finset V, G.IsWeakComponent T → T.card ≤ S.card
theorem isLargestWeakComponent_def (G : DirectedMultigraph V) (S : Finset V) :
    G.IsLargestWeakComponent S =
      (G.IsWeakComponent S ∧ ∀ T : Finset V, G.IsWeakComponent T → T.card ≤ S.card) := rfl

/-- `S` is a strongly connected component (SCC) of `G`. -/
def IsStrongComponent (G : DirectedMultigraph V) (S : Finset V) : Prop :=
  ∃ v ∈ S, ∀ x : V, x ∈ S ↔ G.MutuallyReachable v x
theorem isStrongComponent_def (G : DirectedMultigraph V) (S : Finset V) :
    G.IsStrongComponent S = ∃ v ∈ S, ∀ x : V, x ∈ S ↔ G.MutuallyReachable v x := rfl

/-- The induced sub-multigraph on any strongly connected component `S` is strongly connected. -/
theorem IsStrongComponent.isStronglyConnected_induce {G : DirectedMultigraph V} {S : Finset V}
    (hS : G.IsStrongComponent S) : (G.induce S).IsStronglyConnected := by
  obtain ⟨v₀, _, hv₀⟩ := hS
  intro ⟨x, hx⟩ ⟨y, hy⟩
  have hwalk : ∀ {a b : V}, Relation.ReflTransGen (fun p q ↦ 0 < G.adj p q) a b →
      (ha : a ∈ S) → (hb : b ∈ S) →
      Relation.ReflTransGen (fun p q : S ↦ 0 < (G.induce S).adj p q) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab; induction hab with
    | refl => intro _ _; exact .refl
    | @tail w z _ hwz ih =>
      intro ha hz
      have hw : w ∈ S := (hv₀ w).mpr
        ⟨((hv₀ a).mp ha).1.trans ‹_›, Relation.ReflTransGen.head hwz ((hv₀ z).mp hz).2⟩
      exact (ih ha hw).trans (.single hwz)
  exact hwalk (((hv₀ x).mp hx).2.trans ((hv₀ y).mp hy).1) hx hy

/-- `S` is a largest strongly connected component (LSCC) of `G`. -/
def IsLargestStrongComponent (G : DirectedMultigraph V) (S : Finset V) : Prop :=
  G.IsStrongComponent S ∧ ∀ T : Finset V, G.IsStrongComponent T → T.card ≤ S.card
theorem isLargestStrongComponent_def (G : DirectedMultigraph V) (S : Finset V) :
    G.IsLargestStrongComponent S =
      (G.IsStrongComponent S ∧ ∀ T : Finset V, G.IsStrongComponent T → T.card ≤ S.card) := rfl

private theorem exists_max_equivClass {V : Type*} [Finite V] [Nonempty V] {R : V → V → Prop}
    (hrefl : ∀ v, R v v) : ∃ S : Finset V, (∃ v ∈ S, ∀ x, x ∈ S ↔ R v x) ∧
      ∀ T : Finset V, (∃ w ∈ T, ∀ x, x ∈ T ↔ R w x) → T.card ≤ S.card := by
  classical
  let _ := Fintype.ofFinite V
  let comp (v : V) : Finset V := Finset.univ.filter (R v)
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v ↦ (comp v).card)
    Finset.univ_nonempty
  refine ⟨comp v₀, ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hrefl v₀⟩,
    fun x ↦ by simp [comp]⟩, fun T ⟨w, _, hw⟩ ↦ ?_⟩
  rw [show T = comp w from Finset.ext fun x ↦ by simp [comp, hw x]]; exact hv₀ w (Finset.mem_univ w)

/-- Every nonempty finite directed multigraph possesses at least one largest weak component. -/
theorem exists_isLargestWeakComponent [Finite V] [Nonempty V] (G : DirectedMultigraph V) :
    ∃ S : Finset V, G.IsLargestWeakComponent S := exists_max_equivClass (SameWeakComponent.refl G)

/-- Every nonempty finite directed multigraph possesses at least one largest strong component. -/
theorem exists_isLargestStrongComponent [Finite V] [Nonempty V] (G : DirectedMultigraph V) :
    ∃ S : Finset V, G.IsLargestStrongComponent S := exists_max_equivClass (MutuallyReachable.refl G)

/-- On a nonempty finite strongly connected multigraph, `Finset.univ` is the unique LSCC. -/
theorem isLargestStrongComponent_iff_eq_univ_of_isStronglyConnected [Fintype V] [Nonempty V]
    {G : DirectedMultigraph V} (hsc : G.IsStronglyConnected) (S : Finset V) :
    G.IsLargestStrongComponent S ↔ S = Finset.univ := by
  have hm : ∀ u v : V, G.MutuallyReachable u v := fun u v ↦ ⟨hsc u v, hsc v u⟩
  refine ⟨fun ⟨⟨v, _, hv⟩, _⟩ ↦ Finset.eq_univ_iff_forall.mpr fun x ↦ (hv x).mpr (hm v x), ?_⟩
  rintro rfl; obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨⟨v₀, Finset.mem_univ v₀, fun x ↦ ⟨fun _ ↦ hm v₀ x, fun _ ↦ Finset.mem_univ x⟩⟩,
    fun T _ ↦ Finset.card_le_univ T⟩

end DirectedMultigraph

/-- Local empirical $k$-th degree moment $\frac{1}{|S|} \sum_{x \in S} d_x^k$ on `S : Finset V`. -/
def localEmpMoment {V : Type*} (d : V → ℕ) (S : Finset V) (k : ℕ) : ℝ :=
  empDegMoment (fun x : S ↦ d x.1) k
theorem localEmpMoment_def {V : Type*} (d : V → ℕ) (S : Finset V) (k : ℕ) :
    localEmpMoment d S k = empDegMoment (fun x : S ↦ d x.1) k := rfl
theorem localEmpMoment_eq_sum_div {V : Type*} (d : V → ℕ) (S : Finset V) (k : ℕ) :
    localEmpMoment d S k = (∑ x ∈ S, (d x : ℝ) ^ k) / (S.card : ℝ) := by
  rw [localEmpMoment_def, empDegMoment_def, Fintype.card_coe,
    Finset.sum_coe_sort S (fun x ↦ (d x : ℝ) ^ k)]
@[simp] theorem localEmpMoment_univ {V : Type*} [Fintype V] (d : V → ℕ) (k : ℕ) :
    localEmpMoment d Finset.univ k = empDegMoment d k := by
  rw [localEmpMoment_eq_sum_div, empDegMoment_def, Finset.card_univ]

/-- Local undirected Sood--Redner consensus time scale $H(u)\,|S|\,m_{1,S}^2 / m_{2,S}$ on `S`. -/
def localSoodRednerScale {V : Type*} (u : ℝ) (d : V → ℕ) (S : Finset V) : ℝ :=
  soodRednerScale u (fun x : S ↦ d x.1)
theorem localSoodRednerScale_def {V : Type*} (u : ℝ) (d : V → ℕ) (S : Finset V) :
    localSoodRednerScale u d S = soodRednerScale u (fun x : S ↦ d x.1) := rfl
theorem localSoodRednerScale_eq {V : Type*} (u : ℝ) (d : V → ℕ) (S : Finset V) :
    localSoodRednerScale u d S =
      voterEntropy u * (S.card : ℝ) * (localEmpMoment d S 1) ^ 2 / localEmpMoment d S 2 := by
  rw [localSoodRednerScale_def, soodRednerScale_def, Fintype.card_coe, ← localEmpMoment_def,
    ← localEmpMoment_def]
@[simp] theorem localSoodRednerScale_univ {V : Type*} [Fintype V] (u : ℝ) (d : V → ℕ) :
    localSoodRednerScale u d Finset.univ = soodRednerScale u d := by
  rw [localSoodRednerScale_eq, soodRednerScale_def, Finset.card_univ, localEmpMoment_univ,
    localEmpMoment_univ]

/-- Local directed consensus prefactor $\vartheta_S(\mathbf{d}^+, \mathbf{d}^-)$ on `S`. -/
def localDcmTheta {V : Type*} (dOut dIn : V → ℕ) (S : Finset V) : ℝ :=
  dcmTheta (fun x : S ↦ dOut x.1) (fun x : S ↦ dIn x.1)
theorem localDcmTheta_def {V : Type*} (dOut dIn : V → ℕ) (S : Finset V) :
    localDcmTheta dOut dIn S = dcmTheta (fun x : S ↦ dOut x.1) (fun x : S ↦ dIn x.1) := rfl
@[simp] theorem localDcmTheta_univ {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    localDcmTheta dOut dIn Finset.univ = dcmTheta dOut dIn := by
  have htot := Finset.sum_coe_sort (Finset.univ : Finset V) dIn
  have hs2 := Finset.sum_coe_sort (Finset.univ : Finset V) (fun x ↦ (dIn x : ℝ) ^ 2)
  have hsr := Finset.sum_coe_sort (Finset.univ : Finset V) (fun x ↦ (dIn x : ℝ) / (dOut x : ℝ))
  have hsg := Finset.sum_coe_sort (Finset.univ : Finset V) (fun x ↦ (dIn x : ℝ) ^ 2 / (dOut x : ℝ))
  simp only [localDcmTheta_def, dcmTheta_def, dcmDelta_def, dcmBeta_def, dcmRho_def, dcmGamma_def,
    totalEdges_def, Fintype.card_coe, Finset.card_univ, htot, hs2, hsr, hsg]

end ComponentFunctionals


end Papers.arxiv_2506_12169

end
