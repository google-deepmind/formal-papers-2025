module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2512_22042.EsakiaCompactifications
public import Papers.arxiv_2512_22042.NachbinCompactification

/-!
# Counterexamples for Statement Discrepancies in Sections 3 and 4

Concrete topological poset counterexamples on `OnePoint` carriers accompanying Sections 3 and 4 of
Rodrigo Nicolau Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia
order-compactifications and locally Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».NachbinNonNCompactSpace`,
  `Papers.«arxiv-2512.22042».not_isNBasis_clopenUpperSet_nachbinNonNCompactSpace`,
  `Papers.«arxiv-2512.22042».not_isNOrderCompactification_nachbinCompactification`,
  `Papers.«arxiv-2512.22042».nachbinNonNCompactSpace_counterexample`:
  a countable order-zero-dimensional and strongly-order-zero-dimensional space whose Nachbin
  order-compactification $\eta X \cong \eta_0 X$ is not an N-order-compactification under
  Definition 3.2.
- `Papers.«arxiv-2512.22042».OrderedStoneNotPriestley`,
  `Papers.«arxiv-2512.22042».not_isClosed_Iic_orderedStoneNotPriestley`,
  `Papers.«arxiv-2512.22042».orderedStoneNotPriestley_counterexample`:
  a compact Hausdorff totally disconnected zero-dimensional space with a continuous partial order
  whose principal downset at `0` is not closed, refuting `OrderClosedTopology`, `PriestleySpace`,
  and `EsakiaSpace`.
- `Papers.«arxiv-2512.22042».DiscreteChain`, `Papers.«arxiv-2512.22042».CompactChain`,
  `Papers.«arxiv-2512.22042».chainInclusion`,
  `Papers.«arxiv-2512.22042».comap_chainInclusion_map_himp`,
  `Papers.«arxiv-2512.22042».not_isPMorphism_chainInclusion`,
  `Papers.«arxiv-2512.22042».chainInclusion_counterexample`:
  a continuous monotone map from a non-image-compact Esakia space to a compact Esakia space whose
  clopen-upset pullback preserves `⇨` without being a p-morphism.
- `Papers.«arxiv-2512.22042».LadderSpace`, `Papers.«arxiv-2512.22042».PuncturedLadder`,
  `Papers.«arxiv-2512.22042».not_esakiaSpace_puncturedLadder`,
  `Papers.«arxiv-2512.22042».puncturedLadder_counterexample`:
  an image-compact continuously ordered order-zero-dimensional space failing `EsakiaSpace` and
  `IsEOrderZeroDimensional`.
- `Papers.«arxiv-2512.22042».SplitFanCompact`, `Papers.«arxiv-2512.22042».SplitFanSpace`,
  `Papers.«arxiv-2512.22042».splitFanEmb`,
  `Papers.«arxiv-2512.22042».isEsakiaOrderCompactification_splitFanEmb`,
  `Papers.«arxiv-2512.22042».not_isEsakiaBasis_clopenUpperSet_splitFanSpace`,
  `Papers.«arxiv-2512.22042».splitFanSpace_counterexample`:
  an E-order-zero-dimensional space (not image-compact) whose $\mathsf{ClopUp}(X)$ is not an Esakia
  basis and whose $\eta_0 X$ is not an Esakia order-compactification.

## Source correspondence

Corresponds to formalization notes for `main.tex` (`arXiv:2512.22042v1`): Section 3 prose on
$\eta X$ (line 389), Definition 4.1(3) & Theorem 4.2 (lines 585, 597–607), Fact 4.6(3)
(lines 667–678), and Theorem 4.17 (lines 976–1011).
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology
open scoped OnePoint

private lemma onePoint_cases {α : Type*} (z : OnePoint α) :
    z = ∞ ∨ ∃ a : α, z = OnePoint.some a := by
  induction z using OnePoint.rec with | infty => exact Or.inl rfl | coe a => exact Or.inr ⟨a, rfl⟩

private lemma isOpen_onePoint_of_notMem_infty {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {s : Set (OnePoint α)} (h : (∞ : OnePoint α) ∉ s) : IsOpen s :=
  (OnePoint.isOpen_iff_of_notMem h).mpr (isOpen_discrete _)

private lemma isClosed_onePoint_of_mem_infty {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {s : Set (OnePoint α)} (h : (∞ : OnePoint α) ∈ s) : IsClosed s :=
  (OnePoint.isClosed_iff_of_mem h).mpr (isClosed_discrete _)

private lemma isClosed_onePoint_iff_finite_of_notMem_infty {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {s : Set (OnePoint α)} (h : (∞ : OnePoint α) ∉ s) :
    IsClosed s ↔ (((↑) : α → OnePoint α) ⁻¹' s).Finite :=
  (OnePoint.isClosed_iff_of_notMem h).trans
    ⟨fun h2 ↦ h2.2.finite_of_discrete, fun hf ↦ ⟨isClosed_discrete _, hf.isCompact⟩⟩

private lemma isOpen_onePoint_iff_finite_compl_of_mem_infty {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {s : Set (OnePoint α)} (h : (∞ : OnePoint α) ∈ s) :
    IsOpen s ↔ ((((↑) : α → OnePoint α) ⁻¹' s)ᶜ).Finite :=
  (OnePoint.isOpen_iff_of_mem h).trans
    ⟨fun h2 ↦ h2.2.finite_of_discrete, fun hf ↦ ⟨isClosed_discrete _, hf.isCompact⟩⟩

private lemma isClopen_onePoint_singleton_some {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [T1Space α] (a : α) : IsClopen ({OnePoint.some a} : Set (OnePoint α)) :=
  ⟨isClosed_singleton, isOpen_onePoint_of_notMem_infty (by simp)⟩

private lemma isClopen_onePoint_image_finite {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {F : Set α} (hF : F.Finite) :
    IsClopen (((↑) : α → OnePoint α) '' F) := by
  have hinf : (∞ : OnePoint α) ∉ (((↑) : α → OnePoint α) '' F) := OnePoint.infty_notMem_image_coe
  refine ⟨(isClosed_onePoint_iff_finite_of_notMem_infty hinf).mpr ?_,
    isOpen_onePoint_of_notMem_infty hinf⟩
  rwa [Set.preimage_image_eq _ OnePoint.coe_injective]

private lemma not_isClosed_compl_infty_nat :
    ¬ IsClosed ({(∞ : OnePoint ℕ)}ᶜ : Set (OnePoint ℕ)) := by
  rw [isClosed_onePoint_iff_finite_of_notMem_infty (by simp)]
  have hpre : (((↑) : ℕ → OnePoint ℕ) ⁻¹' ({(∞ : OnePoint ℕ)}ᶜ : Set (OnePoint ℕ))) = Set.univ :=
    Set.ext fun _ ↦ by simp
  exact hpre ▸ Set.infinite_univ

private lemma totallyDisconnectedSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hy : TotallyDisconnectedSpace Y] (e : X ≃ₜ Y) :
    TotallyDisconnectedSpace X where
  isTotallyDisconnected_univ _ _ ht x hx y hy' :=
    e.injective (hy.isTotallyDisconnected_univ _ (Set.subset_univ _)
      (ht.image e e.continuous.continuousOn) ⟨x, hx, rfl⟩ ⟨y, hy', rfl⟩)

private lemma isOrderZeroDimensional_of_discrete {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [DiscreteTopology X] : IsOrderZeroDimensional X where
  isTopologicalBasis_clopenUpperSet_sdiff := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun x W hxW _ ↦ ?_
    let U : ClopenUpperSet X :=
      ClopenUpperSet.ofIsClopen (Set.Ici x) (isClopen_discrete _) (IsUpperSet.Ici x)
    let V : ClopenUpperSet X :=
      ClopenUpperSet.ofIsClopen (Set.Ioi x) (isClopen_discrete _) (IsUpperSet.Ioi x)
    have hs : (U : Set X) \ V = {x} := by
      ext y; simp only [U, V, ClopenUpperSet.coe_ofIsClopen, Set.mem_sdiff, Set.mem_Ici,
        Set.mem_Ioi, Set.mem_singleton_iff, lt_iff_le_and_ne, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ (h2 h1).symm, fun h ↦ ⟨h.ge, fun _ ↦ h.symm⟩⟩
    exact ⟨(U : Set X) \ V, ⟨U, V, rfl⟩, by rw [hs]; rfl,
      hs.trans_subset (Set.singleton_subset_iff.mpr hxW)⟩

/-! ### 1. Continuously ordered Stone space that is not Priestley (`OrderedStoneNotPriestley`) -/

/-- `OnePoint ℕ` equipped with the partial order where `OnePoint.some (n + 1) < OnePoint.some 0`
for all `n : ℕ` and `∞` is incomparable with every other element. -/
@[ext]
structure OrderedStoneNotPriestley : Type where
  /-- Underlying point of `OnePoint ℕ`. -/
  val : OnePoint ℕ

namespace OrderedStoneNotPriestley

/-- Stone topology on `OrderedStoneNotPriestley` induced from `OnePoint ℕ`. -/
instance instTopologicalSpace : TopologicalSpace OrderedStoneNotPriestley :=
  TopologicalSpace.induced val inferInstance

private def homeomorphOnePoint : OrderedStoneNotPriestley ≃ₜ OnePoint ℕ :=
  ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

/-- Convergent-star partial order placing `OnePoint.some n ≤ OnePoint.some 0` for all `n ≥ 1`. -/
instance instPartialOrder : PartialOrder OrderedStoneNotPriestley where
  le x y := x = y ∨ ∃ n : ℕ, 1 ≤ n ∧ x.val = OnePoint.some n ∧ y.val = OnePoint.some 0
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨n, hn, hxn, hy0⟩; · exact hyz
    rcases hyz with rfl | ⟨m, hm, hym, _⟩; · exact Or.inr ⟨n, hn, hxn, hy0⟩
    rw [hy0] at hym; exact absurd (OnePoint.some_eq_iff 0 m |>.mp hym ▸ hm) (by omega)
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | ⟨_, _, _, hy0⟩; · rfl
    rcases hyx with rfl | ⟨m, hm, hym, _⟩; · rfl
    rw [hy0] at hym; exact absurd (OnePoint.some_eq_iff 0 m |>.mp hym ▸ hm) (by omega)

@[simp] private lemma le_def {x y : OrderedStoneNotPriestley} :
    x ≤ y ↔ x = y ∨ ∃ n : ℕ, 1 ≤ n ∧ x.val = OnePoint.some n ∧ y.val = OnePoint.some 0 := Iff.rfl

/-- Compactness of `OrderedStoneNotPriestley`. -/
instance instCompactSpace : CompactSpace OrderedStoneNotPriestley :=
  homeomorphOnePoint.symm.compactSpace

/-- Hausdorff separation of `OrderedStoneNotPriestley`. -/
instance instT2Space : T2Space OrderedStoneNotPriestley :=
  homeomorphOnePoint.symm.t2Space

/-- Total disconnectedness of `OrderedStoneNotPriestley`. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace OrderedStoneNotPriestley :=
  totallyDisconnectedSpace_of_homeomorph homeomorphOnePoint

/-- Zero-dimensionality of `OrderedStoneNotPriestley`. -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace OrderedStoneNotPriestley := inferInstance

/-- Continuous partial order on `OrderedStoneNotPriestley`. -/
instance instIsContinuouslyOrdered : IsContinuouslyOrdered OrderedStoneNotPriestley where
  isClosed_Ici x := by
    refine (((Set.finite_singleton ⟨OnePoint.some 0⟩).insert x).subset fun y hy ↦ ?_).isClosed
    rcases le_def.mp hy with rfl | ⟨_, _, _, hy0⟩
    · exact Or.inl rfl
    · exact Or.inr (OrderedStoneNotPriestley.ext hy0)
  isOpen_lowerClosure U hU := by
    by_cases h0 : (⟨OnePoint.some 0⟩ : OrderedStoneNotPriestley) ∈ U
    · by_cases hinf : (⟨∞⟩ : OrderedStoneNotPriestley) ∈ U
      · have heq : (lowerClosure U : Set OrderedStoneNotPriestley) = Set.univ := Set.ext fun z ↦
          ⟨fun _ ↦ trivial, fun _ ↦ mem_lowerClosure.mpr <| by
            rcases onePoint_cases z.val with hz | ⟨_ | n, hz⟩
            · exact ⟨⟨∞⟩, hinf, Or.inl (OrderedStoneNotPriestley.ext hz)⟩
            · exact ⟨⟨OnePoint.some 0⟩, h0, Or.inl (OrderedStoneNotPriestley.ext hz)⟩
            · exact ⟨⟨OnePoint.some 0⟩, h0, Or.inr ⟨n + 1, by omega, hz, rfl⟩⟩⟩
        rw [heq]; exact isOpen_univ
      · have heq : (lowerClosure U : Set OrderedStoneNotPriestley) = {⟨∞⟩}ᶜ := Set.ext fun z ↦ by
          simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_compl_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨y, hyU, hzy⟩ hz ↦ ?_, fun hz ↦ ?_⟩
          · subst hz
            rcases hzy with rfl | ⟨_, _, hinf_eq, _⟩
            · exact hinf hyU
            · exact nomatch hinf_eq
          · rcases onePoint_cases z.val with hzv | ⟨_ | n, hzv⟩
            · exact absurd (OrderedStoneNotPriestley.ext hzv) hz
            · exact ⟨⟨OnePoint.some 0⟩, h0, Or.inl (OrderedStoneNotPriestley.ext hzv)⟩
            · exact ⟨⟨OnePoint.some 0⟩, h0, Or.inr ⟨n + 1, by omega, hzv, rfl⟩⟩
        rw [heq]; exact isClosed_singleton.isOpen_compl
    · have heq : (lowerClosure U : Set OrderedStoneNotPriestley) = U := by
        refine Set.Subset.antisymm (fun _ hz ↦ ?_) subset_lowerClosure
        obtain ⟨y, hyU, rfl | ⟨_, _, _, hy0⟩⟩ := mem_lowerClosure.mp hz
        · exact hyU
        · exact absurd (OrderedStoneNotPriestley.ext hy0 ▸ hyU) h0
      rw [heq]; exact hU

end OrderedStoneNotPriestley

/-- The principal downset `Set.Iic ⟨OnePoint.some 0⟩` equals `{⟨∞⟩}ᶜ` and is not closed. -/
theorem not_isClosed_Iic_orderedStoneNotPriestley :
    ¬ IsClosed (Set.Iic (⟨OnePoint.some 0⟩ : OrderedStoneNotPriestley)) := by
  intro hclosed
  let f : OnePoint ℕ → OrderedStoneNotPriestley := OrderedStoneNotPriestley.mk
  have hf_cont : Continuous f := OrderedStoneNotPriestley.homeomorphOnePoint.symm.continuous
  have hpre : f ⁻¹' Set.Iic (⟨OnePoint.some 0⟩ : OrderedStoneNotPriestley) =
      ({(∞ : OnePoint ℕ)}ᶜ : Set (OnePoint ℕ)) := by
    ext z; rcases onePoint_cases z with rfl | ⟨_ | n, rfl⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd rfl h⟩
      rcases OrderedStoneNotPriestley.le_def.mp h with heq | ⟨_, _, h1, _⟩
      · exact (OnePoint.infty_ne_coe 0 (congrArg OrderedStoneNotPriestley.val heq)).elim
      · exact nomatch h1
    · exact ⟨fun _ ↦ OnePoint.coe_ne_infty 0,
        fun _ ↦ show f (OnePoint.some 0) ≤ ⟨OnePoint.some 0⟩ from le_rfl⟩
    · exact ⟨fun _ ↦ OnePoint.coe_ne_infty (n + 1),
        fun _ ↦ OrderedStoneNotPriestley.le_def.mpr (Or.inr ⟨n + 1, by omega, rfl, rfl⟩)⟩
  exact not_isClosed_compl_infty_nat (hpre ▸ hclosed.preimage hf_cont)

/-- `OrderedStoneNotPriestley` does not have an order-closed topology. -/
theorem not_orderClosedTopology_orderedStoneNotPriestley :
    ¬ OrderClosedTopology OrderedStoneNotPriestley :=
  fun _ ↦ not_isClosed_Iic_orderedStoneNotPriestley isClosed_Iic

/-- `OrderedStoneNotPriestley` does not satisfy the Priestley separation axiom. -/
theorem not_priestleySpace_orderedStoneNotPriestley :
    ¬ PriestleySpace OrderedStoneNotPriestley :=
  fun hp ↦ @not_isClosed_Iic_orderedStoneNotPriestley (@PriestleySpace.isClosed_Iic _ _ _ hp _)

/-- `OrderedStoneNotPriestley` is not an Esakia space. -/
theorem not_esakiaSpace_orderedStoneNotPriestley :
    ¬ EsakiaSpace OrderedStoneNotPriestley :=
  fun he ↦ not_priestleySpace_orderedStoneNotPriestley he.toPriestleySpace

/-- Combined witness for a continuously ordered Stone space failing `OrderClosedTopology`,
`PriestleySpace`, and `EsakiaSpace`. -/
theorem orderedStoneNotPriestley_counterexample :
    CompactSpace OrderedStoneNotPriestley ∧ T2Space OrderedStoneNotPriestley ∧
      TotallyDisconnectedSpace OrderedStoneNotPriestley ∧
      ZeroDimensionalSpace OrderedStoneNotPriestley ∧
      IsContinuouslyOrdered OrderedStoneNotPriestley ∧
      ¬ IsClosed (Set.Iic (⟨OnePoint.some 0⟩ : OrderedStoneNotPriestley)) ∧
      ¬ OrderClosedTopology OrderedStoneNotPriestley ∧
      ¬ PriestleySpace OrderedStoneNotPriestley ∧
      ¬ EsakiaSpace OrderedStoneNotPriestley :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isClosed_Iic_orderedStoneNotPriestley, not_orderClosedTopology_orderedStoneNotPriestley,
    not_priestleySpace_orderedStoneNotPriestley, not_esakiaSpace_orderedStoneNotPriestley⟩

/-! ### 2. Heyting-preserving pullback without p-morphism (`DiscreteChain →Co CompactChain`) -/

/-- The natural numbers equipped with the discrete topology and standard linear order. -/
@[ext]
structure DiscreteChain : Type where
  /-- Underlying natural number. -/
  val : ℕ

namespace DiscreteChain

/-- Discrete topology on `DiscreteChain`. -/
instance instTopologicalSpace : TopologicalSpace DiscreteChain := ⊥

/-- Explicit discrete-topology witness on `DiscreteChain`. -/
instance instDiscreteTopology : DiscreteTopology DiscreteChain := ⟨rfl⟩

/-- Standard linear order on `DiscreteChain` inherited from `ℕ`. -/
instance instLinearOrder : LinearOrder DiscreteChain :=
  LinearOrder.lift' val fun _ _ ↦ DiscreteChain.ext

/-- `DiscreteChain` is an Esakia space by discreteness. -/
instance instEsakiaSpace : EsakiaSpace DiscreteChain := inferInstance

/-- `DiscreteChain` is order-zero-dimensional. -/
instance instIsOrderZeroDimensional : IsOrderZeroDimensional DiscreteChain :=
  isOrderZeroDimensional_of_discrete

end DiscreteChain

/-- `DiscreteChain` is not image-compact. -/
theorem not_isImageCompact_discreteChain : ¬ IsImageCompact DiscreteChain := by
  intro h
  have hfin : (Set.Ici (⟨0⟩ : DiscreteChain)).Finite := (h.isCompact_Ici ⟨0⟩).finite_of_discrete
  have huniv : Set.Ici (⟨0⟩ : DiscreteChain) = Set.univ :=
    Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ Nat.zero_le x.val⟩
  exact Set.infinite_univ_iff.mpr
    (Infinite.of_injective DiscreteChain.mk fun _ _ hmk ↦ congrArg DiscreteChain.val hmk)
    (huniv ▸ hfin)

/-- `OnePoint ℕ` ordered as an $\omega + 1$ chain with top element `∞`. -/
@[ext]
structure CompactChain : Type where
  /-- Underlying point in `OnePoint ℕ`. -/
  val : OnePoint ℕ

namespace CompactChain

/-- Topology on `CompactChain` induced from `OnePoint ℕ`. -/
instance instTopologicalSpace : TopologicalSpace CompactChain :=
  TopologicalSpace.induced val inferInstance

private def homeomorphOnePoint : CompactChain ≃ₜ OnePoint ℕ :=
  ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

/-- Chain partial order on `CompactChain` with `∞` as top element. -/
instance instPartialOrder : PartialOrder CompactChain where
  le x y := y.val = ∞ ∨ ∃ m n : ℕ, m ≤ n ∧ x.val = OnePoint.some m ∧ y.val = OnePoint.some n
  le_refl x := by
    rcases onePoint_cases x.val with hx | ⟨n, hx⟩; · exact Or.inl hx
    exact Or.inr ⟨n, n, le_rfl, hx, hx⟩
  le_trans _ _ _ hxy hyz := by
    rcases hyz with hz | ⟨n, k, hnk, hyn, hzk⟩; · exact Or.inl hz
    rcases hxy with hy | ⟨m, n', hmn', hxm, hyn'⟩; · rw [hy] at hyn; exact nomatch hyn
    obtain rfl := OnePoint.some_eq_iff n n' |>.mp (hyn ▸ hyn')
    exact Or.inr ⟨m, k, hmn'.trans hnk, hxm, hzk⟩
  le_antisymm x y hxy hyx := by
    apply CompactChain.ext
    rcases hxy with hy | ⟨m, n, hmn, hxm, hyn⟩
    · rcases hyx with hx | ⟨_, _, _, hy', _⟩; · exact hx.trans hy.symm
      rw [hy] at hy'; exact nomatch hy'
    · rcases hyx with hx | ⟨n', m', hnm, hyn', hxm'⟩; · rw [hx] at hxm; exact nomatch hxm
      obtain rfl := OnePoint.some_eq_iff m m' |>.mp (hxm ▸ hxm')
      obtain rfl := OnePoint.some_eq_iff n n' |>.mp (hyn ▸ hyn')
      rw [hxm, hyn, Nat.le_antisymm hmn hnm]

@[simp] private lemma le_def {x y : CompactChain} :
    x ≤ y ↔ y.val = ∞ ∨ ∃ m n : ℕ, m ≤ n ∧ x.val = OnePoint.some m ∧ y.val = OnePoint.some n :=
  Iff.rfl

/-- Compactness of `CompactChain`. -/
instance instCompactSpace : CompactSpace CompactChain := homeomorphOnePoint.symm.compactSpace

private lemma isClopen_Ici_some (m : ℕ) :
    IsClopen (Set.Ici (⟨OnePoint.some m⟩ : CompactChain)) := by
  let S : Set (OnePoint ℕ) := {z | z = ∞ ∨ ∃ k : ℕ, m ≤ k ∧ z = OnePoint.some k}
  have hpre : homeomorphOnePoint ⁻¹' S = Set.Ici (⟨OnePoint.some m⟩ : CompactChain) := by
    ext y; simp only [Set.mem_preimage, homeomorphOnePoint, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, S, Set.mem_ofPred_eq, Set.mem_Ici, le_def]
    refine ⟨?_, ?_⟩
    · rintro (hy | ⟨k, hmk, hyk⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨m, k, hmk, rfl, hyk⟩
    · rintro (hy | ⟨m', k, hm'k, hm'eq, hyk⟩)
      · exact Or.inl hy
      · obtain rfl := OnePoint.some_eq_iff m m' |>.mp hm'eq; exact Or.inr ⟨k, hm'k, hyk⟩
  have hS_open : IsOpen S := (isOpen_onePoint_iff_finite_compl_of_mem_infty (Or.inl rfl)).mpr
    ((Set.finite_Iio m).subset fun k hk ↦
      Set.mem_Iio.mpr (Nat.lt_of_not_ge fun hmk ↦ hk (Or.inr ⟨k, hmk, rfl⟩)))
  rw [← hpre]
  exact IsClopen.preimage ⟨isClosed_onePoint_of_mem_infty (Or.inl rfl), hS_open⟩
    homeomorphOnePoint.continuous

/-- Priestley separation on `CompactChain`. -/
instance instPriestleySpace : PriestleySpace CompactChain where
  priestley {x y} hxy := by
    rcases onePoint_cases y.val with hy | ⟨n, hy⟩
    · exact absurd (Or.inl hy) hxy
    · refine ⟨Set.Ici ⟨OnePoint.some (n + 1)⟩, isClopen_Ici_some (n + 1), IsUpperSet.Ici _, ?_, ?_⟩
      · rcases onePoint_cases x.val with hx | ⟨m, hx⟩
        · exact Or.inl hx
        · have hnot : ¬ m ≤ n := fun hmn ↦ hxy (Or.inr ⟨m, n, hmn, hx, hy⟩)
          exact Or.inr ⟨n + 1, m, by omega, rfl, hx⟩
      · rintro (hy' | ⟨m', k, hm'k, hm'eq, hyk⟩)
        · rw [hy] at hy'; exact nomatch hy'
        · rw [hy] at hyk
          obtain rfl := OnePoint.some_eq_iff (n + 1) m' |>.mp hm'eq
          obtain rfl := OnePoint.some_eq_iff n k |>.mp hyk
          omega

/-- Order-closedness of `CompactChain`. -/
instance instOrderClosedTopology : OrderClosedTopology CompactChain := inferInstance

/-- `CompactChain` is an Esakia space. -/
instance instEsakiaSpace : EsakiaSpace CompactChain where
  isClopen_lowerClosure {s} hs := by
    refine ⟨isCompact_isClosed_lowerClosure hs.isClosed.isCompact, ?_⟩
    by_cases hinf : (⟨∞⟩ : CompactChain) ∈ s
    · have huniv : (lowerClosure s : Set CompactChain) = Set.univ :=
        Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_lowerClosure.mpr ⟨⟨∞⟩, hinf, Or.inl rfl⟩⟩
      rw [huniv]; exact isOpen_univ
    · have hnot : (∞ : OnePoint ℕ) ∉
          homeomorphOnePoint.symm ⁻¹' (lowerClosure s : Set CompactChain) := by
        rintro ⟨y, hys, hy' | ⟨_, _, _, h1, _⟩⟩
        · exact hinf (CompactChain.ext hy' ▸ hys)
        · exact nomatch h1
      simpa using (isOpen_onePoint_of_notMem_infty hnot).preimage homeomorphOnePoint.continuous

end CompactChain

/-- Continuous order-preserving inclusion of `DiscreteChain` into `CompactChain`. -/
def chainInclusion : DiscreteChain →Co CompactChain where
  toFun x := ⟨OnePoint.some x.val⟩
  monotone' x y hxy := Or.inr ⟨x.val, y.val, hxy, rfl, rfl⟩
  continuous_toFun := continuous_of_discreteTopology

@[simp, grind =] theorem chainInclusion_apply (x : DiscreteChain) :
    chainInclusion x = ⟨OnePoint.some x.val⟩ := by rfl

/-- Pullback along `chainInclusion` preserves Heyting implication on `ClopenUpperSet`. -/
theorem comap_chainInclusion_map_himp (U V : ClopenUpperSet CompactChain) :
    ClopenUpperSet.comap chainInclusion (U ⇨ V) =
      ClopenUpperSet.comap chainInclusion U ⇨ ClopenUpperSet.comap chainInclusion V := by
  revert U V
  refine (comap_map_himp_iff_preimage_lowerClosure_subset chainInclusion).mpr fun U V x hx ↦ ?_
  obtain ⟨y, hyUV, hxy⟩ := mem_lowerClosure.mp hx
  rcases onePoint_cases y.val with hy | ⟨m, hy⟩
  · let W : Set (OnePoint ℕ) :=
      CompactChain.homeomorphOnePoint.symm ⁻¹' ((U : Set CompactChain) \ V)
    have hW_open : IsOpen W := (U.isClopen.diff V.isClopen).isOpen.preimage
      CompactChain.homeomorphOnePoint.symm.continuous
    have hfin := (isOpen_onePoint_iff_finite_compl_of_mem_infty
      (show (⟨∞⟩ : CompactChain) ∈ (U : Set CompactChain) \ V from
        CompactChain.ext hy ▸ hyUV)).mp hW_open
    have hinf : (Set.range fun k : ℕ ↦ x.val + k).Infinite :=
      Set.infinite_range_of_injective (add_right_injective x.val)
    obtain ⟨_, ⟨⟨k, rfl⟩, hk⟩⟩ := (hinf.sdiff hfin).nonempty
    exact mem_lowerClosure.mpr ⟨⟨x.val + k⟩, Classical.not_not.mp hk, Nat.le_add_right x.val k⟩
  · rcases CompactChain.le_def.mp hxy with hy' | ⟨m', n', hmn, hxm', hyn'⟩
    · rw [hy] at hy'; exact nomatch hy'
    · rw [hy] at hyn'
      obtain rfl := OnePoint.some_eq_iff x.val m' |>.mp hxm'
      obtain rfl := OnePoint.some_eq_iff m n' |>.mp hyn'
      have hmUV : (⟨OnePoint.some m⟩ : CompactChain) ∈ (U : Set CompactChain) \ V :=
        CompactChain.ext hy ▸ hyUV
      exact mem_lowerClosure.mpr ⟨⟨m⟩, hmUV, hmn⟩

/-- `chainInclusion` is not a p-morphism because `∞` has no preimage. -/
theorem not_isPMorphism_chainInclusion : ¬ IsPMorphism chainInclusion := by
  intro hp
  obtain ⟨x, -, hx⟩ := hp.exists_map_eq_of_map_le (x := ⟨0⟩) (y := ⟨∞⟩) (Or.inl rfl)
  exact OnePoint.coe_ne_infty x.val (congrArg CompactChain.val hx)

/-- Combined witness for Heyting-preserving clopen-upset pullback without p-morphism lifting. -/
theorem chainInclusion_counterexample :
    EsakiaSpace DiscreteChain ∧ IsOrderZeroDimensional DiscreteChain ∧
      ¬ IsImageCompact DiscreteChain ∧ CompactSpace CompactChain ∧ EsakiaSpace CompactChain ∧
      (∀ U V : ClopenUpperSet CompactChain,
        ClopenUpperSet.comap chainInclusion (U ⇨ V) =
          ClopenUpperSet.comap chainInclusion U ⇨ ClopenUpperSet.comap chainInclusion V) ∧
      ¬ IsPMorphism chainInclusion :=
  ⟨inferInstance, inferInstance, not_isImageCompact_discreteChain, inferInstance, inferInstance,
    comap_chainInclusion_map_himp, not_isPMorphism_chainInclusion⟩

/-! ### 3a. Continuously ordered image-compact OZD space that is not E-OZD (`PuncturedLadder`) -/

/-- Product `OnePoint ℕ × Bool` with product topology, equality order on `OnePoint ℕ`, and
`false ≤ true` order on `Bool`. -/
@[ext]
structure LadderSpace : Type where
  /-- First coordinate in `OnePoint ℕ`. -/
  fst : OnePoint ℕ
  /-- Second coordinate in `Bool`. -/
  snd : Bool

namespace LadderSpace

/-- Product topology on `LadderSpace`. -/
instance instTopologicalSpace : TopologicalSpace LadderSpace :=
  TopologicalSpace.induced (fun p : LadderSpace ↦ (p.fst, p.snd)) inferInstance

private def homeomorphProd : LadderSpace ≃ₜ OnePoint ℕ × Bool :=
  ⟨⟨fun p ↦ (p.fst, p.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩

/-- Fibrewise two-element chain partial order `(a, b) ≤ (c, d) ↔ a = c ∧ b ≤ d`. -/
instance instPartialOrder : PartialOrder LadderSpace where
  le p q := p.fst = q.fst ∧ p.snd ≤ q.snd
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := LadderSpace.ext h1.1 (le_antisymm h1.2 h2.2)

private lemma continuous_fst : Continuous (fst : LadderSpace → OnePoint ℕ) :=
  show Continuous (Prod.fst ∘ fun p : LadderSpace ↦ (p.fst, p.snd)) from
    _root_.continuous_fst.comp continuous_induced_dom

private lemma continuous_snd : Continuous (snd : LadderSpace → Bool) :=
  show Continuous (Prod.snd ∘ fun p : LadderSpace ↦ (p.fst, p.snd)) from
    _root_.continuous_snd.comp continuous_induced_dom

/-- Compactness of `LadderSpace`. -/
instance instCompactSpace : CompactSpace LadderSpace := homeomorphProd.symm.compactSpace

/-- Priestley separation on `LadderSpace`. -/
instance instPriestleySpace : PriestleySpace LadderSpace where
  priestley {p q} hpq := by
    by_cases hfst : p.fst = q.fst
    · have hsnd : ¬ p.snd ≤ q.snd := fun h ↦ hpq ⟨hfst, h⟩
      have hp_true : p.snd = true := by cases h1 : p.snd <;> cases h2 : q.snd <;> simp_all
      have hq_false : q.snd = false := by cases h1 : p.snd <;> cases h2 : q.snd <;> simp_all
      refine ⟨snd ⁻¹' {true}, (isClopen_discrete ({true} : Set Bool)).preimage continuous_snd,
        fun _ b hab ha ↦ ?_, hp_true, by simp [hq_false]⟩
      change b.snd = true
      have hle : true ≤ b.snd := (Set.mem_singleton_iff.mp ha) ▸ hab.2
      cases hb : b.snd
      · rw [hb] at hle; exact absurd hle (by decide)
      · rfl
    · rcases onePoint_cases p.fst with hp | ⟨n, hp⟩
      · rcases onePoint_cases q.fst with hq | ⟨m, hq⟩
        · exact absurd (hp.trans hq.symm) hfst
        · refine ⟨fst ⁻¹' ({OnePoint.some m}ᶜ : Set (OnePoint ℕ)),
            (isClopen_onePoint_singleton_some m).compl.preimage continuous_fst,
            fun _ b hab ha ↦ ?_, by simp [hp], by simp [hq]⟩
          change b.fst ∈ ({OnePoint.some m}ᶜ : Set (OnePoint ℕ)); rwa [← hab.1]
      · refine ⟨fst ⁻¹' ({OnePoint.some n} : Set (OnePoint ℕ)),
          (isClopen_onePoint_singleton_some n).preimage continuous_fst,
          fun _ b hab ha ↦ ?_, by simp [hp], by simpa [hp, eq_comm] using hfst⟩
        change b.fst ∈ ({OnePoint.some n} : Set (OnePoint ℕ)); rwa [← hab.1]

/-- `LadderSpace` is order-zero-dimensional as a compact Priestley space. -/
instance instIsOrderZeroDimensional : IsOrderZeroDimensional LadderSpace :=
  PriestleySpace.instIsOrderZeroDimensional

end LadderSpace

/-- Punctured subspace of `LadderSpace` obtained by removing `⟨∞, true⟩`. -/
abbrev PuncturedLadder : Type := {p : LadderSpace // p ≠ ⟨∞, true⟩}

/-- Image-compactness of `PuncturedLadder`: every principal upset has at most two points. -/
instance instIsImageCompactPuncturedLadder : IsImageCompact PuncturedLadder where
  isCompact_Ici p := by
    have hinj : Function.Injective (fun q : Set.Ici p ↦ q.1.1.snd) := fun q₁ q₂ h ↦
      Subtype.ext (Subtype.ext (LadderSpace.ext (q₁.2.1.symm.trans q₂.2.1) h))
    have : Finite (Set.Ici p) := Finite.of_injective _ hinj
    exact (Set.toFinite (Set.Ici p)).isCompact

/-- `PuncturedLadder` is continuously ordered. -/
instance instIsContinuouslyOrderedPuncturedLadder : IsContinuouslyOrdered PuncturedLadder where
  isClosed_Ici := PriestleySpace.isClosed_Ici
  isOpen_lowerClosure U hU := by
    rw [isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨y, hyU, hxy⟩ := mem_lowerClosure.mp hx
    by_cases heq : x = y
    · subst heq; exact ⟨U, subset_lowerClosure, hU, hyU⟩
    · have hfst : x.1.fst = y.1.fst := hxy.1
      have ⟨hxsnd, hysnd⟩ : x.1.snd = false ∧ y.1.snd = true := by
        cases hx2 : x.1.snd <;> cases hy2 : y.1.snd
        · exact absurd (Subtype.ext (LadderSpace.ext hfst (hx2.trans hy2.symm))) heq
        · exact ⟨rfl, rfl⟩
        · exact absurd (hx2 ▸ hy2 ▸ hxy.2 : true ≤ false) (by decide)
        · exact absurd (Subtype.ext (LadderSpace.ext hfst (hx2.trans hy2.symm))) heq
      rcases onePoint_cases y.1.fst with hyfst | ⟨n, hyfst⟩
      · exact absurd (LadderSpace.ext hyfst hysnd) y.2
      · have hxval : x.1 = ⟨OnePoint.some n, false⟩ := LadderSpace.ext (hfst.trans hyfst) hxsnd
        have hiso : IsOpen ({x} : Set PuncturedLadder) := by
          have hset : ({x} : Set PuncturedLadder) = Subtype.val ⁻¹'
              ((LadderSpace.fst ⁻¹' {OnePoint.some n}) ∩ (LadderSpace.snd ⁻¹' {false})) := by
            ext z; refine ⟨fun h ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
            · subst h; exact ⟨congrArg LadderSpace.fst hxval, congrArg LadderSpace.snd hxval⟩
            · have hz1' : z.1.fst = OnePoint.some n := hz1; have hz2' : z.1.snd = false := hz2
              exact Subtype.ext ((LadderSpace.ext hz1' hz2').trans hxval.symm)
          rw [hset]
          exact (((isClopen_onePoint_singleton_some n).isOpen.preimage
            LadderSpace.continuous_fst).inter
            ((isOpen_discrete ({false} : Set Bool)).preimage LadderSpace.continuous_snd)).preimage
            continuous_subtype_val
        exact ⟨{x}, Set.singleton_subset_iff.mpr hx, hiso, rfl⟩

/-- `PuncturedLadder` fails `EsakiaSpace`: the clopen top layer has non-closed downward closure. -/
theorem not_esakiaSpace_puncturedLadder : ¬ EsakiaSpace PuncturedLadder := by
  intro he
  let S : Set PuncturedLadder := {p | p.1.snd = true}
  have hS : IsClopen S := (isClopen_discrete ({true} : Set Bool)).preimage
    (LadderSpace.continuous_snd.comp continuous_subtype_val)
  let botMap : OnePoint ℕ → LadderSpace := fun z ↦ ⟨z, false⟩
  have hbotMap_cont : Continuous botMap :=
    show Continuous (LadderSpace.homeomorphProd.symm ∘ fun z : OnePoint ℕ ↦ (z, false)) from
      LadderSpace.homeomorphProd.symm.continuous.comp (continuous_id.prodMk continuous_const)
  let botEmb : OnePoint ℕ → PuncturedLadder := fun z ↦ ⟨botMap z, fun h ↦ by cases h⟩
  have hpre : botEmb ⁻¹' (lowerClosure S : Set PuncturedLadder) =
      ({(∞ : OnePoint ℕ)}ᶜ : Set (OnePoint ℕ)) := by
    ext z; rcases onePoint_cases z with rfl | ⟨n, rfl⟩
    · simp only [botEmb, botMap, Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure, S,
        Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, iff_false,
        not_exists, not_and]
      exact fun y hy hle ↦ y.2 (LadderSpace.ext hle.1.symm hy)
    · simp only [botEmb, botMap, Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure, S,
        Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty,
        not_false_eq_true, iff_true]
      exact ⟨⟨⟨OnePoint.some n, true⟩, fun h ↦ by cases h⟩, rfl,
        ⟨rfl, show (false : Bool) ≤ true by decide⟩⟩
  exact not_isClosed_compl_infty_nat
    (hpre ▸ (he.isClopen_lowerClosure hS).isClosed.preimage (Continuous.subtype_mk hbotMap_cont _))

/-- $\eta_0$ of `PuncturedLadder` is not an Esakia order-compactification. -/
theorem not_isEsakiaOrderCompactification_etaZero_puncturedLadder :
    ¬ IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero PuncturedLadder).emb :=
  fun h ↦ not_esakiaSpace_puncturedLadder
    (((eOrderZeroDimensional_imageCompact_tfae (X := PuncturedLadder)).out 2 1).mp h)

/-- `PuncturedLadder` is not E-order-zero-dimensional. -/
theorem not_isEOrderZeroDimensional_puncturedLadder :
    ¬ IsEOrderZeroDimensional PuncturedLadder :=
  fun h ↦ not_esakiaSpace_puncturedLadder
    (((eOrderZeroDimensional_imageCompact_tfae (X := PuncturedLadder)).out 3 1).mp h)

/-- The clopen-upset family of `PuncturedLadder` is not an Esakia basis. -/
theorem not_isEsakiaBasis_clopenUpperSet_puncturedLadder :
    ¬ IsEsakiaBasis
      (PriestleyBasis.clopenUpperSetPriestleyBasis PuncturedLadder : Set (Upset PuncturedLadder)) :=
  fun h ↦ not_esakiaSpace_puncturedLadder
    (((eOrderZeroDimensional_imageCompact_tfae (X := PuncturedLadder)).out 4 1).mp h)

/-- Combined witness for `PuncturedLadder`. -/
theorem puncturedLadder_counterexample :
    IsOrderZeroDimensional PuncturedLadder ∧ IsImageCompact PuncturedLadder ∧
      IsContinuouslyOrdered PuncturedLadder ∧ ¬ EsakiaSpace PuncturedLadder ∧
      ¬ IsEsakiaOrderCompactification
          (PriestleyOrderCompactification.etaZero PuncturedLadder).emb ∧
      ¬ IsEOrderZeroDimensional PuncturedLadder ∧
      ¬ IsEsakiaBasis (PriestleyBasis.clopenUpperSetPriestleyBasis PuncturedLadder :
          Set (Upset PuncturedLadder)) :=
  ⟨inferInstance, inferInstance, inferInstance, not_esakiaSpace_puncturedLadder,
    not_isEsakiaOrderCompactification_etaZero_puncturedLadder,
    not_isEOrderZeroDimensional_puncturedLadder, not_isEsakiaBasis_clopenUpperSet_puncturedLadder⟩

/-! ### 3b. E-OZD space whose $\mathsf{ClopUp}(X)$ is not an Esakia basis (`SplitFanSpace`) -/

/-- Compact bipartite Esakia space `OnePoint ℕ ⊕ OnePoint (ℕ ⊕ ℕ)` compactifying `SplitFanSpace`. -/
@[ext]
structure SplitFanCompact : Type where
  /-- Underlying point in `OnePoint ℕ ⊕ OnePoint (ℕ ⊕ ℕ)`. -/
  val : OnePoint ℕ ⊕ OnePoint (ℕ ⊕ ℕ)

namespace SplitFanCompact

/-- Disjoint-union topology on `SplitFanCompact`. -/
instance instTopologicalSpace : TopologicalSpace SplitFanCompact :=
  TopologicalSpace.induced val inferInstance

private def homeomorphSum : SplitFanCompact ≃ₜ OnePoint ℕ ⊕ OnePoint (ℕ ⊕ ℕ) :=
  ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

private lemma continuous_mk_inl :
    Continuous (fun a : OnePoint ℕ ↦ (⟨Sum.inl a⟩ : SplitFanCompact)) :=
  homeomorphSum.symm.continuous.comp continuous_inl

private lemma continuous_mk_inr :
    Continuous (fun b : OnePoint (ℕ ⊕ ℕ) ↦ (⟨Sum.inr b⟩ : SplitFanCompact)) :=
  homeomorphSum.symm.continuous.comp continuous_inr

/-- Strict bipartite relation between `OnePoint ℕ` and `OnePoint (ℕ ⊕ ℕ)` generating the partial
order on `SplitFanCompact`. -/
def bipartiteRel (a : OnePoint ℕ) (b : OnePoint (ℕ ⊕ ℕ)) : Prop :=
  (∃ n : ℕ, a = OnePoint.some n ∧ b = OnePoint.some (Sum.inl n)) ∨
    (∃ n k : ℕ, k ≤ n ∧ a = OnePoint.some n ∧ b = OnePoint.some (Sum.inr k)) ∨
    (∃ k : ℕ, a = ∞ ∧ b = OnePoint.some (Sum.inr k)) ∨
    (a = ∞ ∧ b = ∞)

/-- Bipartite partial order on `SplitFanCompact`. -/
instance instPartialOrder : PartialOrder SplitFanCompact where
  le x y := x = y ∨ ∃ a b, x.val = Sum.inl a ∧ y.val = Sum.inr b ∧ bipartiteRel a b
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨a, b, hx, hy, h1⟩; · exact hyz
    rcases hyz with rfl | ⟨_, _, hy', _, _⟩; · exact Or.inr ⟨a, b, hx, hy, h1⟩
    rw [hy] at hy'; exact nomatch hy'
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | ⟨_, _, hx, _, _⟩; · rfl
    rcases hyx with rfl | ⟨_, _, _, hx', _⟩; · rfl
    rw [hx] at hx'; exact nomatch hx'

@[simp] private lemma le_def {x y : SplitFanCompact} :
    x ≤ y ↔ x = y ∨ ∃ a b, x.val = Sum.inl a ∧ y.val = Sum.inr b ∧ bipartiteRel a b := Iff.rfl

private def mkSumSet (A : Set (OnePoint ℕ)) (B : Set (OnePoint (ℕ ⊕ ℕ))) : Set SplitFanCompact :=
  {z | match z.val with | Sum.inl a => a ∈ A | Sum.inr b => b ∈ B}

@[simp] private lemma mem_mkSumSet_inl {A : Set (OnePoint ℕ)} {B : Set (OnePoint (ℕ ⊕ ℕ))}
    {a : OnePoint ℕ} : (⟨Sum.inl a⟩ : SplitFanCompact) ∈ mkSumSet A B ↔ a ∈ A := Iff.rfl

@[simp] private lemma mem_mkSumSet_inr {A : Set (OnePoint ℕ)} {B : Set (OnePoint (ℕ ⊕ ℕ))}
    {b : OnePoint (ℕ ⊕ ℕ)} : (⟨Sum.inr b⟩ : SplitFanCompact) ∈ mkSumSet A B ↔ b ∈ B := Iff.rfl

private lemma isOpen_mkSumSet {A : Set (OnePoint ℕ)} {B : Set (OnePoint (ℕ ⊕ ℕ))}
    (hA : IsOpen A) (hB : IsOpen B) : IsOpen (mkSumSet A B) := by
  let S : Set (OnePoint ℕ ⊕ OnePoint (ℕ ⊕ ℕ)) :=
    {u | match u with | Sum.inl a => a ∈ A | Sum.inr b => b ∈ B}
  exact (isOpen_sum_iff.mpr ⟨hA, hB⟩ : IsOpen S).preimage homeomorphSum.continuous

private lemma isClosed_mkSumSet {A : Set (OnePoint ℕ)} {B : Set (OnePoint (ℕ ⊕ ℕ))}
    (hA : IsClosed A) (hB : IsClosed B) : IsClosed (mkSumSet A B) := by
  let S : Set (OnePoint ℕ ⊕ OnePoint (ℕ ⊕ ℕ)) :=
    {u | match u with | Sum.inl a => a ∈ A | Sum.inr b => b ∈ B}
  exact (isClosed_sum_iff.mpr ⟨hA, hB⟩ : IsClosed S).preimage homeomorphSum.continuous

private lemma isClopen_mkSumSet {A : Set (OnePoint ℕ)} {B : Set (OnePoint (ℕ ⊕ ℕ))}
    (hA : IsClopen A) (hB : IsClopen B) : IsClopen (mkSumSet A B) :=
  ⟨isClosed_mkSumSet hA.isClosed hB.isClosed, isOpen_mkSumSet hA.isOpen hB.isOpen⟩

private lemma isUpperSet_mkSumSet {A : Set (OnePoint ℕ)} {B : Set (OnePoint (ℕ ⊕ ℕ))}
    (hrel : ∀ a ∈ A, ∀ b, bipartiteRel a b → b ∈ B) : IsUpperSet (mkSumSet A B) := by
  rintro x y (rfl | ⟨a, b, hxa, hyb, hab⟩) hx
  · exact hx
  · rw [SplitFanCompact.ext hxa, mem_mkSumSet_inl] at hx
    rw [SplitFanCompact.ext hyb, mem_mkSumSet_inr]
    exact hrel a hx b hab

/-- Compactness of `SplitFanCompact`. -/
instance instCompactSpace : CompactSpace SplitFanCompact := homeomorphSum.symm.compactSpace

/-- Priestley separation on `SplitFanCompact`. -/
instance instPriestleySpace : PriestleySpace SplitFanCompact where
  priestley {x y} hxy := by
    rcases hx : x.val with a | b
    · rcases onePoint_cases a with rfl | ⟨n, rfl⟩
      · rcases hy : y.val with a' | b'
        · rcases onePoint_cases a' with rfl | ⟨m, rfl⟩
          · exact absurd (Or.inl (SplitFanCompact.ext (hx.trans hy.symm))) hxy
          · exact ⟨mkSumSet ({OnePoint.some m}ᶜ) Set.univ,
              isClopen_mkSumSet (isClopen_onePoint_singleton_some m).compl isClopen_univ,
              isUpperSet_mkSumSet (fun _ _ _ _ ↦ trivial),
              by rw [SplitFanCompact.ext hx]; simp, by rw [SplitFanCompact.ext hy]; simp⟩
        · rcases onePoint_cases b' with rfl | ⟨m | k, rfl⟩
          · exact absurd (Or.inr ⟨∞, ∞, hx, hy, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩) hxy
          · refine ⟨mkSumSet ({OnePoint.some m}ᶜ) ({OnePoint.some (Sum.inl m)}ᶜ),
              isClopen_mkSumSet (isClopen_onePoint_singleton_some m).compl
                (isClopen_onePoint_singleton_some (Sum.inl m : ℕ ⊕ ℕ)).compl,
              isUpperSet_mkSumSet ?_,
              by rw [SplitFanCompact.ext hx]; simp, by rw [SplitFanCompact.ext hy]; simp⟩
            rintro a₀ ha₀ b₀ (⟨n₀, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact fun h ↦ ha₀ (congrArg OnePoint.some
                (Sum.inl.inj (OnePoint.some_eq_iff _ _ |>.mp h)))
            · simp
            · simp
            · simp
          · exact absurd (Or.inr ⟨∞, _, hx, hy, Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl⟩))⟩) hxy
      · let F : Set (ℕ ⊕ ℕ) := {Sum.inl n} ∪ Sum.inr '' Set.Iic n
        have hF : F.Finite := (Set.finite_singleton _).union ((Set.finite_Iic n).image _)
        refine ⟨mkSumSet {OnePoint.some n} (((↑) : (ℕ ⊕ ℕ) → OnePoint (ℕ ⊕ ℕ)) '' F),
          isClopen_mkSumSet (isClopen_onePoint_singleton_some n)
            (isClopen_onePoint_image_finite hF),
          isUpperSet_mkSumSet ?_, by rw [SplitFanCompact.ext hx]; simp, fun hyU ↦ hxy ?_⟩
        · rintro a₀ ha₀ b₀ hab
          rw [Set.mem_singleton_iff] at ha₀; subst ha₀
          rcases hab with ⟨n₀, hn₀, rfl⟩ | ⟨n₀, k₀, hkn, hn₀, rfl⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
          · obtain rfl := OnePoint.some_eq_iff n n₀ |>.mp hn₀; exact ⟨Sum.inl n, Or.inl rfl, rfl⟩
          · obtain rfl := OnePoint.some_eq_iff n n₀ |>.mp hn₀
            exact ⟨Sum.inr k₀, Or.inr ⟨k₀, hkn, rfl⟩, rfl⟩
          · exact nomatch h1
          · exact nomatch h1
        · rcases hy : y.val with a' | b'
          · rw [SplitFanCompact.ext hy, mem_mkSumSet_inl, Set.mem_singleton_iff] at hyU
            exact Or.inl (SplitFanCompact.ext (hx.trans (hy.trans (congrArg Sum.inl hyU)).symm))
          · rw [SplitFanCompact.ext hy, mem_mkSumSet_inr] at hyU
            obtain ⟨s, rfl | ⟨k, hkn, rfl⟩, rfl⟩ := hyU
            · exact Or.inr ⟨_, _, hx, hy, Or.inl ⟨n, rfl, rfl⟩⟩
            · exact Or.inr ⟨_, _, hx, hy, Or.inr (Or.inl ⟨n, k, hkn, rfl, rfl⟩)⟩
    · rcases hy : y.val with a' | b'
      · exact ⟨mkSumSet ∅ Set.univ, isClopen_mkSumSet isClopen_empty isClopen_univ,
          isUpperSet_mkSumSet (fun _ h ↦ h.elim),
          by rw [SplitFanCompact.ext hx]; simp, by rw [SplitFanCompact.ext hy]; simp⟩
      · have hne : b ≠ b' := fun h ↦ hxy (Or.inl (SplitFanCompact.ext (hx.trans (h ▸ hy.symm))))
        obtain ⟨B, hBcl, hbB, hb'B⟩ := exists_clopen_of_closed_subset_open (Z := {b}) (U := {b'}ᶜ)
          isClosed_singleton isClosed_singleton.isOpen_compl (Set.singleton_subset_iff.mpr hne)
        exact ⟨mkSumSet ∅ B, isClopen_mkSumSet isClopen_empty hBcl,
          isUpperSet_mkSumSet (fun _ h ↦ h.elim),
          by rw [SplitFanCompact.ext hx]; exact hbB rfl,
          by rw [SplitFanCompact.ext hy]; exact fun h ↦ hb'B h rfl⟩

/-- Order-closedness of `SplitFanCompact`. -/
instance instOrderClosedTopology : OrderClosedTopology SplitFanCompact := inferInstance

/-- Order-zero-dimensionality of `SplitFanCompact`. -/
instance instIsOrderZeroDimensional : IsOrderZeroDimensional SplitFanCompact :=
  PriestleySpace.instIsOrderZeroDimensional

/-- `SplitFanCompact` is a compact Esakia space. -/
instance instEsakiaSpace : EsakiaSpace SplitFanCompact where
  isClopen_lowerClosure {S} hS := by
    refine ⟨isCompact_isClosed_lowerClosure hS.isClosed.isCompact, ?_⟩
    have hopen_sum : IsOpen (homeomorphSum.symm ⁻¹' (lowerClosure S : Set SplitFanCompact)) := by
      rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
      · let L : Set (OnePoint ℕ) :=
          (fun a : OnePoint ℕ ↦ (⟨Sum.inl a⟩ : SplitFanCompact)) ⁻¹' lowerClosure S
        change IsOpen L
        by_cases hinfL : (∞ : OnePoint ℕ) ∈ L
        · rw [isOpen_onePoint_iff_finite_compl_of_mem_infty hinfL]
          obtain ⟨y, hyS, rfl | ⟨a, b, hxa, hyb, hab⟩⟩ := mem_lowerClosure.mp hinfL
          · exact ((isOpen_onePoint_iff_finite_compl_of_mem_infty hyS).mp
              (hS.isOpen.preimage continuous_mk_inl)).subset fun _ hn hnS ↦
              hn (subset_lowerClosure hnS)
          · have ha : a = ∞ := Sum.inl.inj hxa.symm; subst ha
            rcases hab with ⟨_, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨k, _, rfl⟩ | ⟨_, rfl⟩
            · exact nomatch h1
            · exact nomatch h1
            · exact (Set.finite_Iio k).subset fun n hn ↦ Set.mem_Iio.mpr (Nat.lt_of_not_ge
                fun hkn ↦ hn (mem_lowerClosure.mpr ⟨y, hyS,
                  Or.inr ⟨_, _, rfl, hyb, Or.inr (Or.inl ⟨n, k, hkn, rfl, rfl⟩)⟩⟩))
            · have hfinSR := (isOpen_onePoint_iff_finite_compl_of_mem_infty
                (show (⟨Sum.inr ∞⟩ : SplitFanCompact) ∈ S from SplitFanCompact.ext hyb ▸ hyS)).mp
                (hS.isOpen.preimage continuous_mk_inr)
              obtain ⟨_, ⟨⟨k, rfl⟩, hk⟩⟩ :=
                ((Set.infinite_range_of_injective Sum.inr_injective).sdiff hfinSR).nonempty
              exact (Set.finite_Iio k).subset fun n hn ↦ Set.mem_Iio.mpr (Nat.lt_of_not_ge
                fun hkn ↦ hn (mem_lowerClosure.mpr ⟨_, Classical.not_not.mp hk,
                  Or.inr ⟨_, _, rfl, rfl, Or.inr (Or.inl ⟨n, k, hkn, rfl, rfl⟩)⟩⟩))
        · exact isOpen_onePoint_of_notMem_infty hinfL
      · change IsOpen ((fun b : OnePoint (ℕ ⊕ ℕ) ↦ (⟨Sum.inr b⟩ : SplitFanCompact)) ⁻¹'
          (lowerClosure S : Set SplitFanCompact))
        have heqR : ((fun b : OnePoint (ℕ ⊕ ℕ) ↦ (⟨Sum.inr b⟩ : SplitFanCompact)) ⁻¹'
            (lowerClosure S : Set SplitFanCompact)) =
            (fun b : OnePoint (ℕ ⊕ ℕ) ↦ (⟨Sum.inr b⟩ : SplitFanCompact)) ⁻¹' S := by
          ext b; refine ⟨fun ⟨_, hyS, hle⟩ ↦ ?_, fun hbS ↦ ⟨_, hbS, le_rfl⟩⟩
          rcases hle with rfl | ⟨_, _, hxa, _, _⟩
          · exact hyS
          · exact nomatch hxa
        rw [heqR]; exact hS.isOpen.preimage continuous_mk_inr
    simpa using hopen_sum.preimage homeomorphSum.continuous

end SplitFanCompact

/-- Punctured subspace `SplitFanCompact \ {⟨Sum.inr ∞⟩}`. -/
abbrev SplitFanSpace : Type := {y : SplitFanCompact // y ≠ ⟨Sum.inr ∞⟩}

/-- Subspace inclusion of `SplitFanSpace` into `SplitFanCompact`. -/
def splitFanEmb : SplitFanSpace → SplitFanCompact := Subtype.val

@[simp, grind =] theorem splitFanEmb_apply (x : SplitFanSpace) : splitFanEmb x = x.1 := by rfl

private lemma mem_closure_inr_infty_of_forall_inr {A : Set SplitFanCompact}
    (hA : ∀ k : ℕ, (⟨Sum.inr (OnePoint.some (Sum.inr k))⟩ : SplitFanCompact) ∈ A) :
    (⟨Sum.inr ∞⟩ : SplitFanCompact) ∈ closure A := by
  rw [mem_closure_iff]; intro U hUo hinfU
  have hfinR := (isOpen_onePoint_iff_finite_compl_of_mem_infty hinfU).mp
    (hUo.preimage SplitFanCompact.continuous_mk_inr)
  obtain ⟨_, ⟨⟨k, rfl⟩, hk⟩⟩ :=
    ((Set.infinite_range_of_injective Sum.inr_injective).sdiff hfinR).nonempty
  exact ⟨⟨Sum.inr (OnePoint.some (Sum.inr k))⟩, Classical.not_not.mp hk, hA k⟩

/-- The inclusion `splitFanEmb : SplitFanSpace → SplitFanCompact` is an Esakia
order-compactification. -/
theorem isEsakiaOrderCompactification_splitFanEmb :
    IsEsakiaOrderCompactification splitFanEmb := by
  refine ⟨⟨⟨inferInstance, inferInstance, ⟨IsEmbedding.subtypeVal, fun _ _ ↦ Iff.rfl⟩, ?_⟩,
    inferInstance⟩, ?_⟩
  · intro y; by_cases hy : y = ⟨Sum.inr ∞⟩
    · subst hy; exact mem_closure_inr_infty_of_forall_inr fun k ↦
        ⟨⟨⟨Sum.inr (OnePoint.some (Sum.inr k))⟩, fun h ↦ by cases h⟩, rfl⟩
    · exact subset_closure ⟨⟨y, hy⟩, rfl⟩
  · intro x y hxy; by_cases hy : y = ⟨Sum.inr ∞⟩
    · subst hy
      rcases hxy with heq | ⟨_, b, hxa, hyb, hab⟩
      · exact absurd heq x.2
      · have hb : b = ∞ := Sum.inr.inj hyb.symm; subst hb
        rcases hab with ⟨_, _, h2⟩ | ⟨_, _, _, _, h2⟩ | ⟨_, _, h2⟩ | ⟨rfl, -⟩
        · exact nomatch h2
        · exact nomatch h2
        · exact nomatch h2
        · exact mem_closure_inr_infty_of_forall_inr fun k ↦
            ⟨⟨⟨Sum.inr (OnePoint.some (Sum.inr k))⟩, fun h ↦ by cases h⟩,
              SplitFanCompact.le_def.mpr (Or.inr ⟨∞, _, hxa, rfl,
                Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl⟩))⟩), rfl⟩
    · exact subset_closure ⟨⟨y, hy⟩, hxy, rfl⟩

/-- Bundled Esakia order-compactification of `SplitFanSpace` with carrier `SplitFanCompact`. -/
def splitFanCompactification : EsakiaOrderCompactification SplitFanSpace where
  carrier := SplitFanCompact
  emb := splitFanEmb
  isTopOrderEmbedding_emb := ⟨IsEmbedding.subtypeVal, fun _ _ ↦ Iff.rfl⟩
  denseRange_emb := isEsakiaOrderCompactification_splitFanEmb.1.denseRange
  subset_closure_image_Ici' := isEsakiaOrderCompactification_splitFanEmb.2

/-- `SplitFanSpace` is E-order-zero-dimensional, witnessed by `splitFanCompactification`. -/
instance instIsEOrderZeroDimensionalSplitFanSpace : IsEOrderZeroDimensional SplitFanSpace :=
  isEOrderZeroDimensional_iff.mpr ⟨splitFanCompactification⟩

/-- `SplitFanSpace` is continuously ordered as an E-order-zero-dimensional space. -/
instance instIsContinuouslyOrderedSplitFanSpace : IsContinuouslyOrdered SplitFanSpace :=
  inferInstance

/-- `SplitFanSpace` is not image-compact. -/
theorem not_isImageCompact_splitFanSpace : ¬ IsImageCompact SplitFanSpace := by
  intro h
  let x₀ : SplitFanSpace := ⟨⟨Sum.inl ∞⟩, fun h0 ↦ by cases h0⟩
  have hclosed : IsClosed (splitFanEmb '' Set.Ici x₀) :=
    ((h.isCompact_Ici x₀).image continuous_subtype_val).isClosed
  have hmem : (⟨Sum.inr ∞⟩ : SplitFanCompact) ∈ splitFanEmb '' Set.Ici x₀ := by
    rw [← hclosed.closure_eq]
    exact isEsakiaOrderCompactification_splitFanEmb.2 x₀
      (SplitFanCompact.le_def.mpr (Or.inr ⟨∞, ∞, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
  obtain ⟨z, -, hz⟩ := hmem
  exact z.2 hz

/-- The clopen-upset family of `SplitFanSpace` is not an Esakia basis. -/
theorem not_isEsakiaBasis_clopenUpperSet_splitFanSpace :
    ¬ IsEsakiaBasis
      (PriestleyBasis.clopenUpperSetPriestleyBasis SplitFanSpace : Set (Upset SplitFanSpace)) := by
  intro hBasis
  let E_set : Set SplitFanSpace :=
    {y | ∃ n : ℕ, y.1.val = Sum.inr (OnePoint.some (Sum.inl n))}
  have hE_up : IsUpperSet E_set := by
    rintro y z hyz ⟨n, hn⟩
    rcases SplitFanCompact.le_def.mp hyz with heq | ⟨_, _, hya, _, _⟩
    · exact Subtype.ext heq ▸ ⟨n, hn⟩
    · rw [hn] at hya; exact nomatch hya
  have hE_open : IsOpen E_set := by
    let B : Set (OnePoint (ℕ ⊕ ℕ)) := {b | ∃ n : ℕ, b = OnePoint.some (Sum.inl n)}
    have hW := SplitFanCompact.isOpen_mkSumSet isOpen_empty
      (isOpen_onePoint_of_notMem_infty (by rintro ⟨_, h⟩; exact nomatch h) : IsOpen B)
    have hpre : splitFanEmb ⁻¹' SplitFanCompact.mkSumSet ∅ B = E_set := by
      ext y; rcases hy : y.1.val with a | b <;>
        simp [splitFanEmb, SplitFanCompact.mkSumSet, E_set, B, hy]
    exact hpre ▸ hW.preimage continuous_subtype_val
  have hE_closed : IsClosed E_set := by
    let B : Set (OnePoint (ℕ ⊕ ℕ)) := {b | b = ∞ ∨ ∃ n : ℕ, b = OnePoint.some (Sum.inl n)}
    have hF := SplitFanCompact.isClosed_mkSumSet isClosed_empty
      (isClosed_onePoint_of_mem_infty (Or.inl rfl) : IsClosed B)
    have hpre : splitFanEmb ⁻¹' SplitFanCompact.mkSumSet ∅ B = E_set := by
      ext y; rcases hy : y.1.val with a | b
      · simp [splitFanEmb, SplitFanCompact.mkSumSet, E_set, hy]
      · simp only [Set.mem_preimage, splitFanEmb_apply, SplitFanCompact.mkSumSet, E_set, B, hy,
          Set.mem_ofPred_eq, Sum.inr.injEq]
        exact ⟨fun h ↦ h.elim (fun hinf ↦ absurd (SplitFanCompact.ext (hy.trans
          (congrArg Sum.inr hinf))) y.2) id, Or.inr⟩
    exact hpre ▸ hF.preimage continuous_subtype_val
  let E : Upset SplitFanSpace := ⟨E_set, hE_up⟩
  have hhimp : E ⇨ ⊥ ∈ PriestleyBasis.clopenUpperSetPriestleyBasis SplitFanSpace :=
    (isEsakiaBasis_iff_isPriestleyBasis_and_himp_mem.mp hBasis).2 ⟨hE_closed, hE_open⟩
      (PriestleyBasis.bot_mem _)
  have hlow_closed : IsClosed (lowerClosure E_set : Set SplitFanSpace) := by
    have hcompl : IsClopen ((E ⇨ ⊥ : Upset SplitFanSpace) : Set SplitFanSpace) := hhimp
    simpa [E, Upset.coe_himp, Upset.coe_bot] using hcompl.compl.isClosed
  let inlEmb : OnePoint ℕ → SplitFanSpace := fun a ↦ ⟨⟨Sum.inl a⟩, fun h ↦ by cases h⟩
  have hinl_cont : Continuous inlEmb :=
    Continuous.subtype_mk SplitFanCompact.continuous_mk_inl _
  have hpre_inl : inlEmb ⁻¹' (lowerClosure E_set : Set SplitFanSpace) =
      ({(∞ : OnePoint ℕ)}ᶜ : Set (OnePoint ℕ)) := by
    ext a; rcases onePoint_cases a with rfl | ⟨n, rfl⟩
    · simp only [inlEmb, Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure, E_set,
        Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, iff_false,
        not_exists, not_and]
      intro z ⟨n, hn⟩ hle
      rcases SplitFanCompact.le_def.mp hle with heq | ⟨a₀, b₀, hxa, hzb, hab⟩
      · have hval : Sum.inl ∞ = z.1.val := congrArg SplitFanCompact.val heq
        rw [hn] at hval; exact nomatch hval
      · have ha₀ : a₀ = ∞ := Sum.inl.inj hxa.symm
        have hb₀ : b₀ = OnePoint.some (Sum.inl n) := Sum.inr.inj (hzb.symm.trans hn)
        subst ha₀ hb₀
        rcases hab with ⟨_, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch (OnePoint.some_eq_iff _ _ |>.mp h2)
        · exact nomatch h2
    · simp only [inlEmb, Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure, E_set,
        Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty,
        not_false_eq_true, iff_true]
      exact ⟨⟨⟨Sum.inr (OnePoint.some (Sum.inl n))⟩, fun h ↦ by cases h⟩, ⟨n, rfl⟩,
        SplitFanCompact.le_def.mpr (Or.inr ⟨OnePoint.some n, _, rfl, rfl, Or.inl ⟨n, rfl, rfl⟩⟩)⟩
  exact not_isClosed_compl_infty_nat (hpre_inl ▸ hlow_closed.preimage hinl_cont)

/-- $\eta_0$ of `SplitFanSpace` is not an Esakia order-compactification. -/
theorem not_isEsakiaOrderCompactification_etaZero_splitFanSpace :
    ¬ IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero SplitFanSpace).emb :=
  fun h ↦ not_isEsakiaBasis_clopenUpperSet_splitFanSpace
    (isEsakiaOrderCompactification_etaZero_iff_isEsakiaBasis_clopenUpperSet.mp h)

/-- `SplitFanSpace` does not satisfy `EsakiaSpace`. -/
theorem not_esakiaSpace_splitFanSpace : ¬ EsakiaSpace SplitFanSpace :=
  fun h ↦ not_isEsakiaBasis_clopenUpperSet_splitFanSpace
    (@EsakiaSpace.isEsakiaBasis_clopenUpperSetPriestleyBasis SplitFanSpace _ _ _ h)

/-- Combined witness for `SplitFanSpace`. -/
theorem splitFanSpace_counterexample :
    IsOrderZeroDimensional SplitFanSpace ∧ IsContinuouslyOrdered SplitFanSpace ∧
      IsEOrderZeroDimensional SplitFanSpace ∧ ¬ IsImageCompact SplitFanSpace ∧
      ¬ IsEsakiaBasis (PriestleyBasis.clopenUpperSetPriestleyBasis SplitFanSpace :
          Set (Upset SplitFanSpace)) ∧
      ¬ IsEsakiaOrderCompactification
          (PriestleyOrderCompactification.etaZero SplitFanSpace).emb :=
  ⟨inferInstance, inferInstance, inferInstance, not_isImageCompact_splitFanSpace,
    not_isEsakiaBasis_clopenUpperSet_splitFanSpace,
    not_isEsakiaOrderCompactification_etaZero_splitFanSpace⟩

/-! ### 4. Strongly-OZD space whose Nachbin compactification fails `IsNOrderCompactification` -/

/-- Countable order-zero-dimensional and strongly-order-zero-dimensional space
`ℕ ⊕ (OnePoint (ℕ ⊕ ℕ) ⊕ ℕ)` whose Nachbin order-compactification $\eta X \cong \eta_0 X$ is not
an N-order-compactification. -/
@[ext]
structure NachbinNonNCompactSpace : Type where
  /-- Underlying point in `ℕ ⊕ (OnePoint (ℕ ⊕ ℕ) ⊕ ℕ)`. -/
  val : ℕ ⊕ (OnePoint (ℕ ⊕ ℕ) ⊕ ℕ)

namespace NachbinNonNCompactSpace

/-- Left discrete copy of `ℕ` in `NachbinNonNCompactSpace`. -/
def in1 (n : ℕ) : NachbinNonNCompactSpace := ⟨Sum.inl n⟩

/-- Middle `OnePoint (ℕ ⊕ ℕ)` summand in `NachbinNonNCompactSpace`. -/
def in2 (z : OnePoint (ℕ ⊕ ℕ)) : NachbinNonNCompactSpace := ⟨Sum.inr (Sum.inl z)⟩

/-- Right discrete copy of `ℕ` in `NachbinNonNCompactSpace`. -/
def in3 (k : ℕ) : NachbinNonNCompactSpace := ⟨Sum.inr (Sum.inr k)⟩

private lemma cases_of (x : NachbinNonNCompactSpace) :
    (∃ n, x = in1 n) ∨ (∃ z, x = in2 z) ∨ (∃ k, x = in3 k) := by
  rcases hx : x.val with n | (z | k)
  · exact Or.inl ⟨n, NachbinNonNCompactSpace.ext hx⟩
  · exact Or.inr (Or.inl ⟨z, NachbinNonNCompactSpace.ext hx⟩)
  · exact Or.inr (Or.inr ⟨k, NachbinNonNCompactSpace.ext hx⟩)

/-- Disjoint-union topology on `NachbinNonNCompactSpace`. -/
instance instTopologicalSpace : TopologicalSpace NachbinNonNCompactSpace :=
  TopologicalSpace.induced val inferInstance

private def homeomorphSum : NachbinNonNCompactSpace ≃ₜ ℕ ⊕ (OnePoint (ℕ ⊕ ℕ) ⊕ ℕ) :=
  ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

private lemma continuous_in2 : Continuous in2 :=
  homeomorphSum.symm.continuous.comp (continuous_inr.comp continuous_inl)

private lemma isOpen_iff_preimage_in2 {s : Set NachbinNonNCompactSpace} :
    IsOpen s ↔ IsOpen (in2 ⁻¹' s) := by
  refine ⟨fun hs ↦ hs.preimage continuous_in2, fun hs2 ↦ ?_⟩
  let S : Set (ℕ ⊕ (OnePoint (ℕ ⊕ ℕ) ⊕ ℕ)) := {u | (⟨u⟩ : NachbinNonNCompactSpace) ∈ s}
  have hS : IsOpen S := isOpen_sum_iff.mpr
    ⟨isOpen_discrete _, isOpen_sum_iff.mpr ⟨hs2, isOpen_discrete _⟩⟩
  exact hS.preimage homeomorphSum.continuous

private lemma isClosed_iff_preimage_in2 {s : Set NachbinNonNCompactSpace} :
    IsClosed s ↔ IsClosed (in2 ⁻¹' s) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, isOpen_iff_preimage_in2]; rfl

private lemma isClopen_iff_preimage_in2 {s : Set NachbinNonNCompactSpace} :
    IsClopen s ↔ IsClopen (in2 ⁻¹' s) :=
  isClosed_iff_preimage_in2.and isOpen_iff_preimage_in2

/-- Partial order on `NachbinNonNCompactSpace` generated by `in1 n ≤ in2 (some (inl n))` and
`in2 (some (inr k)) ≤ in3 k`. -/
instance instPartialOrder : PartialOrder NachbinNonNCompactSpace where
  le x y := x = y ∨
    (∃ n : ℕ, x = in1 n ∧ y = in2 (OnePoint.some (Sum.inl n))) ∨
    (∃ k : ℕ, x = in2 (OnePoint.some (Sum.inr k)) ∧ y = in3 k)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨n, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨m, hm, _⟩ | ⟨k, hk, _⟩
      · exact Or.inr (Or.inl ⟨n, rfl, rfl⟩)
      · cases congrArg val hm
      · have h := congrArg val hk
        simp only [in2, Sum.inr.injEq, Sum.inl.injEq, OnePoint.some_eq_iff] at h
        exact nomatch h
    · rcases hyz with rfl | ⟨m, hm, _⟩ | ⟨l, hl, _⟩
      · exact Or.inr (Or.inr ⟨k, rfl, rfl⟩)
      · cases congrArg val hm
      · cases congrArg val hl
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨n, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · rfl
    · rcases hyx with h | ⟨m, hm, _⟩ | ⟨l, _, hl⟩
      · exact h.symm
      · cases congrArg val hm
      · cases congrArg val hl
    · rcases hyx with h | ⟨m, _, hm⟩ | ⟨l, hl, _⟩
      · exact h.symm
      · cases congrArg val hm
      · cases congrArg val hl

@[simp] private lemma le_def {x y : NachbinNonNCompactSpace} :
    x ≤ y ↔ x = y ∨
      (∃ n : ℕ, x = in1 n ∧ y = in2 (OnePoint.some (Sum.inl n))) ∨
      (∃ k : ℕ, x = in2 (OnePoint.some (Sum.inr k)) ∧ y = in3 k) := Iff.rfl

private lemma isClopen_Ici_of_ne_infty {x : NachbinNonNCompactSpace} (hx : x ≠ in2 ∞) :
    IsClopen (Set.Ici x) := by
  rw [isClopen_iff_preimage_in2]
  rcases cases_of x with ⟨n, rfl⟩ | ⟨z, rfl⟩ | ⟨k, rfl⟩
  · have hpre : in2 ⁻¹' Set.Ici (in1 n) = {OnePoint.some (Sum.inl n)} := by
      ext z; simp only [Set.mem_preimage, Set.mem_Ici, le_def, Set.mem_singleton_iff]
      refine ⟨?_, fun hz ↦ Or.inr (Or.inl ⟨n, rfl, congrArg in2 hz⟩)⟩
      rintro (h | ⟨m, hm, h⟩ | ⟨l, hl, _⟩)
      · cases congrArg val h
      · have hm' : n = m := Sum.inl.inj (congrArg val hm)
        subst hm'
        exact Sum.inl.inj (Sum.inr.inj (congrArg val h))
      · cases congrArg val hl
    rw [hpre]; exact isClopen_onePoint_singleton_some (Sum.inl n)
  · rcases onePoint_cases z with rfl | ⟨w, rfl⟩
    · exact absurd rfl hx
    · have hpre : in2 ⁻¹' Set.Ici (in2 (OnePoint.some w)) = {OnePoint.some w} := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ici, le_def, Set.mem_singleton_iff]
        refine ⟨?_, fun hz ↦ Or.inl (congrArg in2 hz.symm)⟩
        rintro (h | ⟨m, hm, _⟩ | ⟨l, _, hl⟩)
        · exact (Sum.inl.inj (Sum.inr.inj (congrArg val h))).symm
        · cases congrArg val hm
        · cases congrArg val hl
      rw [hpre]; exact isClopen_onePoint_singleton_some w
  · have hpre : in2 ⁻¹' Set.Ici (in3 k) = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_Ici, le_def, Set.mem_empty_iff_false, iff_false]
      rintro (h | ⟨m, hm, _⟩ | ⟨l, hl, _⟩)
      · cases congrArg val h
      · cases congrArg val hm
      · cases congrArg val hl
    rw [hpre]; exact isClopen_empty

private def upSetOf (S : Set (OnePoint (ℕ ⊕ ℕ))) : Set NachbinNonNCompactSpace :=
  {u | match u.val with
    | Sum.inl _ => False
    | Sum.inr (Sum.inl z) => z ∈ S
    | Sum.inr (Sum.inr k) => OnePoint.some (Sum.inr k) ∈ S}

private lemma isClopen_upSetOf {S : Set (OnePoint (ℕ ⊕ ℕ))} (hS : IsClopen S) :
    IsClopen (upSetOf S) :=
  isClopen_iff_preimage_in2.mpr hS

private lemma isUpperSet_upSetOf (S : Set (OnePoint (ℕ ⊕ ℕ))) : IsUpperSet (upSetOf S) := by
  rintro x y (rfl | ⟨n, rfl, rfl⟩ | ⟨k, rfl, rfl⟩) hx
  · exact hx
  · exact hx.elim
  · exact hx

private lemma isClopen_range_in3 : IsClopen (Set.range in3) := by
  rw [isClopen_iff_preimage_in2]
  have : in2 ⁻¹' Set.range in3 = ∅ := by
    ext z; simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk⟩; cases congrArg val hk
  rw [this]; exact isClopen_empty

private lemma isUpperSet_range_in3 : IsUpperSet (Set.range in3) := by
  rintro x y (rfl | ⟨n, rfl, rfl⟩ | ⟨k, rfl, rfl⟩) ⟨m, hm⟩
  · exact ⟨m, hm⟩
  · cases congrArg val hm
  · cases congrArg val hm

/-- `NachbinNonNCompactSpace` satisfies Priestley separation. -/
instance instPriestleySpace : PriestleySpace NachbinNonNCompactSpace where
  priestley {x y} hxy := by
    by_cases hx : x = in2 ∞
    · subst hx
      rcases cases_of y with ⟨n, rfl⟩ | ⟨z, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨upSetOf Set.univ, isClopen_upSetOf isClopen_univ, isUpperSet_upSetOf _,
          trivial, id⟩
      · rcases onePoint_cases z with rfl | ⟨w, rfl⟩
        · exact absurd le_rfl hxy
        · exact ⟨upSetOf ({OnePoint.some w}ᶜ),
            isClopen_upSetOf (isClopen_onePoint_singleton_some w).compl,
            isUpperSet_upSetOf _, by simp [upSetOf, in2], by simp [upSetOf, in2]⟩
      · exact ⟨upSetOf ({OnePoint.some (Sum.inr k)}ᶜ),
          isClopen_upSetOf (isClopen_onePoint_singleton_some (Sum.inr k : ℕ ⊕ ℕ)).compl,
          isUpperSet_upSetOf _, by simp [upSetOf, in2], by simp [upSetOf, in3]⟩
    · exact ⟨Set.Ici x, isClopen_Ici_of_ne_infty hx, IsUpperSet.Ici x, Set.mem_Ici.mpr le_rfl, hxy⟩

/-- `NachbinNonNCompactSpace` is order-zero-dimensional. -/
instance instIsOrderZeroDimensional : IsOrderZeroDimensional NachbinNonNCompactSpace where
  isTopologicalBasis_clopenUpperSet_sdiff := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, V, rfl⟩; exact (U.isClopen.diff V.isClopen).isOpen
    · intro x O hxO hOo
      rcases cases_of x with ⟨n, rfl⟩ | ⟨z, rfl⟩ | ⟨k, rfl⟩
      · let U := ClopenUpperSet.ofIsClopen (Set.Ici (in1 n))
          (isClopen_Ici_of_ne_infty (fun h ↦ by cases congrArg val h)) (IsUpperSet.Ici _)
        let V := ClopenUpperSet.ofIsClopen (Set.Ici (in2 (OnePoint.some (Sum.inl n))))
          (isClopen_Ici_of_ne_infty (fun h ↦ by
            have := Sum.inl.inj (Sum.inr.inj (congrArg val h))
            exact OnePoint.coe_ne_infty _ this))
          (IsUpperSet.Ici _)
        refine ⟨(U : Set _) \ V, ⟨U, V, rfl⟩,
          ⟨Set.mem_Ici.mpr le_rfl, fun h ↦ by
            rcases le_def.mp h with h | ⟨_, hm, _⟩ | ⟨_, _, hk⟩
            · cases congrArg val h
            · cases congrArg val hm
            · cases congrArg val hk⟩, fun y ⟨hyU, hyV⟩ ↦ ?_⟩
        rcases le_def.mp hyU with rfl | ⟨m, hm, rfl⟩ | ⟨l, hl, _⟩
        · exact hxO
        · have hm' : n = m := Sum.inl.inj (congrArg val hm)
          subst hm'; exact absurd (Set.mem_Ici.mpr le_rfl) hyV
        · cases congrArg val hl
      · rcases onePoint_cases z with rfl | ⟨w | k, rfl⟩
        · have hSo : IsOpen (in2 ⁻¹' O) := isOpen_iff_preimage_in2.mp hOo
          have hScl : IsClopen (in2 ⁻¹' O) := ⟨isClosed_onePoint_of_mem_infty hxO, hSo⟩
          let U := ClopenUpperSet.ofIsClopen (upSetOf (in2 ⁻¹' O)) (isClopen_upSetOf hScl)
            (isUpperSet_upSetOf _)
          let V := ClopenUpperSet.ofIsClopen (Set.range in3) isClopen_range_in3 isUpperSet_range_in3
          refine ⟨(U : Set _) \ V, ⟨U, V, rfl⟩,
            ⟨hxO, fun ⟨k, hk⟩ ↦ by cases congrArg val hk⟩, fun y ⟨hyU, hyV⟩ ↦ ?_⟩
          rcases cases_of y with ⟨n, rfl⟩ | ⟨z', rfl⟩ | ⟨k, rfl⟩
          · exact hyU.elim
          · exact hyU
          · exact (hyV ⟨k, rfl⟩).elim
        · let U := ClopenUpperSet.ofIsClopen (Set.Ici (in2 (OnePoint.some (Sum.inl w))))
            (isClopen_Ici_of_ne_infty (fun h ↦ by
              have := Sum.inl.inj (Sum.inr.inj (congrArg val h))
              exact OnePoint.coe_ne_infty _ this)) (IsUpperSet.Ici _)
          let B : ClopenUpperSet NachbinNonNCompactSpace := ⊥
          refine ⟨(U : Set _) \ B, ⟨U, B, rfl⟩,
            ⟨Set.mem_Ici.mpr le_rfl, fun h ↦ h⟩, fun y ⟨hyU, _⟩ ↦ ?_⟩
          rcases le_def.mp hyU with rfl | ⟨m, hm, _⟩ | ⟨l, hl, _⟩
          · exact hxO
          · cases congrArg val hm
          · have hl' := Sum.inl.inj (Sum.inr.inj (congrArg val hl))
            exact nomatch (OnePoint.some_eq_iff _ _ |>.mp hl')
        · let U := ClopenUpperSet.ofIsClopen (Set.Ici (in2 (OnePoint.some (Sum.inr k))))
            (isClopen_Ici_of_ne_infty (fun h ↦ by
              have := Sum.inl.inj (Sum.inr.inj (congrArg val h))
              exact OnePoint.coe_ne_infty _ this)) (IsUpperSet.Ici _)
          let V := ClopenUpperSet.ofIsClopen (Set.Ici (in3 k))
            (isClopen_Ici_of_ne_infty (fun h ↦ by cases congrArg val h)) (IsUpperSet.Ici _)
          refine ⟨(U : Set _) \ V, ⟨U, V, rfl⟩,
            ⟨Set.mem_Ici.mpr le_rfl, fun h ↦ by
              rcases le_def.mp h with h | ⟨_, hm, _⟩ | ⟨_, hl, _⟩
              · cases congrArg val h
              · cases congrArg val hm
              · cases congrArg val hl⟩, fun y ⟨hyU, hyV⟩ ↦ ?_⟩
          rcases le_def.mp hyU with rfl | ⟨m, hm, _⟩ | ⟨l, hl, rfl⟩
          · exact hxO
          · cases congrArg val hm
          · have hl' : k = l := Sum.inr.inj (OnePoint.some_eq_iff _ _ |>.mp
              (Sum.inl.inj (Sum.inr.inj (congrArg val hl))))
            subst hl'; exact absurd (Set.mem_Ici.mpr le_rfl) hyV
      · let U := ClopenUpperSet.ofIsClopen (Set.Ici (in3 k))
          (isClopen_Ici_of_ne_infty (fun h ↦ by cases congrArg val h)) (IsUpperSet.Ici _)
        let B : ClopenUpperSet NachbinNonNCompactSpace := ⊥
        refine ⟨(U : Set _) \ B, ⟨U, B, rfl⟩,
          ⟨Set.mem_Ici.mpr le_rfl, fun h ↦ h⟩, fun y ⟨hyU, _⟩ ↦ ?_⟩
        rcases le_def.mp hyU with rfl | ⟨m, hm, _⟩ | ⟨l, hl, _⟩
        · exact hxO
        · cases congrArg val hm
        · cases congrArg val hl

/-- `NachbinNonNCompactSpace` is strongly-order-zero-dimensional, so $\eta X \cong \eta_0 X$. -/
instance instIsStronglyOrderZeroDimensional :
    IsStronglyOrderZeroDimensional NachbinNonNCompactSpace where
  exists_clopenUpperSet_of_areCompletelyOrderSeparated := by
    rintro A B ⟨_, _, _, f, hfA, hfB⟩
    let c : ℝ := (f (in2 ∞) : ℝ)
    have hc0 : 0 ≤ c := (f (in2 ∞)).2.1
    have hf_cont : Continuous (fun x : NachbinNonNCompactSpace ↦ (f x : ℝ)) :=
      continuous_subtype_val.comp f.continuous_toFun
    by_cases hc1 : c < 1
    · let K : Set NachbinNonNCompactSpace := {x | (1 + c) / 2 ≤ (f x : ℝ)}
      have hK_cl : IsClosed K := isClosed_Ici.preimage hf_cont
      have hinf : (∞ : OnePoint (ℕ ⊕ ℕ)) ∉ in2 ⁻¹' K := by
        change ¬ (1 + c) / 2 ≤ c; linarith
      have hK_clop : IsClopen K :=
        ⟨hK_cl, isOpen_iff_preimage_in2.mpr (isOpen_onePoint_of_notMem_infty hinf)⟩
      have hK_up : IsUpperSet K :=
        fun _ _ hxy hx ↦ hx.trans (Subtype.coe_le_coe.mpr (f.monotone' hxy))
      refine ⟨ClopenUpperSet.ofIsClopen K hK_clop hK_up, fun x hx ↦ ?_, fun x hx hxK ↦ ?_⟩
      · change (1 + c) / 2 ≤ (f x : ℝ); rw [hfA x hx]; linarith
      · have : (1 + c) / 2 ≤ (f x : ℝ) := hxK
        rw [hfB x hx] at this; linarith
    · let K : Set NachbinNonNCompactSpace := {x | (1 / 2 : ℝ) < (f x : ℝ)}
      have hK_op : IsOpen K := isOpen_Ioi.preimage hf_cont
      have hinf : (∞ : OnePoint (ℕ ⊕ ℕ)) ∈ in2 ⁻¹' K := by
        change (1 / 2 : ℝ) < c; linarith
      have hK_clop : IsClopen K :=
        ⟨isClosed_iff_preimage_in2.mpr (isClosed_onePoint_of_mem_infty hinf), hK_op⟩
      have hK_up : IsUpperSet K :=
        fun _ _ hxy hx ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.mpr (f.monotone' hxy))
      refine ⟨ClopenUpperSet.ofIsClopen K hK_clop hK_up, fun x hx ↦ ?_, fun x hx hxK ↦ ?_⟩
      · change (1 / 2 : ℝ) < (f x : ℝ); rw [hfA x hx]; norm_num
      · have : (1 / 2 : ℝ) < (f x : ℝ) := hxK
        rw [hfB x hx] at this; linarith

end NachbinNonNCompactSpace

/-- $\mathsf{ClopUp}(\mathtt{NachbinNonNCompactSpace})$ is not an N-basis. -/
theorem not_isNBasis_clopenUpperSet_nachbinNonNCompactSpace :
    ¬ (PriestleyBasis.clopenUpperSetPriestleyBasis NachbinNonNCompactSpace).IsNBasis := by
  intro hNB
  let R := PriestleyBasis.clopenUpperSetPriestleyBasis NachbinNonNCompactSpace
  have hU₁_up : IsUpperSet (Set.range NachbinNonNCompactSpace.in1)ᶜ := by
    rintro x y (rfl | ⟨n, rfl, rfl⟩ | ⟨k, rfl, rfl⟩) hx
    · exact hx
    · exact (hx ⟨n, rfl⟩).elim
    · rintro ⟨m, hm⟩; cases congrArg NachbinNonNCompactSpace.val hm
  have hU₁_clop : IsClopen (Set.range NachbinNonNCompactSpace.in1)ᶜ := by
    refine (NachbinNonNCompactSpace.isClopen_iff_preimage_in2.mpr ?_).compl
    have : NachbinNonNCompactSpace.in2 ⁻¹' Set.range NachbinNonNCompactSpace.in1 = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, hn⟩; cases congrArg NachbinNonNCompactSpace.val hn
    rw [this]; exact isClopen_empty
  let U₁ : Upset NachbinNonNCompactSpace := ⟨(Set.range NachbinNonNCompactSpace.in1)ᶜ, hU₁_up⟩
  let U₃ : Upset NachbinNonNCompactSpace :=
    ⟨Set.range NachbinNonNCompactSpace.in3, NachbinNonNCompactSpace.isUpperSet_range_in3⟩
  have hW_mem : Set.range NachbinNonNCompactSpace.in1 ∈ R.booleanBasisSet := by
    have h₁ : (U₁ : Set NachbinNonNCompactSpace) ∈ R.booleanAlgebra :=
      BooleanSubalgebra.mem_closure_of_mem
        ⟨U₁, PriestleyBasis.mem_clopenUpperSetPriestleyBasis_iff.mpr hU₁_clop, rfl⟩
    simpa [U₁] using R.booleanAlgebra.compl_mem h₁
  have hV_mem : Set.range NachbinNonNCompactSpace.in3 ∈ R.booleanBasisSet :=
    BooleanSubalgebra.mem_closure_of_mem ⟨U₃,
      PriestleyBasis.mem_clopenUpperSetPriestleyBasis_iff.mpr
        NachbinNonNCompactSpace.isClopen_range_in3, rfl⟩
  have hdisj : Disjoint
      (upperClosure (Set.range NachbinNonNCompactSpace.in1) : Set NachbinNonNCompactSpace)
      (lowerClosure (Set.range NachbinNonNCompactSpace.in3) : Set NachbinNonNCompactSpace) := by
    rw [Set.disjoint_left]
    intro z hz1 hz3
    obtain ⟨_, ⟨n, rfl⟩, h1⟩ := mem_upperClosure.mp hz1
    obtain ⟨_, ⟨k, rfl⟩, h3⟩ := mem_lowerClosure.mp hz3
    rcases NachbinNonNCompactSpace.le_def.mp h1 with rfl | ⟨m, _, rfl⟩ | ⟨l, hl, _⟩
    · rcases NachbinNonNCompactSpace.le_def.mp h3 with h | ⟨_, _, hm⟩ | ⟨_, hl, _⟩
      · cases congrArg NachbinNonNCompactSpace.val h
      · cases congrArg NachbinNonNCompactSpace.val hm
      · cases congrArg NachbinNonNCompactSpace.val hl
    · rcases NachbinNonNCompactSpace.le_def.mp h3 with h | ⟨_, _, hm⟩ | ⟨l, hl, _⟩
      · cases congrArg NachbinNonNCompactSpace.val h
      · cases congrArg NachbinNonNCompactSpace.val hm
      · have h := Sum.inl.inj (Sum.inr.inj (congrArg NachbinNonNCompactSpace.val hl))
        exact nomatch (OnePoint.some_eq_iff _ _ |>.mp h)
    · cases congrArg NachbinNonNCompactSpace.val hl
  obtain ⟨K, hKR, hWK, hVK⟩ := hNB hW_mem hV_mem hdisj
  have hKclop : IsClopen (K : Set NachbinNonNCompactSpace) :=
    PriestleyBasis.mem_clopenUpperSetPriestleyBasis_iff.mp hKR
  have hK2 : IsClopen (NachbinNonNCompactSpace.in2 ⁻¹' (K : Set NachbinNonNCompactSpace)) :=
    NachbinNonNCompactSpace.isClopen_iff_preimage_in2.mp hKclop
  have hinl : ∀ n : ℕ, NachbinNonNCompactSpace.in2 (OnePoint.some (Sum.inl n)) ∈ K := fun n ↦
    K.upper (Or.inr (Or.inl ⟨n, rfl, rfl⟩)) (hWK ⟨n, rfl⟩)
  have hinf : (∞ : OnePoint (ℕ ⊕ ℕ)) ∈
      NachbinNonNCompactSpace.in2 ⁻¹' (K : Set NachbinNonNCompactSpace) := by
    by_contra hnot
    have hfin := (isClosed_onePoint_iff_finite_of_notMem_infty hnot).mp hK2.isClosed
    have hfin_nat : (Set.univ : Set ℕ).Finite := by
      refine (hfin.preimage Sum.inl_injective.injOn).subset fun n _ ↦ ?_
      exact hinl n
    exact Set.infinite_univ hfin_nat
  have hfin_compl := (isOpen_onePoint_iff_finite_compl_of_mem_infty hinf).mp hK2.isOpen
  have hfin_inr :
      {k : ℕ | NachbinNonNCompactSpace.in2 (OnePoint.some (Sum.inr k)) ∉ K}.Finite :=
    hfin_compl.preimage Sum.inr_injective.injOn
  obtain ⟨k, -, hk_not⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hfin_inr
  have hkK : NachbinNonNCompactSpace.in2 (OnePoint.some (Sum.inr k)) ∈ K := by
    simpa using hk_not
  exact hVK ⟨k, rfl⟩ (K.upper (Or.inr (Or.inr ⟨k, rfl, rfl⟩)) hkK)

/-- The Nachbin order-compactification $\eta X$ of `NachbinNonNCompactSpace` is not an
N-order-compactification. -/
theorem not_isNOrderCompactification_nachbinCompactification :
    ¬ IsNOrderCompactification (nachbinCompactification NachbinNonNCompactSpace).emb := by
  rw [isNOrderCompactification_nachbinCompactification_iff_isNBasis]
  exact not_isNBasis_clopenUpperSet_nachbinNonNCompactSpace

/-- Combined witness for `NachbinNonNCompactSpace`: countable order-zero-dimensional,
completely-order-regular, and strongly-order-zero-dimensional space whose Nachbin
order-compactification $\eta X \cong \eta_0 X$ fails `IsNOrderCompactification`. -/
theorem nachbinNonNCompactSpace_counterexample :
    IsOrderZeroDimensional NachbinNonNCompactSpace ∧
      IsCompletelyOrderRegular NachbinNonNCompactSpace ∧
      IsStronglyOrderZeroDimensional NachbinNonNCompactSpace ∧
      ¬ IsNOrderCompactification
          (PriestleyOrderCompactification.etaZero NachbinNonNCompactSpace).emb ∧
      ¬ IsNOrderCompactification (nachbinCompactification NachbinNonNCompactSpace).emb :=
  ⟨inferInstance, inferInstance, inferInstance,
    fun h ↦ not_isNBasis_clopenUpperSet_nachbinNonNCompactSpace
      (PriestleyOrderCompactification.priestleyBasis_etaZero (X := NachbinNonNCompactSpace) ▸
        (PriestleyOrderCompactification.etaZero
          NachbinNonNCompactSpace).isNOrderCompactification_iff_isNBasis.mp h),
    not_isNOrderCompactification_nachbinCompactification⟩

end Papers.arxiv_2512_22042
