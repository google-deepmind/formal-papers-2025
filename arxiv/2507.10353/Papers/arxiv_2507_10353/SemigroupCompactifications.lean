module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. L. Kozlov, A. G. Leiderman, "On two
   methods of constructing compactifications of topological groups", arXiv:2507.10353,
   https://arxiv.org/abs/2507.10353v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.Algebra.LawsonJointContinuity
public import PaperLib.Topology.Algebra.RoelckeUniformity
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Equivariant
public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.Compactification.Samuel
public import Papers.arxiv_2507_10353.CompactificationClasses
public import Papers.arxiv_2507_10353.Defs

import Mathlib.Topology.Order.IsLUB

/-!
# Semigroup Compactifications, Involution Classes, Extrema, and Morphisms

Formalization of Sections 3.2--3.3 of K. L. Kozlov and A. G. Leiderman,
*"On two methods of constructing compactifications of topological groups"* (`arXiv:2507.10353v2`),
under standard Lean axioms: `lts`-, Ellis, `sm`-, `sm*`-, and `sim`-compactifications, Lawson
joint-continuity characterizations, the two-point compactification of $\mathbb{Z}$,
extremal elements ($\beta_G G$, Raĭkov completion, Alexandroff $\alpha G$, and `piSup`
suprema), and compactification morphisms with poset order embeddings.

## Main declarations

- `IsEllisCompactification.monoid`, `IsSMCompactification.monoid`,
  `IsTopologicalGroupCompactification`, `IsSMCompactification.isGBiCompactification`,
  `IsSMCompactification.isEllisCompactification`, `IsSMCompactification.isLTSCompactification`:
  unique semigroup structures and inclusion hierarchy among `lts`, Ellis, `sm`, and
  $G^{\leftrightarrow}$-compactifications.
- `IsEllisWithSelfInverse.isSMStarCompactification_iff_involution`,
  `twoPointIntCompactification`, `isEllisWithSelfInverse_twoPointIntCompactification`,
  `not_isSMCompactification_twoPointIntCompactification`,
  `IsSIMCompactificationClass.isSMStarCompactificationClass`: involution equivalence on Ellis
  compactifications, two-point $\mathbb{Z}$ counterexample, and the `sim`/`sm*` hierarchy.
- `isEllisCompactification_maximalG`, `isTopologicalGroupCompactification_raikov`,
  `isSIMCompactification_onePoint`, `isLeast_onePointGPoset`,
  `exists_isGreatest_smStarCompactificationPoset`, `exists_isGreatest_simCompactificationPoset`:
  extremal compactifications across the posets.
- `hom_map_action`, `hom_map_biAction`, `hom_commutesWithSelfInverse`, `hom_map_ellisMul`,
  `hom_map_smStar`, and order embeddings `gStarToGBiOrderEmbedding` through
  `ltsToGOrderEmbedding`: algebraic and equivariant preservation under compactification maps.

## Source correspondence

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`), §3.2--§3.3:
  Remark `\label{seminvtop}`, Remark `\label{tscomp}`, Proposition `\label{compsg}`,
  Proposition `\label{ssaieqinv}`, Example `\label{example}`, Proposition `\label{order*comp}`,
  Remark 3.16 (a)--(e), Proposition on maps of $G$-compactifications, and Corollary 3.20.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2507_10353
open Filter Function Set TopologicalSpace Topology
open scoped Uniformity
universe u

/-! ### 3. Semigroup compactifications, Lawson characterizations, and maximal `sm`-elements -/
section SemigroupCompactifications
/-- Right translation $x \mapsto x y$ is continuous iff left translation $x \mapsto s(y) x$ is. -/
theorem IsSemigroupInvolution.continuous_mul_right_iff_left {X : Type*} [Mul X]
    [TopologicalSpace X] {s : X → X} (hs : IsSemigroupInvolution s) (hc : Continuous s)
    (y : X) : Continuous (· * y) ↔ Continuous (s y * ·) :=
  ⟨fun hr ↦ by
    rw [show (fun x ↦ s y * x) = s ∘ (· * y) ∘ s from
      funext fun x ↦ by simp [hs.map_mul, hs.isSelfInverse.apply_apply]]
    exact hc.comp (hr.comp hc), fun hl ↦ by
    rw [show (fun x ↦ x * y) = s ∘ (s y * ·) ∘ s from
      funext fun x ↦ by simp [hs.map_mul, hs.isSelfInverse.apply_apply]]
    exact hc.comp (hl.comp hc)⟩
/-- A right-topological magma/semigroup with continuous anti-involution is semitopological. -/
theorem IsSemigroupInvolution.separatelyContinuousMul_of_right {X : Type*} [Mul X]
    [TopologicalSpace X] {s : X → X} (hs : IsSemigroupInvolution s) (hc : Continuous s)
    (hright : ∀ y : X, Continuous (· * y)) : SeparatelyContinuousMul X where
  continuous_mul_const {y} := hright y
  continuous_const_mul {y} := by
    simpa [hs.isSelfInverse.apply_apply] using
      (hs.continuous_mul_right_iff_left hc (s y)).mp (hright (s y))
/-- A left-topological magma/semigroup with continuous anti-involution is semitopological. -/
theorem IsSemigroupInvolution.separatelyContinuousMul_of_left {X : Type*} [Mul X]
    [TopologicalSpace X] {s : X → X} (hs : IsSemigroupInvolution s) (hc : Continuous s)
    (hleft : ∀ y : X, Continuous (y * ·)) : SeparatelyContinuousMul X :=
  ⟨fun {y} ↦ hleft y, fun {y} ↦ (hs.continuous_mul_right_iff_left hc y).mpr (hleft (s y))⟩
private lemma exists_isGreatest_poset_of_piSup {X : Type u} [TopologicalSpace X]
    {Q : HausdorffCompactification X → Prop} {P : CompactificationClass X → Prop}
    (hmk : ∀ {C}, P (.mk C) ↔ Q C)
    (hsup : ∀ {ι : Type u} [Nonempty ι] {F : ι → HausdorffCompactification X},
      (∀ i, Q (F i)) → Q (.piSup F))
    (hne : Nonempty { c : CompactificationClass X // P c }) :
    ∃ M : { c // P c }, IsGreatest (Set.univ : Set { c // P c }) M := by
  let ι : Type u := Shrink.{u} { c : CompactificationClass X // P c }
  have _ : Nonempty ι := Nonempty.map (equivShrink _) hne
  let F : ι → HausdorffCompactification X := fun i ↦ ((equivShrink _).symm i).1.out
  refine ⟨⟨.mk (.piSup F), hmk.mpr (hsup fun i ↦
    hmk.mp (by rw [CompactificationClass.mk_out]; exact ((equivShrink _).symm i).2))⟩,
    mem_univ _, fun x _ ↦ ?_⟩
  change x.1 ≤ CompactificationClass.mk (.piSup F); rw [← CompactificationClass.mk_out x.1]
  rw [show x.1.out = F (equivShrink _ x) by simp [F]]
  exact HausdorffCompactification.le_piSup F (equivShrink _ x)

variable {G : Type u} [Group G] [TopologicalSpace G]
/-- The unique right-topological monoid structure on an Ellis compactification `C`. -/
@[instance_reducible] noncomputable def IsEllisCompactification.monoid
    {C : HausdorffCompactification G} (hC : IsEllisCompactification C) : Monoid C :=
  (isEllisCompactification_iff.mp hC).2.choose
/-- Right translations are continuous in `hC.monoid`. -/
theorem IsEllisCompactification.continuous_mul_const {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) (y : C) :
    Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C hC.monoid.toMul) x y :=
  (isEllisCompactification_iff.mp hC).2.choose_spec.choose_spec.2.2.2.2.1 y
/-- Left multiplication by `C.emb g` agrees with `hC.isGCompactification.action g`. -/
theorem IsEllisCompactification.mul_emb_action {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) (g : G) (x : C) :
    @HMul.hMul C C C (@instHMul C hC.monoid.toMul) (C.emb g) x =
      hC.isGCompactification.action g x := by
  have hspec := (isEllisCompactification_iff.mp hC).2.choose_spec.choose_spec
  exact (hspec.2.2.2.2.2 g x).trans (congrFun (congrFun
    (eq_of_isGCompactification hspec.1 hC.isGCompactification.continuous_uncurry_action
      hspec.2.2.2.1 hC.isGCompactification.action_emb) g) x)
/-- On an Ellis compactification, `C.emb` is multiplicative. -/
theorem IsEllisCompactification.mul_emb {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) (g k : G) :
    @HMul.hMul C C C (@instHMul C hC.monoid.toMul) (C.emb g) (C.emb k) = C.emb (g * k) :=
  (hC.mul_emb_action g (C.emb k)).trans (hC.isGCompactification.action_emb g k)
/-- On an Ellis compactification, the monoid identity equals `C.emb 1`. -/
theorem IsEllisCompactification.one_eq_emb_one {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) : hC.monoid.one = C.emb 1 :=
  (((hC.monoid.mul_one (C.emb 1)).symm.trans (hC.mul_emb_action 1 hC.monoid.one)).trans
    (hC.isGCompactification.action_one hC.monoid.one)).symm
/-- The unique semitopological monoid structure on an `sm`-compactification `C`. -/
@[instance_reducible] noncomputable def IsSMCompactification.monoid
    {C : HausdorffCompactification G} (hC : IsSMCompactification C) : Monoid C :=
  (isSMCompactification_iff.mp hC).2.choose
/-- Separate continuity of multiplication in `hC.monoid`. -/
theorem IsSMCompactification.separatelyContinuousMul {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) : @SeparatelyContinuousMul C _ hC.monoid.toMul :=
  (isSMCompactification_iff.mp hC).2.choose_spec.1
/-- On an `sm`-compactification, `C.emb` preserves multiplication. -/
theorem IsSMCompactification.mul_emb {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) (g k : G) :
    @HMul.hMul C C C (@instHMul C hC.monoid.toMul) (C.emb g) (C.emb k) = C.emb (g * k) :=
  (isSMCompactification_iff.mp hC).2.choose_spec.2 g k
/-- On an `lts`-compactification, left multiplication by `C.emb g` equals `hG.action g`. -/
theorem IsLTSCompactification.mul_emb_eq_action {C : HausdorffCompactification G}
    (hG : IsGCompactification C) (m : Semigroup C)
    (hleft : ∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) y x)
    (hmul : ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) = C.emb (g * k))
    (g : G) (x : C) : @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) x = hG.action g x :=
  congrFun (congrFun (hG.eq_action_of_continuous (fun k ↦ hleft (C.emb k)) hmul) g) x
/-- On an `sm`-compactification, left multiplication by `C.emb g` agrees with `action g`. -/
theorem IsSMCompactification.mul_emb_eq_action {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) (g : G) (x : C) :
    @HMul.hMul C C C (@instHMul C hC.monoid.toMul) (C.emb g) x =
      hC.isGCompactification.action g x :=
  IsLTSCompactification.mul_emb_eq_action hC.isGCompactification hC.monoid.toSemigroup
    (fun y ↦ @continuous_const_mul C _ hC.monoid.toMul hC.separatelyContinuousMul y)
    hC.mul_emb g x
/-- On an `sm`-compactification, the monoid identity equals `C.emb 1`. -/
theorem IsSMCompactification.one_eq_emb_one {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) : hC.monoid.one = C.emb 1 :=
  (((hC.monoid.mul_one (C.emb 1)).symm.trans (hC.mul_emb_eq_action 1 hC.monoid.one)).trans
    (hC.isGCompactification.action_one hC.monoid.one)).symm
@[instance_reducible]
private def monoidOfSemitopologicalSemigroup {C : HausdorffCompactification G} (m : Semigroup C)
    (hsep : @SeparatelyContinuousMul C _ m.toMul)
    (hmul : ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) =
      C.emb (g * k)) : Monoid C where
  toSemigroup := m
  one := C.emb 1
  one_mul x := congrFun (Continuous.ext_on C.denseRange_emb
    (@continuous_const_mul C _ m.toMul hsep (C.emb 1)) continuous_id
    fun _ ⟨k, hk⟩ ↦ hk ▸ (hmul 1 k).trans (by simp)) x
  mul_one x := congrFun (Continuous.ext_on C.denseRange_emb
    (@continuous_mul_const C _ m.toMul hsep (C.emb 1)) continuous_id
    fun _ ⟨g, hg⟩ ↦ hg ▸ (hmul g 1).trans (by simp)) x
/-- By Lawson's theorem, `C` is `sm` iff it carries a compatible semitopological monoid. -/
theorem isSMCompactification_iff_exists_monoid {C : HausdorffCompactification G} :
    IsSMCompactification C ↔ ∃ m : Monoid C, @SeparatelyContinuousMul C _ m.toMul ∧
      ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) = C.emb (g * k) := by
  refine ⟨fun hC ↦ (isSMCompactification_iff.mp hC).2, fun ⟨m, hsep, hmul⟩ ↦ ?_⟩
  let _ : Monoid C := m; have _ : SeparatelyContinuousMul C := hsep
  let φ : G →* C := { toFun := C.emb, map_mul' := fun g k ↦ (hmul g k).symm
                      map_one' := (mul_one (C.emb 1)).symm.trans
                        ((monoidOfSemitopologicalSemigroup m.toSemigroup hsep hmul).one_mul 1) }
  exact isSMCompactification_iff.mpr ⟨IsGCompactification.of_continuous_ext
    (θ := fun g x ↦ φ g * x) (Monoid.continuous_mul_left_of_continuous_monoidHom C.continuous_emb)
    hmul, m, hsep, hmul⟩
/-- Characterization of `IsSMCompactification C` via $b(g) \bullet x = \tilde\alpha(g,x)$. -/
theorem isSMCompactification_iff_action_eq_mul {C : HausdorffCompactification G} :
    IsSMCompactification C ↔ ∃ (hG : IsGCompactification C) (m : Monoid C),
      @SeparatelyContinuousMul C _ m.toMul ∧
      ∀ (g : G) (x : C), @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) x = hG.action g x :=
  ⟨fun hC ↦ ⟨hC.isGCompactification, hC.monoid, hC.separatelyContinuousMul, hC.mul_emb_eq_action⟩,
   fun ⟨hG, m, hsep, hact⟩ ↦ isSMCompactification_iff.mpr
      ⟨hG, m, hsep, fun g k ↦ (hact g (C.emb k)).trans (hG.action_emb g k)⟩⟩
/-- A right-topological semigroup on `C` compatible with `hG.action` is an Ellis
compactification. -/
theorem IsEllisCompactification.of_rightTopologicalSemigroup {C : HausdorffCompactification G}
    (hG : IsGCompactification C) (m : Semigroup C)
    (hright : ∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) x y)
    (hact : ∀ (g : G) (x : C),
      @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) x = hG.action g x) :
    IsEllisCompactification C :=
  isEllisCompactification_iff.mpr ⟨hG,
    { toSemigroup := m, one := C.emb 1, one_mul := fun x ↦ (hact 1 x).trans (hG.action_one x)
      mul_one := fun x ↦ congrFun (Continuous.ext_on C.denseRange_emb (hright (C.emb 1))
        continuous_id fun _ ⟨g, hg⟩ ↦ hg ▸ (hact g (C.emb 1)).trans (by simp)) x },
    hG.action, hG.continuous_uncurry_action, hG.action_one, hG.action_mul, hG.action_emb,
    hright, hact⟩
/-- A semitopological semigroup on `C` extending multiplication on $G$ yields an
`sm`-compactification. -/
theorem IsSMCompactification.of_semitopologicalSemigroup {C : HausdorffCompactification G}
    (m : Semigroup C) (hsep : @SeparatelyContinuousMul C _ m.toMul)
    (hmul : ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) =
      C.emb (g * k)) : IsSMCompactification C :=
  isSMCompactification_iff_exists_monoid.mpr
    ⟨monoidOfSemitopologicalSemigroup m hsep hmul, hsep, hmul⟩
/-- `C` carries a compact topological group structure extending multiplication on $G$. -/
def IsTopologicalGroupCompactification (C : HausdorffCompactification G) : Prop :=
  ∃ grp : Group C, @IsTopologicalGroup C _ grp ∧
    ∀ g k : G, @HMul.hMul C C C (@instHMul C grp.toMul) (C.emb g) (C.emb k) = C.emb (g * k)
theorem isTopologicalGroupCompactification_def (C : HausdorffCompactification G) :
    IsTopologicalGroupCompactification C = (∃ grp : Group C, @IsTopologicalGroup C _ grp ∧
      ∀ g k : G, @HMul.hMul C C C (@instHMul C grp.toMul) (C.emb g) (C.emb k) = C.emb (g * k)) :=
  by rfl
@[simp, grind =]
theorem isTopologicalGroupCompactification_iff {C : HausdorffCompactification G} :
    IsTopologicalGroupCompactification C ↔ ∃ grp : Group C, @IsTopologicalGroup C _ grp ∧
      ∀ g k : G, @HMul.hMul C C C (@instHMul C grp.toMul) (C.emb g) (C.emb k) = C.emb (g * k) :=
  by rfl
/-- A jointly continuous semigroup structure on `C` extending multiplication on $G$ is a
topological group. -/
theorem IsTopologicalGroupCompactification.of_continuousMul_semigroup
    {C : HausdorffCompactification G} (m : Semigroup C) (hcont : @ContinuousMul C _ m.toMul)
    (hmul : ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) =
      C.emb (g * k)) : IsTopologicalGroupCompactification C := by
  let _ : Semigroup C := m; have _ : ContinuousMul C := hcont
  let _ : Monoid C := monoidOfSemitopologicalSemigroup m inferInstance hmul
  let φ : G →* C := { toFun := C.emb, map_one' := rfl, map_mul' := fun g k ↦ (hmul g k).symm }
  exact isTopologicalGroupCompactification_iff.mpr
    ⟨groupOfIsUnit (Monoid.isUnit_of_denseRange_monoidHom (φ := φ) C.denseRange_emb),
      Monoid.isTopologicalGroup_of_denseRange_monoidHom (φ := φ) C.denseRange_emb, hmul⟩
/-- Every `sm`-compactification of a topological group $G$ is $G^{\leftrightarrow}$. -/
theorem IsSMCompactification.isGBiCompactification [IsTopologicalGroup G]
    {C : HausdorffCompactification G} (hC : IsSMCompactification C) :
    IsGBiCompactification C := by
  let _ : Monoid C := hC.monoid; have _ : SeparatelyContinuousMul C := hC.separatelyContinuousMul
  let φ : G →* C := { toFun := C.emb, map_one' := hC.one_eq_emb_one.symm
                      map_mul' := fun g k ↦ (hC.mul_emb g k).symm }
  exact IsGBiCompactification.of_continuous_ext (θ' := fun g x ↦ x * φ g⁻¹) hC.isGCompactification
    ((Monoid.continuous_mul_right_of_continuous_monoidHom C.continuous_emb).comp
      (continuous_snd.prodMk (continuous_inv.comp continuous_fst))) fun g k ↦ hC.mul_emb k g⁻¹
/-- Every `sm`-compactification of $G$ is an Ellis compactification. -/
theorem IsSMCompactification.isEllisCompactification {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) : IsEllisCompactification C :=
  isEllisCompactification_iff.mpr ⟨hC.isGCompactification, hC.monoid,
    hC.isGCompactification.action, hC.isGCompactification.continuous_uncurry_action,
    hC.isGCompactification.action_one, hC.isGCompactification.action_mul,
    hC.isGCompactification.action_emb,
    fun y ↦ @continuous_mul_const C _ hC.monoid.toMul hC.separatelyContinuousMul y,
    hC.mul_emb_eq_action⟩
/-- Every `sm`-compactification of $G$ is an `lts`-compactification. -/
theorem IsSMCompactification.isLTSCompactification {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) : IsLTSCompactification C :=
  isLTSCompactification_iff.mpr ⟨hC.isGCompactification, hC.monoid.toSemigroup,
    fun y ↦ @continuous_const_mul C _ hC.monoid.toMul hC.separatelyContinuousMul y, hC.mul_emb⟩
/-- The monoid structure of an `sm`-compactification agrees with its Ellis monoid structure. -/
theorem IsSMCompactification.monoid_eq_ellisMonoid {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) :
    hC.monoid.mul = hC.isEllisCompactification.monoid.mul ∧
      hC.monoid.one = hC.isEllisCompactification.monoid.one :=
  eq_monoid_of_isEllisCompactification hC.isGCompactification.continuous_uncurry_action
    hC.isEllisCompactification.isGCompactification.continuous_uncurry_action
    hC.isGCompactification.action_emb hC.isEllisCompactification.isGCompactification.action_emb
    (fun y ↦ @continuous_mul_const C _ hC.monoid.toMul hC.separatelyContinuousMul y)
    hC.isEllisCompactification.continuous_mul_const
    hC.mul_emb_eq_action hC.isEllisCompactification.mul_emb_action
/-- Class-level implication from `sm` to $G^{\leftrightarrow}$. -/
theorem IsSMCompactificationClass.isGBiCompactificationClass [IsTopologicalGroup G]
    {c : CompactificationClass G} (hc : IsSMCompactificationClass c) :
    IsGBiCompactificationClass c :=
  (isGBiCompactificationClass_def c).mpr
    ((isSMCompactificationClass_def c).mp hc).isGBiCompactification
/-- Class-level implication from `sm` to Ellis. -/
theorem IsSMCompactificationClass.isEllisCompactificationClass {c : CompactificationClass G}
    (hc : IsSMCompactificationClass c) : IsEllisCompactificationClass c :=
  (isEllisCompactificationClass_def c).mpr
    ((isSMCompactificationClass_def c).mp hc).isEllisCompactification
/-- Class-level implication from `sm` to `lts`. -/
theorem IsSMCompactificationClass.isLTSCompactificationClass {c : CompactificationClass G}
    (hc : IsSMCompactificationClass c) : IsLTSCompactificationClass c :=
  (isLTSCompactificationClass_def c).mpr
    ((isSMCompactificationClass_def c).mp hc).isLTSCompactification
/-- Class-level implication from `lts` to $G$-compactifications. -/
theorem IsLTSCompactificationClass.isGCompactificationClass {c : CompactificationClass G}
    (hc : IsLTSCompactificationClass c) : IsGCompactificationClass c :=
  (isGCompactificationClass_def c).mpr
    ((isLTSCompactificationClass_def c).mp hc).isGCompactification
/-- Every `sm`-compactification of a Hausdorff topological group $G$ satisfies $bG \le b_r G$. -/
theorem le_roelcke_of_isSMCompactification [IsTopologicalGroup G] [T2Space G]
    {C : HausdorffCompactification G} (hC : IsSMCompactification C) :
    C ≤ RoelckeCompactification.hausdorffCompactification G :=
  le_roelcke_of_isGBiCompactification hC.isGBiCompactification
/-- Every Ellis compactification of a Hausdorff SIN group $G$ satisfies $bG \le b_r G$. -/
theorem le_roelcke_of_isEllisCompactification_of_isSINGroup [IsTopologicalGroup G] [T2Space G]
    [TopologicalGroup.IsSINGroup G] {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) : C ≤ RoelckeCompactification.hausdorffCompactification G :=
  le_roelcke_of_isGCompactification_of_isSINGroup hC.isGCompactification
private lemma piDiagonal_mul_mem_closure {ι : Type u} {F : ι → HausdorffCompactification G}
    (m : ∀ i, Monoid (F i)) (hsep : ∀ i, @SeparatelyContinuousMul (F i) _ (m i).toMul)
    (hmul : ∀ i (g k : G), @HMul.hMul (F i) (F i) (F i) (@instHMul (F i) (m i).toMul)
      ((F i).emb g) ((F i).emb k) = (F i).emb (g * k))
    {x y : ∀ i, F i} (hx : x ∈ closure (Set.range (HausdorffCompactification.piDiagonal F)))
    (hy : y ∈ closure (Set.range (HausdorffCompactification.piDiagonal F))) :
    (fun i ↦ @HMul.hMul (F i) (F i) (F i) (@instHMul (F i) (m i).toMul) (x i) (y i)) ∈
      closure (Set.range (HausdorffCompactification.piDiagonal F)) := by
  let D := Set.range (HausdorffCompactification.piDiagonal F)
  have hstep₁ (g : G) : (fun i ↦ (m i).mul ((F i).emb g) (y i)) ∈ closure D :=
    closure_mono (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨g * k, funext fun i ↦ (hmul i g k).symm⟩)
      (image_closure_subset_closure_image (continuous_pi fun i ↦
        (@continuous_const_mul (F i) _ (m i).toMul (hsep i) ((F i).emb g)).comp
          (continuous_apply i)) ⟨y, hy, rfl⟩)
  exact isClosed_closure.closure_subset_iff.mpr (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hstep₁ g)
    (image_closure_subset_closure_image (continuous_pi fun i ↦
      (@continuous_mul_const (F i) _ (m i).toMul (hsep i) (y i)).comp (continuous_apply i))
      ⟨x, hx, rfl⟩)
/-- The diagonal supremum `piSup F` of `sm`-compactifications is an `sm`-compactification. -/
theorem isSMCompactification_piSup {ι : Type u} [Nonempty ι]
    {F : ι → HausdorffCompactification G} (hF : ∀ i, IsSMCompactification (F i)) :
    IsSMCompactification (.piSup F) := by
  let S := closure (Set.range (HausdorffCompactification.piDiagonal F))
  let monS : Monoid S :=
    { mul := fun x y ↦ ⟨fun i ↦ (hF i).monoid.mul (x.1 i) (y.1 i),
        piDiagonal_mul_mem_closure (fun i ↦ (hF i).monoid)
          (fun i ↦ (hF i).separatelyContinuousMul) (fun i ↦ (hF i).mul_emb) x.2 y.2⟩
      mul_assoc := fun a b c ↦ Subtype.ext (funext fun i ↦ (hF i).monoid.mul_assoc _ _ _)
      one := ⟨fun i ↦ (hF i).monoid.one,
        subset_closure ⟨1, funext fun i ↦ (hF i).one_eq_emb_one.symm⟩⟩
      one_mul := fun a ↦ Subtype.ext (funext fun i ↦ (hF i).monoid.one_mul _)
      mul_one := fun a ↦ Subtype.ext (funext fun i ↦ (hF i).monoid.mul_one _) }
  exact isSMCompactification_iff_exists_monoid.mpr ⟨monS,
    @SeparatelyContinuousMul.mk S _ monS.toMul
      (fun {a} ↦ Continuous.subtype_mk (continuous_pi fun i ↦
        (@continuous_const_mul (F i) _ (hF i).monoid.toMul (hF i).separatelyContinuousMul
          (a.1 i)).comp ((continuous_apply i).comp continuous_subtype_val)) _)
      (fun {b} ↦ Continuous.subtype_mk (continuous_pi fun i ↦
        (@continuous_mul_const (F i) _ (hF i).monoid.toMul (hF i).separatelyContinuousMul
          (b.1 i)).comp ((continuous_apply i).comp continuous_subtype_val)) _),
    fun g k ↦ Subtype.ext (funext fun i ↦ (hF i).mul_emb g k)⟩
/-- Whenever `SMCompactificationPoset G` is nonempty, it possesses a greatest element. -/
theorem exists_isGreatest_smCompactificationPoset (hne : Nonempty (SMCompactificationPoset G)) :
    ∃ M : SMCompactificationPoset G, IsGreatest (Set.univ : Set (SMCompactificationPoset G)) M :=
  exists_isGreatest_poset_of_piSup (fun {C} ↦ isSMCompactificationClass_mk (C := C))
    isSMCompactification_piSup hne
end SemigroupCompactifications

/-! ### 4. Self-inverse involutions, two-point integer example, and inverse-monoid hierarchy -/

section InvolutionsAndExamples
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- On an `sm`-compactification `C`, any continuous self-inverse map extending group inversion is
an anti-involution of `hC.monoid`. -/
theorem IsSMCompactification.isSemigroupInvolution_of_selfInverse {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) {s : C → C} (hc : Continuous s) (hs : IsSelfInverse s)
    (hext : ∀ g : G, s (C.emb g) = C.emb g⁻¹) : @IsSemigroupInvolution C hC.monoid.toMul s := by
  let _ : Monoid C := hC.monoid; have _ : SeparatelyContinuousMul C := hC.separatelyContinuousMul
  have hstep₁ : ∀ (g : G) (y : C), s (C.emb g * y) = s y * s (C.emb g) := fun g y ↦
    congrFun (Continuous.ext_on C.denseRange_emb (hc.comp (continuous_const_mul (C.emb g)))
      ((continuous_mul_const (s (C.emb g))).comp hc) fun _ ⟨k, hk⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← hk, hC.mul_emb, hext, hext, hext, mul_inv_rev, hC.mul_emb]) y
  exact isSemigroupInvolution_iff.mpr ⟨hs, fun x y ↦
    congrFun (Continuous.ext_on C.denseRange_emb (hc.comp (continuous_mul_const y))
      ((continuous_const_mul (s y)).comp hc) fun _ ⟨g, hg⟩ ↦ hg ▸ hstep₁ g y) x⟩
/-- Every `sm`-compactification that is also $G^*$ is an `sm*`-compactification. -/
theorem IsSMCompactification.isSMStarCompactification_of_isGStarCompactification
    {C : HausdorffCompactification G} (hSM : IsSMCompactification C)
    (hStar : IsGStarCompactification C) : IsSMStarCompactification C :=
  isSMStarCompactification_iff.mpr ⟨hSM.isGCompactification, hSM.monoid, hStar.selfInverse,
    hSM.separatelyContinuousMul, hSM.mul_emb, hStar.continuous_selfInverse,
    hSM.isSemigroupInvolution_of_selfInverse hStar.continuous_selfInverse
      hStar.isSelfInverse_selfInverse hStar.selfInverse_emb, hStar.selfInverse_emb⟩
/-- An `lts`-compactification with continuous semigroup involution is `sm`. -/
theorem IsLTSCompactification.isSMCompactification_of_involution {C : HausdorffCompactification G}
    (m : Semigroup C)
    (hleft : ∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) y x)
    (hmul : ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) = C.emb (g * k))
    {s : C → C} (hc : Continuous s) (hs : @IsSemigroupInvolution C m.toMul s) :
    IsSMCompactification C :=
  let _ : Semigroup C := m
  IsSMCompactification.of_semitopologicalSemigroup m (hs.separatelyContinuousMul_of_left hc hleft)
    hmul
/-- An `lts`-compactification with continuous involution extending inversion is `sm*`. -/
theorem IsLTSCompactification.isSMStarCompactification_of_involution
    {C : HausdorffCompactification G} (hG : IsGCompactification C) (m : Semigroup C)
    (hleft : ∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) y x)
    (hmul : ∀ g k : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb k) = C.emb (g * k))
    {s : C → C} (hc : Continuous s) (hs : @IsSemigroupInvolution C m.toMul s)
    (hext : ∀ g : G, s (C.emb g) = C.emb g⁻¹) : IsSMStarCompactification C := by
  let _ : Semigroup C := m
  have hsep : SeparatelyContinuousMul C := hs.separatelyContinuousMul_of_left hc hleft
  exact isSMStarCompactification_iff.mpr
    ⟨hG, monoidOfSemitopologicalSemigroup m hsep hmul, s, hsep, hmul, hc, hs, hext⟩
/-- An Ellis compactification with self-inverse is `sm*` iff the self-inverse is an involution. -/
theorem IsEllisWithSelfInverse.isSMStarCompactification_iff_involution
    {C : HausdorffCompactification G} (hC : IsEllisWithSelfInverse C) :
    IsSMStarCompactification C ↔
      @IsSemigroupInvolution C (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).1.monoid.toMul
        (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).2.selfInverse := by
  let hE := (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).1
  let hS := (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).2
  refine ⟨fun hSMStar ↦ ?_, fun hs ↦ ?_⟩
  · have hSM := hSMStar.isSMCompactification
    have hmul_eq : hSM.monoid.toMul = hE.monoid.toMul :=
      congrArg Mul.mk (eq_monoid_of_isEllisCompactification
        hSM.isGCompactification.continuous_uncurry_action
        hE.isGCompactification.continuous_uncurry_action
        hSM.isGCompactification.action_emb hE.isGCompactification.action_emb
        (fun y ↦ @continuous_mul_const C _ hSM.monoid.toMul hSM.separatelyContinuousMul y)
        hE.continuous_mul_const hSM.mul_emb_eq_action hE.mul_emb_action).1
    exact hmul_eq ▸ hSM.isSemigroupInvolution_of_selfInverse hS.continuous_selfInverse
      hS.isSelfInverse_selfInverse hS.selfInverse_emb
  · let _ : Monoid C := hE.monoid
    exact isSMStarCompactification_iff.mpr ⟨hE.isGCompactification, hE.monoid, hS.selfInverse,
      hs.separatelyContinuousMul_of_right hS.continuous_selfInverse hE.continuous_mul_const,
      hE.mul_emb, hS.continuous_selfInverse, hs, hS.selfInverse_emb⟩
/-- On an Ellis compactification with self-inverse, `IsSMCompactification` iff anti-involution. -/
theorem IsEllisWithSelfInverse.isSMCompactification_iff_involution
    {C : HausdorffCompactification G} (hC : IsEllisWithSelfInverse C) :
    IsSMCompactification C ↔
      @IsSemigroupInvolution C (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).1.monoid.toMul
        (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).2.selfInverse :=
  ⟨fun hSM ↦ hC.isSMStarCompactification_iff_involution.mp
    (hSM.isSMStarCompactification_of_isGStarCompactification
      (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).2),
   fun hs ↦ (hC.isSMStarCompactification_iff_involution.mpr hs).isSMCompactification⟩

/-- Order topology on `WithBot (WithTop ℤ) = {-∞} ∪ ℤ ∪ {+∞}`. -/
scoped instance instTopologicalSpaceTwoPtInt : TopologicalSpace (WithBot (WithTop ℤ)) :=
  Preorder.topology (WithBot (WithTop ℤ))
/-- `WithBot (WithTop ℤ)` carries the order topology. -/
scoped instance instOrderTopologyTwoPtInt : OrderTopology (WithBot (WithTop ℤ)) := ⟨rfl⟩

private abbrev zp (n : ℤ) : WithBot (WithTop ℤ) := WithBot.some (WithTop.some n)
@[elab_as_elim] private def twoPtRec {C : WithBot (WithTop ℤ) → Sort*} (hb : C ⊥) (ht : C ⊤)
    (hc : ∀ n : ℤ, C (zp n)) (x : WithBot (WithTop ℤ)) : C x :=
  @WithBot.recBotCoe (WithTop ℤ) C hb
    (fun y ↦ @WithTop.recTopCoe ℤ (fun z ↦ C (WithBot.some z)) ht hc y) x

/-- Canonical dense embedding of `Multiplicative ℤ` into `WithBot (WithTop ℤ)`. -/
@[expose] def twoPointIntEmb (g : Multiplicative ℤ) : WithBot (WithTop ℤ) :=
  WithBot.some (WithTop.some (Multiplicative.toAdd g))
theorem twoPointIntEmb_def (g : Multiplicative ℤ) :
    twoPointIntEmb g = WithBot.some (WithTop.some (Multiplicative.toAdd g)) := by rfl
@[simp, grind =] theorem twoPointIntEmb_apply (g : Multiplicative ℤ) :
    twoPointIntEmb g = WithBot.some (WithTop.some (Multiplicative.toAdd g)) := by rfl
private lemma bot_lt_zp (n : ℤ) : (⊥ : WithBot (WithTop ℤ)) < zp n := WithBot.bot_lt_coe _
private lemma zp_lt_top (n : ℤ) : zp n < (⊤ : WithBot (WithTop ℤ)) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top n)
private lemma zp_le_zp {m n : ℤ} : zp m ≤ zp n ↔ m ≤ n :=
  WithBot.coe_le_coe.trans WithTop.coe_le_coe

private lemma tendsto_twoPointIntEmb_top :
    Tendsto (fun n : ℕ ↦ twoPointIntEmb (Multiplicative.ofAdd (n : ℤ))) atTop (𝓝 ⊤) :=
  tendsto_order.mpr ⟨fun b hb ↦ by
    induction b using twoPtRec with
    | hb => exact Filter.Eventually.of_forall fun _ ↦ bot_lt_zp _
    | ht => exact absurd hb (lt_irrefl _)
    | hc k => exact eventually_atTop.mpr ⟨k.natAbs + 1, fun _ _ ↦
        WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by simp only [toAdd_ofAdd]; omega))⟩,
    fun _ hb ↦ absurd hb not_top_lt⟩
private lemma tendsto_twoPointIntEmb_bot :
    Tendsto (fun n : ℕ ↦ twoPointIntEmb (Multiplicative.ofAdd (-(n : ℤ)))) atTop (𝓝 ⊥) :=
  tendsto_order.mpr ⟨fun _ hb ↦ absurd hb not_lt_bot, fun b hb ↦ by
    induction b using twoPtRec with
    | hb => exact absurd hb (lt_irrefl _)
    | ht => exact Filter.Eventually.of_forall fun _ ↦ zp_lt_top _
    | hc k => exact eventually_atTop.mpr ⟨k.natAbs + 1, fun _ _ ↦
        WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by simp only [toAdd_ofAdd]; omega))⟩⟩

/-- `twoPointIntEmb` makes `WithBot (WithTop ℤ)` a Hausdorff compactification of
`Multiplicative ℤ`. -/
theorem isHausdorffCompactification_twoPointIntEmb :
    IsHausdorffCompactification twoPointIntEmb := by
  have huniv : (Set.univ : Set (WithBot (WithTop ℤ))) = Set.Icc ⊥ ⊤ := by ext x; simp
  have hind : IsInducing twoPointIntEmb := by
    rw [isInducing_iff_nhds]; intro g; let a : ℤ := Multiplicative.toAdd g
    refine le_antisymm (tendsto_iff_comap.mp continuous_of_discreteTopology.continuousAt)
      fun U hU ↦ mem_comap.mpr ⟨Set.Ioo (zp (a - 1)) (zp (a + 1)),
        isOpen_Ioo.mem_nhds ⟨WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (sub_one_lt a)),
          WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (lt_add_one a))⟩, fun k hk ↦ ?_⟩
    have h₁ := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hk.1)
    have h₂ := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hk.2)
    exact Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd k = a) ▸
      mem_of_mem_nhds hU
  have hdense : DenseRange twoPointIntEmb := by
    rw [denseRange_iff_closure_range]; refine Set.eq_univ_of_forall fun x ↦ ?_
    induction x using twoPtRec with
    | hb =>
      exact mem_closure_of_tendsto tendsto_twoPointIntEmb_bot
        (Filter.Eventually.of_forall fun _ ↦ ⟨_, rfl⟩)
    | ht =>
      exact mem_closure_of_tendsto tendsto_twoPointIntEmb_top
        (Filter.Eventually.of_forall fun _ ↦ ⟨_, rfl⟩)
    | hc k => exact subset_closure ⟨Multiplicative.ofAdd k, rfl⟩
  exact ⟨⟨huniv ▸ isCompact_Icc⟩, inferInstance,
    { hind with
      dense := hdense
      injective := fun _ _ h ↦
        Multiplicative.toAdd.injective (WithTop.coe_inj.mp (WithBot.coe_inj.mp h)) }⟩

/-- The linearly ordered two-point compactification $b_2 \mathbb{Z} = \{-\infty\} \cup \mathbb{Z}
\cup \{+\infty\}$ of discrete `Multiplicative ℤ`. -/
@[expose] noncomputable def twoPointIntCompactification :
    HausdorffCompactification (Multiplicative ℤ) :=
  .ofIsHausdorffCompactification isHausdorffCompactification_twoPointIntEmb
/-- Right-absorbing addition/multiplication on `WithBot (WithTop ℤ)` extending `ℤ`. -/
def twoPointIntMul (x y : WithBot (WithTop ℤ)) : WithBot (WithTop ℤ) :=
  twoPtRec ⊥ ⊤ (fun n ↦ twoPtRec ⊥ ⊤ (fun m ↦ zp (m + n)) x) y
@[instance_reducible] private def twoPointIntSemigroup : Semigroup (WithBot (WithTop ℤ)) where
  mul := twoPointIntMul
  mul_assoc a b c := by
    induction a using twoPtRec <;> induction b using twoPtRec <;> induction c using twoPtRec <;>
      try rfl
    exact congrArg zp (add_assoc _ _ _)
/-- The right-absorbing monoid structure on `WithBot (WithTop ℤ)` with identity `0`. -/
@[instance_reducible] def twoPointIntMonoid : Monoid (WithBot (WithTop ℤ)) where
  toSemigroup := twoPointIntSemigroup
  one := zp 0
  one_mul a := by induction a using twoPtRec <;> [rfl; rfl; exact congrArg zp (zero_add _)]
  mul_one a := by induction a using twoPtRec <;> [rfl; rfl; exact congrArg zp (add_zero _)]
  npow := @npowRec _ ⟨zp 0⟩ ⟨twoPointIntMul⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl
/-- Order-reversing self-inverse map on `WithBot (WithTop ℤ)`. -/
def twoPointIntSelfInverse (x : WithBot (WithTop ℤ)) : WithBot (WithTop ℤ) :=
  twoPtRec ⊤ ⊥ (fun n ↦ zp (-n)) x

private def twoPointIntShiftOrderIso (k : ℤ) : WithBot (WithTop ℤ) ≃o WithBot (WithTop ℤ) where
  toFun x := twoPointIntMul x (zp k)
  invFun x := twoPointIntMul x (zp (-k))
  left_inv x := by induction x using twoPtRec <;> [rfl; rfl; exact congrArg zp (by omega)]
  right_inv x := by induction x using twoPtRec <;> [rfl; rfl; exact congrArg zp (by omega)]
  map_rel_iff' {a b} := by
    induction a using twoPtRec <;> induction b using twoPtRec
    exacts [Iff.rfl, Iff.rfl, ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩, Iff.rfl, Iff.rfl,
      ⟨fun h ↦ absurd h (not_le_of_gt (zp_lt_top _)),
        fun h ↦ absurd h (not_le_of_gt (zp_lt_top _))⟩,
      ⟨fun h ↦ absurd h (not_le_of_gt (bot_lt_zp _)),
        fun h ↦ absurd h (not_le_of_gt (bot_lt_zp _))⟩,
      ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩,
      (zp_le_zp.trans ⟨fun h ↦ by omega, fun h ↦ by omega⟩).trans zp_le_zp.symm]

private lemma continuous_twoPointIntMul_right (y : WithBot (WithTop ℤ)) :
    Continuous fun x ↦ twoPointIntMul x y := by
  induction y using twoPtRec
  exacts [continuous_const, continuous_const, (twoPointIntShiftOrderIso _).toHomeomorph.continuous]

private def twoPointIntInvOrderIso : WithBot (WithTop ℤ) ≃o (WithBot (WithTop ℤ))ᵒᵈ where
  toFun x := OrderDual.toDual (twoPointIntSelfInverse x)
  invFun x := twoPointIntSelfInverse (OrderDual.ofDual x)
  left_inv x := by induction x using twoPtRec <;> [rfl; rfl; exact congrArg zp (neg_neg _)]
  right_inv x := by
    induction hx : OrderDual.ofDual x using twoPtRec <;> rw [← OrderDual.toDual_ofDual x, hx]
    exacts [rfl, rfl, congrArg OrderDual.toDual (congrArg zp (neg_neg _))]
  map_rel_iff' {a b} := by
    change twoPointIntSelfInverse b ≤ twoPointIntSelfInverse a ↔ a ≤ b
    induction a using twoPtRec <;> induction b using twoPtRec
    exacts [⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩,
      ⟨fun _ ↦ bot_le, fun _ ↦ le_top⟩,
      ⟨fun h ↦ absurd h (not_le_of_gt bot_lt_top), fun h ↦ absurd h (not_le_of_gt bot_lt_top)⟩,
      ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
      ⟨fun h ↦ absurd h (not_le_of_gt (bot_lt_zp _)),
        fun h ↦ absurd h (not_le_of_gt (zp_lt_top _))⟩,
      ⟨fun h ↦ absurd h (not_le_of_gt (zp_lt_top _)),
        fun h ↦ absurd h (not_le_of_gt (bot_lt_zp _))⟩,
      ⟨fun _ ↦ le_top, fun _ ↦ bot_le⟩,
      (zp_le_zp.trans ⟨fun h ↦ by omega, fun h ↦ by omega⟩).trans zp_le_zp.symm]

private lemma continuous_twoPointIntSelfInverse : Continuous twoPointIntSelfInverse :=
  twoPointIntInvOrderIso.toHomeomorph.continuous

private lemma twoPointIntMul_emb_comm (g : Multiplicative ℤ) :
    (fun x ↦ twoPointIntMul (twoPointIntEmb g) x) = fun x ↦ twoPointIntMul x (twoPointIntEmb g) :=
  funext fun x ↦ by induction x using twoPtRec <;> [rfl; rfl; exact congrArg zp (add_comm _ _)]

/-- `twoPointIntCompactification` is an Ellis compactification with continuous self-inverse. -/
theorem isEllisWithSelfInverse_twoPointIntCompactification :
    IsEllisWithSelfInverse twoPointIntCompactification := by
  let θ : Multiplicative ℤ → WithBot (WithTop ℤ) → WithBot (WithTop ℤ) :=
    fun g x ↦ twoPointIntMul (twoPointIntEmb g) x
  have hθ_cont : Continuous (Function.uncurry θ) :=
    continuous_prod_of_discrete_left.mpr fun g ↦
      show Continuous fun x ↦ twoPointIntMul (twoPointIntEmb g) x by
        rw [twoPointIntMul_emb_comm g]; exact continuous_twoPointIntMul_right _
  have hG : IsGCompactification twoPointIntCompactification :=
    IsGCompactification.of_continuous_ext (C := twoPointIntCompactification) (θ := θ) hθ_cont
      fun _ _ ↦ rfl
  have hact_eq : θ = hG.action :=
    hG.eq_action_of_continuous (fun _ ↦ hθ_cont.comp (continuous_const.prodMk continuous_id))
      fun _ _ ↦ rfl
  exact isEllisWithSelfInverse_iff_isEllis_and_isGStar.mpr
    ⟨IsEllisCompactification.of_rightTopologicalSemigroup hG twoPointIntSemigroup
      continuous_twoPointIntMul_right (fun g x ↦ congrFun (congrFun hact_eq g) x),
      IsGStarCompactification.of_continuous_ext hG continuous_twoPointIntSelfInverse fun _ ↦ rfl⟩

/-- `twoPointIntSelfInverse` is **not** an anti-involution of `twoPointIntMonoid`. -/
theorem not_isSemigroupInvolution_twoPointIntSelfInverse :
    ¬ @IsSemigroupInvolution (WithBot (WithTop ℤ)) twoPointIntMonoid.toMul
      twoPointIntSelfInverse := fun hs ↦
  bot_ne_top (show (⊥ : WithBot (WithTop ℤ)) = ⊤ from
    (@IsSemigroupInvolution.map_mul _ twoPointIntMonoid.toMul _ hs) ⊥ ⊤)
/-- Left multiplication by $+\infty$ (`⊤`) in `twoPointIntMonoid` is discontinuous at $-\infty$. -/
theorem not_continuousAt_top_mul_twoPointInt :
    ¬ ContinuousAt (twoPointIntMul ⊤) ⊥ := fun hc ↦
  bot_ne_top (tendsto_nhds_unique (hc.tendsto.comp tendsto_twoPointIntEmb_bot)
    (tendsto_const_nhds : Tendsto (fun n : ℕ ↦ twoPointIntMul ⊤
      (twoPointIntEmb (Multiplicative.ofAdd (-(n : ℤ))))) atTop (𝓝 ⊤)))
/-- `twoPointIntCompactification` is **not** an `sm`-compactification of `Multiplicative ℤ`. -/
theorem not_isSMCompactification_twoPointIntCompactification :
    ¬ IsSMCompactification twoPointIntCompactification := fun hSM ↦ by
  let hES := isEllisWithSelfInverse_twoPointIntCompactification
  let hE := (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hES).1
  let hS := (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hES).2
  have hinv := hES.isSMCompactification_iff_involution.mp hSM
  have hθ : (fun k y ↦ twoPointIntMul (twoPointIntEmb k) y) = hE.isGCompactification.action :=
    hE.isGCompactification.eq_action_of_continuous
      (fun k ↦ by rw [twoPointIntMul_emb_comm k]; exact continuous_twoPointIntMul_right _)
      fun _ _ ↦ rfl
  have hmul_eq : hE.monoid.toMul = twoPointIntMonoid.toMul :=
    congrArg Mul.mk (eq_monoid_of_isEllisCompactification (C := twoPointIntCompactification)
      (m₁ := hE.monoid) (m₂ := twoPointIntMonoid)
      hE.isGCompactification.continuous_uncurry_action
      hE.isGCompactification.continuous_uncurry_action
      hE.isGCompactification.action_emb hE.isGCompactification.action_emb
      hE.continuous_mul_const continuous_twoPointIntMul_right hE.mul_emb_action
      fun g x ↦ congrFun (congrFun hθ g) x).1
  have hs_eq : hS.selfInverse = twoPointIntSelfInverse :=
    eq_of_isGStarCompactification (C := twoPointIntCompactification) (s₂ := twoPointIntSelfInverse)
      hS.continuous_selfInverse continuous_twoPointIntSelfInverse hS.selfInverse_emb fun _ ↦ rfl
  rw [hmul_eq, hs_eq] at hinv; exact not_isSemigroupInvolution_twoPointIntSelfInverse hinv

/-- Every `InverseSemigroup` is a semigroup with anti-involution `star`. -/
theorem isSemigroupInvolution_star_of_inverseSemigroup (S : Type*) [InverseSemigroup S] :
    IsSemigroupInvolution (star : S → S) :=
  isSemigroupInvolution_iff.mpr ⟨isSelfInverse_iff.mpr star_involutive, star_mul⟩
/-- Every `sm*`-compactification of $G$ is an Ellis compactification with self-inverse map. -/
theorem IsSMStarCompactification.isEllisWithSelfInverse {C : HausdorffCompactification G}
    (hC : IsSMStarCompactification C) : IsEllisWithSelfInverse C :=
  isEllisWithSelfInverse_iff_isEllis_and_isGStar.mpr
    ⟨hC.isSMCompactification.isEllisCompactification, hC.isGStarCompactification⟩
/-- Every Ellis compactification with self-inverse map is a $G$-compactification. -/
theorem IsEllisWithSelfInverse.isGCompactification {C : HausdorffCompactification G}
    (hC : IsEllisWithSelfInverse C) : IsGCompactification C :=
  (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hC).1.isGCompactification
/-- Class-level implication from `sim` to `sm*`. -/
theorem IsSIMCompactificationClass.isSMStarCompactificationClass {c : CompactificationClass G}
    (hc : IsSIMCompactificationClass c) : IsSMStarCompactificationClass c :=
  (isSMStarCompactificationClass_def c).mpr
    ((isSIMCompactificationClass_def c).mp hc).isSMStarCompactification
/-- Class-level implication from `sm*` to `sm`. -/
theorem IsSMStarCompactificationClass.isSMCompactificationClass {c : CompactificationClass G}
    (hc : IsSMStarCompactificationClass c) : IsSMCompactificationClass c :=
  (isSMCompactificationClass_def c).mpr
    ((isSMStarCompactificationClass_def c).mp hc).isSMCompactification
/-- Class-level implication from `sm*` to $G^*$. -/
theorem IsSMStarCompactificationClass.isGStarCompactificationClass {c : CompactificationClass G}
    (hc : IsSMStarCompactificationClass c) : IsGStarCompactificationClass c :=
  (isGStarCompactificationClass_def c).mpr
    ((isSMStarCompactificationClass_def c).mp hc).isGStarCompactification
/-- Class-level implication from `sm*` to Ellis compactifications with self-inverse. -/
theorem IsSMStarCompactificationClass.isEllisWithSelfInverseClass {c : CompactificationClass G}
    (hc : IsSMStarCompactificationClass c) : IsEllisWithSelfInverseClass c :=
  (isEllisWithSelfInverseClass_def c).mpr
    ((isSMStarCompactificationClass_def c).mp hc).isEllisWithSelfInverse
/-- Class-level implication from Ellis with self-inverse to $G$-compactifications. -/
theorem IsEllisWithSelfInverseClass.isGCompactificationClass {c : CompactificationClass G}
    (hc : IsEllisWithSelfInverseClass c) : IsGCompactificationClass c :=
  (isGCompactificationClass_def c).mpr
    ((isEllisWithSelfInverseClass_def c).mp hc).isGCompactification
end InvolutionsAndExamples

/-! ### 5. Extremal compactifications: Ellis envelope, Raikov precompactness, and Alexandroff -/

section ExtremalCompactifications
section MaximalEllis
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- The maximal equivariant compactification $\beta_G G$ is a $G$-compactification of $G$. -/
theorem isGCompactification_maximalG :
    IsGCompactification
      (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) :=
  IsGCompactification.of_continuous_ext
    (C := MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    (θ := (· • · : G → MaximalGCompactification G G → MaximalGCompactification G G))
    (@continuous_smul G (MaximalGCompactification G G) _ _ _ _) fun g k ↦ by
      rw [MaximalGCompactification.emb_hausdorffCompactification]
      exact TopologicalSpace.smul_maximalGCompactificationUnit g k
/-- $\beta_G G$ carries a canonical Ellis right-topological monoid structure extending $G$. -/
theorem isEllisCompactification_maximalG :
    IsEllisCompactification
      (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  let hX := isGTychonoffSpace_self G; let M := MaximalGCompactification.hausdorffCompactification hX
  let hG : IsGCompactification M := isGCompactification_maximalG
  let actM : MulAction G M :=
    { smul := hG.action, one_smul := hG.action_one, mul_smul := hG.action_mul }
  have hcM : @ContinuousSMul G M actM.toSMul _ _ := ⟨hG.continuous_uncurry_action⟩
  have hsmul_eq : (· • · : G → MaximalGCompactification G G → MaximalGCompactification G G) =
      hG.action := hG.eq_action_of_continuous
    (fun g ↦ (@continuous_smul G (MaximalGCompactification G G) _ _ _ _).comp
      (continuous_const.prodMk continuous_id)) fun g k ↦ by
    rw [MaximalGCompactification.emb_hausdorffCompactification]
    exact TopologicalSpace.smul_maximalGCompactificationUnit g k
  let mulM : M → M → M := fun x y ↦ MaximalGCompactification.extend G (fun g ↦ hG.action g y) x
  have hsc (y : M) : Continuous fun g : G ↦ hG.action g y :=
    hG.continuous_uncurry_action.comp (continuous_id.prodMk continuous_const)
  let e_unit (y : M) (g : G) : mulM (maximalGCompactificationUnit G G g) y = hG.action g y :=
    @MaximalGCompactification.extend_unit G G M _ _ _ _ _ M.compactSpace M.t2Space
      actM hcM hX _ (hsc y) (fun g k ↦ hG.action_mul g k y) g
  let e_smul (y : M) (g : G) (z : MaximalGCompactification G G) :
      mulM (g • z) y = hG.action g (mulM z y) :=
    @MaximalGCompactification.extend_smul G G M _ _ _ _ _ M.compactSpace M.t2Space
      actM hcM hX _ (hsc y) (fun g k ↦ hG.action_mul g k y) g z
  exact IsEllisCompactification.of_rightTopologicalSemigroup hG
    { mul := mulM
      mul_assoc := fun a b c ↦ congrFun (MaximalGCompactification.ext
        ((MaximalGCompactification.continuous_extend G _).comp
          (MaximalGCompactification.continuous_extend G _))
        (MaximalGCompactification.continuous_extend G _) fun g ↦
          (congrArg (mulM · c) (e_unit b g)).trans <|
            (congrArg (mulM · c) (congrFun (congrFun hsmul_eq g) b).symm).trans <|
              (e_smul c g b).trans (e_unit (mulM b c) g).symm) a }
    (fun y ↦ MaximalGCompactification.continuous_extend G (fun g ↦ hG.action g y)) fun g y ↦ by
      rw [MaximalGCompactification.emb_hausdorffCompactification]; exact e_unit y g
/-- On a Hausdorff SIN group $G$, $\beta_G G = b_r G$ in `CompactificationClass G`. -/
theorem maximalG_eq_roelcke_of_isSINGroup [TopologicalGroup.IsSINGroup G] :
    CompactificationClass.mk
      (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) =
      .mk (RoelckeCompactification.hausdorffCompactification G) :=
  CompactificationClass.mk_eq_mk_iff.mpr ⟨maximalGEquivRoelckeOfSIN⟩
end MaximalEllis

section MaximalEllisExplicit
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- $\beta_G G$ as an element of `GCompactificationPoset G`. -/
noncomputable def maximalGGPoset : GCompactificationPoset G :=
  GCompactificationPoset.mk
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    isGCompactification_maximalG
theorem maximalGGPoset_def : maximalGGPoset G = GCompactificationPoset.mk
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    isGCompactification_maximalG := by rfl
@[simp, grind =] theorem coe_maximalGGPoset :
    ((maximalGGPoset G : GCompactificationPoset G) : CompactificationClass G) =
      .mk (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  rw [maximalGGPoset_def, GCompactificationPoset.coe_mk]
/-- $\beta_G G$ as an element of `EllisCompactificationPoset G`. -/
noncomputable def maximalGEllisPoset : EllisCompactificationPoset G :=
  EllisCompactificationPoset.mk
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    isEllisCompactification_maximalG
theorem maximalGEllisPoset_def : maximalGEllisPoset G = EllisCompactificationPoset.mk
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    isEllisCompactification_maximalG := by rfl
@[simp, grind =] theorem coe_maximalGEllisPoset :
    ((maximalGEllisPoset G : EllisCompactificationPoset G) : CompactificationClass G) =
      .mk (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  rw [maximalGEllisPoset_def, EllisCompactificationPoset.coe_mk]
/-- $\beta_G G$ is the greatest element of `GCompactificationPoset G`. -/
theorem isGreatest_maximalGGPoset :
    IsGreatest (Set.univ : Set (GCompactificationPoset G)) (maximalGGPoset G) :=
  ⟨mem_univ _, fun x _ ↦ by
    rw [← GCompactificationPoset.mk_out x, GCompactificationPoset.le_iff,
      GCompactificationPoset.coe_mk, coe_maximalGGPoset]
    exact le_maximalG_of_isGCompactification x.isGCompactification_out⟩
/-- $\beta_G G$ is the greatest element of `EllisCompactificationPoset G`. -/
theorem isGreatest_maximalGEllisPoset :
    IsGreatest (Set.univ : Set (EllisCompactificationPoset G)) (maximalGEllisPoset G) :=
  ⟨mem_univ _, fun x _ ↦ by
    rw [← EllisCompactificationPoset.mk_out x, EllisCompactificationPoset.le_iff,
      EllisCompactificationPoset.coe_mk, coe_maximalGEllisPoset]
    exact le_maximalG_of_isGCompactification x.isEllisCompactification_out.isGCompactification⟩
end MaximalEllisExplicit

section RaikovPrecompact
/-- For a Hausdorff precompact topological group $G$, the Raikov completion `RaikovCompletion G`
viewed as a `HausdorffCompactification G`. -/
@[expose] noncomputable def raikovCompactification (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TopologicalGroup.IsPrecompact G] :
    HausdorffCompactification G :=
  HausdorffCompactification.mk (RaikovCompletion G) (RaikovCompletion.coeHom G)
    { (RaikovCompletion.isEmbedding_coeHom G).isInducing with
      dense := RaikovCompletion.denseRange_coeHom G
      injective := (RaikovCompletion.isEmbedding_coeHom G).injective }
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- `raikovCompactification G` is a compact topological group compactification of $G$. -/
theorem isTopologicalGroupCompactification_raikov [TopologicalGroup.IsPrecompact G] :
    IsTopologicalGroupCompactification (raikovCompactification G) :=
  isTopologicalGroupCompactification_iff.mpr
    ⟨RaikovCompletion.instGroup, RaikovCompletion.instIsTopologicalGroup,
      fun g k ↦ (map_mul (RaikovCompletion.coeHom G) g k).symm⟩
/-- $G$ admits a topological group compactification iff `TopologicalGroup.IsPrecompact G`. -/
theorem exists_isTopologicalGroupCompactification_iff_isPrecompact :
    (∃ C : HausdorffCompactification G, IsTopologicalGroupCompactification C) ↔
      TopologicalGroup.IsPrecompact G := by
  refine ⟨fun ⟨C, grp, htop, hmul⟩ ↦ ?_,
    fun _ ↦ ⟨raikovCompactification G, isTopologicalGroupCompactification_raikov⟩⟩
  let _ : Group C := grp; have _ : IsTopologicalGroup C := htop
  let φ : G →* C :=
    { toFun := C.emb, map_mul' := fun g k ↦ (hmul g k).symm
      map_one' := (mul_right_inj (C.emb 1)).mp ((hmul 1 1).trans
        ((congrArg C.emb (one_mul 1)).trans (mul_one (C.emb 1)).symm)) }
  have _ : TopologicalGroup.IsPrecompact C := .of_compactSpace C
  exact .of_isInducing φ C.isDenseEmbedding_emb.isEmbedding.isInducing inferInstance
/-- When $G$ is precompact, every $G$-compactification of $G$ is equivalent to `RaikovCompletion`.
-/
theorem nonempty_equiv_raikov_of_isGCompactification [TopologicalGroup.IsPrecompact G]
    {C : HausdorffCompactification G} (hC : IsGCompactification C) :
    Nonempty ((raikovCompactification G).Equiv C) := by
  let uG : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  let uC : UniformSpace C := uniformSpaceOfCompactR1
  have hu : @UniformContinuous G C uG uC C.emb := uniformContinuous_iff_le_comap.mpr <|
    (IsTopologicalGroup.twoSidedUniformSpace_le_rightUniformSpace G).trans
      (TopologicalSpace.rightUniformSpace_le_of_isEquiuniformity
        ((subspaceUniformity_def C).subst (isEquiuniformity_subspaceUniformity hC)))
  have hind := RaikovCompletion.isUniformInducing_coeHom G
  have hd := RaikovCompletion.denseRange_coeHom G
  let fn : RaikovCompletion G → C := (hind.isDenseInducing hd).extend C.emb
  have hfn_cont : Continuous fn :=
    (@uniformContinuous_uniformly_extend (RaikovCompletion G) G C _ uG uC
      (RaikovCompletion.coeHom G) hind hd C.emb hu inferInstance).continuous
  have hfn_emb : ∀ g : G, fn (RaikovCompletion.coeHom G g) = C.emb g :=
    @uniformly_extend_of_ind (RaikovCompletion G) G C _ uG uC
      (RaikovCompletion.coeHom G) hind hd C.emb hu inferInstance
  let φ : (raikovCompactification G).Hom C := ⟨⟨fn, hfn_cont⟩, hfn_emb⟩
  have hact (g : G) (z : RaikovCompletion G) :
      fn (RaikovCompletion.coeHom G g * z) = hC.action g (fn z) :=
    congrFun (RaikovCompletion.ext
      (hfn_cont.comp (continuous_const_mul (RaikovCompletion.coeHom G g)))
      ((hC.continuous_action g).comp hfn_cont) fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [← map_mul (RaikovCompletion.coeHom G), hfn_emb, hfn_emb, hC.action_emb]) z
  have hinj : Function.Injective fn := fun z₁ z₂ h₁₂ ↦ by
    let ι : G → RaikovCompletion G := RaikovCompletion.coeHom G
    let F : Filter G := comap ι (𝓝 z₁⁻¹)
    have _ : F.NeBot := ({ (RaikovCompletion.isEmbedding_coeHom G).isInducing with dense := hd } :
      IsDenseInducing ι).comap_nhds_neBot z₁⁻¹
    have ht₁ : Tendsto (fun g : G ↦ fn (ι g * z₁)) F (𝓝 (C.emb 1)) := by
      rw [← (show fn (z₁⁻¹ * z₁) = C.emb 1 by
        rw [inv_mul_cancel, ← map_one (RaikovCompletion.coeHom G)]; exact hfn_emb 1)]
      exact (hfn_cont.comp (continuous_mul_const z₁)).continuousAt.tendsto.comp tendsto_comap
    have ht₂ : Tendsto (fun g : G ↦ fn (ι g * z₂)) F (𝓝 (fn (z₁⁻¹ * z₂))) :=
      (hfn_cont.comp (continuous_mul_const z₂)).continuousAt.tendsto.comp tendsto_comap
    rw [show (fun g : G ↦ fn (ι g * z₁)) = fun g : G ↦ fn (ι g * z₂) from
      funext fun g ↦ (hact g z₁).trans ((congrArg (hC.action g) h₁₂).trans (hact g z₂).symm)] at ht₁
    have hmem : z₁⁻¹ * z₂ ∈ (φ : (raikovCompactification G).carrier → C) ⁻¹' {C.emb 1} :=
      tendsto_nhds_unique ht₂ ht₁
    rw [φ.preimage_singleton_emb 1] at hmem
    exact inv_mul_eq_one.mp ((Set.mem_singleton_iff.mp hmem).trans
      (map_one (RaikovCompletion.coeHom G)))
  exact ⟨⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fn ⟨hinj, φ.surjective⟩)
    hfn_cont, hfn_emb⟩⟩
/-- When $G$ is precompact, `GCompactificationPoset G` is a subsingleton. -/
theorem subsingleton_gCompactificationPoset_of_isPrecompact [TopologicalGroup.IsPrecompact G] :
    Subsingleton (GCompactificationPoset G) :=
  ⟨fun x y ↦ by
    obtain ⟨ex⟩ := nonempty_equiv_raikov_of_isGCompactification x.isGCompactification_out
    obtain ⟨ey⟩ := nonempty_equiv_raikov_of_isGCompactification y.isGCompactification_out
    rw [← GCompactificationPoset.mk_out x, ← GCompactificationPoset.mk_out y]
    exact Subtype.ext (by
      rw [GCompactificationPoset.coe_mk, GCompactificationPoset.coe_mk,
        CompactificationClass.mk_eq_mk_iff]
      exact ⟨ex.symm.trans ey⟩)⟩
/-- When $G$ is precompact, every element of `GCompactificationPoset G` equals $\beta_G G$. -/
theorem eq_maximalGGPoset_of_isPrecompact [TopologicalGroup.IsPrecompact G]
    (x : GCompactificationPoset G) : x = maximalGGPoset G :=
  @Subsingleton.elim _ subsingleton_gCompactificationPoset_of_isPrecompact x (maximalGGPoset G)
/-- When $G$ is precompact, $\beta_G G = \mathrm{mk}(\text{RaikovCompletion } G)$. -/
theorem maximalG_eq_raikov_of_isPrecompact [TopologicalGroup.IsPrecompact G] :
    CompactificationClass.mk
      (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) =
      .mk (raikovCompactification G) :=
  CompactificationClass.mk_eq_mk_iff.mpr
    ⟨(Classical.choice (nonempty_equiv_raikov_of_isGCompactification
      isGCompactification_maximalG)).symm⟩
end RaikovPrecompact

section OnePointAlexandroff
section OnePointImplicit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] [NoncompactSpace G]
private def onePointMul (x y : OnePoint G) : OnePoint G :=
  @OnePoint.rec G (fun _ ↦ OnePoint G) OnePoint.infty
    (fun k ↦ @OnePoint.rec G (fun _ ↦ OnePoint G) OnePoint.infty
      (fun g ↦ ((g * k : G) : OnePoint G)) x) y
private def onePointStar (x : OnePoint G) : OnePoint G :=
  @OnePoint.rec G (fun _ ↦ OnePoint G) OnePoint.infty (fun g ↦ ((g⁻¹ : G) : OnePoint G)) x
/-- The Alexandroff one-point compactification $\alpha G$ is a `sim`-compactification. -/
theorem isSIMCompactification_onePoint :
    IsSIMCompactification (HausdorffCompactification.onePoint G) := by
  let semi : Semigroup (OnePoint G) :=
    { mul := onePointMul
      mul_assoc := fun a b c ↦ by
        induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
          induction c using OnePoint.rec <;> [rfl; rfl; rfl; rfl; rfl; rfl; rfl;
            exact congrArg OnePoint.some (mul_assoc _ _ _)] }
  let st : StarMul (OnePoint G) :=
    { star := onePointStar
      star_involutive := fun x ↦ by
        induction x using OnePoint.rec <;> [rfl; exact congrArg OnePoint.some (inv_inv _)]
      star_mul := fun x y ↦ by
        induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
          [rfl; rfl; rfl; exact congrArg OnePoint.some (mul_inv_rev _ _)] }
  let invS : InverseSemigroup (OnePoint G) := @InverseSemigroup.mk (OnePoint G) semi st
    (fun x ↦ by induction x using OnePoint.rec <;> [rfl; exact congrArg OnePoint.some (by simp)])
    (fun {e f} he hf ↦ by
      induction e using OnePoint.rec <;> induction f using OnePoint.rec <;> try rfl
      rename_i g k
      have hg := (mul_right_inj g).mp ((OnePoint.coe_injective (X := G) he).trans (mul_one g).symm)
      have hk := (mul_right_inj k).mp ((OnePoint.coe_injective (X := G) hf).trans (mul_one k).symm)
      subst hg hk; rfl)
  have hc_star : Continuous (onePointStar (G := G)) := by
    rw [show onePointStar (G := G) = ((Homeomorph.inv G).onePointCongr : OnePoint G → OnePoint G)
      from funext fun x ↦ by induction x using OnePoint.rec <;> rfl]
    exact (Homeomorph.inv G).onePointCongr.continuous
  have hc_right : ∀ y : OnePoint G, Continuous fun x ↦ onePointMul x y := fun y ↦ by
    induction y using OnePoint.rec with
    | infty =>
      exact (continuous_const : Continuous fun _ : OnePoint G ↦ (OnePoint.infty : OnePoint G))
    | coe k =>
      rw [show (fun x ↦ onePointMul x (k : OnePoint G)) = (Homeomorph.mulRight k).onePointCongr
        from funext fun x ↦ by induction x using OnePoint.rec <;> rfl]
      exact (Homeomorph.mulRight k).onePointCongr.continuous
  have hs_inv : @IsSemigroupInvolution (OnePoint G) semi.toMul (onePointStar (G := G)) :=
    @isSemigroupInvolution_star_of_inverseSemigroup (OnePoint G) invS
  have hsep : @SeparatelyContinuousMul (OnePoint G) _ invS.toMul :=
    @IsSemigroupInvolution.separatelyContinuousMul_of_right (OnePoint G) semi.toMul _
      (onePointStar (G := G)) hs_inv hc_star hc_right
  have hmul (g k : G) :
      @HMul.hMul (OnePoint G) (OnePoint G) (OnePoint G) (@instHMul (OnePoint G) invS.toMul)
        ((HausdorffCompactification.onePoint G).emb g)
        ((HausdorffCompactification.onePoint G).emb k) =
      (HausdorffCompactification.onePoint G).emb (g * k) := by
    simp only [HausdorffCompactification.emb_onePoint_apply]; rfl
  exact isSIMCompactification_iff.mpr
    ⟨(IsSMCompactification.of_semitopologicalSemigroup invS.toSemigroup hsep hmul)
      |>.isGCompactification, invS, ⟨((1 : G) : OnePoint G)⟩,
      fun x ↦ by induction x using OnePoint.rec <;> [rfl; exact congrArg OnePoint.some (one_mul _)],
      fun x ↦ by induction x using OnePoint.rec <;> [rfl; exact congrArg OnePoint.some (mul_one _)],
      hsep, @ContinuousStar.mk (OnePoint G) _ invS.toStar hc_star, hmul⟩
/-- $\alpha G$ is an `sm*`-compactification of $G$. -/
theorem isSMStarCompactification_onePoint :
    IsSMStarCompactification (HausdorffCompactification.onePoint G) :=
  isSIMCompactification_onePoint.isSMStarCompactification
end OnePointImplicit

section OnePointExplicit
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] [NoncompactSpace G]
/-- $\alpha G$ as an element of `GCompactificationPoset G`. -/
noncomputable def onePointGPoset : GCompactificationPoset G :=
  GCompactificationPoset.mk (HausdorffCompactification.onePoint G)
    isSMStarCompactification_onePoint.isGStarCompactification.isGCompactification
theorem onePointGPoset_def : onePointGPoset G =
    GCompactificationPoset.mk (HausdorffCompactification.onePoint G)
      isSMStarCompactification_onePoint.isGStarCompactification.isGCompactification := by rfl
/-- $\alpha G$ is the least element of `GCompactificationPoset G`. -/
theorem isLeast_onePointGPoset :
    IsLeast (Set.univ : Set (GCompactificationPoset G)) (onePointGPoset G) :=
  ⟨mem_univ _, fun x _ ↦ by
    rw [← GCompactificationPoset.mk_out x, onePointGPoset_def, GCompactificationPoset.le_iff,
      GCompactificationPoset.coe_mk, GCompactificationPoset.coe_mk]
    exact HausdorffCompactification.onePoint_le x.out⟩
end OnePointExplicit
end OnePointAlexandroff

section PiSupGreatest
variable {G : Type u} [Group G] [TopologicalSpace G]
private lemma piDiagonal_inv_mem_closure {ι : Type u} {F : ι → HausdorffCompactification G}
    (s : ∀ i, F i → F i) (hc : ∀ i, Continuous (s i))
    (hext : ∀ i (g : G), s i ((F i).emb g) = (F i).emb g⁻¹)
    {x : ∀ i, F i} (hx : x ∈ closure (Set.range (HausdorffCompactification.piDiagonal F))) :
    (fun i ↦ s i (x i)) ∈ closure (Set.range (HausdorffCompactification.piDiagonal F)) :=
  closure_mono (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g⁻¹, funext fun i ↦ (hext i g).symm⟩)
    (image_closure_subset_closure_image
      (continuous_pi fun i ↦ (hc i).comp (continuous_apply i)) ⟨x, hx, rfl⟩)
/-- The diagonal supremum `piSup F` of `sm*`-compactifications is an `sm*`-compactification. -/
theorem isSMStarCompactification_piSup {ι : Type u} [Nonempty ι]
    {F : ι → HausdorffCompactification G} (hF : ∀ i, IsSMStarCompactification (F i)) :
    IsSMStarCompactification (.piSup F) := by
  have hSM := isSMCompactification_piSup fun i ↦ (hF i).isSMCompactification
  refine hSM.isSMStarCompactification_of_isGStarCompactification <|
    IsGStarCompactification.of_continuous_ext (C := .piSup F)
      (s := fun x ↦ ⟨fun i ↦ (hF i).isGStarCompactification.selfInverse (x.1 i),
        piDiagonal_inv_mem_closure (fun i ↦ (hF i).isGStarCompactification.selfInverse)
          (fun i ↦ (hF i).isGStarCompactification.continuous_selfInverse)
          (fun i ↦ (hF i).isGStarCompactification.selfInverse_emb) x.2⟩)
      hSM.isGCompactification
      (Continuous.subtype_mk (continuous_pi fun i ↦
        ((hF i).isGStarCompactification.continuous_selfInverse).comp
          ((continuous_apply i).comp continuous_subtype_val)) _)
      fun g ↦ Subtype.ext (funext fun i ↦ (hF i).isGStarCompactification.selfInverse_emb g)
/-- The diagonal supremum `piSup F` of `sim`-compactifications is a `sim`-compactification. -/
theorem isSIMCompactification_piSup {ι : Type u} [Nonempty ι]
    {F : ι → HausdorffCompactification G} (hF : ∀ i, IsSIMCompactification (F i)) :
    IsSIMCompactification (.piSup F) := by
  have hG : IsGCompactification (.piSup F) :=
    (isSMCompactification_piSup fun i ↦ (hF i).isSMStarCompactification.isSMCompactification)
      |>.isGCompactification
  let invF (i : ι) : InverseSemigroup (F i) := (isSIMCompactification_iff.mp (hF i)).2.choose
  have hspec (i : ι) := (isSIMCompactification_iff.mp (hF i)).2.choose_spec
  let oneF (i : ι) : One (F i) := (hspec i).choose
  have hprop (i : ι) := (hspec i).choose_spec
  let monF (i : ι) : Monoid (F i) :=
    { toSemigroup := (invF i).toSemigroup, one := (oneF i).one
      one_mul := (hprop i).1, mul_one := (hprop i).2.1 }
  let S := closure (Set.range (HausdorffCompactification.piDiagonal F))
  let semiS : Semigroup S :=
    { mul := fun x y ↦ ⟨fun i ↦ (monF i).mul (x.1 i) (y.1 i),
        piDiagonal_mul_mem_closure monF (fun i ↦ (hprop i).2.2.1)
          (fun i ↦ (hprop i).2.2.2.2) x.2 y.2⟩
      mul_assoc := fun a b c ↦ Subtype.ext (funext fun i ↦ (invF i).mul_assoc _ _ _) }
  let starS : StarMul S :=
    { star := fun x ↦ ⟨fun i ↦ @Star.star (F i) (invF i).toStar (x.1 i),
        piDiagonal_inv_mem_closure (fun i ↦ @Star.star (F i) (invF i).toStar)
          (fun i ↦ @(hprop i).2.2.2.1.continuous_star)
          (fun i ↦ @star_emb_eq_of_inverseSemigroup G _ _ (F i) (invF i) (hprop i).2.2.2.2) x.2⟩
      star_involutive := fun x ↦ Subtype.ext (funext fun i ↦ (invF i).star_involutive _)
      star_mul := fun x y ↦ Subtype.ext (funext fun i ↦ (invF i).star_mul _ _) }
  let invS : InverseSemigroup S := @InverseSemigroup.mk S semiS starS
    (fun x ↦ Subtype.ext (funext fun i ↦
      @InverseSemigroup.mul_star_mul_self (F i) (invF i) (x.1 i)))
    (fun {e f} he hf ↦ Subtype.ext (funext fun i ↦
      @InverseSemigroup.comm_of_idempotent (F i) (invF i) (e.1 i) (f.1 i)
        (congrFun (congrArg Subtype.val he) i) (congrFun (congrArg Subtype.val hf) i)))
  have hone_mem : (fun i ↦ (monF i).one) ∈ S := subset_closure ⟨1, funext fun i ↦
    (((monF i).mul_one ((F i).emb 1)).symm.trans <|
      congrFun (Continuous.ext_on (F i).denseRange_emb
        (@continuous_const_mul (F i) _ (monF i).toMul (hprop i).2.2.1 ((F i).emb 1))
        continuous_id fun _ ⟨k, hk⟩ ↦ hk ▸ ((hprop i).2.2.2.2 1 k).trans (by simp)) (monF i).one)⟩
  exact isSIMCompactification_iff.mpr ⟨hG, invS, ⟨⟨fun i ↦ (monF i).one, hone_mem⟩⟩,
    fun x ↦ Subtype.ext (funext fun i ↦ (hprop i).1 (x.1 i)),
    fun x ↦ Subtype.ext (funext fun i ↦ (hprop i).2.1 (x.1 i)),
    @SeparatelyContinuousMul.mk S _ invS.toMul
      (fun {a} ↦ Continuous.subtype_mk (continuous_pi fun i ↦
        (@continuous_const_mul (F i) _ (monF i).toMul (hprop i).2.2.1 (a.1 i)).comp
          ((continuous_apply i).comp continuous_subtype_val)) _)
      (fun {b} ↦ Continuous.subtype_mk (continuous_pi fun i ↦
        (@continuous_mul_const (F i) _ (monF i).toMul (hprop i).2.2.1 (b.1 i)).comp
          ((continuous_apply i).comp continuous_subtype_val)) _),
    @ContinuousStar.mk S _ invS.toStar (Continuous.subtype_mk (continuous_pi fun i ↦
      (hprop i).2.2.2.1.continuous_star.comp ((continuous_apply i).comp continuous_subtype_val)) _),
    fun g k ↦ Subtype.ext (funext fun i ↦ (hprop i).2.2.2.2 g k)⟩
/-- Whenever `SMStarCompactificationPoset G` is nonempty, it has a greatest element. -/
theorem exists_isGreatest_smStarCompactificationPoset
    (hne : Nonempty (SMStarCompactificationPoset G)) :
    ∃ M : SMStarCompactificationPoset G,
      IsGreatest (Set.univ : Set (SMStarCompactificationPoset G)) M :=
  exists_isGreatest_poset_of_piSup (fun {C} ↦ isSMStarCompactificationClass_mk (C := C))
    isSMStarCompactification_piSup hne
/-- Whenever `SIMCompactificationPoset G` is nonempty, it has a greatest element. -/
theorem exists_isGreatest_simCompactificationPoset (hne : Nonempty (SIMCompactificationPoset G)) :
    ∃ M : SIMCompactificationPoset G, IsGreatest (Set.univ : Set (SIMCompactificationPoset G)) M :=
  exists_isGreatest_poset_of_piSup (fun {C} ↦ isSIMCompactificationClass_mk (C := C))
    isSIMCompactification_piSup hne
end PiSupGreatest
end ExtremalCompactifications

/-! ### 6. Equivariance and homomorphisms of compactification maps and poset embeddings -/

section CompactificationMorphisms
section HomProperties
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Any compactification morphism $\varphi : C' \to C$ between $G$-compactifications is
$G$-equivariant. -/
theorem hom_map_action {C' C : HausdorffCompactification G} (hC' : IsGCompactification C')
    (hC : IsGCompactification C) (φ : C'.Hom C) (g : G) (x : C') :
    φ (hC'.action g x) = hC.action g (φ x) :=
  congrFun (Continuous.ext_on C'.denseRange_emb (φ.continuous.comp (hC'.continuous_action g))
    ((hC.continuous_action g).comp φ.continuous) fun _ ⟨k, hk⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [← hk, hC'.action_emb, φ.map_emb, φ.map_emb, hC.action_emb]) x
/-- Any morphism between $G^{\leftrightarrow}$-compactifications preserves `biAction`. -/
theorem hom_map_biAction {C' C : HausdorffCompactification G} (hC' : IsGBiCompactification C')
    (hC : IsGBiCompactification C) (φ : C'.Hom C) (g : G) (x : C') :
    φ (hC'.biAction g x) = hC.biAction g (φ x) :=
  congrFun (Continuous.ext_on C'.denseRange_emb (φ.continuous.comp (hC'.continuous_biAction g))
    ((hC.continuous_biAction g).comp φ.continuous) fun _ ⟨k, hk⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [← hk, hC'.biAction_emb, φ.map_emb, φ.map_emb, hC.biAction_emb]) x
/-- Any morphism between $G^*$-compactifications commutes with their self-inverse maps. -/
theorem hom_commutesWithSelfInverse {C' C : HausdorffCompactification G}
    (hC' : IsGStarCompactification C') (hC : IsGStarCompactification C) (φ : C'.Hom C) :
    CommutesWithSelfInverse hC'.selfInverse hC.selfInverse φ :=
  commutesWithSelfInverse_iff.mpr fun x ↦
    congrFun (Continuous.ext_on C'.denseRange_emb (φ.continuous.comp hC'.continuous_selfInverse)
      (hC.continuous_selfInverse.comp φ.continuous) fun _ ⟨g, hg⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← hg, hC'.selfInverse_emb, φ.map_emb, φ.map_emb, hC.selfInverse_emb]) x
/-- Applied form of `hom_commutesWithSelfInverse`. -/
theorem hom_map_selfInverse {C' C : HausdorffCompactification G}
    (hC' : IsGStarCompactification C') (hC : IsGStarCompactification C) (φ : C'.Hom C) (x : C') :
    φ (hC'.selfInverse x) = hC.selfInverse (φ x) :=
  (commutesWithSelfInverse_iff.mp (hom_commutesWithSelfInverse hC' hC φ)) x
/-- Any morphism between Ellis compactifications preserves the monoid identity. -/
theorem hom_map_ellisOne {C' C : HausdorffCompactification G}
    (hC' : IsEllisCompactification C') (hC : IsEllisCompactification C) (φ : C'.Hom C) :
    φ hC'.monoid.one = hC.monoid.one := by
  rw [hC'.one_eq_emb_one, hC.one_eq_emb_one, φ.map_emb]
/-- Any morphism between Ellis compactifications is a monoid homomorphism. -/
theorem hom_map_ellisMul {C' C : HausdorffCompactification G}
    (hC' : IsEllisCompactification C') (hC : IsEllisCompactification C) (φ : C'.Hom C)
    (x y : C') :
    φ (@HMul.hMul C' C' C' (@instHMul C' hC'.monoid.toMul) x y) =
      @HMul.hMul C C C (@instHMul C hC.monoid.toMul) (φ x) (φ y) :=
  congrFun (Continuous.ext_on C'.denseRange_emb (φ.continuous.comp (hC'.continuous_mul_const y))
    ((hC.continuous_mul_const (φ y)).comp φ.continuous) fun _ ⟨g, hg⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [← hg, hC'.mul_emb_action, hom_map_action hC'.isGCompactification hC.isGCompactification,
        φ.map_emb, hC.mul_emb_action]) x
/-- Any morphism between `sm*`-compactifications preserves identity, multiplication, and star. -/
theorem hom_map_smStar {C' C : HausdorffCompactification G}
    (hC' : IsSMStarCompactification C') (hC : IsSMStarCompactification C) (φ : C'.Hom C) :
    φ hC'.isSMCompactification.monoid.one = hC.isSMCompactification.monoid.one ∧
      (∀ x y : C',
        φ (@HMul.hMul C' C' C' (@instHMul C' hC'.isSMCompactification.monoid.toMul) x y) =
          @HMul.hMul C C C (@instHMul C hC.isSMCompactification.monoid.toMul) (φ x) (φ y)) ∧
      CommutesWithSelfInverse hC'.isGStarCompactification.selfInverse
        hC.isGStarCompactification.selfInverse φ := by
  refine ⟨?_, fun x y ↦ ?_,
    hom_commutesWithSelfInverse hC'.isGStarCompactification hC.isGStarCompactification φ⟩
  · rw [hC'.isSMCompactification.one_eq_emb_one, hC.isSMCompactification.one_eq_emb_one,
      φ.map_emb]
  · change φ (hC'.isSMCompactification.monoid.mul x y) =
      hC.isSMCompactification.monoid.mul (φ x) (φ y)
    rw [hC'.isSMCompactification.monoid_eq_ellisMonoid.1,
      hC.isSMCompactification.monoid_eq_ellisMonoid.1]
    exact hom_map_ellisMul hC'.isSMCompactification.isEllisCompactification
      hC.isSMCompactification.isEllisCompactification φ x y
end HomProperties

section OrderEmbeddings
private def subtypeOrderEmbedding {α : Type*} [PartialOrder α] {P Q : α → Prop}
    (h : ∀ {x}, P x → Q x) : Subtype P ↪o Subtype Q :=
  OrderEmbedding.ofMapLEIff (fun x ↦ ⟨x.1, h x.2⟩) fun _ _ ↦ Iff.rfl
variable (G : Type u) [Group G] [TopologicalSpace G]
/-- Canonical order embedding $\mathbb{G}^*(G) \hookrightarrow_o \mathbb{G}^{\leftrightarrow}(G)$.
-/
def gStarToGBiOrderEmbedding : GStarCompactificationPoset G ↪o GBiCompactificationPoset G :=
  subtypeOrderEmbedding IsGStarCompactificationClass.isGBiCompactificationClass
/-- Canonical order embedding $\mathbb{G}^{\leftrightarrow}(G) \hookrightarrow_o \mathbb{G}(G)$. -/
def gBiToGOrderEmbedding : GBiCompactificationPoset G ↪o GCompactificationPoset G :=
  subtypeOrderEmbedding IsGBiCompactificationClass.isGCompactificationClass
/-- Canonical order embedding $\mathbb{S}_{im}(G) \hookrightarrow_o \mathbb{S}^*(G)$. -/
def simToSMStarOrderEmbedding : SIMCompactificationPoset G ↪o SMStarCompactificationPoset G :=
  subtypeOrderEmbedding IsSIMCompactificationClass.isSMStarCompactificationClass
/-- Canonical order embedding $\mathbb{S}^*(G) \hookrightarrow_o \mathbb{S}(G)$. -/
def smStarToSMOrderEmbedding : SMStarCompactificationPoset G ↪o SMCompactificationPoset G :=
  subtypeOrderEmbedding IsSMStarCompactificationClass.isSMCompactificationClass
/-- Canonical order embedding $\mathbb{S}(G) \hookrightarrow_o \mathbb{E}(G)$. -/
def smToEllisOrderEmbedding : SMCompactificationPoset G ↪o EllisCompactificationPoset G :=
  subtypeOrderEmbedding IsSMCompactificationClass.isEllisCompactificationClass
/-- Canonical order embedding $\mathbb{S}(G) \hookrightarrow_o \mathbb{G}^{\leftrightarrow}(G)$. -/
def smToGBiOrderEmbedding [IsTopologicalGroup G] :
    SMCompactificationPoset G ↪o GBiCompactificationPoset G :=
  subtypeOrderEmbedding IsSMCompactificationClass.isGBiCompactificationClass
/-- Canonical order embedding $\mathbb{LTS}(G) \hookrightarrow_o \mathbb{G}(G)$. -/
def ltsToGOrderEmbedding : LTSCompactificationPoset G ↪o GCompactificationPoset G :=
  subtypeOrderEmbedding IsLTSCompactificationClass.isGCompactificationClass
end OrderEmbeddings
end CompactificationMorphisms

end Papers.arxiv_2507_10353
