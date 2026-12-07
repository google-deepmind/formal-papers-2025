module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ApproachSpace.Pointfree
public import PaperLib.Topology.ApproachSpace.UnitInterval


/-!
# Shared Paper Definitions for Closure Theory and Pointfree Characterizations

This module provides the shared definitions from Sections 2 and 3 of Frédéric Mynard, *"On
(pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`), together with
their foundational `@[simp]` / `_def` / `_iff` API lemmas so downstream modules need not unfold
imported definitions.

## Main declarations

- **§2 Closure theory definitions**:
  - `Papers.arxiv_2506_10951.ContractionUnit`,
    `Papers.arxiv_2506_10951.lowerHull`,
    `Papers.arxiv_2506_10951.thetaLevel`,
    `Papers.arxiv_2506_10951.tauEpsilonLimit`,
    `Papers.arxiv_2506_10951.approachClosure`,
    `Papers.arxiv_2506_10951.approachReflect`,
    `Papers.arxiv_2506_10951.IsDevelopment`: unit-interval contractions, lower-hull closure
    operator, level-$\varepsilon$ indicator functions and preconvergence $\tau_\varepsilon$,
    approach closure function `cl A`, approach reflection `T X`, and finite developments.
- **§3 Pointfree definitions**:
  - `Papers.arxiv_2506_10951.ptFunLimit`,
    `Papers.arxiv_2506_10951.thm7Limit`,
    `Papers.arxiv_2506_10951.frameGrill`,
    `Papers.arxiv_2506_10951.lambdaOfFrame`,
    `Papers.arxiv_2506_10951.pushFilter`: transported convergence operators on `X × [0, 1)`
    and `X × [0, 1]`, frame grills, induced convergence-approach functions `λ_lim`, and
    pushforward filters `f⋆ G`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`):
  - §2 (`sec:Closure`, L804–1214): `ContractionUnit`, `lowerHull` (`eq:C(f)`), `thetaLevel`
    ($\theta_A^\varepsilon$), `tauEpsilonLimit` ($\tau_\varepsilon$), `approachClosure` ($\cl A$),
    `approachReflect` (`thm:approachreflection`), `IsDevelopment`.
  - §3 (L1310–1522): `ptFunLimit`, `thm7Limit`, `frameGrill`, `lambdaOfFrame` (`eq:lambdalim`),
    `pushFilter` (`eq:fstarG`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace Order Order.ConvergenceFrame

section Section2Defs

attribute [local instance] ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval

variable {X : Type*}

/-- Bundled type of contractions `X → unitInterval` with respect to
`instConvergenceApproachSpaceUnitInterval`. -/
@[ext]
structure ContractionUnit (X : Type*) [ConvergenceApproachSpace X] where
  /-- Underlying unit-interval-valued function. -/
  toFun : X → unitInterval
  /-- Contractivity proof into `unitInterval`. -/
  isContraction_toFun :
    @IsContraction X unitInterval _ instConvergenceApproachSpaceUnitInterval toFun

/-- Function coercion instance for `ContractionUnit X`. -/
scoped instance instFunLikeContractionUnit [ConvergenceApproachSpace X] :
    FunLike (ContractionUnit X) X unitInterval where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
lemma ContractionUnit.coe_mk [ConvergenceApproachSpace X]
    (f : X → unitInterval) (hf : IsContraction f) :
    ((⟨f, hf⟩ : ContractionUnit X) : X → unitInterval) = f := rfl

/-- Extract contractivity from a bundled `ContractionUnit`. -/
lemma ContractionUnit.isContraction [ConvergenceApproachSpace X]
    (f : ContractionUnit X) : IsContraction (f : X → unitInterval) :=
  f.isContraction_toFun

/-- Order comparison on `ContractionUnit X` defined pointwise. -/
scoped instance instLEContractionUnit [ConvergenceApproachSpace X] : LE (ContractionUnit X) where
  le f g := ∀ x : X, f x ≤ g x

lemma ContractionUnit.le_iff [ConvergenceApproachSpace X] {f g : ContractionUnit X} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x := Iff.rfl

/-- Lower-hull operator `C(f) = ⨅ {g ∈ C(X, V) | f ≤ g}`. -/
@[expose]
noncomputable def lowerHull [ConvergenceApproachSpace X] (f : X → unitInterval) :
    X → unitInterval :=
  sInf {g : X → unitInterval | IsContraction g ∧ f ≤ g}

/-- Definitional unfolding of `lowerHull`. -/
lemma lowerHull_def [ConvergenceApproachSpace X] (f : X → unitInterval) :
    lowerHull f = sInf {g : X → unitInterval | IsContraction g ∧ f ≤ g} := rfl

/-- Extensiveness of `lowerHull`: `f ≤ lowerHull f`. -/
lemma le_lowerHull [ConvergenceApproachSpace X] (f : X → unitInterval) :
    f ≤ lowerHull f :=
  le_sInf fun _ hg ↦ hg.2

/-- Minimality of `lowerHull f` among contractions dominating `f`. -/
lemma lowerHull_minimal [ConvergenceApproachSpace X] {f g : X → unitInterval}
    (hg : IsContraction g) (hfg : f ≤ g) : lowerHull f ≤ g :=
  sInf_le ⟨hg, hfg⟩

/-- Level-`ε` indicator function `θ_A^ε : X → unitInterval` taking `1` on `A` and `ε` outside
`A`. -/
@[expose]
noncomputable def thetaLevel (A : Set X) (ε : unitInterval) (x : X) : unitInterval := by
  classical
  exact if x ∈ A then 1 else ε

/-- Definitional unfolding of `thetaLevel`. -/
lemma thetaLevel_def (A : Set X) (ε : unitInterval) (x : X) :
    thetaLevel A ε x = @ite unitInterval (x ∈ A) (Classical.propDecidable _) 1 ε := rfl

@[simp, grind =]
lemma thetaLevel_apply_mem {A : Set X} {ε : unitInterval} {x : X} (hx : x ∈ A) :
    thetaLevel A ε x = 1 :=
  (thetaLevel_def A ε x).trans (ite_eq_left hx)

@[simp, grind =]
lemma thetaLevel_apply_notMem {A : Set X} {ε : unitInterval} {x : X} (hx : x ∉ A) :
    thetaLevel A ε x = ε :=
  (thetaLevel_def A ε x).trans (ite_eq_right hx)

@[simp]
lemma thetaLevel_zero (A : Set X) : thetaLevel A 0 = theta A := by
  funext x; rfl

/-- `theta A ≤ thetaLevel A ε` pointwise. -/
lemma theta_le_thetaLevel (A : Set X) (ε : unitInterval) : theta A ≤ thetaLevel A ε := by
  intro x
  by_cases hx : x ∈ A
  · rw [theta_apply_mem hx, thetaLevel_apply_mem hx]
  · rw [theta_apply_notMem hx, thetaLevel_apply_notMem hx]
    exact bot_le

/-- The level-`ε` preconvergence `τ_ε` on a convergence approach space `X`:
`x ∈ tauEpsilonLimit X ε F ↔ ε < limit F x`. -/
@[expose]
def tauEpsilonLimit (X : Type*) [ConvergenceApproachSpace X] (ε : unitInterval)
    (F : Filter X) : Set X :=
  {x : X | ε < limit F x}

/-- Definitional unfolding of `tauEpsilonLimit`. -/
lemma tauEpsilonLimit_def (X : Type*) [ConvergenceApproachSpace X] (ε : unitInterval)
    (F : Filter X) :
    tauEpsilonLimit X ε F = {x : X | ε < limit F x} := rfl

@[simp, grind =]
lemma mem_tauEpsilonLimit_iff (X : Type*) [ConvergenceApproachSpace X] (ε : unitInterval)
    (F : Filter X) (x : X) :
    x ∈ tauEpsilonLimit X ε F ↔ ε < limit F x := Iff.rfl

/-- `tauEpsilonLimit X ε` is a preconvergence operator. -/
lemma isPreconvergence_tauEpsilonLimit (X : Type*) [ConvergenceApproachSpace X]
    (ε : unitInterval) :
    FilterConvergence.IsPreconvergence (tauEpsilonLimit X ε) := fun _ _ hFG x hx ↦
  lt_of_lt_of_le hx (limit_anti hFG x)

/-- `tauEpsilonLimit X ε` is a Kent convergence space whenever `ε < 1`. -/
lemma isKentSpace_tauEpsilonLimit (X : Type*) [ConvergenceApproachSpace X] {ε : unitInterval}
    (hε : ε < 1) :
    FilterConvergence.IsKentSpace (tauEpsilonLimit X ε) :=
  ⟨isPreconvergence_tauEpsilonLimit X ε, fun x ↦ by
    rw [mem_tauEpsilonLimit_iff, pure_limit]
    exact hε⟩

/-- Approach closure function `cl A = lowerHull (theta A)`. -/
@[expose]
noncomputable def approachClosure [ConvergenceApproachSpace X] (A : Set X) :
    X → unitInterval :=
  lowerHull (theta A)

/-- Definitional unfolding of `approachClosure`. -/
lemma approachClosure_def [ConvergenceApproachSpace X] (A : Set X) :
    approachClosure A = lowerHull (theta A) := rfl

/-- `theta A` is bounded pointwise by `approachClosure A`. -/
lemma theta_le_approachClosure [ConvergenceApproachSpace X] (A : Set X) :
    theta A ≤ approachClosure A :=
  le_lowerHull (theta A)

/-- Approach reflection `T X`: `limit_T F x = ⨅ B ∈ F.grill, approachClosure B x`. -/
@[expose, instance_reducible]
noncomputable def approachReflect (X : Type*) [ConvergenceApproachSpace X] :
    ConvergenceApproachSpace X where
  limit F x := ⨅ B ∈ F.grill, approachClosure B x
  pure_limit x := by
    apply top_unique
    refine le_iInf₂ fun (B : Set X) (hB : B ∈ (pure x : Filter X).grill) ↦ ?_
    have hxB : x ∈ B := by
      have hm := Filter.mem_grill_iff.mp hB {x} (Filter.mem_pure.mpr rfl)
      rcases hm with ⟨y, hyx, hyB⟩
      exact (Set.mem_singleton_iff.mp hyx) ▸ hyB
    have h := theta_le_approachClosure B x
    rwa [theta_apply_mem hxB] at h
  antitone_limit _ _ hFG x := le_iInf₂ (f := fun (B : Set X) (_ : B ∈ _) ↦ approachClosure B x)
    fun B hB ↦ iInf₂_le (f := fun (C : Set X) (_ : C ∈ _) ↦ approachClosure C x) B
      (Filter.grill_mono_filter hFG hB)

/-- Evaluation formula for `approachReflect`. -/
lemma approachReflect_limit (X : Type*) [ConvergenceApproachSpace X] (F : Filter X) (x : X) :
    @limit X (approachReflect X) F x = ⨅ B ∈ F.grill, approachClosure B x := rfl

/-- A family `D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set X)` is a *finite
development* of `f : X → unitInterval` if for every `ε < 1`, the finite supremum
`μ_ε(x) = ⨆ p ∈ D ε, p.1 * theta p.2 x` satisfies `μ_ε ≥ f ≥ μ_ε * ε`. -/
@[expose]
def IsDevelopment (f : X → unitInterval)
    (D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set X)) : Prop :=
  ∀ (ε : Set.Iio (1 : unitInterval)) (x : X),
    f x ≤ (⨆ p ∈ D ε, p.1 * theta p.2 x) ∧
    (⨆ p ∈ D ε, p.1 * theta p.2 x) * ε.1 ≤ f x

/-- Unfolding characterization of `IsDevelopment`. -/
lemma isDevelopment_iff (f : X → unitInterval)
    (D : Set.Iio (1 : unitInterval) → Finset (unitInterval × Set X)) :
    IsDevelopment f D ↔
      ∀ (ε : Set.Iio (1 : unitInterval)) (x : X),
        f x ≤ (⨆ p ∈ D ε, p.1 * theta p.2 x) ∧
        (⨆ p ∈ D ε, p.1 * theta p.2 x) * ε.1 ≤ f x :=
  Iff.rfl

end Section2Defs

section Section3Defs

/-- Transported Kent convergence limit operator on `X × Set.Iio (1 : unitInterval)`. -/
@[expose]
def ptFunLimit (X : Type*) [ConvergenceApproachSpace X]
    (F : Filter (X × Set.Iio (1 : unitInterval))) : Set (X × Set.Iio (1 : unitInterval)) :=
  {q : X × Set.Iio (1 : unitInterval) | q.2.1 < limit (Filter.map Prod.fst F) q.1}

/-- Definitional unfolding of `ptFunLimit`. -/
lemma ptFunLimit_def (X : Type*) [ConvergenceApproachSpace X]
    (F : Filter (X × Set.Iio (1 : unitInterval))) :
    ptFunLimit X F =
      {q : X × Set.Iio (1 : unitInterval) | q.2.1 < limit (Filter.map Prod.fst F) q.1} := rfl

@[simp, grind =]
lemma mem_ptFunLimit_iff (X : Type*) [ConvergenceApproachSpace X]
    {F : Filter (X × Set.Iio (1 : unitInterval))} {q : X × Set.Iio (1 : unitInterval)} :
    q ∈ ptFunLimit X F ↔ q.2.1 < limit (Filter.map Prod.fst F) q.1 := Iff.rfl

/-- `ptFunLimit X` is a Kent convergence space on `X × Set.Iio (1 : unitInterval)`. -/
lemma isKentSpace_ptFunLimit (X : Type*) [ConvergenceApproachSpace X] :
    FilterConvergence.IsKentSpace (ptFunLimit X) := by
  refine ⟨fun F G hFG q hq ↦ ?_, fun q ↦ ?_⟩
  · exact lt_of_lt_of_le hq (limit_anti (Filter.map_mono hFG) q.1)
  · rw [mem_ptFunLimit_iff, Filter.map_pure, limit_pure_self]
    exact q.2.2

/-- Candidate limit operator on `X × unitInterval` using `∀ v < 1, v < limit (map Prod.fst F) x`
and `v = 1 → limit (map Prod.fst F) x = 1`. -/
@[expose]
def thm7Limit (X : Type*) [ConvergenceApproachSpace X]
    (F : Filter (X × unitInterval)) : Set (X × unitInterval) :=
  {p : X × unitInterval |
    (p.2 < 1 → p.2 < limit (Filter.map Prod.fst F) p.1) ∧
    (p.2 = 1 → limit (Filter.map Prod.fst F) p.1 = 1)}

/-- Definitional unfolding of `thm7Limit`. -/
lemma thm7Limit_def (X : Type*) [ConvergenceApproachSpace X]
    (F : Filter (X × unitInterval)) :
    thm7Limit X F = {p : X × unitInterval |
      (p.2 < 1 → p.2 < limit (Filter.map Prod.fst F) p.1) ∧
      (p.2 = 1 → limit (Filter.map Prod.fst F) p.1 = 1)} := rfl

/-- Membership characterization for `thm7Limit` when `v < 1`. -/
lemma mem_thm7Limit_iff_lt {X : Type*} [ConvergenceApproachSpace X]
    {F : Filter (X × unitInterval)} {x : X} {v : unitInterval} (hv : v < 1) :
    (x, v) ∈ thm7Limit X F ↔ v < limit (Filter.map Prod.fst F) x :=
  ⟨fun h ↦ h.1 hv, fun h ↦ ⟨fun _ ↦ h, fun h1 ↦ absurd h1 hv.ne⟩⟩

/-- Membership characterization for `thm7Limit` when `v = 1`. -/
lemma mem_thm7Limit_iff_one {X : Type*} [ConvergenceApproachSpace X]
    {F : Filter (X × unitInterval)} {x : X} :
    (x, (1 : unitInterval)) ∈ thm7Limit X F ↔ limit (Filter.map Prod.fst F) x = 1 :=
  ⟨fun h ↦ h.2 rfl, fun h ↦ ⟨fun hlt ↦ absurd rfl hlt.ne, fun _ ↦ h⟩⟩

/-- `thm7Limit X` is a Kent convergence space on `X × unitInterval`. -/
lemma isKentSpace_thm7Limit (X : Type*) [ConvergenceApproachSpace X] :
    FilterConvergence.IsKentSpace (thm7Limit X) := by
  refine ⟨fun F G hFG p hp ↦ ⟨fun hv ↦ ?_, fun h1 ↦ ?_⟩, fun p ↦ ⟨fun hv ↦ ?_, fun _ ↦ ?_⟩⟩
  · exact lt_of_lt_of_le (hp.1 hv) (limit_anti (Filter.map_mono hFG) p.1)
  · exact top_unique ((hp.2 h1).symm.le.trans (limit_anti (Filter.map_mono hFG) p.1))
  · rw [Filter.map_pure, limit_pure_self]
    exact hv
  · rw [Filter.map_pure, limit_pure_self]

/-- Grill `S^# = {l : L | ∀ s ∈ S, l ⊓ s ≠ ⊥}` of a subset `S : Set L` in a frame `L`. -/
@[expose]
def frameGrill {L : Type*} [Order.Frame L] (S : Set L) : Set L :=
  {l : L | ∀ s ∈ S, l ⊓ s ≠ ⊥}

/-- Definitional unfolding of `frameGrill`. -/
lemma frameGrill_def {L : Type*} [Order.Frame L] (S : Set L) :
    frameGrill S = {l : L | ∀ s ∈ S, l ⊓ s ≠ ⊥} := rfl

lemma mem_frameGrill_iff {L : Type*} [Order.Frame L] {S : Set L} {l : L} :
    l ∈ frameGrill S ↔ ∀ s ∈ S, l ⊓ s ≠ ⊥ := Iff.rfl

/-- Raw convergence-approach map `λ_lim : Filter X → X → unitInterval` induced by a convergence
frame `C` on `X → unitInterval` via `F ↦ C.lim (thetaImage F)` for proper filters `F`. -/
@[expose]
noncomputable def lambdaOfFrame {X : Type*} (C : ConvergenceFrame (X → unitInterval))
    (F : Filter X) (x : X) : unitInterval :=
  ⨅ h : F.NeBot, C.lim (@thetaImage X F h) x

/-- Definitional unfolding of `lambdaOfFrame`. -/
lemma lambdaOfFrame_def {X : Type*} (C : ConvergenceFrame (X → unitInterval))
    (F : Filter X) (x : X) :
    lambdaOfFrame C F x = ⨅ h : F.NeBot, C.lim (@thetaImage X F h) x := rfl

/-- On proper filters `F.NeBot`, `lambdaOfFrame C F = C.lim (thetaImage F)`. -/
lemma lambdaOfFrame_of_neBot {X : Type*} (C : ConvergenceFrame (X → unitInterval))
    {F : Filter X} (hF : F.NeBot) (x : X) :
    lambdaOfFrame C F x = C.lim (@thetaImage X F hF) x := by
  rw [lambdaOfFrame_def, iInf_pos hF]

/-- `lambdaOfFrame C` is always antitone with respect to filter refinement. -/
lemma antitone_lambdaOfFrame {X : Type*} (C : ConvergenceFrame (X → unitInterval)) :
    Antitone (lambdaOfFrame C) := by
  intro F G hFG x
  by_cases hF : F.NeBot
  · have hG : G.NeBot := hF.mono hFG
    rw [lambdaOfFrame_of_neBot C hF, lambdaOfFrame_of_neBot C hG]
    exact C.lim_mono (thetaImage_anti hFG) x
  · rw [lambdaOfFrame_def C F, iInf_neg hF]
    exact le_top

/-- Pushforward filter `f⋆ G = {A ⊆ unitInterval | θ_A ∘ f ∈ G}` on `unitInterval` associated to
`f : X → unitInterval` and `G : Order.ProperPFilter (X → unitInterval)`. -/
@[expose]
noncomputable def pushFilter {X : Type*} (f : X → unitInterval)
    (G : Order.ProperPFilter (X → unitInterval)) : Filter unitInterval :=
  thetaPreimage (G.comap (compFrameHom f))

/-- Definitional unfolding of `pushFilter`. -/
lemma pushFilter_def {X : Type*} (f : X → unitInterval)
    (G : Order.ProperPFilter (X → unitInterval)) :
    pushFilter f G = thetaPreimage (G.comap (compFrameHom f)) := rfl

@[simp, grind =]
lemma mem_pushFilter_iff {X : Type*} (f : X → unitInterval)
    (G : Order.ProperPFilter (X → unitInterval)) (A : Set unitInterval) :
    A ∈ pushFilter f G ↔ theta A ∘ f ∈ G := by
  rw [pushFilter_def, mem_thetaPreimage_iff, Order.ProperPFilter.mem_comap_iff, compFrameHom_apply]

/-- Every `pushFilter f G` is a `NeBot` filter on `unitInterval`. -/
scoped instance instNeBotPushFilter {X : Type*} (f : X → unitInterval)
    (G : Order.ProperPFilter (X → unitInterval)) : (pushFilter f G).NeBot := by
  rw [pushFilter_def]
  exact instNeBotThetaPreimage _

end Section3Defs

end Papers.arxiv_2506_10951
