module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v2), https://arxiv.org/abs/2510.25716v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium

/-!
# Two-Player Nash Equilibria, Best Responses, and Existence

This module formalizes the foundational Nash equilibrium definitions and existence theory of
Vater, Foglia, Colao, and Borzì, *A Low-Rank Symplectic Gradient Adjustment Method for Computing
Nash Equilibria* (`arXiv:2510.25716v2`, Section 2):

* Coupled two-player minimization Nash equilibria (`IsTwoPlayerNashEquilibriumOn`,
  `IsTwoPlayerNashEquilibrium`), bridged to `GameTheory.IsNashEquilibriumOn` for negated
  payoffs, together with best-response correspondences (`bestResponseOne`, `bestResponseTwo`,
  `bestResponseMap`) and their fixed-point characterization.
* Local and isolated local Nash equilibria (`IsLocalTwoPlayerNashEquilibrium`,
  `IsIsolatedLocalTwoPlayerNashEquilibrium`).
* Existence of pure Nash equilibria on compact convex strategy sets
  (`exists_isTwoPlayerNashEquilibriumOn`) via
  `GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn`,
  and its zero-sum saddle-point corollary (`exists_zeroSum_saddlePoint`).

## Source correspondence

* `DefNE` (`main.tex:521-539`): `IsTwoPlayerNashEquilibriumOn`, `IsTwoPlayerNashEquilibrium`.
* Best-response fixed point (`main.tex:553-568`): `bestResponseOne`, `bestResponseTwo`,
  `bestResponseMap`, `mem_bestResponseMap_iff_isTwoPlayerNashEquilibriumOn`.
* Local and isolated NE (`main.tex:570-574`): `IsLocalTwoPlayerNashEquilibrium`,
  `IsIsolatedLocalTwoPlayerNashEquilibrium`.
* `theorem-Nash` & zero-sum saddle point (`main.tex:580-593`):
  `exists_isTwoPlayerNashEquilibriumOn`, `exists_zeroSum_saddlePoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

section NashDefinitions

variable {α β γ : Type*} [Preorder γ]

/-- A pair `(xStar, yStar) ∈ X × Y` is a Nash equilibrium of a two-player minimization game
with strategy sets `X ⊆ α`, `Y ⊆ β` and loss functions `f g : α × β → γ` when neither player
can strictly decrease their own loss by a unilateral deviation inside their strategy set. -/
@[nolint defsWithUnderscore, expose]
def IsTwoPlayerNashEquilibriumOn (X : Set α) (Y : Set β) (f g : α × β → γ)
    (wStar : α × β) : Prop :=
  wStar.1 ∈ X ∧ wStar.2 ∈ Y ∧
    (∀ x ∈ X, f wStar ≤ f (x, wStar.2)) ∧
    (∀ y ∈ Y, g wStar ≤ g (wStar.1, y))

theorem isTwoPlayerNashEquilibriumOn_def (X : Set α) (Y : Set β) (f g : α × β → γ)
    (wStar : α × β) :
    IsTwoPlayerNashEquilibriumOn X Y f g wStar =
      (wStar.1 ∈ X ∧ wStar.2 ∈ Y ∧
        (∀ x ∈ X, f wStar ≤ f (x, wStar.2)) ∧
        (∀ y ∈ Y, g wStar ≤ g (wStar.1, y))) :=
  rfl

@[simp]
theorem isTwoPlayerNashEquilibriumOn_iff {X : Set α} {Y : Set β} {f g : α × β → γ}
    {wStar : α × β} :
    IsTwoPlayerNashEquilibriumOn X Y f g wStar ↔
      wStar.1 ∈ X ∧ wStar.2 ∈ Y ∧
        (∀ x ∈ X, f wStar ≤ f (x, wStar.2)) ∧
        (∀ y ∈ Y, g wStar ≤ g (wStar.1, y)) :=
  Iff.rfl

/-- Unconstrained two-player minimization Nash equilibrium on `Set.univ ×ˢ Set.univ`. -/
@[nolint defsWithUnderscore, expose]
def IsTwoPlayerNashEquilibrium (f g : α × β → γ) (wStar : α × β) : Prop :=
  (∀ x : α, f wStar ≤ f (x, wStar.2)) ∧ (∀ y : β, g wStar ≤ g (wStar.1, y))

theorem isTwoPlayerNashEquilibrium_def (f g : α × β → γ) (wStar : α × β) :
    IsTwoPlayerNashEquilibrium f g wStar =
      ((∀ x : α, f wStar ≤ f (x, wStar.2)) ∧ (∀ y : β, g wStar ≤ g (wStar.1, y))) :=
  rfl

@[simp]
theorem isTwoPlayerNashEquilibrium_iff {f g : α × β → γ} {wStar : α × β} :
    IsTwoPlayerNashEquilibrium f g wStar ↔
      (∀ x : α, f wStar ≤ f (x, wStar.2)) ∧ (∀ y : β, g wStar ≤ g (wStar.1, y)) :=
  Iff.rfl

theorem isTwoPlayerNashEquilibriumOn_univ_iff {f g : α × β → γ} {wStar : α × β} :
    IsTwoPlayerNashEquilibriumOn Set.univ Set.univ f g wStar ↔
      IsTwoPlayerNashEquilibrium f g wStar := by
  simp

/-- Best-response correspondence `R₁(y)` of player 1 minimizing `x ↦ f (x, y)` over `X`. -/
@[nolint defsWithUnderscore, expose]
def bestResponseOne (X : Set α) (f : α × β → γ) (y : β) : Set α :=
  {x ∈ X | ∀ x' ∈ X, f (x, y) ≤ f (x', y)}

theorem bestResponseOne_def (X : Set α) (f : α × β → γ) (y : β) :
    bestResponseOne X f y = {x ∈ X | ∀ x' ∈ X, f (x, y) ≤ f (x', y)} :=
  rfl

@[simp]
theorem mem_bestResponseOne_iff {X : Set α} {f : α × β → γ} {y : β} {x : α} :
    x ∈ bestResponseOne X f y ↔ x ∈ X ∧ ∀ x' ∈ X, f (x, y) ≤ f (x', y) :=
  Iff.rfl

/-- Best-response correspondence `R₂(x)` of player 2 minimizing `y ↦ g (x, y)` over `Y`. -/
@[nolint defsWithUnderscore, expose]
def bestResponseTwo (Y : Set β) (g : α × β → γ) (x : α) : Set β :=
  {y ∈ Y | ∀ y' ∈ Y, g (x, y) ≤ g (x, y')}

theorem bestResponseTwo_def (Y : Set β) (g : α × β → γ) (x : α) :
    bestResponseTwo Y g x = {y ∈ Y | ∀ y' ∈ Y, g (x, y) ≤ g (x, y')} :=
  rfl

@[simp]
theorem mem_bestResponseTwo_iff {Y : Set β} {g : α × β → γ} {x : α} {y : β} :
    y ∈ bestResponseTwo Y g x ↔ y ∈ Y ∧ ∀ y' ∈ Y, g (x, y) ≤ g (x, y') :=
  Iff.rfl

/-- Joint best-response multifunction `R(x, y) = R₁(y) ×ˢ R₂(x)`. -/
@[nolint defsWithUnderscore, expose]
def bestResponseMap (X : Set α) (Y : Set β) (f g : α × β → γ) (w : α × β) :
    Set (α × β) :=
  bestResponseOne X f w.2 ×ˢ bestResponseTwo Y g w.1

theorem bestResponseMap_def (X : Set α) (Y : Set β) (f g : α × β → γ) (w : α × β) :
    bestResponseMap X Y f g w = bestResponseOne X f w.2 ×ˢ bestResponseTwo Y g w.1 :=
  rfl

@[simp]
theorem mem_bestResponseMap_iff_isTwoPlayerNashEquilibriumOn {X : Set α} {Y : Set β}
    {f g : α × β → γ} {wStar : α × β} :
    wStar ∈ bestResponseMap X Y f g wStar ↔ IsTwoPlayerNashEquilibriumOn X Y f g wStar := by
  rcases wStar with ⟨xStar, yStar⟩
  simp only [bestResponseMap, Set.mem_prod, mem_bestResponseOne_iff, mem_bestResponseTwo_iff,
    isTwoPlayerNashEquilibriumOn_iff]
  tauto

/-- A point `(xStar, yStar) ∈ X ×ˢ Y` is a local two-player Nash equilibrium if there exist
neighbourhoods `U ∈ 𝓝 xStar` and `V ∈ 𝓝 yStar` on which unilateral deviations in `X ∩ U` and
`Y ∩ V` do not improve either player's objective. -/
@[nolint defsWithUnderscore, expose]
def IsLocalTwoPlayerNashEquilibrium {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    (X : Set E₁) (Y : Set E₂) (f g : E₁ × E₂ → ℝ) (wStar : E₁ × E₂) : Prop :=
  ∃ U ∈ nhds wStar.1, ∃ V ∈ nhds wStar.2,
    IsTwoPlayerNashEquilibriumOn (X ∩ U) (Y ∩ V) f g wStar

theorem isLocalTwoPlayerNashEquilibrium_def {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    (X : Set E₁) (Y : Set E₂) (f g : E₁ × E₂ → ℝ) (wStar : E₁ × E₂) :
    IsLocalTwoPlayerNashEquilibrium X Y f g wStar =
      (∃ U ∈ nhds wStar.1, ∃ V ∈ nhds wStar.2,
        IsTwoPlayerNashEquilibriumOn (X ∩ U) (Y ∩ V) f g wStar) :=
  rfl

@[simp]
theorem isLocalTwoPlayerNashEquilibrium_iff {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {f g : E₁ × E₂ → ℝ} {wStar : E₁ × E₂} :
    IsLocalTwoPlayerNashEquilibrium X Y f g wStar ↔
      ∃ U ∈ nhds wStar.1, ∃ V ∈ nhds wStar.2,
        IsTwoPlayerNashEquilibriumOn (X ∩ U) (Y ∩ V) f g wStar :=
  Iff.rfl

/-- A local two-player Nash equilibrium `wStar` is isolated if there is a neighbourhood of
`wStar` in which it is the unique local two-player Nash equilibrium. -/
@[nolint defsWithUnderscore, expose]
def IsIsolatedLocalTwoPlayerNashEquilibrium {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    (X : Set E₁) (Y : Set E₂) (f g : E₁ × E₂ → ℝ) (wStar : E₁ × E₂) : Prop :=
  IsLocalTwoPlayerNashEquilibrium X Y f g wStar ∧
    ∃ W ∈ nhds wStar, ∀ w ∈ W, IsLocalTwoPlayerNashEquilibrium X Y f g w → w = wStar

theorem isIsolatedLocalTwoPlayerNashEquilibrium_def {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    (X : Set E₁) (Y : Set E₂) (f g : E₁ × E₂ → ℝ) (wStar : E₁ × E₂) :
    IsIsolatedLocalTwoPlayerNashEquilibrium X Y f g wStar =
      (IsLocalTwoPlayerNashEquilibrium X Y f g wStar ∧
        ∃ W ∈ nhds wStar, ∀ w ∈ W, IsLocalTwoPlayerNashEquilibrium X Y f g w → w = wStar) :=
  rfl

@[simp]
theorem isIsolatedLocalTwoPlayerNashEquilibrium_iff {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {f g : E₁ × E₂ → ℝ} {wStar : E₁ × E₂} :
    IsIsolatedLocalTwoPlayerNashEquilibrium X Y f g wStar ↔
      IsLocalTwoPlayerNashEquilibrium X Y f g wStar ∧
        ∃ W ∈ nhds wStar, ∀ w ∈ W, IsLocalTwoPlayerNashEquilibrium X Y f g w → w = wStar :=
  Iff.rfl

end NashDefinitions

section ExistenceAndBridge

universe u₁ u₂

/-- Type family indexing two-player strategy spaces lifted to `Type (max u₁ u₂)`. -/
@[nolint defsWithUnderscore, expose]
def twoPlayerType (E₁ : Type u₁) (E₂ : Type u₂) : Fin 2 → Type (max u₁ u₂)
  | ⟨0, _⟩ => ULift.{u₂, u₁} E₁
  | ⟨1, _⟩ => ULift.{u₁, u₂} E₂

@[instance_reducible]
private noncomputable def twoPlayerType_normedAddCommGroup {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (i : Fin 2) :
    NormedAddCommGroup (twoPlayerType E₁ E₂ i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (NormedAddCommGroup (ULift.{u₂, u₁} E₁))
  | ⟨1, _⟩ => inferInstanceAs (NormedAddCommGroup (ULift.{u₁, u₂} E₂))

@[instance_reducible]
private noncomputable def twoPlayerType_normedSpace {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (i : Fin 2) :
    @NormedSpace ℝ (twoPlayerType E₁ E₂ i) _
      (twoPlayerType_normedAddCommGroup i).toSeminormedAddCommGroup :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (NormedSpace ℝ (ULift.{u₂, u₁} E₁))
  | ⟨1, _⟩ => inferInstanceAs (NormedSpace ℝ (ULift.{u₁, u₂} E₂))

private lemma twoPlayerType_finiteDimensional {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] (i : Fin 2) :
    @FiniteDimensional ℝ (twoPlayerType E₁ E₂ i) _
      (twoPlayerType_normedAddCommGroup i).toAddCommGroup
      (twoPlayerType_normedSpace i).toModule :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (FiniteDimensional ℝ (ULift.{u₂, u₁} E₁))
  | ⟨1, _⟩ => inferInstanceAs (FiniteDimensional ℝ (ULift.{u₁, u₂} E₂))

/-- Lifted strategy sets `S 0 = ULift.up ⁻¹' X`, `S 1 = ULift.up ⁻¹' Y` indexed by `Fin 2`. -/
@[nolint defsWithUnderscore, expose]
def twoPlayerStrategySets {E₁ : Type u₁} {E₂ : Type u₂} (X : Set E₁) (Y : Set E₂) :
    ∀ i : Fin 2, Set (twoPlayerType E₁ E₂ i)
  | ⟨0, _⟩ => {z : ULift.{u₂, u₁} E₁ | z.down ∈ X}
  | ⟨1, _⟩ => {z : ULift.{u₁, u₂} E₂ | z.down ∈ Y}

/-- Bridge between two-player minimization Nash equilibria on `X ×ˢ Y` and
`GameTheory.IsNashEquilibriumOn` for the negated payoff utilities on `Fin 2`. -/
theorem isTwoPlayerNashEquilibriumOn_iff_gameTheory {E₁ : Type u₁} {E₂ : Type u₂}
    {X : Set E₁} {Y : Set E₂} {f g : E₁ × E₂ → ℝ} {wStar : E₁ × E₂} :
    IsTwoPlayerNashEquilibriumOn X Y f g wStar ↔
      GameTheory.IsNashEquilibriumOn
        (twoPlayerStrategySets X Y)
        (fun i : Fin 2 ↦ fun p : ∀ j : Fin 2, twoPlayerType E₁ E₂ j ↦
          match i with
          | ⟨0, _⟩ => -f ((p 0).down, (p 1).down)
          | ⟨1, _⟩ => -g ((p 0).down, (p 1).down))
        (fun i : Fin 2 ↦ match i with
          | ⟨0, _⟩ => ULift.up wStar.1
          | ⟨1, _⟩ => ULift.up wStar.2) := by
  let pStar : ∀ i : Fin 2, twoPlayerType E₁ E₂ i := fun i ↦ match i with
    | ⟨0, _⟩ => ULift.up wStar.1
    | ⟨1, _⟩ => ULift.up wStar.2
  change IsTwoPlayerNashEquilibriumOn X Y f g wStar ↔
    GameTheory.IsNashEquilibriumOn (twoPlayerStrategySets X Y)
      (fun i : Fin 2 ↦ fun p : ∀ j : Fin 2, twoPlayerType E₁ E₂ j ↦
        match i with
        | ⟨0, _⟩ => -f ((p 0).down, (p 1).down)
        | ⟨1, _⟩ => -g ((p 0).down, (p 1).down)) pStar
  rw [GameTheory.isNashEquilibriumOn_iff]
  simp only [isTwoPlayerNashEquilibriumOn_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨hx, hy, hf, hg⟩
    refine ⟨⟨hx, hy⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · change -f ((Function.update pStar 0 z 0).down,
          (Function.update pStar 0 z 1).down) ≤ -f (wStar.1, wStar.2)
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact neg_le_neg (hf z.down hz)
    · change -g ((Function.update pStar 1 z 0).down,
          (Function.update pStar 1 z 1).down) ≤ -g (wStar.1, wStar.2)
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact neg_le_neg (hg z.down hz)
  · rintro ⟨⟨hx, hy⟩, h0, h1⟩
    refine ⟨hx, hy, fun x hx' ↦ ?_, fun y hy' ↦ ?_⟩
    · let zx : twoPlayerType E₁ E₂ 0 := ULift.up x
      have h0x := h0 zx hx'
      change -f ((Function.update pStar 0 zx 0).down,
          (Function.update pStar 0 zx 1).down) ≤ -f (wStar.1, wStar.2) at h0x
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0x
      exact neg_le_neg_iff.mp h0x
    · let zy : twoPlayerType E₁ E₂ 1 := ULift.up y
      have h1y := h1 zy hy'
      change -g ((Function.update pStar 1 zy 0).down,
          (Function.update pStar 1 zy 1).down) ≤ -g (wStar.1, wStar.2) at h1y
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h1y
      exact neg_le_neg_iff.mp h1y

/-- Existence of a pure two-player Nash equilibrium on compact convex nonempty strategy sets
`X ⊆ E₁`, `Y ⊆ E₂` for continuous objectives `f, g` convex in each player's own variable. -/
theorem exists_isTwoPlayerNashEquilibriumOn {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {f g : E₁ × E₂ → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty)
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hf_cont : ContinuousOn f (X ×ˢ Y)) (hg_cont : ContinuousOn g (X ×ˢ Y))
    (hf_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f (x, y)))
    (hg_conv : ∀ x ∈ X, ConvexOn ℝ Y (fun y ↦ g (x, y))) :
    ∃ wStar, IsTwoPlayerNashEquilibriumOn X Y f g wStar := by
  let S := twoPlayerStrategySets X Y
  let u : ∀ i : Fin 2, (∀ j : Fin 2, twoPlayerType E₁ E₂ j) → ℝ := fun i p ↦
    match i with
    | ⟨0, _⟩ => -f ((p 0).down, (p 1).down)
    | ⟨1, _⟩ => -g ((p 0).down, (p 1).down)
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦ match i with
    | ⟨0, _⟩ => let ⟨x, hx⟩ := hX_ne; ⟨ULift.up x, hx⟩
    | ⟨1, _⟩ => let ⟨y, hy⟩ := hY_ne; ⟨ULift.up y, hy⟩
  have hS_comp : ∀ i,
      @IsCompact _
        (twoPlayerType_normedAddCommGroup (E₁ := E₁) (E₂ := E₂) i).toUniformSpace.toTopologicalSpace
        (S i) :=
    fun i ↦ match i with
    | ⟨0, _⟩ => (@Homeomorph.ulift E₁).isCompact_preimage.mpr hX_comp
    | ⟨1, _⟩ => (@Homeomorph.ulift E₂).isCompact_preimage.mpr hY_comp
  let proj : (∀ j : Fin 2, twoPlayerType E₁ E₂ j) → E₁ × E₂ :=
    fun p ↦ ((p 0).down, (p 1).down)
  let topJ : ∀ j : Fin 2, TopologicalSpace (twoPlayerType E₁ E₂ j) := fun j ↦
    (twoPlayerType_normedAddCommGroup (E₁ := E₁) (E₂ := E₂) j).toUniformSpace.toTopologicalSpace
  let topPi : TopologicalSpace (∀ j : Fin 2, twoPlayerType E₁ E₂ j) :=
    @Pi.topologicalSpace (Fin 2) (twoPlayerType E₁ E₂) topJ
  have hpi_cont : @Continuous _ _ topPi _ proj := by
    rw [@continuous_iff_continuousAt _ _ topPi _]
    intro p
    exact ContinuousAt.prodMk
      (continuous_uliftDown.continuousAt.comp
        ((@continuous_apply (Fin 2) (twoPlayerType E₁ E₂) topJ 0).continuousAt))
      (continuous_uliftDown.continuousAt.comp
        ((@continuous_apply (Fin 2) (twoPlayerType E₁ E₂) topJ 1).continuousAt))
  have hpi_maps : Set.MapsTo proj (Set.pi Set.univ S) (X ×ˢ Y) := fun p hp ↦
    ⟨hp 0 (Set.mem_univ _), hp 1 (Set.mem_univ _)⟩
  have hu_cont : ∀ i, @ContinuousOn _ _ topPi _ (u i) (Set.pi Set.univ S) := fun i ↦ match i with
    | ⟨0, _⟩ => hf_cont.neg.comp hpi_cont.continuousOn hpi_maps
    | ⟨1, _⟩ => hg_cont.neg.comp hpi_cont.continuousOn hpi_maps
  have hu_qc : ∀ i, ∀ p ∈ Set.pi Set.univ S,
      @QuasiconcaveOn ℝ (twoPlayerType E₁ E₂ i) ℝ _ _
        (twoPlayerType_normedAddCommGroup (E₁ := E₁) (E₂ := E₂) i).toAddCommGroup.toAddCommMonoid
        _ (twoPlayerType_normedSpace (E₁ := E₁) (E₂ := E₂) i).toModule.toSMul (S i)
        (fun z ↦ u i (Function.update p i z)) := by
    intro i p hp
    match i with
    | ⟨0, _⟩ =>
      have hy : (p 1).down ∈ Y := hp 1 (Set.mem_univ _)
      have hconv : ConcaveOn ℝ X (fun x : E₁ ↦ -f (x, (p 1).down)) := (hf_conv _ hy).neg
      intro r x hx y hy' a b ha hb hab
      have h1 : x.down ∈ X ∧ r ≤ -f (x.down, (p 1).down) :=
        ⟨hx.1, by simpa [u, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hx.2⟩
      have h2 : y.down ∈ X ∧ r ≤ -f (y.down, (p 1).down) :=
        ⟨hy'.1, by simpa [u, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hy'.2⟩
      have h3 := hconv.quasiconcaveOn r h1 h2 ha hb hab
      refine ⟨h3.1, ?_⟩
      simp only [u]
      exact h3.2
    | ⟨1, _⟩ =>
      have hx : (p 0).down ∈ X := hp 0 (Set.mem_univ _)
      have hconv : ConcaveOn ℝ Y (fun y : E₂ ↦ -g ((p 0).down, y)) := (hg_conv _ hx).neg
      intro r x hx' y hy' a b ha hb hab
      have h1 : x.down ∈ Y ∧ r ≤ -g ((p 0).down, x.down) :=
        ⟨hx'.1, by simpa [u, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hx'.2⟩
      have h2 : y.down ∈ Y ∧ r ≤ -g ((p 0).down, y.down) :=
        ⟨hy'.1, by simpa [u, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hy'.2⟩
      have h3 := hconv.quasiconcaveOn r h1 h2 ha hb hab
      refine ⟨h3.1, ?_⟩
      simp only [u]
      exact h3.2
  obtain ⟨pStar, hpStar⟩ :=
    @GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn (Fin 2) _ _
      (twoPlayerType E₁ E₂)
      twoPlayerType_normedAddCommGroup twoPlayerType_normedSpace
      twoPlayerType_finiteDimensional S u hS_ne hS_comp hu_cont hu_qc
  refine ⟨((pStar 0).down, (pStar 1).down), isTwoPlayerNashEquilibriumOn_iff_gameTheory.mpr ?_⟩
  convert hpStar using 1
  funext i
  fin_cases i <;> rfl

/-- Zero-sum saddle-point existence corollary (`g = -f`, `φ = f` convex in `x` and concave in
`y`). -/
theorem exists_zeroSum_saddlePoint {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {φ : E₁ × E₂ → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty)
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hφ_cont : ContinuousOn φ (X ×ˢ Y))
    (hφ_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ φ (x, y)))
    (hφ_conc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ φ (x, y))) :
    ∃ wStar, IsTwoPlayerNashEquilibriumOn X Y φ (-φ) wStar :=
  exists_isTwoPlayerNashEquilibriumOn hX_ne hY_ne hX_comp hY_comp
    hφ_cont hφ_cont.neg hφ_conv (fun x hx ↦ (hφ_conc x hx).neg)

end ExistenceAndBridge

end Papers.arxiv_2510_25716
