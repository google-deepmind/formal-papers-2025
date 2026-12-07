module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Oguri, Mao Shinoda, "On the
   stability of the penalty function for the $\mathbb{Z}^2$-hard square shift", arXiv:2503.06958
   (v3), https://arxiv.org/abs/2503.06958v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import Papers.arxiv_2503_06958.Defs

/-!
# Nearest-Neighbor SFTs, Single-Site Fillability, Penalty Function, and Maximizing Measures

This module formalizes the symbolic dynamics and ergodic optimization definitions from Section 1
(Introduction) and Section 2 (Settings) of Chihiro Oguri and Mao Shinoda, *On the stability of the
penalty function for a nearest-neighbor $\mathbb{Z}^2$ subshift of finite type with the single-site
fillability* (`arXiv:2503.06958v3`):

* Nearest-neighbor subshifts of finite type (n.n. SFTs) $X = X_F$ on
  `SymbolicDynamics.FullShift.Subshift A (ℤ × ℤ)` (`IsNearestNeighborForbiddenSet`,
  `IsNearestNeighborSFT`), local and global admissibility (`IsLocallyAdmissible`,
  `IsGloballyAdmissible`), the single-site fillability (SSF) property (Definition 2.1,
  `IsSingleSiteFillableFor`, `IsSingleSiteFillable`), and safe symbols (`IsSafeSymbol`).
* The penalty function $f : \mathcal{A}^{\mathbb{Z}^2} \to \mathbb{R}$ (`penaltyFn`), the zero set
  $I = f^{-1}\{0\}$ (`goodSet`), Birkhoff sums
  $S_T \varphi = \sum_{\boldsymbol{u} \in T} \varphi \circ \sigma^{\boldsymbol{u}}$
  (`birkhoffSum`), the Lipschitz norm $\|\cdot\|_{\mathrm{Lip}}$ (`lipNorm`, `supNorm`,
  `lipSeminorm`), shift-invariant Borel probability measures
  $\mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})$ (`shiftInvariantMeasures`), the maximum ergodic
  average $\beta(\varphi)$ (`maxErgodicAvg`), and the set of maximizing measures
  $\mathcal{M}_{\mathrm{max}}(\varphi)$ (`maximizingMeasures`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06958

open Filter Function MeasureTheory Set SymbolicDynamics SymbolicDynamics.FullShift Topology
open scoped ENNReal NNReal

/-! ### 1. Nearest-Neighbor SFTs, Admissibility, and Single-Site Fillability (Definition 2.1) -/

/-- Scoped classical `DecidableEq` instance for finite patterns on `ℤ × ℤ`. -/
scoped instance instDecidableEqPattern {A : Type*} [Inhabited A] :
    DecidableEq (Pattern A (ℤ × ℤ)) :=
  Classical.typeDecidableEq _

/-- The horizontal nearest-neighbor pair $\{\boldsymbol{0}, \boldsymbol{0} + e_1\}$. -/
def horizEdge : Finset (ℤ × ℤ) := {origin, e₁}

theorem horizEdge_def : horizEdge = {origin, e₁} := by rfl

@[simp] theorem mem_horizEdge_iff {u : ℤ × ℤ} :
    u ∈ horizEdge ↔ u = origin ∨ u = e₁ := by
  simp [horizEdge]

/-- The vertical nearest-neighbor pair $\{\boldsymbol{0}, \boldsymbol{0} + e_2\}$. -/
def vertEdge : Finset (ℤ × ℤ) := {origin, e₂}

theorem vertEdge_def : vertEdge = {origin, e₂} := by rfl

@[simp] theorem mem_vertEdge_iff {u : ℤ × ℤ} :
    u ∈ vertEdge ↔ u = origin ∨ u = e₂ := by
  simp [vertEdge]

/-- Helper constructing a nearest-neighbor pattern on $\{\boldsymbol{0}, e_1\}$ with symbol `a` at
$\boldsymbol{0}$ and `b` at $e_1$. -/
def mkHorizPattern {A : Type*} [Inhabited A] (a b : A) : Pattern A (ℤ × ℤ) where
  config u := if u = origin then a else if u = e₁ then b else default
  support := horizEdge
  condition u hu := by
    rw [mem_horizEdge_iff, not_or] at hu
    rw [ite_eq_right_iff.mpr fun h => False.elim (hu.1 h),
      ite_eq_right_iff.mpr fun h => False.elim (hu.2 h)]

@[simp] theorem mkHorizPattern_support {A : Type*} [Inhabited A] (a b : A) :
    (mkHorizPattern a b).support = horizEdge := by rfl

theorem mkHorizPattern_occursInAt_iff {A : Type*} [Inhabited A] (a b : A)
    (x : ℤ × ℤ → A) (u : ℤ × ℤ) :
    (mkHorizPattern a b).occursInAt x u ↔ x u = a ∧ x (u + e₁) = b := by
  have hne : e₁ ≠ (0 : ℤ × ℤ) := by decide
  simp [Pattern.occursInAt, mkHorizPattern, horizEdge, hne]

/-- Helper constructing a nearest-neighbor pattern on $\{\boldsymbol{0}, e_2\}$ with symbol `a` at
$\boldsymbol{0}$ and `b` at $e_2$. -/
def mkVertPattern {A : Type*} [Inhabited A] (a b : A) : Pattern A (ℤ × ℤ) where
  config u := if u = origin then a else if u = e₂ then b else default
  support := vertEdge
  condition u hu := by
    rw [mem_vertEdge_iff, not_or] at hu
    rw [ite_eq_right_iff.mpr fun h => False.elim (hu.1 h),
      ite_eq_right_iff.mpr fun h => False.elim (hu.2 h)]

@[simp] theorem mkVertPattern_support {A : Type*} [Inhabited A] (a b : A) :
    (mkVertPattern a b).support = vertEdge := by rfl

theorem mkVertPattern_occursInAt_iff {A : Type*} [Inhabited A] (a b : A)
    (x : ℤ × ℤ → A) (u : ℤ × ℤ) :
    (mkVertPattern a b).occursInAt x u ↔ x u = a ∧ x (u + e₂) = b := by
  have hne : e₂ ≠ (0 : ℤ × ℤ) := by decide
  simp [Pattern.occursInAt, mkVertPattern, vertEdge, hne]

/-- Concatenation $w|_S w'|_{S^c}$ of two configurations along a shape $S \subset \mathbb{Z}^2$
(Section 2, p. 3). -/
def concatConfig {A : Type*} (S : Set (ℤ × ℤ)) [DecidablePred (· ∈ S)]
    (w w' : ℤ × ℤ → A) : ℤ × ℤ → A :=
  fun u => if u ∈ S then w u else w' u

theorem concatConfig_def {A : Type*} (S : Set (ℤ × ℤ)) [DecidablePred (· ∈ S)]
    (w w' : ℤ × ℤ → A) :
    concatConfig S w w' = fun u => if u ∈ S then w u else w' u := by rfl

@[simp] theorem concatConfig_apply_of_mem {A : Type*} {S : Set (ℤ × ℤ)} [DecidablePred (· ∈ S)]
    (w w' : ℤ × ℤ → A) {u : ℤ × ℤ} (hu : u ∈ S) :
    concatConfig S w w' u = w u := by
  simp [concatConfig, hu]

@[simp] theorem concatConfig_apply_of_notMem {A : Type*} {S : Set (ℤ × ℤ)} [DecidablePred (· ∈ S)]
    (w w' : ℤ × ℤ → A) {u : ℤ × ℤ} (hu : u ∉ S) :
    concatConfig S w w' u = w' u := by
  simp [concatConfig, hu]

/-- A finite forbidden set $F \subset \mathcal{A}^*$ is a nearest-neighbor forbidden set if every
pattern in $F$ has support $\{\boldsymbol{0}, \boldsymbol{0} + e_1\}$ or
$\{\boldsymbol{0}, \boldsymbol{0} + e_2\}$ (Section 2, p. 3). -/
def IsNearestNeighborForbiddenSet {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) : Prop :=
  ∀ p ∈ F, p.support = horizEdge ∨ p.support = vertEdge

theorem isNearestNeighborForbiddenSet_def {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) :
    IsNearestNeighborForbiddenSet F =
      (∀ p ∈ F, p.support = horizEdge ∨ p.support = vertEdge) := by rfl

@[simp] theorem isNearestNeighborForbiddenSet_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} :
    IsNearestNeighborForbiddenSet F ↔
      ∀ p ∈ F, p.support = horizEdge ∨ p.support = vertEdge := by rfl

/-- A subshift $X \subset \mathcal{A}^{\mathbb{Z}^2}$ is a nearest-neighbor subshift of finite type
(n.n. SFT) if $X = X_F$ for a finite nearest-neighbor forbidden set $F$ (Section 2, p. 3). -/
def IsNearestNeighborSFT {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    (X : Subshift A (ℤ × ℤ)) : Prop :=
  ∃ F : Finset (Pattern A (ℤ × ℤ)),
    IsNearestNeighborForbiddenSet F ∧ X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ)))

theorem isNearestNeighborSFT_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] (X : Subshift A (ℤ × ℤ)) :
    IsNearestNeighborSFT X =
      (∃ F : Finset (Pattern A (ℤ × ℤ)),
        IsNearestNeighborForbiddenSet F ∧
          X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ)))) := by rfl

@[simp] theorem isNearestNeighborSFT_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] {X : Subshift A (ℤ × ℤ)} :
    IsNearestNeighborSFT X ↔
      ∃ F : Finset (Pattern A (ℤ × ℤ)),
        IsNearestNeighborForbiddenSet F ∧
          X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) := by rfl

theorem IsNearestNeighborSFT.isOfFiniteType {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] {X : Subshift A (ℤ × ℤ)} (hX : IsNearestNeighborSFT X) :
    X.IsOfFiniteType := by
  rcases hX with ⟨F, -, rfl⟩
  exact Subshift.isOfFiniteType_iff.mpr ⟨F, rfl⟩

/-- A configuration $w$ on a shape $S \subset \mathbb{Z}^2$ is locally admissible for $X_F$ if no
translate of any pattern $p \in F$ whose support is contained in $S$ occurs in $w$
(Section 2, p. 3). -/
def IsLocallyAdmissible {A : Type*} [Inhabited A]
    (F : Set (Pattern A (ℤ × ℤ))) (S : Set (ℤ × ℤ)) (w : ℤ × ℤ → A) : Prop :=
  ∀ p ∈ F, ∀ u : ℤ × ℤ, (∀ h ∈ p.support, u + h ∈ S) → ¬ p.occursInAt w u

theorem isLocallyAdmissible_def {A : Type*} [Inhabited A]
    (F : Set (Pattern A (ℤ × ℤ))) (S : Set (ℤ × ℤ)) (w : ℤ × ℤ → A) :
    IsLocallyAdmissible F S w =
      (∀ p ∈ F, ∀ u : ℤ × ℤ, (∀ h ∈ p.support, u + h ∈ S) → ¬ p.occursInAt w u) := by rfl

@[simp] theorem isLocallyAdmissible_iff {A : Type*} [Inhabited A]
    {F : Set (Pattern A (ℤ × ℤ))} {S : Set (ℤ × ℤ)} {w : ℤ × ℤ → A} :
    IsLocallyAdmissible F S w ↔
      ∀ p ∈ F, ∀ u : ℤ × ℤ, (∀ h ∈ p.support, u + h ∈ S) → ¬ p.occursInAt w u := by rfl

theorem IsLocallyAdmissible.mono {A : Type*} [Inhabited A]
    {F : Set (Pattern A (ℤ × ℤ))} {S T : Set (ℤ × ℤ)} {w : ℤ × ℤ → A}
    (h : IsLocallyAdmissible F T w) (hST : S ⊆ T) :
    IsLocallyAdmissible F S w :=
  fun p hp u hu => h p hp u fun k hk => hST (hu k hk)

theorem isLocallyAdmissible_univ_iff_mem_ofForbidden {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {F : Set (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    IsLocallyAdmissible F Set.univ x ↔ x ∈ Subshift.ofForbidden F := by
  simp [IsLocallyAdmissible, Subshift.mem_ofForbidden_iff]

/-- A configuration $w$ on a shape $S \subset \mathbb{Z}^2$ is globally admissible for a subshift
$X$ if there exists $\underline{x} \in X$ such that $\underline{x}|_S = w|_S$
(Section 2, p. 3). -/
def IsGloballyAdmissible {A : Type*} [TopologicalSpace A]
    (X : Subshift A (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (w : ℤ × ℤ → A) : Prop :=
  ∃ x ∈ X, ∀ u ∈ S, x u = w u

theorem isGloballyAdmissible_def {A : Type*} [TopologicalSpace A]
    (X : Subshift A (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (w : ℤ × ℤ → A) :
    IsGloballyAdmissible X S w = (∃ x ∈ X, ∀ u ∈ S, x u = w u) := by rfl

@[simp] theorem isGloballyAdmissible_iff {A : Type*} [TopologicalSpace A]
    {X : Subshift A (ℤ × ℤ)} {S : Set (ℤ × ℤ)} {w : ℤ × ℤ → A} :
    IsGloballyAdmissible X S w ↔ ∃ x ∈ X, ∀ u ∈ S, x u = w u := by rfl

theorem Pattern.occursInAt_congr {A : Type*} [Inhabited A] {p : Pattern A (ℤ × ℤ)}
    {x y : ℤ × ℤ → A} {u : ℤ × ℤ} (h : ∀ k ∈ p.support, x (u + k) = y (u + k)) :
    p.occursInAt x u ↔ p.occursInAt y u := by
  simp only [Pattern.occursInAt]
  exact forall₂_congr fun k hk => by rw [h k hk]

theorem IsGloballyAdmissible.isLocallyAdmissible {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {F : Set (Pattern A (ℤ × ℤ))} {S : Set (ℤ × ℤ)}
    {w : ℤ × ℤ → A} (h : IsGloballyAdmissible (Subshift.ofForbidden F) S w) :
    IsLocallyAdmissible F S w := by
  rcases h with ⟨x, hx, hxw⟩
  rw [Subshift.mem_ofForbidden_iff] at hx
  intro p hp u hu hpocc
  refine hx p hp u ((Pattern.occursInAt_congr ?_).mpr hpocc)
  intro k hk
  exact hxw (u + k) (hu k hk)

/-- **Definition 2.1 (Single-site fillability / SSF)** for a nearest-neighbor forbidden set $F$:
for every site $\boldsymbol{u} \in \mathbb{Z}^2$ and every configuration $w$ on
$\partial\{\boldsymbol{u}\}$, there exists $a \in \mathcal{A}$ at site $\boldsymbol{u}$ such that
the combined configuration on $\partial\{\boldsymbol{u}\} \cup \{\boldsymbol{u}\}$ is locally
admissible (Section 2, p. 3). -/
def IsSingleSiteFillableFor {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) : Prop :=
  IsNearestNeighborForbiddenSet F ∧
    ∀ (u : ℤ × ℤ) (w : ℤ × ℤ → A),
      ∃ a : A, IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
        ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a)

theorem isSingleSiteFillableFor_def {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) :
    IsSingleSiteFillableFor F =
      (IsNearestNeighborForbiddenSet F ∧
        ∀ (u : ℤ × ℤ) (w : ℤ × ℤ → A),
          ∃ a : A, IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
            ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a)) := by rfl

@[simp] theorem isSingleSiteFillableFor_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} :
    IsSingleSiteFillableFor F ↔
      IsNearestNeighborForbiddenSet F ∧
        ∀ (u : ℤ × ℤ) (w : ℤ × ℤ → A),
          ∃ a : A, IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
            ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a) := by rfl

theorem IsSingleSiteFillableFor.isNearestNeighborForbiddenSet {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} (hF : IsSingleSiteFillableFor F) :
    IsNearestNeighborForbiddenSet F :=
  hF.1

theorem IsSingleSiteFillableFor.exists_locallyAdmissible_update {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} (hF : IsSingleSiteFillableFor F)
    (u : ℤ × ℤ) (w : ℤ × ℤ → A) :
    ∃ a : A, IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
      ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a) :=
  hF.2 u w

/-- **Definition 2.1 (Single-site fillability / SSF)** for a subshift $X$: $X$ is a nearest-neighbor
SFT admitting a single-site fillable forbidden set $F$ with $X = X_F$ (Section 2, p. 3). -/
def IsSingleSiteFillable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    (X : Subshift A (ℤ × ℤ)) : Prop :=
  ∃ F : Finset (Pattern A (ℤ × ℤ)),
    IsSingleSiteFillableFor F ∧ X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ)))

theorem isSingleSiteFillable_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] (X : Subshift A (ℤ × ℤ)) :
    IsSingleSiteFillable X =
      (∃ F : Finset (Pattern A (ℤ × ℤ)),
        IsSingleSiteFillableFor F ∧
          X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ)))) := by rfl

@[simp] theorem isSingleSiteFillable_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] {X : Subshift A (ℤ × ℤ)} :
    IsSingleSiteFillable X ↔
      ∃ F : Finset (Pattern A (ℤ × ℤ)),
        IsSingleSiteFillableFor F ∧
          X = Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) := by rfl

theorem IsSingleSiteFillable.isNearestNeighborSFT {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {X : Subshift A (ℤ × ℤ)} (hX : IsSingleSiteFillable X) :
    IsNearestNeighborSFT X := by
  rcases hX with ⟨F, hF, rfl⟩
  exact ⟨F, hF.1, rfl⟩

/-- A symbol $a \in \mathcal{A}$ is a **safe symbol** for $F$ if replacing the value at any site
$\boldsymbol{u} \in \mathbb{Z}^2$ by $a$ produces a locally admissible configuration on
$\partial\{\boldsymbol{u}\} \cup \{\boldsymbol{u}\}$ independently of the surrounding configuration
(Section 2, p. 4). -/
def IsSafeSymbol {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (a : A) : Prop :=
  IsNearestNeighborForbiddenSet F ∧
    ∀ (u : ℤ × ℤ) (w : ℤ × ℤ → A),
      IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
        ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a)

theorem isSafeSymbol_def {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (a : A) :
    IsSafeSymbol F a =
      (IsNearestNeighborForbiddenSet F ∧
        ∀ (u : ℤ × ℤ) (w : ℤ × ℤ → A),
          IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
            ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a)) := by rfl

@[simp] theorem isSafeSymbol_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {a : A} :
    IsSafeSymbol F a ↔
      IsNearestNeighborForbiddenSet F ∧
        ∀ (u : ℤ × ℤ) (w : ℤ × ℤ → A),
          IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
            ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a) := by rfl

/-- Having a safe symbol implies single-site fillability (Section 2, p. 4). -/
theorem IsSafeSymbol.isSingleSiteFillableFor {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {a : A} (ha : IsSafeSymbol F a) :
    IsSingleSiteFillableFor F :=
  ⟨ha.1, fun u w => ⟨a, ha.2 u w⟩⟩

/-- For a nearest-neighbor pattern $p \in F$ occurring at $v$, its support $v + \mathrm{supp}(p)$
is contained in $\partial\{u\} \cup \{u\}$ if and only if $u \in v + \mathrm{supp}(p)$. -/
theorem nearestNeighbor_support_subset_neighbors_union_singleton_iff
    {A : Type*} [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))}
    (hF : IsNearestNeighborForbiddenSet F) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F)
    (u v : ℤ × ℤ) :
    (∀ h ∈ p.support, v + h ∈ (neighbors u : Set (ℤ × ℤ)) ∪ {u}) ↔
      ∃ h ∈ p.support, v + h = u := by
  have hadj_e1 : IsAdjacent (u - e₁) u ∧ IsAdjacent u (u + e₁) := by
    rcases u with ⟨u₁, u₂⟩
    simp [isAdjacent_iff, l1Norm_apply, e₁_def]
  have hadj_e2 : IsAdjacent (u - e₂) u ∧ IsAdjacent u (u + e₂) := by
    rcases u with ⟨u₁, u₂⟩
    simp [isAdjacent_iff, l1Norm_apply, e₂_def]
  rcases hF p hp with hsupp | hsupp
  · rw [hsupp]
    simp only [horizEdge, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, origin_eq_zero, add_zero, Set.mem_union, Finset.mem_coe, mem_neighbors_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨h1 | rfl, h2 | h2⟩
      · right
        rcases u with ⟨u₁, u₂⟩
        rcases v with ⟨v₁, v₂⟩
        simp only [isAdjacent_iff, l1Norm_apply, e₁_def, Prod.mk_add_mk, Prod.mk_sub_mk,
          add_zero, Prod.mk.injEq] at h1 h2 ⊢
        omega
      · exact Or.inr h2
      · exact Or.inl rfl
      · exact Or.inl rfl
    · rintro (rfl | h2)
      · exact ⟨Or.inr rfl, Or.inl hadj_e1.2⟩
      · have hv : v = u - e₁ := eq_sub_of_add_eq h2
        subst hv
        exact ⟨Or.inl hadj_e1.1.symm, Or.inr (sub_add_cancel u e₁)⟩
  · rw [hsupp]
    simp only [vertEdge, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, origin_eq_zero, add_zero, Set.mem_union, Finset.mem_coe, mem_neighbors_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨h1 | rfl, h2 | h2⟩
      · right
        rcases u with ⟨u₁, u₂⟩
        rcases v with ⟨v₁, v₂⟩
        simp only [isAdjacent_iff, l1Norm_apply, e₂_def, Prod.mk_add_mk, Prod.mk_sub_mk,
          add_zero, Prod.mk.injEq] at h1 h2 ⊢
        omega
      · exact Or.inr h2
      · exact Or.inl rfl
      · exact Or.inl rfl
    · rintro (rfl | h2)
      · exact ⟨Or.inr rfl, Or.inl hadj_e2.2⟩
      · have hv : v = u - e₂ := eq_sub_of_add_eq h2
        subst hv
        exact ⟨Or.inl hadj_e2.1.symm, Or.inr (sub_add_cancel u e₂)⟩

/-- Key monotonicity property of single-site SSF replacement: if $w' = \mathrm{update}\ w\ u\ a$
is locally admissible on $\partial\{u\} \cup \{u\}$, then:
(1) no pattern $p \in F$ occurs in $w'$ at any $v$ whose translated support contains $u$, and
(2) any pattern $p \in F$ occurring in $w'$ at $v$ must already have occurred in $w$ at $v$
(Section 3, p. 8: "the change does not introduce any new bad words"). -/
theorem not_occursInAt_of_isLocallyAdmissible_neighbors_update
    {A : Type*} [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))}
    (hF : IsNearestNeighborForbiddenSet F) {u : ℤ × ℤ} {w : ℤ × ℤ → A} {a : A}
    (hadm : IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
      ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a))
    {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F) {v : ℤ × ℤ} :
    (∃ h ∈ p.support, v + h = u) → ¬ p.occursInAt (Function.update w u a) v := by
  intro hex
  exact hadm p hp v
    ((nearestNeighbor_support_subset_neighbors_union_singleton_iff hF hp u v).mpr hex)

theorem occursInAt_update_imp_occursInAt
    {A : Type*} [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))}
    (hF : IsNearestNeighborForbiddenSet F) {u : ℤ × ℤ} {w : ℤ × ℤ → A} {a : A}
    (hadm : IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
      ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (Function.update w u a))
    {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F) {v : ℤ × ℤ}
    (hocc : p.occursInAt (Function.update w u a) v) :
    p.occursInAt w v := by
  by_cases hex : ∃ h ∈ p.support, v + h = u
  · exact False.elim
      (not_occursInAt_of_isLocallyAdmissible_neighbors_update hF hadm hp hex hocc)
  · push Not at hex
    refine (Pattern.occursInAt_congr fun h hh => ?_).mp hocc
    exact Function.update_of_ne (hex h hh) a w

/-! ### 2. Penalty Function $f$, Birkhoff Sums $S_T$, and Maximizing Measures -/

/-- A configuration $\underline{x} \in \mathcal{A}^{\mathbb{Z}^2}$ has a forbidden pattern at the
origin if some $p \in F$ occurs in $\underline{x}$ at $\boldsymbol{0}$ (for a nearest-neighbor
forbidden set $F$, this is $x_{(0,0)} x_{(1,0)} \in F$ or $x_{(0,0)} x_{(0,1)} \in F$;
Section 1, p. 2). -/
def HasBadWordAtOrigin {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) : Prop :=
  ∃ p ∈ F, p.occursInAt x origin

theorem hasBadWordAtOrigin_def {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) :
    HasBadWordAtOrigin F x = (∃ p ∈ F, p.occursInAt x origin) := by rfl

@[simp] theorem hasBadWordAtOrigin_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    HasBadWordAtOrigin F x ↔ ∃ p ∈ F, p.occursInAt x origin := by rfl

theorem hasBadWordAtOrigin_shift_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} {u : ℤ × ℤ} :
    HasBadWordAtOrigin F (shift u x) ↔ ∃ p ∈ F, p.occursInAt x u := by
  simp only [HasBadWordAtOrigin, Pattern.occursInAt_shift, origin_eq_zero, add_zero]

/-- The **penalty function** $f : \mathcal{A}^{\mathbb{Z}^2} \to \mathbb{R}$ of a nearest-neighbor
SFT with forbidden set $F$, taking value $-1$ if a forbidden pattern occurs at the origin and $0$
otherwise (Section 1, p. 2). -/
def penaltyFn {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) : ℝ := by
  classical
  exact if HasBadWordAtOrigin F x then -1 else 0

theorem penaltyFn_eq_neg_one_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    penaltyFn F x = -1 ↔ HasBadWordAtOrigin F x := by
  classical
  simp [penaltyFn]

theorem penaltyFn_eq_zero_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    penaltyFn F x = 0 ↔ ¬ HasBadWordAtOrigin F x := by
  classical
  simp [penaltyFn]

theorem penaltyFn_nonpos {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) :
    penaltyFn F x ≤ 0 := by
  classical
  dsimp [penaltyFn]
  split_ifs <;> norm_num

theorem neg_one_le_penaltyFn {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) :
    -1 ≤ penaltyFn F x := by
  classical
  dsimp [penaltyFn]
  split_ifs <;> norm_num

theorem penaltyFn_eq_zero_or_neg_one {A : Type*} [Inhabited A]
    (F : Finset (Pattern A (ℤ × ℤ))) (x : ℤ × ℤ → A) :
    penaltyFn F x = 0 ∨ penaltyFn F x = -1 := by
  classical
  dsimp [penaltyFn]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The set $I = f^{-1}\{0\}$ of configurations without a bad word at the origin
(Section 3, p. 4). -/
def goodSet {A : Type*} [Inhabited A] (F : Finset (Pattern A (ℤ × ℤ))) : Set (ℤ × ℤ → A) :=
  penaltyFn F ⁻¹' {0}

theorem goodSet_def {A : Type*} [Inhabited A] (F : Finset (Pattern A (ℤ × ℤ))) :
    goodSet F = penaltyFn F ⁻¹' {0} := by rfl

@[simp] theorem mem_goodSet_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    x ∈ goodSet F ↔ penaltyFn F x = 0 := by rfl

theorem mem_compl_goodSet_iff {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    x ∈ (goodSet F)ᶜ ↔ penaltyFn F x = -1 := by
  rw [Set.mem_compl_iff, mem_goodSet_iff, penaltyFn_eq_zero_iff, penaltyFn_eq_neg_one_iff,
    Classical.not_not]

theorem mem_ofForbidden_iff_forall_penaltyFn_shift_eq_zero {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))} {x : ℤ × ℤ → A} :
    x ∈ Subshift.ofForbidden (F : Set (Pattern A (ℤ × ℤ))) ↔
      ∀ u : ℤ × ℤ, penaltyFn F (shift u x) = 0 := by
  simp only [Subshift.mem_ofForbidden_iff, Finset.mem_coe, penaltyFn_eq_zero_iff,
    hasBadWordAtOrigin_shift_iff, not_exists, not_and]
  exact ⟨fun h u p hp => h p hp u, fun h p hp u => h u p hp⟩

theorem penaltyFn_eq_of_eq_on_box_one {A : Type*} [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} (hF : IsNearestNeighborForbiddenSet F)
    {x y : ℤ × ℤ → A} (hxy : ∀ u ∈ box 1, x u = y u) :
    penaltyFn F x = penaltyFn F y := by
  classical
  have hiff : HasBadWordAtOrigin F x ↔ HasBadWordAtOrigin F y := by
    refine exists_congr fun p => and_congr_right fun hp => Pattern.occursInAt_congr fun k hk => ?_
    rw [origin_eq_zero, zero_add]
    apply hxy k
    rw [mem_box_iff]
    rcases hF p hp with hsupp | hsupp
    · rw [hsupp] at hk
      rcases mem_horizEdge_iff.mp hk with rfl | rfl <;> simp
    · rw [hsupp] at hk
      rcases mem_vertEdge_iff.mp hk with rfl | rfl <;> simp
  unfold penaltyFn
  simp only [hiff]

theorem lipschitzWith_penaltyFn {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))} (hF : IsNearestNeighborForbiddenSet F) :
    LipschitzWith 2 (penaltyFn F) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  by_cases hdist : shiftDist x y < (1 / 2 : ℝ) ^ (1 : ℕ)
  · have heq : penaltyFn F x = penaltyFn F y :=
      penaltyFn_eq_of_eq_on_box_one hF fun u hu =>
        apply_eq_of_shiftDist_lt hdist (mem_box_iff.mp hu)
    rw [heq, dist_self]
    positivity
  · push Not at hdist
    have hdiff : dist (penaltyFn F x) (penaltyFn F y) ≤ 1 := by
      rw [Real.dist_eq]
      rcases penaltyFn_eq_zero_or_neg_one F x with hx | hx <;>
        rcases penaltyFn_eq_zero_or_neg_one F y with hy | hy <;>
        simp [hx, hy]
    calc dist (penaltyFn F x) (penaltyFn F y)
        ≤ 1 := hdiff
      _ = (2 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ≥0) * dist x y := by
          rw [dist_fullShift_eq_shiftDist]
          push_cast
          exact mul_le_mul_of_nonneg_left hdist (by positivity)

theorem continuous_penaltyFn {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} (hF : IsNearestNeighborForbiddenSet F) :
    Continuous (penaltyFn F) :=
  (lipschitzWith_penaltyFn hF).continuous

/-- The **Birkhoff sum** $S_T \varphi(\underline{x}) = \sum_{\boldsymbol{u} \in T}
\varphi(\sigma^{\boldsymbol{u}}\underline{x})$ over a finite subset $T \subset \mathbb{Z}^2$
(Section 2, p. 4). -/
def birkhoffSum {A : Type*} (T : Finset (ℤ × ℤ)) (φ : (ℤ × ℤ → A) → ℝ)
    (x : ℤ × ℤ → A) : ℝ :=
  ∑ u ∈ T, φ (shift u x)

theorem birkhoffSum_def {A : Type*} (T : Finset (ℤ × ℤ)) (φ : (ℤ × ℤ → A) → ℝ)
    (x : ℤ × ℤ → A) :
    birkhoffSum T φ x = ∑ u ∈ T, φ (shift u x) := by rfl

@[simp] theorem birkhoffSum_apply {A : Type*} (T : Finset (ℤ × ℤ)) (φ : (ℤ × ℤ → A) → ℝ)
    (x : ℤ × ℤ → A) :
    birkhoffSum T φ x = ∑ u ∈ T, φ (shift u x) := by rfl

theorem birkhoffSum_empty {A : Type*} (φ : (ℤ × ℤ → A) → ℝ) (x : ℤ × ℤ → A) :
    birkhoffSum ∅ φ x = 0 := by
  simp [birkhoffSum]

theorem birkhoffSum_singleton {A : Type*} (u : ℤ × ℤ) (φ : (ℤ × ℤ → A) → ℝ)
    (x : ℤ × ℤ → A) :
    birkhoffSum {u} φ x = φ (shift u x) := by
  simp [birkhoffSum]

theorem birkhoffSum_union {A : Type*} {S T : Finset (ℤ × ℤ)} (hST : Disjoint S T)
    (φ : (ℤ × ℤ → A) → ℝ) (x : ℤ × ℤ → A) :
    birkhoffSum (S ∪ T) φ x = birkhoffSum S φ x + birkhoffSum T φ x :=
  Finset.sum_union hST

theorem birkhoffSum_biUnion {A ι : Type*} {s : Finset ι} {t : ι → Finset (ℤ × ℤ)}
    (hs : (s : Set ι).PairwiseDisjoint t) (φ : (ℤ × ℤ → A) → ℝ) (x : ℤ × ℤ → A) :
    birkhoffSum (s.biUnion t) φ x = ∑ i ∈ s, birkhoffSum (t i) φ x :=
  Finset.sum_biUnion hs

theorem birkhoffSum_sub {A : Type*} (T : Finset (ℤ × ℤ)) (φ : (ℤ × ℤ → A) → ℝ)
    (x y : ℤ × ℤ → A) :
    birkhoffSum T φ x - birkhoffSum T φ y = ∑ u ∈ T, (φ (shift u x) - φ (shift u y)) := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

/-! ### 3. Lipschitz Norm, Shift-Invariant Measures, and Maximizing Measures -/

/-- The supremum norm $\|h\|_\infty = \sup_{x} |h(x)|$ of a real-valued function. -/
def supNorm {α : Type*} (h : α → ℝ) : ℝ :=
  sSup (Set.range fun x : α => |h x|)

theorem supNorm_def {α : Type*} (h : α → ℝ) :
    supNorm h = sSup (Set.range fun x : α => |h x|) := by rfl

/-- The Lipschitz seminorm $\mathrm{Lip}(h) = \sup_{x \neq y} \frac{|h(x) - h(y)|}{d(x, y)}$. -/
def lipSeminorm {α : Type*} [PseudoMetricSpace α] (h : α → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : α, x ≠ y ∧ r = |h x - h y| / dist x y}

theorem lipSeminorm_def {α : Type*} [PseudoMetricSpace α] (h : α → ℝ) :
    lipSeminorm h = sSup {r : ℝ | ∃ x y : α, x ≠ y ∧ r = |h x - h y| / dist x y} := by rfl

/-- The **Lipschitz norm** $\|h\|_{\mathrm{Lip}} = \|h\|_\infty + \mathrm{Lip}(h)$
(Section 1, Theorem 1; Section 3, Lemma 3.1). -/
def lipNorm {α : Type*} [PseudoMetricSpace α] (h : α → ℝ) : ℝ :=
  supNorm h + lipSeminorm h

theorem lipNorm_def {α : Type*} [PseudoMetricSpace α] (h : α → ℝ) :
    lipNorm h = supNorm h + lipSeminorm h := by rfl

/-- Predicate that a function $h : \alpha \to \mathbb{R}$ is Lipschitz continuous. -/
def IsLipschitz {α : Type*} [PseudoMetricSpace α] (h : α → ℝ) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K h

theorem isLipschitz_def {α : Type*} [PseudoMetricSpace α] (h : α → ℝ) :
    IsLipschitz h = (∃ K : ℝ≥0, LipschitzWith K h) := by rfl

@[simp] theorem isLipschitz_iff {α : Type*} [PseudoMetricSpace α] {h : α → ℝ} :
    IsLipschitz h ↔ ∃ K : ℝ≥0, LipschitzWith K h := by rfl

theorem IsLipschitz.continuous {α : Type*} [PseudoMetricSpace α] {h : α → ℝ}
    (hh : IsLipschitz h) : Continuous h := by
  rcases hh with ⟨K, hK⟩
  exact hK.continuous

theorem IsLipschitz.sub {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ}
    (hf : IsLipschitz f) (hg : IsLipschitz g) : IsLipschitz (f - g) := by
  rcases hf with ⟨Kf, hKf⟩
  rcases hg with ⟨Kg, hKg⟩
  refine ⟨Kf + Kg, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  calc dist ((f - g) x) ((f - g) y)
      = |(f x - f y) - (g x - g y)| := by
        rw [Real.dist_eq]
        dsimp
        ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_sub _ _
    _ = dist (f x) (f y) + dist (g x) (g y) := by simp [Real.dist_eq]
    _ ≤ Kf * dist x y + Kg * dist x y :=
        add_le_add (lipschitzWith_iff_dist_le_mul.mp hKf x y)
          (lipschitzWith_iff_dist_le_mul.mp hKg x y)
    _ = ↑(Kf + Kg) * dist x y := by push_cast; ring

theorem isLipschitz_penaltyFn {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    {F : Finset (Pattern A (ℤ × ℤ))} (hF : IsNearestNeighborForbiddenSet F) :
    IsLipschitz (penaltyFn F) :=
  ⟨2, lipschitzWith_penaltyFn hF⟩

theorem bddAbove_range_abs_of_continuous {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {h : α → ℝ} (hh : Continuous h) :
    BddAbove (Set.range fun x : α => |h x|) :=
  (isCompact_range hh.abs).bddAbove

theorem abs_le_supNorm {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {h : α → ℝ} (hh : Continuous h) (x : α) :
    |h x| ≤ supNorm h :=
  le_csSup (bddAbove_range_abs_of_continuous hh) ⟨x, rfl⟩

theorem supNorm_nonneg {α : Type*} [TopologicalSpace α] [CompactSpace α] [Nonempty α]
    {h : α → ℝ} (hh : Continuous h) :
    0 ≤ supNorm h := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact (abs_nonneg (h x₀)).trans (abs_le_supNorm hh x₀)

theorem bddAbove_lipQuotients {α : Type*} [MetricSpace α]
    {h : α → ℝ} (hh : IsLipschitz h) :
    BddAbove {r : ℝ | ∃ x y : α, x ≠ y ∧ r = |h x - h y| / dist x y} := by
  rcases hh with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  rw [div_le_iff₀ (dist_pos.mpr hxy), ← Real.dist_eq]
  exact lipschitzWith_iff_dist_le_mul.mp hK x y

theorem lipSeminorm_nonneg {α : Type*} [MetricSpace α] (h : α → ℝ) :
    0 ≤ lipSeminorm h := by
  unfold lipSeminorm
  by_cases hbdd : BddAbove {r : ℝ | ∃ x y : α, x ≠ y ∧ r = |h x - h y| / dist x y}
  · by_cases hne : {r : ℝ | ∃ x y : α, x ≠ y ∧ r = |h x - h y| / dist x y}.Nonempty
    · rcases hne with ⟨r, x, y, hxy, rfl⟩
      exact (div_nonneg (abs_nonneg _) dist_nonneg).trans
        (le_csSup hbdd ⟨x, y, hxy, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · rw [csSup_of_not_bddAbove hbdd, Real.sSup_empty]

theorem abs_sub_le_lipSeminorm_mul_dist {α : Type*} [MetricSpace α]
    {h : α → ℝ} (hh : IsLipschitz h) (x y : α) :
    |h x - h y| ≤ lipSeminorm h * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [← div_le_iff₀ (dist_pos.mpr hxy)]
    exact le_csSup (bddAbove_lipQuotients hh) ⟨x, y, hxy, rfl⟩

theorem abs_le_lipNorm {α : Type*} [MetricSpace α] [CompactSpace α]
    {h : α → ℝ} (hh : IsLipschitz h) (x : α) :
    |h x| ≤ lipNorm h := by
  calc |h x|
      ≤ supNorm h := abs_le_supNorm hh.continuous x
    _ ≤ supNorm h + lipSeminorm h := le_add_of_nonneg_right (lipSeminorm_nonneg h)

theorem abs_sub_le_lipNorm_mul_dist {α : Type*} [MetricSpace α] [CompactSpace α] [Nonempty α]
    {h : α → ℝ} (hh : IsLipschitz h) (x y : α) :
    |h x - h y| ≤ lipNorm h * dist x y := by
  calc |h x - h y|
      ≤ lipSeminorm h * dist x y := abs_sub_le_lipSeminorm_mul_dist hh x y
    _ ≤ (supNorm h + lipSeminorm h) * dist x y :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (supNorm_nonneg hh.continuous)) dist_nonneg

/-- The space $\mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})$ of $\mathbb{Z}^2$-shift-invariant
Borel probability measures on $\mathcal{A}^{\mathbb{Z}^2}$ (Section 1, p. 1). -/
def shiftInvariantMeasures (A : Type*) [MeasurableSpace A] :
    Set (ProbabilityMeasure (ℤ × ℤ → A)) :=
  {μ : ProbabilityMeasure (ℤ × ℤ → A) | ∀ u : ℤ × ℤ,
    MeasurePreserving (shift u) (μ : Measure (ℤ × ℤ → A)) (μ : Measure (ℤ × ℤ → A))}

theorem shiftInvariantMeasures_def (A : Type*) [MeasurableSpace A] :
    shiftInvariantMeasures A =
      {μ : ProbabilityMeasure (ℤ × ℤ → A) | ∀ u : ℤ × ℤ,
        MeasurePreserving (shift u) (μ : Measure (ℤ × ℤ → A))
          (μ : Measure (ℤ × ℤ → A))} := by
  rfl

@[simp] theorem mem_shiftInvariantMeasures_iff {A : Type*} [MeasurableSpace A]
    {μ : ProbabilityMeasure (ℤ × ℤ → A)} :
    μ ∈ shiftInvariantMeasures A ↔
      ∀ u : ℤ × ℤ,
        MeasurePreserving (shift u) (μ : Measure (ℤ × ℤ → A))
          (μ : Measure (ℤ × ℤ → A)) := by
  rfl

theorem shiftInvariantMeasures_eq_iInter (A : Type*) [MeasurableSpace A] :
    shiftInvariantMeasures A = ⋂ u : ℤ × ℤ, Dynamics.invariantProbMeasures (shift u) := by
  ext μ
  simp [shiftInvariantMeasures, Dynamics.mem_invariantProbMeasures_iff]

/-- The **maximum ergodic average**
$\beta(\varphi) = \sup_{\mu \in \mathcal{M}_\sigma(\mathcal{A}^{\mathbb{Z}^2})}
\int \varphi \, d\mu$ (Section 1, p. 1). -/
def maxErgodicAvg {A : Type*} [MeasurableSpace A] (φ : (ℤ × ℤ → A) → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure (ℤ × ℤ → A) =>
    ∫ x, φ x ∂(μ : Measure (ℤ × ℤ → A))) '' shiftInvariantMeasures A)

theorem maxErgodicAvg_def {A : Type*} [MeasurableSpace A] (φ : (ℤ × ℤ → A) → ℝ) :
    maxErgodicAvg φ =
      sSup ((fun μ : ProbabilityMeasure (ℤ × ℤ → A) =>
        ∫ x, φ x ∂(μ : Measure (ℤ × ℤ → A))) '' shiftInvariantMeasures A) := by rfl

/-- The set $\mathcal{M}_{\mathrm{max}}(\varphi)$ of **maximizing measures** for $\varphi$,
consisting of shift-invariant Borel probability measures attaining $\beta(\varphi)$
(Section 1, p. 1). -/
def maximizingMeasures {A : Type*} [MeasurableSpace A] (φ : (ℤ × ℤ → A) → ℝ) :
    Set (ProbabilityMeasure (ℤ × ℤ → A)) :=
  {μ ∈ shiftInvariantMeasures A |
    ∫ x, φ x ∂(μ : Measure (ℤ × ℤ → A)) = maxErgodicAvg φ}

theorem maximizingMeasures_def {A : Type*} [MeasurableSpace A] (φ : (ℤ × ℤ → A) → ℝ) :
    maximizingMeasures φ =
      {μ ∈ shiftInvariantMeasures A |
        ∫ x, φ x ∂(μ : Measure (ℤ × ℤ → A)) = maxErgodicAvg φ} := by rfl

@[simp] theorem mem_maximizingMeasures_iff {A : Type*} [MeasurableSpace A]
    {φ : (ℤ × ℤ → A) → ℝ} {μ : ProbabilityMeasure (ℤ × ℤ → A)} :
    μ ∈ maximizingMeasures φ ↔
      μ ∈ shiftInvariantMeasures A ∧
        ∫ x, φ x ∂(μ : Measure (ℤ × ℤ → A)) = maxErgodicAvg φ := by rfl

end Papers.arxiv_2503_06958
