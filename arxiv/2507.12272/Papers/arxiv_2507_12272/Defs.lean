module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Hyperspace.Vietoris
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic

/-!
# Core Definitions for Orbit Sets, Transitivity, and Sensitivity of Upper Semicontinuous Maps

This module defines the paper-specific continuum-theoretic notions (`IsDendrite`, `IsAposyndetic`,
`jonesT`, `IsJonesTIdempotentOnClosed`) on top of canonical `PaperLib` carriers
(`TopologicalSpace.IsContinuum`, `TopologicalSpace.IsSimpleClosedCurve`,
`TopologicalSpace.IsDecomposable`, `TopologicalSpace.IsIndecomposable`, `Metric.IsArcLike`,
`TopologicalSpace.NonemptyCompacts`, `TopologicalSpace.IsTopologicallyHomogeneous`), together with
set-valued map composition and iteration, orbit sets and finite orbit truncations, transitivity and
dense-orbit properties, and strong/Hausdorff/weak/Li--Yorke sensitivity notions from Sections 2, 3,
5, and 6 of `arXiv:2507.12272`.

## Main declarations

- Continuum notions: `jonesT`, `IsDendrite`, `IsAposyndetic`, `IsJonesTIdempotentOnClosed`.
- Set-valued dynamics: `setImage`, `setMapComp`, `setMapIter`, `setGraph`, `orbitSet`,
  `orbitSetTrunc`, `IsVietorisContinuous`.
- Transitivity and dense orbits: `IsSingleTransitive`, `HasSingleDenseOrbit`,
  `IsSingleDenseMinimal`, `IsSetTransitive`, `HasSetDenseOrbit`, `HasSetWeakDenseOrbit`,
  `IsSetDenseMinimal`, `IsSetWeakDenseMinimal`.
- Sensitivity: `metricThickening`, `IsDevaneySensitive`, `IsStronglySensitive`,
  `IsSetSensitive`, `IsWeaklySensitive`, `IsLiYorkeSensitive`.

## Source correspondence

- `arXiv:2507.12272`, Section 2 (`\label{Def}`, `\label{defT}`), Section 3 (`\label{Orbits}`,
  `\label{eq00}`, `\label{rem001}`), Section 5 (`\label{DensOrbTrans}`), and Section 6
  (`\label{Sensitive}`).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section ContinuumSubsetNotions

variable {X : Type*} [TopologicalSpace X]

/-- Jones' set function $\mathcal{T}(A)$ on a topological space `X`, consisting of all points
$x \in X$ not admitting a subcontinuum $W \subseteq X \setminus A$ with $x \in \mathrm{Int}(W)$. -/
def jonesT (A : Set X) : Set X :=
  {x : X | ∀ W : Set X, TopologicalSpace.IsContinuum W → x ∈ interior W →
    (W ∩ A).Nonempty}

lemma jonesT_def (A : Set X) :
    jonesT A = {x : X | ∀ W : Set X, TopologicalSpace.IsContinuum W → x ∈ interior W →
      (W ∩ A).Nonempty} := by rfl

@[simp, grind =]
lemma mem_jonesT_iff {A : Set X} {x : X} :
    x ∈ jonesT A ↔ ∀ W : Set X, TopologicalSpace.IsContinuum W → x ∈ interior W →
      (W ∩ A).Nonempty := by exact Iff.rfl

end ContinuumSubsetNotions

section ContinuumSpaceNotions

/-- A topological space `X` is a *dendrite* if it is a locally connected continuum containing no
simple closed curves. -/
def IsDendrite (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
    ∀ C : Set X, ¬ TopologicalSpace.IsSimpleClosedCurve C

lemma isDendrite_def (X : Type*) [TopologicalSpace X] :
    IsDendrite X = (CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      ∀ C : Set X, ¬ TopologicalSpace.IsSimpleClosedCurve C) := by rfl

@[simp, grind =]
lemma isDendrite_iff {X : Type*} [TopologicalSpace X] :
    IsDendrite X ↔ CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      ∀ C : Set X, ¬ TopologicalSpace.IsSimpleClosedCurve C := by exact Iff.rfl

/-- A continuum `X` is *aposyndetic* if for every $p \neq q$ in $X$ there exists a subcontinuum
$W \subseteq X$ with $p \in \mathrm{Int}(W)$ and $q \notin W$. -/
def IsAposyndetic (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧
    ∀ p q : X, q ≠ p → ∃ W : Set X,
      TopologicalSpace.IsContinuum W ∧ p ∈ interior W ∧ q ∉ W

lemma isAposyndetic_def (X : Type*) [TopologicalSpace X] :
    IsAposyndetic X = (CompactSpace X ∧ ConnectedSpace X ∧
      ∀ p q : X, q ≠ p → ∃ W : Set X,
        TopologicalSpace.IsContinuum W ∧ p ∈ interior W ∧ q ∉ W) := by rfl

@[simp, grind =]
lemma isAposyndetic_iff {X : Type*} [TopologicalSpace X] :
    IsAposyndetic X ↔ CompactSpace X ∧ ConnectedSpace X ∧
      ∀ p q : X, q ≠ p → ∃ W : Set X,
        TopologicalSpace.IsContinuum W ∧ p ∈ interior W ∧ q ∉ W := by exact Iff.rfl

/-- Jones' set function $\mathcal{T}$ on `X` is *idempotent on closed sets* if
$\mathcal{T}(\mathcal{T}(A)) = \mathcal{T}(A)$ for every closed $A \subseteq X$. -/
def IsJonesTIdempotentOnClosed (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsClosed A → jonesT (jonesT A) = jonesT A

lemma isJonesTIdempotentOnClosed_def (X : Type*) [TopologicalSpace X] :
    IsJonesTIdempotentOnClosed X = ∀ A : Set X, IsClosed A → jonesT (jonesT A) = jonesT A := by
  rfl

@[simp, grind =]
lemma isJonesTIdempotentOnClosed_iff {X : Type*} [TopologicalSpace X] :
    IsJonesTIdempotentOnClosed X ↔ ∀ A : Set X, IsClosed A → jonesT (jonesT A) = jonesT A := by
  exact Iff.rfl

end ContinuumSpaceNotions

section SetValuedDynamics

variable {X : Type*}

/-- The image of a subset `A` under a set-valued map `F : X → Set X`. -/
def setImage (F : X → Set X) (A : Set X) : Set X :=
  ⋃ x ∈ A, F x

lemma setImage_def (F : X → Set X) (A : Set X) :
    setImage F A = ⋃ x ∈ A, F x := by rfl

@[simp, grind =]
lemma mem_setImage_iff {F : X → Set X} {A : Set X} {y : X} :
    y ∈ setImage F A ↔ ∃ x ∈ A, y ∈ F x := by
  simp [setImage]

/-- Composition `(G ∘ F)(x) = G(F(x))` of two set-valued maps. -/
def setMapComp (G F : X → Set X) (x : X) : Set X :=
  setImage G (F x)

lemma setMapComp_def (G F : X → Set X) :
    setMapComp G F = fun x ↦ setImage G (F x) := by rfl

@[simp, grind =]
lemma mem_setMapComp_iff {G F : X → Set X} {x z : X} :
    z ∈ setMapComp G F x ↔ ∃ y ∈ F x, z ∈ G y := by
  simp [setMapComp]

/-- Forward iterates `F^n` of a compact-valued correspondence `F : X → NonemptyCompacts X`,
indexed so that `setMapIter F 0 x = {x}` and `setMapIter F (n + 1) = F ∘ F^n`. -/
def setMapIter [TopologicalSpace X] (F : X → TopologicalSpace.NonemptyCompacts X) :
    ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => setImage (fun y ↦ (F y : Set X)) (setMapIter F n x)

@[simp, grind =]
lemma setMapIter_zero [TopologicalSpace X] (F : X → TopologicalSpace.NonemptyCompacts X) (x : X) :
    setMapIter F 0 x = {x} := by rfl

@[simp, grind =]
lemma setMapIter_succ [TopologicalSpace X] (F : X → TopologicalSpace.NonemptyCompacts X)
    (n : ℕ) (x : X) :
    setMapIter F (n + 1) x = setImage (fun y ↦ (F y : Set X)) (setMapIter F n x) := by rfl

lemma setMapIter_one [TopologicalSpace X] (F : X → TopologicalSpace.NonemptyCompacts X) (x : X) :
    setMapIter F 1 x = (F x : Set X) := by
  ext y
  simp

/-- The graph $\mathrm{Gr}(F) = \{(x, y) \in X \times X : y \in F(x)\}$ of a set-valued map. -/
def setGraph (F : X → Set X) : Set (X × X) :=
  {p : X × X | p.2 ∈ F p.1}

lemma setGraph_def (F : X → Set X) :
    setGraph F = {p : X × X | p.2 ∈ F p.1} := by rfl

@[simp, grind =]
lemma mem_setGraph_iff {F : X → Set X} {p : X × X} :
    p ∈ setGraph F ↔ p.2 ∈ F p.1 := by exact Iff.rfl

/-- The orbit set $\mathcal{O}_F(z) = \{(x_n)_{n \in \mathbb{N}} \in X^{\mathbb{N}} :
x_0 = z \text{ and } x_{n+1} \in F(x_n)\}$ starting at `z`. -/
def orbitSet (F : X → Set X) (z : X) : Set (ℕ → X) :=
  {x : ℕ → X | x 0 = z ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n)}

lemma orbitSet_def (F : X → Set X) (z : X) :
    orbitSet F z = {x : ℕ → X | x 0 = z ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n)} := by rfl

@[simp, grind =]
lemma mem_orbitSet_iff {F : X → Set X} {z : X} {x : ℕ → X} :
    x ∈ orbitSet F z ↔ x 0 = z ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n) := by exact Iff.rfl

/-- The `n`-step truncated orbit set $\mathcal{O}_F(z)|_{[n+1]} = \{y \in X^{\mathbb{N}} :
y_0 = z \text{ and } y_{i+1} \in F(y_i) \text{ for all } i < n\}$. -/
def orbitSetTrunc (F : X → Set X) (z : X) (n : ℕ) : Set (ℕ → X) :=
  {y : ℕ → X | y 0 = z ∧ ∀ i : ℕ, i < n → y (i + 1) ∈ F (y i)}

lemma orbitSetTrunc_def (F : X → Set X) (z : X) (n : ℕ) :
    orbitSetTrunc F z n = {y : ℕ → X | y 0 = z ∧ ∀ i : ℕ, i < n → y (i + 1) ∈ F (y i)} := by
  rfl

@[simp, grind =]
lemma mem_orbitSetTrunc_iff {F : X → Set X} {z : X} {n : ℕ} {y : ℕ → X} :
    y ∈ orbitSetTrunc F z n ↔ y 0 = z ∧ ∀ i : ℕ, i < n → y (i + 1) ∈ F (y i) := by
  exact Iff.rfl

section Topological

variable [TopologicalSpace X]

/-- A set-valued function `F : X → Set X` is *Vietoris continuous* if it is both upper and lower
hemicontinuous. -/
def IsVietorisContinuous (F : X → Set X) : Prop :=
  UpperHemicontinuous F ∧ LowerHemicontinuous F

lemma isVietorisContinuous_def (F : X → Set X) :
    IsVietorisContinuous F = (UpperHemicontinuous F ∧ LowerHemicontinuous F) := by rfl

@[simp, grind =]
lemma isVietorisContinuous_iff {F : X → Set X} :
    IsVietorisContinuous F ↔ UpperHemicontinuous F ∧ LowerHemicontinuous F := by exact Iff.rfl

/-- A single-valued map `f : X → X` is *transitive* if for every pair of nonempty open subsets
`U, V` of `X`, there exist `z ∈ U` and `m ≥ 1` with `f^[m] z ∈ V`. -/
def IsSingleTransitive (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ z ∈ U, ∃ m : ℕ, 0 < m ∧ f^[m] z ∈ V

lemma isSingleTransitive_def (f : X → X) :
    IsSingleTransitive f = (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ z ∈ U, ∃ m : ℕ, 0 < m ∧ f^[m] z ∈ V) := by rfl

@[simp, grind =]
lemma isSingleTransitive_iff {f : X → X} :
    IsSingleTransitive f ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ z ∈ U, ∃ m : ℕ, 0 < m ∧ f^[m] z ∈ V := by exact Iff.rfl

/-- A point `p : X` has a *dense orbit* under `f : X → X` if `\{f^[n] p : n ∈ ℕ\}` is dense. -/
def HasSingleDenseOrbit (f : X → X) (p : X) : Prop :=
  Dense (Set.range fun n : ℕ ↦ f^[n] p)

lemma hasSingleDenseOrbit_def (f : X → X) (p : X) :
    HasSingleDenseOrbit f p = Dense (Set.range fun n : ℕ ↦ f^[n] p) := by rfl

@[simp, grind =]
lemma hasSingleDenseOrbit_iff {f : X → X} {p : X} :
    HasSingleDenseOrbit f p ↔ Dense (Set.range fun n : ℕ ↦ f^[n] p) := by exact Iff.rfl

/-- A single-valued map `f : X → X` is *dense minimal* if every point of `X` has a dense orbit. -/
def IsSingleDenseMinimal (f : X → X) : Prop :=
  ∀ x : X, HasSingleDenseOrbit f x

lemma isSingleDenseMinimal_def (f : X → X) :
    IsSingleDenseMinimal f = ∀ x : X, HasSingleDenseOrbit f x := by rfl

@[simp, grind =]
lemma isSingleDenseMinimal_iff {f : X → X} :
    IsSingleDenseMinimal f ↔ ∀ x : X, HasSingleDenseOrbit f x := by exact Iff.rfl

/-- A compact-valued map `F : X → NonemptyCompacts X` is *transitive* if for every pair of
nonempty open sets `U, V`, there exist `x ∈ U` and `k ≥ 1` with `F^k(x) ∩ V ≠ ∅`. -/
def IsSetTransitive (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ x ∈ U, ∃ k : ℕ, 0 < k ∧ (setMapIter F k x ∩ V).Nonempty

lemma isSetTransitive_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsSetTransitive F = (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ x ∈ U, ∃ k : ℕ, 0 < k ∧ (setMapIter F k x ∩ V).Nonempty) := by rfl

@[simp, grind =]
lemma isSetTransitive_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsSetTransitive F ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ x ∈ U, ∃ k : ℕ, 0 < k ∧ (setMapIter F k x ∩ V).Nonempty := by exact Iff.rfl

/-- A point `p : X` has a *dense orbit* under `F : X → NonemptyCompacts X` if there exists an
orbit `x ∈ orbitSet F p` whose range is dense in `X`. -/
def HasSetDenseOrbit (F : X → TopologicalSpace.NonemptyCompacts X) (p : X) : Prop :=
  ∃ x ∈ orbitSet (fun y ↦ (F y : Set X)) p, Dense (Set.range x)

lemma hasSetDenseOrbit_def (F : X → TopologicalSpace.NonemptyCompacts X) (p : X) :
    HasSetDenseOrbit F p =
      (∃ x ∈ orbitSet (fun y ↦ (F y : Set X)) p, Dense (Set.range x)) := by rfl

@[simp, grind =]
lemma hasSetDenseOrbit_iff {F : X → TopologicalSpace.NonemptyCompacts X} {p : X} :
    HasSetDenseOrbit F p ↔
      ∃ x ∈ orbitSet (fun y ↦ (F y : Set X)) p, Dense (Set.range x) := by exact Iff.rfl

/-- A point `p : X` has a *weak dense orbit* under `F : X → NonemptyCompacts X` if for every
nonempty open set `U` there exists `k ≥ 1` with `F^k(p) ∩ U ≠ ∅`. -/
def HasSetWeakDenseOrbit (F : X → TopologicalSpace.NonemptyCompacts X) (p : X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ k : ℕ, 0 < k ∧ (setMapIter F k p ∩ U).Nonempty

lemma hasSetWeakDenseOrbit_def (F : X → TopologicalSpace.NonemptyCompacts X) (p : X) :
    HasSetWeakDenseOrbit F p =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ k : ℕ, 0 < k ∧ (setMapIter F k p ∩ U).Nonempty) :=
  by rfl

@[simp, grind =]
lemma hasSetWeakDenseOrbit_iff {F : X → TopologicalSpace.NonemptyCompacts X} {p : X} :
    HasSetWeakDenseOrbit F p ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ k : ℕ, 0 < k ∧ (setMapIter F k p ∩ U).Nonempty :=
  by exact Iff.rfl

/-- `F` is *dense minimal* if every point of `X` has a dense orbit under `F`. -/
def IsSetDenseMinimal (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∀ x : X, HasSetDenseOrbit F x

lemma isSetDenseMinimal_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsSetDenseMinimal F = ∀ x : X, HasSetDenseOrbit F x := by rfl

@[simp, grind =]
lemma isSetDenseMinimal_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsSetDenseMinimal F ↔ ∀ x : X, HasSetDenseOrbit F x := by exact Iff.rfl

/-- `F` is *weak dense minimal* if every point of `X` has a weak dense orbit under `F`. -/
def IsSetWeakDenseMinimal (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∀ x : X, HasSetWeakDenseOrbit F x

lemma isSetWeakDenseMinimal_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsSetWeakDenseMinimal F = ∀ x : X, HasSetWeakDenseOrbit F x := by rfl

@[simp, grind =]
lemma isSetWeakDenseMinimal_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsSetWeakDenseMinimal F ↔ ∀ x : X, HasSetWeakDenseOrbit F x := by exact Iff.rfl

end Topological

end SetValuedDynamics

section SensitivityNotions

variable {X : Type*} [PseudoMetricSpace X]

/-- Open `r`-neighborhood $\mathcal{V}_r(A) = \{x \in X : \exists a \in A, d(x, a) < r\}$. -/
def metricThickening (A : Set X) (r : ℝ) : Set X :=
  {x : X | ∃ a ∈ A, dist x a < r}

lemma metricThickening_def (A : Set X) (r : ℝ) :
    metricThickening A r = {x : X | ∃ a ∈ A, dist x a < r} := by rfl

@[simp, grind =]
lemma mem_metricThickening_iff {A : Set X} {r : ℝ} {x : X} :
    x ∈ metricThickening A r ↔ ∃ a ∈ A, dist x a < r := by exact Iff.rfl

/-- A map `f : X → X` is *sensitive in the sense of Devaney* if there exists $\varepsilon > 0$
such that for every $x \in X$ and $\delta > 0$ there exist $y \in \mathcal{V}_\delta(x)$ and
$m \ge 1$ with $d(f^m(x), f^m(y)) \ge \varepsilon$. -/
def IsDevaneySensitive (f : X → X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧ ε ≤ dist (f^[m] x) (f^[m] y)

lemma isDevaneySensitive_def (f : X → X) :
    IsDevaneySensitive f = (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧ ε ≤ dist (f^[m] x) (f^[m] y)) := by rfl

@[simp, grind =]
lemma isDevaneySensitive_iff {f : X → X} :
    IsDevaneySensitive f ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧ ε ≤ dist (f^[m] x) (f^[m] y) := by exact Iff.rfl

/-- `F : X → NonemptyCompacts X` is *strongly sensitive* if there exists $\varepsilon > 0$ such
that for every $x \in X$ and $\delta > 0$ there exist $y \in \mathcal{V}_\delta(x)$ and $m \ge 1$
with $F^m(y) \nsubseteq \mathcal{V}_\varepsilon(F^m(x))$. -/
def IsStronglySensitive (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧
      ¬ (setMapIter F m y ⊆ metricThickening (setMapIter F m x) ε)

lemma isStronglySensitive_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsStronglySensitive F = (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧
        ¬ (setMapIter F m y ⊆ metricThickening (setMapIter F m x) ε)) := by rfl

@[simp, grind =]
lemma isStronglySensitive_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsStronglySensitive F ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧
        ¬ (setMapIter F m y ⊆ metricThickening (setMapIter F m x) ε) := by exact Iff.rfl

/-- `F : X → NonemptyCompacts X` is *sensitive* if there exists $\varepsilon > 0$ such that for
every $x \in X$ and $\delta > 0$ there exist $y \in \mathcal{V}_\delta(x)$ and $m \ge 1$ with
$\mathcal{H}(F^m(x), F^m(y)) \ge \varepsilon$. -/
def IsSetSensitive (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧
      ε ≤ Metric.hausdorffDist (setMapIter F m x) (setMapIter F m y)

lemma isSetSensitive_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsSetSensitive F = (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧
        ε ≤ Metric.hausdorffDist (setMapIter F m x) (setMapIter F m y)) := by rfl

@[simp, grind =]
lemma isSetSensitive_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsSetSensitive F ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ, ∃ m : ℕ, 0 < m ∧
        ε ≤ Metric.hausdorffDist (setMapIter F m x) (setMapIter F m y) := by exact Iff.rfl

/-- `F : X → NonemptyCompacts X` is *weakly sensitive* if there exists $\varepsilon > 0$ such
that for every $x \in X$ and $\delta > 0$ there exist $y \in \mathcal{V}_\delta(x)$,
$\overline{x} \in \mathcal{O}_F(x)$, $\overline{y} \in \mathcal{O}_F(y)$, and $m \in \mathbb{N}$
with $d(\overline{x}_m, \overline{y}_m) \ge \varepsilon$. -/
def IsWeaklySensitive (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ y ∈ Metric.ball x δ,
      ∃ ox ∈ orbitSet (fun z ↦ (F z : Set X)) x,
      ∃ oy ∈ orbitSet (fun z ↦ (F z : Set X)) y,
      ∃ m : ℕ, ε ≤ dist (ox m) (oy m)

lemma isWeaklySensitive_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsWeaklySensitive F = (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ,
        ∃ ox ∈ orbitSet (fun z ↦ (F z : Set X)) x,
        ∃ oy ∈ orbitSet (fun z ↦ (F z : Set X)) y,
        ∃ m : ℕ, ε ≤ dist (ox m) (oy m)) := by rfl

@[simp, grind =]
lemma isWeaklySensitive_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsWeaklySensitive F ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ,
        ∃ ox ∈ orbitSet (fun z ↦ (F z : Set X)) x,
        ∃ oy ∈ orbitSet (fun z ↦ (F z : Set X)) y,
        ∃ m : ℕ, ε ≤ dist (ox m) (oy m) := by exact Iff.rfl

/-- `F : X → NonemptyCompacts X` is *Li--Yorke sensitive* if there exists $\varepsilon > 0$ such
that for every $x \in X$ and $\delta > 0$ there exists $y \in \mathcal{V}_\delta(x)$ with
$\liminf_{n \to \infty} \mathcal{H}(F^n(x), F^n(y)) = 0$ and
$\limsup_{n \to \infty} \mathcal{H}(F^n(x), F^n(y)) > \varepsilon$. -/
def IsLiYorkeSensitive (F : X → TopologicalSpace.NonemptyCompacts X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
    ∃ y ∈ Metric.ball x δ,
      liminf (fun n : ℕ ↦ Metric.hausdorffDist
        (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)) atTop = 0 ∧
      ε < limsup (fun n : ℕ ↦ Metric.hausdorffDist
        (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)) atTop

lemma isLiYorkeSensitive_def (F : X → TopologicalSpace.NonemptyCompacts X) :
    IsLiYorkeSensitive F = (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ,
        liminf (fun n : ℕ ↦ Metric.hausdorffDist
          (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)) atTop = 0 ∧
        ε < limsup (fun n : ℕ ↦ Metric.hausdorffDist
          (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)) atTop) := by rfl

@[simp, grind =]
lemma isLiYorkeSensitive_iff {F : X → TopologicalSpace.NonemptyCompacts X} :
    IsLiYorkeSensitive F ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ Metric.ball x δ,
        liminf (fun n : ℕ ↦ Metric.hausdorffDist
          (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)) atTop = 0 ∧
        ε < limsup (fun n : ℕ ↦ Metric.hausdorffDist
          (setMapIter F (n + 1) x) (setMapIter F (n + 1) y)) atTop := by exact Iff.rfl

end SensitivityNotions

end Papers.arxiv_2507_12272
