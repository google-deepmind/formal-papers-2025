module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.IntPathwidth
public import PaperLib.Combinatorics.WeightedGraph.QuasiIsometry
public import PaperLib.Combinatorics.SimpleGraph.TreeQuasiIsometry
public import Mathlib.Data.Int.Interval

/-!
# Shared Definitions for "Asymptotic structure. II. Path-width and additive quasi-isometry"

This module defines the paper-specific predicates and bundled structures reused across the
formalization of Tung Nguyen, Alex Scott, and Paul Seymour (*Asymptotic structure. II. Path-width
and additive quasi-isometry*, `arXiv:2509.09031v3`), built strictly on canonical `Mathlib` and
`PaperLib` carriers (`SimpleGraph.IsLineDecomposition`, `SimpleGraph.IsNatGraphQuasiIsometry`,
`SimpleGraph.IsWeightedGraphQuasiIsometry`, `SimpleGraph.edistWeight`, `SimpleGraph.vertexSetEdist`,
`SimpleGraph.Walk.natWeight`):

1. **Integer intervals and cofinal subsets (`IsIntInterval`, `IsIntCofinal`)**:
   convex subsets of `ℤ` and subsets agreeing with `I` on existence and value of minimum and
   maximum elements.
2. **Integer-indexed paths and geodesics (`IndexedPath`, `IsIndexedGeodesic`,
   `IsWeightedPathGeodesic`, `HasWeightSizeLe`)**:
   geodesic paths in `G` and `w`-geodesic paths in `(H, w)` indexed by `I : Set ℤ`, together with
   bounded edge-weight size (`∀ e ∈ H.edgeSet, w e ≤ W`).
3. **Hereditary classes and additive bounders (`IsHereditaryClass`, `IsAdditiveBounder`)**:
   section 3 abstraction for induction on line-width (`usegeo`, `halfinduct`).
4. **Linear-order intervals and border/pervasive notions (`bagInterval`, `IsOrderInterval`,
   `IsInitialInterval`, `IsFinalInterval`, `IsSouthernBorderVertex`, `IsUpfinal`, `IsDownfinal`,
   `IsUpPervasive`, `IsDownPervasive`, `IsUpperOpen`, `IsLowerOpen`)**:
   section 6 notions used to construct spanning quasi-geodesics on infinite line-decompositions.

## Main declarations

* `Papers.arxiv_2509_09031.IsIntInterval`, `Papers.arxiv_2509_09031.IsIntCofinal`
* `Papers.arxiv_2509_09031.IndexedPath`, `Papers.arxiv_2509_09031.IsIndexedGeodesic`
* `Papers.arxiv_2509_09031.IndexedPath.segmentWeight`,
  `Papers.arxiv_2509_09031.IsWeightedPathGeodesic`,
  `Papers.arxiv_2509_09031.HasWeightSizeLe`
* `Papers.arxiv_2509_09031.IsHereditaryClass`,
  `Papers.arxiv_2509_09031.IsAdditiveBounder`
* `Papers.arxiv_2509_09031.bagInterval`, `Papers.arxiv_2509_09031.IsOrderInterval`,
  `Papers.arxiv_2509_09031.IsInitialInterval`, `Papers.arxiv_2509_09031.IsFinalInterval`,
  `Papers.arxiv_2509_09031.IsSouthernBorderVertex`, `Papers.arxiv_2509_09031.IsUpfinal`,
  `Papers.arxiv_2509_09031.IsDownfinal`, `Papers.arxiv_2509_09031.IsUpPervasive`,
  `Papers.arxiv_2509_09031.IsDownPervasive`, `Papers.arxiv_2509_09031.IsUpperOpen`,
  `Papers.arxiv_2509_09031.IsLowerOpen`
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

universe u v

/-! ### 1. Integer intervals and cofinality (`as2.tex` Section 2) -/

/-- A subset `I : Set ℤ` is an *integer interval* if whenever `i < j < k` in `ℤ` with `i ∈ I`
and `k ∈ I`, we also have `j ∈ I` (`as2.tex:265-266`). -/
def IsIntInterval (I : Set ℤ) : Prop :=
  ∀ ⦃i j k : ℤ⦄, i ∈ I → k ∈ I → i < j → j < k → j ∈ I

/-- Unfolding identity for `IsIntInterval`. -/
lemma isIntInterval_def (I : Set ℤ) :
    IsIntInterval I = (∀ ⦃i j k : ℤ⦄, i ∈ I → k ∈ I → i < j → j < k → j ∈ I) := by rfl

/-- Characterization of `IsIntInterval`. -/
@[simp, grind =]
lemma isIntInterval_iff (I : Set ℤ) :
    IsIntInterval I ↔ ∀ ⦃i j k : ℤ⦄, i ∈ I → k ∈ I → i < j → j < k → j ∈ I := Iff.rfl

/-- Membership from non-strict bounds in an integer interval. -/
lemma IsIntInterval.mem_of_le {I : Set ℤ} (hI : IsIntInterval I) {i j k : ℤ}
    (hi : i ∈ I) (hk : k ∈ I) (hij : i ≤ j) (hjk : j ≤ k) : j ∈ I := by
  rcases eq_or_lt_of_le hij with rfl | h1
  · exact hi
  · rcases eq_or_lt_of_le hjk with rfl | h2
    · exact hk
    · exact hI hi hk h1 h2

/-- If `J ⊆ I` are nonempty sets of integers, `J` is *cofinal* with `I` if `J` has a minimum iff
`I` has a minimum (and they are equal), and `J` has a maximum iff `I` has a maximum (and they
are equal) (`as2.tex:289-291`). -/
def IsIntCofinal (J I : Set ℤ) : Prop :=
  J ⊆ I ∧ J.Nonempty ∧
    (∀ m : ℤ, IsLeast I m ↔ IsLeast J m) ∧
    (∀ M : ℤ, IsGreatest I M ↔ IsGreatest J M)

/-- Unfolding identity for `IsIntCofinal`. -/
lemma isIntCofinal_def (J I : Set ℤ) :
    IsIntCofinal J I = (J ⊆ I ∧ J.Nonempty ∧
      (∀ m : ℤ, IsLeast I m ↔ IsLeast J m) ∧
      (∀ M : ℤ, IsGreatest I M ↔ IsGreatest J M)) := by rfl

/-- Characterization of `IsIntCofinal`. -/
@[simp, grind =]
lemma isIntCofinal_iff (J I : Set ℤ) :
    IsIntCofinal J I ↔ J ⊆ I ∧ J.Nonempty ∧
      (∀ m : ℤ, IsLeast I m ↔ IsLeast J m) ∧
      (∀ M : ℤ, IsGreatest I M ↔ IsGreatest J M) := Iff.rfl

/-! ### 2. Integer-indexed paths, geodesics, and edge-weight bounds -/

/-- A (possibly finite, one-way infinite, or doubly infinite) path `p : I → V` indexed by an
integer interval `I : Set ℤ`, with distinct vertices mapped injectively along edges for
consecutive indices `i, i + 1 ∈ I`. -/
structure IndexedPath {V : Type*} (G : SimpleGraph V) (I : Set ℤ) : Type _ where
  /-- Vertex map on the indexing set `I`. -/
  vert : I → V
  /-- Vertices along the path are pairwise distinct. -/
  injective : Function.Injective vert
  /-- Consecutive indices in `I` are adjacent in `G`. -/
  adj_succ : ∀ ⦃i : ℤ⦄ (hi : i ∈ I) (hi1 : i + 1 ∈ I),
    G.Adj (vert ⟨i, hi⟩) (vert ⟨i + 1, hi1⟩)

scoped[Papers.arxiv_2509_09031] attribute [simp] IndexedPath.injective IndexedPath.adj_succ

/-- Extensionality for `IndexedPath`. -/
@[ext]
lemma IndexedPath.ext {V : Type*} {G : SimpleGraph V} {I : Set ℤ}
    {P₁ P₂ : IndexedPath G I} (h : ∀ i : I, P₁.vert i = P₂.vert i) : P₁ = P₂ := by
  rcases P₁ with ⟨v₁, hinj₁, hadj₁⟩
  rcases P₂ with ⟨v₂, hinj₂, hadj₂⟩
  have hfun : v₁ = v₂ := funext h
  subst hfun
  rfl

/-- An integer-indexed path `P : IndexedPath G I` is an unweighted *geodesic* if `I` is an
integer interval and `G.edist (P.vert i) (P.vert j) = Int.natAbs (j - i)` for all `i, j ∈ I`
(`as2.tex:260-262`). -/
def IsIndexedGeodesic {V : Type*} {G : SimpleGraph V} {I : Set ℤ}
    (P : IndexedPath G I) : Prop :=
  IsIntInterval I ∧ ∀ i j : I, G.edist (P.vert i) (P.vert j) = (Int.natAbs (j.1 - i.1) : ℕ∞)

/-- Unfolding identity for `IsIndexedGeodesic`. -/
lemma isIndexedGeodesic_def {V : Type*} {G : SimpleGraph V} {I : Set ℤ}
    (P : IndexedPath G I) :
    IsIndexedGeodesic P = (IsIntInterval I ∧
      ∀ i j : I, G.edist (P.vert i) (P.vert j) = (Int.natAbs (j.1 - i.1) : ℕ∞)) := by rfl

/-- Characterization of `IsIndexedGeodesic`. -/
@[simp, grind =]
lemma isIndexedGeodesic_iff {V : Type*} {G : SimpleGraph V} {I : Set ℤ}
    {P : IndexedPath G I} :
    IsIndexedGeodesic P ↔ IsIntInterval I ∧
      ∀ i j : I, G.edist (P.vert i) (P.vert j) = (Int.natAbs (j.1 - i.1) : ℕ∞) := Iff.rfl

/-- Total `w`-weight of the subpath of `Q : IndexedPath H K` between indices `a, b : ℤ` (`a ≤ b`).
-/
noncomputable def IndexedPath.segmentWeight {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) (w : Sym2 W → ℕ) (a b : ℤ) : ℕ :=
  let _ := Classical.propDecidable
  ∑ k ∈ Finset.Ico a b,
    if hk : k ∈ K ∧ k + 1 ∈ K then
      w s(Q.vert ⟨k, hk.1⟩, Q.vert ⟨k + 1, hk.2⟩)
    else 0

/-- Simplification of `segmentWeight` on an interval `[a, a]`. -/
@[simp]
lemma IndexedPath.segmentWeight_self {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) (w : Sym2 W → ℕ) (a : ℤ) :
    Q.segmentWeight w a a = 0 := by
  simp [IndexedPath.segmentWeight]

/-- Step formula for `segmentWeight` when `a < b` and `a, a + 1 ∈ K`. -/
lemma IndexedPath.segmentWeight_add_one {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) (w : Sym2 W → ℕ) {a : ℤ} (ha : a ∈ K) (ha1 : a + 1 ∈ K) :
    Q.segmentWeight w a (a + 1) = w s(Q.vert ⟨a, ha⟩, Q.vert ⟨a + 1, ha1⟩) := by
  classical
  have hIco : Finset.Ico a (a + 1) = {a} := by
    ext x
    simp [Finset.mem_Ico]
    omega
  simp [IndexedPath.segmentWeight, hIco, ha, ha1]

/-- Additivity of `segmentWeight` over consecutive segments `a ≤ b ≤ c`. -/
lemma IndexedPath.segmentWeight_add {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) (w : Sym2 W → ℕ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Q.segmentWeight w a b + Q.segmentWeight w b c = Q.segmentWeight w a c := by
  classical
  simp only [IndexedPath.segmentWeight]
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    omega
  have hunion : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- An integer-indexed path `Q : IndexedPath H K` is a *`w`-geodesic* in `(H, w)` if `K` is an
integer interval and for all `i ≤ j` in `K`, `H.edistWeight w (Q.vert i) (Q.vert j)` equals
`Q.segmentWeight w i.1 j.1` (`as2.tex:263-264`). -/
def IsWeightedPathGeodesic {W : Type*} {H : SimpleGraph W} (w : Sym2 W → ℕ)
    {K : Set ℤ} (Q : IndexedPath H K) : Prop :=
  IsIntInterval K ∧ ∀ ⦃i j : K⦄, i.1 ≤ j.1 →
    H.edistWeight w (Q.vert i) (Q.vert j) = (Q.segmentWeight w i.1 j.1 : ℕ)

/-- Unfolding identity for `IsWeightedPathGeodesic`. -/
lemma isWeightedPathGeodesic_def {W : Type*} {H : SimpleGraph W} (w : Sym2 W → ℕ)
    {K : Set ℤ} (Q : IndexedPath H K) :
    IsWeightedPathGeodesic w Q = (IsIntInterval K ∧ ∀ ⦃i j : K⦄, i.1 ≤ j.1 →
      H.edistWeight w (Q.vert i) (Q.vert j) = (Q.segmentWeight w i.1 j.1 : ℕ)) := by rfl

/-- Characterization of `IsWeightedPathGeodesic`. -/
@[simp, grind =]
lemma isWeightedPathGeodesic_iff {W : Type*} {H : SimpleGraph W} {w : Sym2 W → ℕ}
    {K : Set ℤ} {Q : IndexedPath H K} :
    IsWeightedPathGeodesic w Q ↔ IsIntInterval K ∧ ∀ ⦃i j : K⦄, i.1 ≤ j.1 →
      H.edistWeight w (Q.vert i) (Q.vert j) = (Q.segmentWeight w i.1 j.1 : ℕ) := Iff.rfl

/-- An edge-weight function `w : Sym2 W → ℕ` on `H` has *size at most `M`* if `w e ≤ M` for
every edge `e ∈ H.edgeSet` (`as2.tex:236-238`). -/
def HasWeightSizeLe {W : Type*} (H : SimpleGraph W) (w : Sym2 W → ℕ) (M : ℕ) : Prop :=
  ∀ e ∈ H.edgeSet, w e ≤ M

/-- Unfolding identity for `HasWeightSizeLe`. -/
lemma hasWeightSizeLe_def {W : Type*} (H : SimpleGraph W) (w : Sym2 W → ℕ) (M : ℕ) :
    HasWeightSizeLe H w M = (∀ e ∈ H.edgeSet, w e ≤ M) := by rfl

/-- Characterization of `HasWeightSizeLe`. -/
@[simp, grind =]
lemma hasWeightSizeLe_iff {W : Type*} {H : SimpleGraph W} {w : Sym2 W → ℕ} {M : ℕ} :
    HasWeightSizeLe H w M ↔ ∀ e ∈ H.edgeSet, w e ≤ M := Iff.rfl

/-- Monotonicity of `HasWeightSizeLe`. -/
lemma HasWeightSizeLe.mono {W : Type*} {H : SimpleGraph W} {w : Sym2 W → ℕ} {M N : ℕ}
    (hw : HasWeightSizeLe H w M) (hMN : M ≤ N) : HasWeightSizeLe H w N :=
  fun e he ↦ (hw e he).trans hMN

/-! ### 3. Hereditary classes and additive bounders (`as2.tex` Section 3) -/

/-- A graph property `C` on universe `u` is *hereditary* if it is closed under taking induced
subgraphs (`as2.tex:523-524`). -/
def IsHereditaryClass (C : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop :=
  ∀ {V : Type u} (H : SimpleGraph V) (S : Set V), C H → C (H.induce S)

/-- Unfolding identity for `IsHereditaryClass`. -/
lemma isHereditaryClass_def (C : ∀ {V : Type u}, SimpleGraph V → Prop) :
    IsHereditaryClass C = (∀ {V : Type u} (H : SimpleGraph V) (S : Set V), C H → C (H.induce S)) :=
  by rfl

/-- Characterization of `IsHereditaryClass`. -/
@[simp, grind =]
lemma isHereditaryClass_iff (C : ∀ {V : Type u}, SimpleGraph V → Prop) :
    IsHereditaryClass C ↔ ∀ {V : Type u} (H : SimpleGraph V) (S : Set V), C H → C (H.induce S) :=
  Iff.rfl

/-- `SimpleGraph.HasLinewidthLe · k` forms a hereditary class in every vertex universe. -/
lemma isHereditaryClass_hasLinewidthLe (k : ℕ) :
    IsHereditaryClass (fun {V : Type u} (H : SimpleGraph V) ↦ H.HasLinewidthLe k) :=
  fun _ S hH ↦ hH.induce S

/-- A function `κ : ℕ → ℕ` is an *additive bounder* for a graph class `C` (across domain universe
`v` and target universe `u`) if for every `c ≥ 1` and every `(c - 1, c)`-quasi-isometry `φ` from
`G` to `H ∈ C`, there exists `w : Sym2 W → ℕ` of size at most `κ c` such that `φ` is a
`(1, κ c)`-quasi-isometry from `G` to `(H, w)` (`as2.tex:517-521`). -/
def IsAdditiveBounder (C : ∀ {W : Type u}, SimpleGraph W → Prop) (κ : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
      C H → G.IsNatGraphQuasiIsometry H (c - 1) c φ →
      ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (κ c) ∧
        G.IsWeightedGraphQuasiIsometry H w 1 (κ c) φ

/-- Unfolding identity for `IsAdditiveBounder`. -/
lemma isAdditiveBounder_def (C : ∀ {W : Type u}, SimpleGraph W → Prop) (κ : ℕ → ℕ) :
    IsAdditiveBounder.{u, v} C κ =
      (∀ c : ℕ, 1 ≤ c →
        ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
          C H → G.IsNatGraphQuasiIsometry H (c - 1) c φ →
          ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (κ c) ∧
            G.IsWeightedGraphQuasiIsometry H w 1 (κ c) φ) := by rfl

/-- Characterization of `IsAdditiveBounder`. -/
@[simp, grind =]
lemma isAdditiveBounder_iff (C : ∀ {W : Type u}, SimpleGraph W → Prop) (κ : ℕ → ℕ) :
    IsAdditiveBounder.{u, v} C κ ↔
      ∀ c : ℕ, 1 ≤ c →
        ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
          C H → G.IsNatGraphQuasiIsometry H (c - 1) c φ →
          ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (κ c) ∧
            G.IsWeightedGraphQuasiIsometry H w 1 (κ c) φ := Iff.rfl

/-! ### 4. Intervals in a line-decomposition (`as2.tex` Section 6) -/

/-- A subset `J : Set T` of a linearly ordered type `T` is an *order interval* if whenever
`t₁ < t₂ < t₃` in `T` with `t₁, t₃ ∈ J`, we have `t₂ ∈ J` (`as2.tex:1051-1052`). -/
def IsOrderInterval {T : Type*} [LinearOrder T] (J : Set T) : Prop :=
  ∀ ⦃t₁ t₂ t₃ : T⦄, t₁ ∈ J → t₃ ∈ J → t₁ < t₂ → t₂ < t₃ → t₂ ∈ J

/-- Unfolding identity for `IsOrderInterval`. -/
lemma isOrderInterval_def {T : Type*} [LinearOrder T] (J : Set T) :
    IsOrderInterval J = (∀ ⦃t₁ t₂ t₃ : T⦄, t₁ ∈ J → t₃ ∈ J → t₁ < t₂ → t₂ < t₃ → t₂ ∈ J) := by rfl

/-- Characterization of `IsOrderInterval`. -/
@[simp, grind =]
lemma isOrderInterval_iff {T : Type*} [LinearOrder T] (J : Set T) :
    IsOrderInterval J ↔ ∀ ⦃t₁ t₂ t₃ : T⦄, t₁ ∈ J → t₃ ∈ J → t₁ < t₂ → t₂ < t₃ → t₂ ∈ J := Iff.rfl

/-- Membership from non-strict bounds in an order interval. -/
lemma IsOrderInterval.mem_of_le {T : Type*} [LinearOrder T] {J : Set T} (hJ : IsOrderInterval J)
    {t₁ t₂ t₃ : T} (h1 : t₁ ∈ J) (h3 : t₃ ∈ J) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) : t₂ ∈ J := by
  rcases eq_or_lt_of_le h12 with rfl | h12'
  · exact h1
  · rcases eq_or_lt_of_le h23 with rfl | h23'
    · exact h3
    · exact hJ h1 h3 h12' h23'

/-- For a line-decomposition `(B_t : t ∈ T)`, `bagInterval B v` (`τ(v)` in `as2.tex:1053-1054`)
is the set `{t : T | v ∈ B t}`. -/
def bagInterval {V T : Type*} (B : T → Set V) (v : V) : Set T :=
  {t : T | v ∈ B t}

/-- Unfolding identity for `bagInterval`. -/
lemma bagInterval_def {V T : Type*} (B : T → Set V) (v : V) :
    bagInterval B v = {t : T | v ∈ B t} := by rfl

/-- Membership characterization for `bagInterval`. -/
@[simp, grind =]
lemma mem_bagInterval_iff {V T : Type*} {B : T → Set V} {v : V} {t : T} :
    t ∈ bagInterval B v ↔ v ∈ B t := Iff.rfl

/-- In a line-decomposition, every `bagInterval B v` is an order interval of `T`. -/
lemma isOrderInterval_bagInterval {V T : Type*} {H : SimpleGraph V} [LinearOrder T] [Nonempty T]
    {B : T → Set V} (hB : H.IsLineDecomposition T B) (v : V) :
    IsOrderInterval (bagInterval B v) := by
  intro t₁ t₂ t₃ h1 h3 h12 h23
  exact hB.inter_subset_of_le h12.le h23.le ⟨h1, h3⟩

/-- `J : Set T` is an *initial interval* of `T` if it is downward-closed (`i ≤ j → j ∈ J → i ∈ J`)
(`as2.tex:1056-1057`). -/
def IsInitialInterval {T : Type*} [LinearOrder T] (J : Set T) : Prop :=
  ∀ ⦃i j : T⦄, i ≤ j → j ∈ J → i ∈ J

/-- Unfolding identity for `IsInitialInterval`. -/
lemma isInitialInterval_def {T : Type*} [LinearOrder T] (J : Set T) :
    IsInitialInterval J = (∀ ⦃i j : T⦄, i ≤ j → j ∈ J → i ∈ J) := by rfl

/-- Characterization of `IsInitialInterval`. -/
@[simp, grind =]
lemma isInitialInterval_iff {T : Type*} [LinearOrder T] (J : Set T) :
    IsInitialInterval J ↔ ∀ ⦃i j : T⦄, i ≤ j → j ∈ J → i ∈ J := Iff.rfl

/-- `L : Set T` is a *final interval* of `T` if it is upward-closed (`i ≤ j → i ∈ L → j ∈ L`)
(`as2.tex:1057-1058`). -/
def IsFinalInterval {T : Type*} [LinearOrder T] (L : Set T) : Prop :=
  ∀ ⦃i j : T⦄, i ≤ j → i ∈ L → j ∈ L

/-- Unfolding identity for `IsFinalInterval`. -/
lemma isFinalInterval_def {T : Type*} [LinearOrder T] (L : Set T) :
    IsFinalInterval L = (∀ ⦃i j : T⦄, i ≤ j → i ∈ L → j ∈ L) := by rfl

/-- Characterization of `IsFinalInterval`. -/
@[simp, grind =]
lemma isFinalInterval_iff {T : Type*} [LinearOrder T] (L : Set T) :
    IsFinalInterval L ↔ ∀ ⦃i j : T⦄, i ≤ j → i ∈ L → j ∈ L := Iff.rfl

/-- The complement of an initial interval is a final interval. -/
lemma IsInitialInterval.compl_isFinalInterval {T : Type*} [LinearOrder T] {J : Set T}
    (hJ : IsInitialInterval J) : IsFinalInterval Jᶜ :=
  fun _ _ hij hi hj ↦ hi (hJ hij hj)

/-- Relative to a final interval `L ⊆ T`, a vertex `v : V` is a *southern border vertex* for `L`
if `bagInterval B v` meets both `L` and `Lᶜ` (`as2.tex:1059-1060`). -/
def IsSouthernBorderVertex {V T : Type*} (B : T → Set V) (L : Set T) (v : V) : Prop :=
  (bagInterval B v ∩ L).Nonempty ∧ ¬ bagInterval B v ⊆ L

/-- Unfolding identity for `IsSouthernBorderVertex`. -/
lemma isSouthernBorderVertex_def {V T : Type*} (B : T → Set V) (L : Set T) (v : V) :
    IsSouthernBorderVertex B L v = ((bagInterval B v ∩ L).Nonempty ∧ ¬ bagInterval B v ⊆ L) := by
  rfl

/-- Characterization of `IsSouthernBorderVertex`. -/
@[simp, grind =]
lemma isSouthernBorderVertex_iff {V T : Type*} {B : T → Set V} {L : Set T} {v : V} :
    IsSouthernBorderVertex B L v ↔ (bagInterval B v ∩ L).Nonempty ∧ ¬ bagInterval B v ⊆ L :=
  Iff.rfl

/-- A subset `Y ⊆ T` is *upfinal* in `T` if it is cofinal upwards and `{y ∈ Y | y < t}` is finite
for every `t : T` (`as2.tex:1091-1095`). -/
def IsUpfinal {T : Type*} [LinearOrder T] (Y : Set T) : Prop :=
  (∀ t : T, ∃ y ∈ Y, t ≤ y) ∧ (∀ t : T, {y ∈ Y | y < t}.Finite)

/-- Unfolding identity for `IsUpfinal`. -/
lemma isUpfinal_def {T : Type*} [LinearOrder T] (Y : Set T) :
    IsUpfinal Y = ((∀ t : T, ∃ y ∈ Y, t ≤ y) ∧ (∀ t : T, {y ∈ Y | y < t}.Finite)) := by rfl

/-- Characterization of `IsUpfinal`. -/
@[simp, grind =]
lemma isUpfinal_iff {T : Type*} [LinearOrder T] (Y : Set T) :
    IsUpfinal Y ↔ (∀ t : T, ∃ y ∈ Y, t ≤ y) ∧ (∀ t : T, {y ∈ Y | y < t}.Finite) := Iff.rfl

/-- A subset `Y ⊆ T` is *downfinal* in `T` if it is cofinal downwards and `{y ∈ Y | t < y}` is
finite for every `t : T` (`as2.tex:1096`). -/
def IsDownfinal {T : Type*} [LinearOrder T] (Y : Set T) : Prop :=
  (∀ t : T, ∃ y ∈ Y, y ≤ t) ∧ (∀ t : T, {y ∈ Y | t < y}.Finite)

/-- Unfolding identity for `IsDownfinal`. -/
lemma isDownfinal_def {T : Type*} [LinearOrder T] (Y : Set T) :
    IsDownfinal Y = ((∀ t : T, ∃ y ∈ Y, y ≤ t) ∧ (∀ t : T, {y ∈ Y | t < y}.Finite)) := by rfl

/-- Characterization of `IsDownfinal`. -/
@[simp, grind =]
lemma isDownfinal_iff {T : Type*} [LinearOrder T] (Y : Set T) :
    IsDownfinal Y ↔ (∀ t : T, ∃ y ∈ Y, y ≤ t) ∧ (∀ t : T, {y ∈ Y | t < y}.Finite) := Iff.rfl

/-- A subset `X ⊆ V` is *up-pervasive* for `(B_t : t ∈ T)` if `X` meets `B t'` for arbitrarily
large `t' ≥ t`, yet `X ∩ ⋃ t' ≤ t, B t'` is finite for every `t : T` (`as2.tex:1097-1101`). -/
def IsUpPervasive {V T : Type*} [LinearOrder T] (B : T → Set V) (X : Set V) : Prop :=
  (∀ t : T, ∃ t' : T, t ≤ t' ∧ (X ∩ B t').Nonempty) ∧
    (∀ t : T, (X ∩ ⋃ t' ≤ t, B t').Finite)

/-- Unfolding identity for `IsUpPervasive`. -/
lemma isUpPervasive_def {V T : Type*} [LinearOrder T] (B : T → Set V) (X : Set V) :
    IsUpPervasive B X = ((∀ t : T, ∃ t' : T, t ≤ t' ∧ (X ∩ B t').Nonempty) ∧
      (∀ t : T, (X ∩ ⋃ t' ≤ t, B t').Finite)) := by rfl

/-- Characterization of `IsUpPervasive`. -/
@[simp, grind =]
lemma isUpPervasive_iff {V T : Type*} [LinearOrder T] {B : T → Set V} {X : Set V} :
    IsUpPervasive B X ↔ (∀ t : T, ∃ t' : T, t ≤ t' ∧ (X ∩ B t').Nonempty) ∧
      (∀ t : T, (X ∩ ⋃ t' ≤ t, B t').Finite) := Iff.rfl

/-- A subset `X ⊆ V` is *down-pervasive* for `(B_t : t ∈ T)` if `X` meets `B t'` for arbitrarily
small `t' ≤ t`, yet `X ∩ ⋃ t' ≥ t, B t'` is finite for every `t : T` (`as2.tex:1102`). -/
def IsDownPervasive {V T : Type*} [LinearOrder T] (B : T → Set V) (X : Set V) : Prop :=
  (∀ t : T, ∃ t' : T, t' ≤ t ∧ (X ∩ B t').Nonempty) ∧
    (∀ t : T, (X ∩ ⋃ t' ≥ t, B t').Finite)

/-- Unfolding identity for `IsDownPervasive`. -/
lemma isDownPervasive_def {V T : Type*} [LinearOrder T] (B : T → Set V) (X : Set V) :
    IsDownPervasive B X = ((∀ t : T, ∃ t' : T, t' ≤ t ∧ (X ∩ B t').Nonempty) ∧
      (∀ t : T, (X ∩ ⋃ t' ≥ t, B t').Finite)) := by rfl

/-- Characterization of `IsDownPervasive`. -/
@[simp, grind =]
lemma isDownPervasive_iff {V T : Type*} [LinearOrder T] {B : T → Set V} {X : Set V} :
    IsDownPervasive B X ↔ (∀ t : T, ∃ t' : T, t' ≤ t ∧ (X ∩ B t').Nonempty) ∧
      (∀ t : T, (X ∩ ⋃ t' ≥ t, B t').Finite) := Iff.rfl

/-- `B : T → Set V` is *upper-open* if no singleton `{x}` is up-pervasive (`as2.tex:1106-1107`).
-/
def IsUpperOpen {V T : Type*} [LinearOrder T] (B : T → Set V) : Prop :=
  ∀ x : V, ¬ IsUpPervasive B {x}

/-- Unfolding identity for `IsUpperOpen`. -/
lemma isUpperOpen_def {V T : Type*} [LinearOrder T] (B : T → Set V) :
    IsUpperOpen B = (∀ x : V, ¬ IsUpPervasive B {x}) := by rfl

/-- Characterization of `IsUpperOpen`. -/
@[simp, grind =]
lemma isUpperOpen_iff {V T : Type*} [LinearOrder T] (B : T → Set V) :
    IsUpperOpen B ↔ ∀ x : V, ¬ IsUpPervasive B {x} := Iff.rfl

/-- `B : T → Set V` is *lower-open* if no singleton `{x}` is down-pervasive (`as2.tex:1108`). -/
def IsLowerOpen {V T : Type*} [LinearOrder T] (B : T → Set V) : Prop :=
  ∀ x : V, ¬ IsDownPervasive B {x}

/-- Unfolding identity for `IsLowerOpen`. -/
lemma isLowerOpen_def {V T : Type*} [LinearOrder T] (B : T → Set V) :
    IsLowerOpen B = (∀ x : V, ¬ IsDownPervasive B {x}) := by rfl

/-- Characterization of `IsLowerOpen`. -/
@[simp, grind =]
lemma isLowerOpen_iff {V T : Type*} [LinearOrder T] (B : T → Set V) :
    IsLowerOpen B ↔ ∀ x : V, ¬ IsDownPervasive B {x} := Iff.rfl

end Papers.arxiv_2509_09031
