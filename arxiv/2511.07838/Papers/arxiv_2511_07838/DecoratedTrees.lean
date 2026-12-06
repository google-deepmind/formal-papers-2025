module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Count
public import Papers.arxiv_2511_07838.PhasePolynomials
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
# Fourier Decorated Trees, Recursive Phase Map, Order, and Symmetry Factors

This module formalizes non-planar planted Fourier decorated trees $T_{\mathfrak{e}}^{\mathfrak{f}}$,
unordered forests $H$, frequency conservation `\eqref{frequencies_identity}`, the alternating
$\mathfrak{t}_2$/$\mathfrak{t}_1$ tree structure `\eqref{T_dec}`, the corolla alphabet $A$,
edge-type order $|\cdot|_{\mathrm{ord}}$, the recursive phase map $\mathscr{F}$, frequency
erasure $\mathcal{P}^0$, and symmetry factors $S(T)$
(`\eqref{symmetry_factor}`).

## Main declarations

- `EdgeType`, `EdgeParity`, `EdgeLabel`: edge decoration types $\mathfrak{t}_1, \mathfrak{t}_2$
  and conjugation parities $\{0, 1\}$.
- `DecTree`, `Forest`, `DecTree.plant`, `DecTree.fold`, `DecTree.induction`: non-planar planted
  decorated trees and unordered forests as multisets of trees.
- `leaf`, `plantT1`, `plantT2`: convenient planted tree constructors.
- `IsFreqBalanced`, `IsForestH2`, `IsLetter`, `IsAlternatingTree`: frequency conservation
  `\eqref{frequencies_identity}`, subspace $\mathcal{H}_2$, corolla alphabet $A$, and alternating
  $\mathfrak{t}_2$/$\mathfrak{t}_1$ tree structure `\eqref{T_dec}`.
- `treeOrd`, `forestOrd`, `edgePoly`, `dispBasePoly`, `treePhase`, `forestPhase`: order
  $|\cdot|_{\mathrm{ord}}$ and recursive phase map $\mathscr{F}$.
- `eraseFreq`, `treeSymFactor`, `forestSymFactor`: frequency erasure $\mathcal{P}^0$ and symmetry
  factor $S(T)$ (`\eqref{symmetry_factor}`).

## Source correspondence

- Fourier decorated trees & frequency conservation `\eqref{frequencies_identity}`
  (`arXiv:2511.07838`, Section 2): `DecTree`, `Forest`, `IsFreqBalanced`.
- Recursive phase map `\label{dom_freq}` (`arXiv:2511.07838`, Section 2):
  `edgePoly`, `dispBasePoly`, `treePhase`, `forestPhase`.
- Order $|\cdot|_{\mathrm{ord}}$ and symmetry factor `\eqref{symmetry_factor}`
  (`arXiv:2511.07838`, Section 2): `treeOrd`, `forestOrd`, `eraseFreq`, `treeSymFactor`.
- Subspace $\mathcal{H}_2$, alphabet $A$, and alternating trees `\eqref{T_dec}`
  (`arXiv:2511.07838`, Section 3): `IsForestH2`, `IsLetter`, `IsAlternatingTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Edge decorations and non-planar planted decorated trees -/

/-- Edge type $\mathfrak{t} \in \{\mathfrak{t}_1, \mathfrak{t}_2\}$ distinguishing linear-flow
edges (`t1`) from Duhamel integration edges (`t2`). -/
inductive EdgeType where
  | t1
  | t2
  deriving DecidableEq, Repr

/-- Conjugation parity $\mathfrak{p} \in \{0, 1\}$ (`pos` for $0$, `conj` for $1$). -/
inductive EdgeParity where
  | pos
  | conj
  deriving DecidableEq, Repr

/-- Natural-number encoding `pos ↦ 0`, `conj ↦ 1` of `EdgeParity`. -/
def EdgeParity.toNat : EdgeParity → ℕ
  | .pos => 0
  | .conj => 1

/-- Sign $(-1)^{\mathfrak{p}} \in \{1, -1\}$ associated with an `EdgeParity`. -/
def EdgeParity.sign : EdgeParity → ℤ
  | .pos => 1
  | .conj => -1

/-- Conjugation involution $\bar{a} = a + 1 \bmod 2$ on `EdgeParity`. -/
def EdgeParity.flip : EdgeParity → EdgeParity
  | .pos => .conj
  | .conj => .pos

@[simp] theorem EdgeParity.toNat_pos : EdgeParity.pos.toNat = 0 := by rfl
@[simp] theorem EdgeParity.toNat_conj : EdgeParity.conj.toNat = 1 := by rfl
@[simp] theorem EdgeParity.sign_pos : EdgeParity.pos.sign = 1 := by rfl
@[simp] theorem EdgeParity.sign_conj : EdgeParity.conj.sign = -1 := by rfl
@[simp] theorem EdgeParity.flip_pos : EdgeParity.pos.flip = .conj := by rfl
@[simp] theorem EdgeParity.flip_conj : EdgeParity.conj.flip = .pos := by rfl

@[simp]
theorem EdgeParity.flip_flip (p : EdgeParity) : p.flip.flip = p := by
  cases p <;> rfl

@[simp]
theorem EdgeParity.sign_mul_self (p : EdgeParity) : p.sign * p.sign = 1 := by
  cases p <;> rfl

@[simp]
theorem EdgeParity.sign_flip (p : EdgeParity) : p.flip.sign = -p.sign := by
  cases p <;> rfl

/-- Edge decoration $o = (\mathfrak{t}, \mathfrak{p}) \in \{\mathfrak{t}_1, \mathfrak{t}_2\}
\times \{0, 1\}$. -/
abbrev EdgeLabel := EdgeType × EdgeParity

/-- Auxiliary planar planted decorated tree used to construct unordered `DecTree` via quotient. -/
private inductive PlanarTree (ι : Type*) where
  | plant (o : EdgeLabel) (k : SymFreq ι) (cs : List (PlanarTree ι))

private def PlanarTree.size {ι : Type*} : PlanarTree ι → ℕ
  | .plant _ _ cs => 1 + (cs.map PlanarTree.size).sum

private inductive TreeEquiv {ι : Type*} : PlanarTree ι → PlanarTree ι → Prop
  | refl (t : PlanarTree ι) : TreeEquiv t t
  | symm {t₁ t₂ : PlanarTree ι} : TreeEquiv t₁ t₂ → TreeEquiv t₂ t₁
  | trans {t₁ t₂ t₃ : PlanarTree ι} : TreeEquiv t₁ t₂ → TreeEquiv t₂ t₃ → TreeEquiv t₁ t₃
  | plant_perm (o : EdgeLabel) (k : SymFreq ι) {cs₁ cs₂ : List (PlanarTree ι)} :
      cs₁.Perm cs₂ → TreeEquiv (.plant o k cs₁) (.plant o k cs₂)
  | plant_cons (o : EdgeLabel) (k : SymFreq ι) {t₁ t₂ : PlanarTree ι} {cs : List (PlanarTree ι)} :
      TreeEquiv t₁ t₂ → TreeEquiv (.plant o k (t₁ :: cs)) (.plant o k (t₂ :: cs))
  | plant_cons_right (o : EdgeLabel) (k : SymFreq ι) (t : PlanarTree ι)
      {cs₁ cs₂ : List (PlanarTree ι)} :
      TreeEquiv (.plant o k cs₁) (.plant o k cs₂) →
        TreeEquiv (.plant o k (t :: cs₁)) (.plant o k (t :: cs₂))

private lemma TreeEquiv.plant_rel {ι : Type*} (o : EdgeLabel) (k : SymFreq ι)
    {cs₁ cs₂ : List (PlanarTree ι)} (hrel : List.Forall₂ TreeEquiv cs₁ cs₂) :
    TreeEquiv (.plant o k cs₁) (.plant o k cs₂) := by
  induction hrel with
  | nil => exact .refl _
  | cons hab _ ih => exact .trans (.plant_cons o k hab) (.plant_cons_right o k _ ih)

private def treeSetoid (ι : Type*) : Setoid (PlanarTree ι) where
  r := TreeEquiv
  iseqv := ⟨TreeEquiv.refl, TreeEquiv.symm, TreeEquiv.trans⟩

private lemma PlanarTree.size_congr {ι : Type*} {t₁ t₂ : PlanarTree ι} (h : TreeEquiv t₁ t₂) :
    t₁.size = t₂.size := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | plant_perm _ _ hperm =>
    simp only [PlanarTree.size]
    exact congrArg (1 + ·) (hperm.map PlanarTree.size).sum_eq
  | plant_cons _ _ _ ih =>
    simp only [PlanarTree.size, List.map_cons, List.sum_cons, ih]
  | plant_cons_right _ _ _ _ ih =>
    simp only [PlanarTree.size, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Non-planar planted Fourier decorated tree $T_{\mathfrak{e}}^{\mathfrak{f}}$ whose root edge
carries decoration $o = (\mathfrak{t}, \mathfrak{p})$, node frequency $k$, and an unordered
multiset of child trees. -/
def DecTree (ι : Type*) : Type _ := Quotient (treeSetoid ι)

/-- Unordered forest $F \in H$ of Fourier decorated trees (`Multiset (DecTree ι)`).
The empty forest $\mathbf{1}$ is `0` and the forest product $F_1 \cdot F_2$ is `F₁ + F₂`. -/
abbrev Forest (ι : Type*) := Multiset (DecTree ι)

private def ofPlanar {ι : Type*} (t : PlanarTree ι) : DecTree ι :=
  Quotient.mk (treeSetoid ι) t

private noncomputable def toPlanar {ι : Type*} (T : DecTree ι) : PlanarTree ι :=
  Quotient.out (s := treeSetoid ι) T

private lemma ofPlanar_toPlanar {ι : Type*} (T : DecTree ι) : ofPlanar (toPlanar T) = T :=
  Quotient.out_eq T

private lemma toPlanar_ofPlanar_equiv {ι : Type*} (t : PlanarTree ι) :
    TreeEquiv (toPlanar (ofPlanar t)) t :=
  Quotient.exact (Quotient.out_eq (ofPlanar t))

/-- Root edge decoration $o = (\mathfrak{t}, \mathfrak{p})$ of a planted decorated tree. -/
def DecTree.rootLabel {ι : Type*} : DecTree ι → EdgeLabel :=
  Quotient.lift (fun | .plant o _ _ => o) fun _ _ h ↦ by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | plant_perm _ _ _ => rfl
    | plant_cons _ _ _ _ => rfl
    | plant_cons_right _ _ _ _ _ => rfl

/-- Frequency decoration $k \in \mathrm{SymFreq}\,\iota$ of the node connected to the root. -/
def DecTree.rootFreq {ι : Type*} : DecTree ι → SymFreq ι :=
  Quotient.lift (fun | .plant _ k _ => k) fun _ _ h ↦ by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | plant_perm _ _ _ => rfl
    | plant_cons _ _ _ _ => rfl
    | plant_cons_right _ _ _ _ _ => rfl

/-- Unordered forest of child subtrees attached to the node connected to the root. -/
def DecTree.children {ι : Type*} : DecTree ι → Forest ι :=
  Quotient.lift (fun | .plant _ _ cs => Multiset.ofList (cs.map ofPlanar))
    fun _ _ h ↦ by
      induction h with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | plant_perm _ _ hperm => exact Multiset.coe_eq_coe.mpr (hperm.map _)
      | plant_cons _ _ hab _ =>
        change Multiset.ofList (ofPlanar _ :: _) = Multiset.ofList (ofPlanar _ :: _)
        have hq : ofPlanar _ = ofPlanar _ := Quotient.sound hab
        rw [hq]
      | plant_cons_right _ _ t _ ih =>
        change ofPlanar t ::ₘ Multiset.ofList (_ : List (DecTree ι)) =
          ofPlanar t ::ₘ Multiset.ofList (_ : List (DecTree ι))
        exact congrArg (Multiset.cons (ofPlanar t)) ih

/-- Number of edges (equivalently non-root nodes) of a planted decorated tree. -/
def DecTree.size {ι : Type*} : DecTree ι → ℕ :=
  Quotient.lift PlanarTree.size fun _ _ h ↦ PlanarTree.size_congr h

/-- Symbolic tree constructor $\mathcal{I}_o(\lambda_k F)$ grafting the forest `F` onto a root
edge decorated by `o` and node frequency `k`. -/
noncomputable def DecTree.plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    DecTree ι :=
  Quotient.liftOn F
    (fun l ↦ ofPlanar (.plant o k (l.map toPlanar)))
    fun _ _ hperm ↦ Quotient.sound (TreeEquiv.plant_perm o k (hperm.map toPlanar))

@[simp]
theorem DecTree.rootLabel_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    (DecTree.plant o k F).rootLabel = o :=
  Quotient.inductionOn F fun _ ↦ rfl

@[simp]
theorem DecTree.rootFreq_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    (DecTree.plant o k F).rootFreq = k :=
  Quotient.inductionOn F fun _ ↦ rfl

@[simp]
theorem DecTree.children_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    (DecTree.plant o k F).children = F :=
  Quotient.inductionOn F fun l ↦ by
    change Multiset.ofList ((l.map toPlanar).map ofPlanar) = Multiset.ofList l
    congr 1
    rw [List.map_map]
    exact List.map_id'' ofPlanar_toPlanar l

/-- Every planted decorated tree reconstructs from its root label, root frequency, and children. -/
@[simp]
theorem DecTree.plant_eta {ι : Type*} (T : DecTree ι) :
    DecTree.plant T.rootLabel T.rootFreq T.children = T :=
  Quotient.inductionOn T fun t ↦ by
    cases t with
    | plant o k cs =>
      apply Quotient.sound
      apply TreeEquiv.plant_rel
      rw [List.map_map]
      refine List.forall₂_map_left_iff.mpr ?_
      exact List.forall₂_iff_get.mpr ⟨rfl, fun i _ _ ↦ toPlanar_ofPlanar_equiv cs[i]⟩

/-- Injectivity of `DecTree.plant`. -/
theorem DecTree.plant_injective {ι : Type*} {o₁ o₂ : EdgeLabel} {k₁ k₂ : SymFreq ι}
    {F₁ F₂ : Forest ι} (h : DecTree.plant o₁ k₁ F₁ = DecTree.plant o₂ k₂ F₂) :
    o₁ = o₂ ∧ k₁ = k₂ ∧ F₁ = F₂ :=
  ⟨by simpa using congrArg DecTree.rootLabel h,
   by simpa using congrArg DecTree.rootFreq h,
   by simpa using congrArg DecTree.children h⟩

@[simp]
theorem DecTree.size_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    (DecTree.plant o k F).size = 1 + (F.map DecTree.size).sum :=
  Quotient.inductionOn F fun l ↦ by
    change (DecTree.plant o k (Multiset.ofList l)).size =
      1 + ((Multiset.ofList l).map DecTree.size).sum
    have h1 : (DecTree.plant o k (Multiset.ofList l)).size =
        PlanarTree.size (.plant o k (l.map toPlanar)) := rfl
    rw [h1, PlanarTree.size, Multiset.map_coe, Multiset.sum_coe, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ ↦ congrArg DecTree.size (ofPlanar_toPlanar x)

/-- Every child of a decorated tree has strictly smaller size than its parent. -/
theorem DecTree.size_lt_of_mem_children {ι : Type*} {T c : DecTree ι} (hc : c ∈ T.children) :
    c.size < T.size := by
  have hsz : T.size = 1 + (T.children.map DecTree.size).sum := by
    conv_lhs => rw [← DecTree.plant_eta T]
    exact DecTree.size_plant T.rootLabel T.rootFreq T.children
  have hle : c.size ≤ (T.children.map DecTree.size).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem DecTree.size hc)
  omega

/-- Structural recursion principle on `DecTree ι` by well-founded recursion on `DecTree.size`. -/
noncomputable def DecTree.fold {ι α : Type*}
    (f : EdgeLabel → SymFreq ι → Multiset (DecTree ι × α) → α) (T : DecTree ι) : α :=
  f T.rootLabel T.rootFreq (T.children.attach.map fun c ↦ (c.1, DecTree.fold f c.1))
termination_by T.size
decreasing_by exact DecTree.size_lt_of_mem_children c.2

/-- Computation rule for `DecTree.fold` on `DecTree.plant`. -/
theorem DecTree.fold_plant {ι α : Type*}
    (f : EdgeLabel → SymFreq ι → Multiset (DecTree ι × α) → α)
    (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    DecTree.fold f (DecTree.plant o k F) = f o k (F.map fun c ↦ (c, DecTree.fold f c)) := by
  conv_lhs => unfold DecTree.fold
  rw [DecTree.rootLabel_plant, DecTree.rootFreq_plant]
  congr 1
  have haux : ∀ (G : Forest ι), G = F →
      (G.attach.map fun c ↦ (c.1, DecTree.fold f c.1)) =
        F.map fun c ↦ (c, DecTree.fold f c) := by
    intro G hG
    subst hG
    have hmap : (G.attach.map fun c ↦ (c.1, DecTree.fold f c.1)) =
        (G.attach.map Subtype.val).map fun c ↦ (c, DecTree.fold f c) := by
      rw [Multiset.map_map]; rfl
    rw [hmap, Multiset.attach_map_val]
  exact haux _ (DecTree.children_plant o k F)

/-- Structural induction principle on `DecTree ι`. -/
theorem DecTree.induction {ι : Type*} {P : DecTree ι → Prop}
    (hplant : ∀ o k F, (∀ c ∈ F, P c) → P (DecTree.plant o k F)) (T : DecTree ι) : P T := by
  have aux : ∀ n (T : DecTree ι), T.size ≤ n → P T := fun n ↦ by
    induction n with
    | zero =>
      intro T hT
      have hpos : 0 < T.size := by
        rw [← DecTree.plant_eta T, DecTree.size_plant]; omega
      omega
    | succ n ih =>
      intro T hT
      rw [← DecTree.plant_eta T]
      refine hplant T.rootLabel T.rootFreq T.children fun c hc ↦ ih c ?_
      have hlt := DecTree.size_lt_of_mem_children hc
      omega
  exact aux T.size T le_rfl

/-- Leaf tree $\mathcal{I}_{(\mathfrak{t}_1, p)}(\lambda_k \mathbf{1})$ with no children. -/
noncomputable def leaf {ι : Type*} (p : EdgeParity) (k : SymFreq ι) : DecTree ι :=
  DecTree.plant (.t1, p) k 0

theorem leaf_def {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    leaf p k = DecTree.plant (.t1, p) k 0 := by rfl

/-- Grafting a forest under a $\mathfrak{t}_1$ edge with parity `p` and frequency `k`. -/
noncomputable def plantT1 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    DecTree ι :=
  DecTree.plant (.t1, p) k F

theorem plantT1_def {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    plantT1 p k F = DecTree.plant (.t1, p) k F := by rfl

/-- Grafting a forest under a $\mathfrak{t}_2$ edge with parity `p` and frequency `k`. -/
noncomputable def plantT2 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    DecTree ι :=
  DecTree.plant (.t2, p) k F

theorem plantT2_def {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    plantT2 p k F = DecTree.plant (.t2, p) k F := by rfl

/-! ### 2. Structural predicates, order, and phase map $\mathscr{F}$ -/

/-- Frequency conservation `\eqref{frequencies_identity}` at every inner node of a decorated tree:
for every node with nonempty children, $(-1)^{\mathfrak{p}(e_u)}\mathfrak{f}(u) =
\sum_{v} (-1)^{\mathfrak{p}(e_v)}\mathfrak{f}(v)$. -/
def IsFreqBalanced {ι : Type*} (T : DecTree ι) : Prop :=
  DecTree.fold
    (fun o k cs ↦
      (cs ≠ 0 → o.2.sign • k = (cs.map fun p ↦ p.1.rootLabel.2.sign • p.1.rootFreq).sum) ∧
        ∀ p ∈ cs, p.2)
    T

theorem isFreqBalanced_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    IsFreqBalanced (DecTree.plant o k F) ↔
      (F ≠ 0 → o.2.sign • k = (F.map fun c ↦ c.rootLabel.2.sign • c.rootFreq).sum) ∧
        ∀ c ∈ F, IsFreqBalanced c := by
  rw [IsFreqBalanced, DecTree.fold_plant]
  simp only [Multiset.map_map, Function.comp_def, Multiset.mem_map]
  constructor
  · rintro ⟨heq, hall⟩
    refine ⟨fun hne ↦ heq (by simpa using hne), fun c hc ↦ hall (c, IsFreqBalanced c) ⟨c, hc, rfl⟩⟩
  · rintro ⟨heq, hall⟩
    refine ⟨fun hne ↦ heq (by simpa using hne), ?_⟩
    rintro ⟨c, h⟩ ⟨c', hc', heq'⟩
    cases heq'
    exact hall c hc'

/-- Membership in $\mathcal{H}_2$: every tree in the forest has root edge type $\mathfrak{t}_2$. -/
def IsForestH2 {ι : Type*} (F : Forest ι) : Prop :=
  ∀ T ∈ F, T.rootLabel.1 = .t2

theorem isForestH2_iff {ι : Type*} (F : Forest ι) :
    IsForestH2 F ↔ ∀ T ∈ F, T.rootLabel.1 = .t2 := by rfl

@[simp]
theorem isForestH2_zero {ι : Type*} : IsForestH2 (0 : Forest ι) := by
  intro T hT; simp at hT

@[simp]
theorem isForestH2_add {ι : Type*} {F₁ F₂ : Forest ι} :
    IsForestH2 (F₁ + F₂) ↔ IsForestH2 F₁ ∧ IsForestH2 F₂ := by
  simp only [IsForestH2, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun T hT ↦ h T (Or.inl hT), fun T hT ↦ h T (Or.inr hT)⟩,
    fun ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)⟩

/-- Alphabet $A$ of corolla letters: a tree rooted by a $\mathfrak{t}_2$ edge whose children are
all $\mathfrak{t}_1$-leaves (`c.rootLabel.1 = .t1 ∧ c.children = 0`). -/
def IsLetter {ι : Type*} (T : DecTree ι) : Prop :=
  T.rootLabel.1 = .t2 ∧ ∀ c ∈ T.children, c.rootLabel.1 = .t1 ∧ c.children = 0

theorem isLetter_iff {ι : Type*} (T : DecTree ι) :
    IsLetter T ↔
      T.rootLabel.1 = .t2 ∧ ∀ c ∈ T.children, c.rootLabel.1 = .t1 ∧ c.children = 0 := by rfl

/-- Alternating $\mathfrak{t}_2$/$\mathfrak{t}_1$ tree structure `\eqref{T_dec}`:
$\mathfrak{t}_2$-rooted trees have $\mathfrak{t}_1$-children, and every $\mathfrak{t}_1$-node
either is a leaf or has a single $\mathfrak{t}_2$-rooted alternating child. -/
def IsAlternatingTree {ι : Type*} (T : DecTree ι) : Prop :=
  DecTree.fold
    (fun o _ cs ↦
      match o.1 with
      | .t2 => ∀ p ∈ cs, p.1.rootLabel.1 = .t1 ∧ p.2
      | .t1 => cs = 0 ∨ ∃ p, cs = {p} ∧ p.1.rootLabel.1 = .t2 ∧ p.2)
    T

theorem isAlternatingTree_plantT2 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    IsAlternatingTree (plantT2 p k F) ↔
      ∀ c ∈ F, c.rootLabel.1 = .t1 ∧ IsAlternatingTree c := by
  rw [IsAlternatingTree, plantT2_def, DecTree.fold_plant]
  simp only [Multiset.mem_map]
  constructor
  · intro h c hc
    exact h (c, IsAlternatingTree c) ⟨c, hc, rfl⟩
  · rintro h ⟨c, P⟩ ⟨c', hc', heq⟩
    cases heq
    exact h c hc'

theorem isAlternatingTree_plantT1 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    IsAlternatingTree (plantT1 p k F) ↔
      F = 0 ∨ ∃ T : DecTree ι, F = {T} ∧ T.rootLabel.1 = .t2 ∧ IsAlternatingTree T := by
  rw [IsAlternatingTree, plantT1_def, DecTree.fold_plant]
  simp only [Multiset.map_eq_zero]
  constructor
  · rintro (h0 | ⟨⟨T, P⟩, hsing, ht2, hP⟩)
    · exact Or.inl h0
    · right
      have hcard : F.card = 1 := by
        have := congrArg Multiset.card hsing
        simpa using this
      obtain ⟨u, rfl⟩ := Multiset.card_eq_one.mp hcard
      rw [Multiset.map_singleton] at hsing
      have hmem : (u, IsAlternatingTree u) ∈ ({(T, P)} : Multiset (DecTree ι × Prop)) := by
        rw [← hsing]
        exact Multiset.mem_singleton_self _
      rw [Multiset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, hPe⟩
      exact ⟨u, rfl, ht2, hPe ▸ hP⟩
  · rintro (rfl | ⟨T, rfl, ht2, hT⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(T, IsAlternatingTree T), by simp [IsAlternatingTree], ht2, hT⟩

/-- Every letter in $A$ is an alternating tree. -/
theorem IsLetter.isAlternatingTree {ι : Type*} {T : DecTree ι} (h : IsLetter T) :
    IsAlternatingTree T := by
  have h1 : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext h.1 rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  rw [h1, isAlternatingTree_plantT2]
  intro c hc
  obtain ⟨ht1, hch⟩ := h.2 c hc
  refine ⟨ht1, ?_⟩
  have hc1 : c = plantT1 c.rootLabel.2 c.rootFreq 0 := by
    rw [plantT1_def]
    have hlab : c.rootLabel = (.t1, c.rootLabel.2) := Prod.ext ht1 rfl
    conv_lhs => rw [← DecTree.plant_eta c, hlab, hch]
  rw [hc1, isAlternatingTree_plantT1]
  exact Or.inl rfl

/-- Order $|T|_{\mathrm{ord}}$ counting the number of $\mathfrak{t}_2$ (blue) edges in a tree. -/
noncomputable def treeOrd {ι : Type*} (T : DecTree ι) : ℕ :=
  DecTree.fold (fun o _ cs ↦ (if o.1 = .t2 then 1 else 0) + (cs.map Prod.snd).sum) T

/-- Order $|F|_{\mathrm{ord}} = \sum_{T \in F} |T|_{\mathrm{ord}}$ of a forest. -/
noncomputable def forestOrd {ι : Type*} (F : Forest ι) : ℕ :=
  (F.map treeOrd).sum

theorem forestOrd_def {ι : Type*} (F : Forest ι) : forestOrd F = (F.map treeOrd).sum := by rfl

@[simp]
theorem forestOrd_zero {ι : Type*} : forestOrd (0 : Forest ι) = 0 := by simp [forestOrd_def]

@[simp]
theorem forestOrd_singleton {ι : Type*} (T : DecTree ι) :
    forestOrd ({T} : Forest ι) = treeOrd T := by
  simp [forestOrd_def]

@[simp]
theorem forestOrd_add {ι : Type*} (F₁ F₂ : Forest ι) :
    forestOrd (F₁ + F₂) = forestOrd F₁ + forestOrd F₂ := by
  simp [forestOrd_def]

@[simp]
theorem treeOrd_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    treeOrd (DecTree.plant o k F) = (if o.1 = .t2 then 1 else 0) + forestOrd F := by
  rw [treeOrd, DecTree.fold_plant, forestOrd_def, Multiset.map_map]
  rfl

@[simp]
theorem treeOrd_leaf {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    treeOrd (leaf p k) = 0 := by simp [leaf_def]

/-- Every letter $T \in A$ has order $|T|_{\mathrm{ord}} = 1$. -/
theorem IsLetter.treeOrd_eq_one {ι : Type*} {T : DecTree ι} (h : IsLetter T) :
    treeOrd T = 1 := by
  rw [← DecTree.plant_eta T, treeOrd_plant, h.1, ite_eq_left rfl, forestOrd_def]
  have h0 : T.children.map treeOrd = Multiset.replicate T.children.card 0 := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun n hn ↦ ?_⟩
    rcases Multiset.mem_map.mp hn with ⟨c, hc, rfl⟩
    obtain ⟨ht1, hch⟩ := h.2 c hc
    rw [← DecTree.plant_eta c, treeOrd_plant, ht1, hch]; simp
  rw [h0, Multiset.sum_replicate, smul_zero, add_zero]

/-- Signed edge polynomial $P_{(\mathfrak{t},\mathfrak{p})}(k) =
(-1)^{\mathfrak{p}} P_{\mathfrak{t}}((-1)^{\mathfrak{p}} k)$ from Definition `dom_freq`. -/
noncomputable def edgePoly {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (o : EdgeLabel) (k : SymFreq ι) : FreqPoly ι d :=
  MvPolynomial.C (o.2.sign : ℝ) * P o.1 (o.2.sign • k)

theorem edgePoly_def {ι : Type*} {d : ℕ} (P : EdgeType → SymFreq ι → FreqPoly ι d)
    (o : EdgeLabel) (k : SymFreq ι) :
    edgePoly P o k = MvPolynomial.C (o.2.sign : ℝ) * P o.1 (o.2.sign • k) := by rfl

/-- Dispersion edge polynomial pair $P_{\mathfrak{t}_1}(k) = -\mathcal{L}(\nabla)(k)$ and
$P_{\mathfrak{t}_2}(k) = \mathcal{L}(\nabla)(k)$ attached to a `DispersionSymbol`. -/
noncomputable def dispBasePoly {ι : Type*} {d σ : ℕ} (L : DispersionSymbol d σ) :
    EdgeType → SymFreq ι → FreqPoly ι d
  | .t1, k => -L.evalSym k
  | .t2, k => L.evalSym k

@[simp]
theorem dispBasePoly_t1 {ι : Type*} {d σ : ℕ} (L : DispersionSymbol d σ) (k : SymFreq ι) :
    dispBasePoly L .t1 k = -L.evalSym k := by rfl

@[simp]
theorem dispBasePoly_t2 {ι : Type*} {d σ : ℕ} (L : DispersionSymbol d σ) (k : SymFreq ι) :
    dispBasePoly L .t2 k = L.evalSym k := by rfl

/-- Recursive phase map $\mathscr{F}(T)$ on decorated trees (Definition `dom_freq`). -/
noncomputable def treePhase {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (T : DecTree ι) : FreqPoly ι d :=
  DecTree.fold (fun o k cs ↦ edgePoly P o k + (cs.map Prod.snd).sum) T

/-- Recursive phase map $\mathscr{F}(F) = \sum_{T \in F} \mathscr{F}(T)$ on forests
(Definition `dom_freq`). -/
noncomputable def forestPhase {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (F : Forest ι) : FreqPoly ι d :=
  (F.map (treePhase P)).sum

theorem forestPhase_def {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (F : Forest ι) :
    forestPhase P F = (F.map (treePhase P)).sum := by rfl

@[simp]
theorem forestPhase_zero {ι : Type*} {d : ℕ} (P : EdgeType → SymFreq ι → FreqPoly ι d) :
    forestPhase P (0 : Forest ι) = 0 := by simp [forestPhase_def]

@[simp]
theorem forestPhase_singleton {ι : Type*} {d : ℕ} (P : EdgeType → SymFreq ι → FreqPoly ι d)
    (T : DecTree ι) : forestPhase P ({T} : Forest ι) = treePhase P T := by
  simp [forestPhase_def]

@[simp]
theorem forestPhase_add {ι : Type*} {d : ℕ} (P : EdgeType → SymFreq ι → FreqPoly ι d)
    (F₁ F₂ : Forest ι) :
    forestPhase P (F₁ + F₂) = forestPhase P F₁ + forestPhase P F₂ := by
  simp [forestPhase_def]

@[simp]
theorem treePhase_plant {ι : Type*} {d : ℕ} (P : EdgeType → SymFreq ι → FreqPoly ι d)
    (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    treePhase P (DecTree.plant o k F) = edgePoly P o k + forestPhase P F := by
  rw [treePhase, DecTree.fold_plant, forestPhase_def, Multiset.map_map]
  rfl

/-! ### 3. Frequency erasure $\mathcal{P}^0$ and symmetry factor $S(T)$ -/

/-- Frequency-erasure projection $\mathcal{P}^0$ setting every node frequency decoration to `0`. -/
noncomputable def eraseFreq {ι : Type*} (T : DecTree ι) : DecTree ι :=
  DecTree.fold (fun o _ cs ↦ DecTree.plant o 0 (cs.map Prod.snd)) T

@[simp]
theorem eraseFreq_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    eraseFreq (DecTree.plant o k F) = DecTree.plant o 0 (F.map eraseFreq) := by
  rw [eraseFreq, DecTree.fold_plant, Multiset.map_map]
  rfl

@[simp]
theorem eraseFreq_idem {ι : Type*} (T : DecTree ι) : eraseFreq (eraseFreq T) = eraseFreq T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [eraseFreq_plant, eraseFreq_plant, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun c hc ↦ ih c hc

/-- Symmetry factor $S(T)$ of a planted decorated tree (`\eqref{symmetry_factor}`), computed from
its edge-only shape $\mathcal{P}^0(T)$. -/
noncomputable def treeSymFactor {ι : Type*} (T : DecTree ι) : ℕ := by
  classical
  exact DecTree.fold
    (fun _ _ cs ↦
      let shapes := cs.map (fun p ↦ (eraseFreq p.1, p.2))
      ∏ s ∈ shapes.toFinset, s.2 ^ (shapes.count s) * (shapes.count s).factorial)
    T

/-- Symmetry factor $S(F)$ of a forest of decorated trees. -/
noncomputable def forestSymFactor {ι : Type*} (F : Forest ι) : ℕ := by
  classical
  let shapes := F.map (fun c ↦ (eraseFreq c, treeSymFactor c))
  exact ∏ s ∈ shapes.toFinset, s.2 ^ (shapes.count s) * (shapes.count s).factorial

/-- Recursive formula `\eqref{symmetry_factor}` for `treeSymFactor` on `DecTree.plant`. -/
theorem treeSymFactor_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    treeSymFactor (DecTree.plant o k F) = forestSymFactor F := by
  classical
  rw [treeSymFactor, DecTree.fold_plant, forestSymFactor]
  simp only [Multiset.map_map, Function.comp_def]
  rfl

theorem treeSymFactor_eraseFreq {ι : Type*} (T : DecTree ι) :
    treeSymFactor (eraseFreq T) = treeSymFactor T := by
  classical
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [eraseFreq_plant, treeSymFactor_plant, treeSymFactor_plant, forestSymFactor, forestSymFactor]
    have heq : (F.map eraseFreq).map (fun c ↦ (eraseFreq c, treeSymFactor c)) =
        F.map (fun c ↦ (eraseFreq c, treeSymFactor c)) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun c hc ↦ Prod.ext (eraseFreq_idem c) (ih c hc)
    simp only [heq]

private lemma multiset_count_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : Multiset α) (a : α) :
    (s.map f).count (f a) = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    simp [Multiset.count_cons, hf.eq_iff, ih]

/-- Symmetry factor of a forest expressed directly via counts of edge-only shapes
`F.map eraseFreq`. -/
theorem forestSymFactor_eq_prod_eraseFreq {ι : Type*} (F : Forest ι) :
    forestSymFactor F = by
      classical
      exact ∏ S ∈ (F.map eraseFreq).toFinset,
        (treeSymFactor S) ^ ((F.map eraseFreq).count S) *
          ((F.map eraseFreq).count S).factorial := by
  classical
  rw [forestSymFactor]
  let g : DecTree ι → DecTree ι × ℕ := fun S ↦ (S, treeSymFactor S)
  have hg_inj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).1
  have hshapes : (F.map fun c ↦ (eraseFreq c, treeSymFactor c)) = (F.map eraseFreq).map g := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ ↦ by
      simp [g, treeSymFactor_eraseFreq]
  rw [hshapes, Multiset.toFinset_map, Finset.prod_image (fun _ _ _ _ h ↦ hg_inj h)]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  rw [multiset_count_map_of_injective hg_inj]

@[simp]
theorem forestSymFactor_zero {ι : Type*} : forestSymFactor (0 : Forest ι) = 1 := by
  classical simp [forestSymFactor_eq_prod_eraseFreq]

@[simp]
theorem treeSymFactor_leaf {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    treeSymFactor (leaf p k) = 1 := by simp [leaf_def, treeSymFactor_plant]

/-- Every symmetry factor `treeSymFactor T` is strictly positive. -/
theorem treeSymFactor_pos {ι : Type*} (T : DecTree ι) : 0 < treeSymFactor T := by
  classical
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [treeSymFactor_plant, forestSymFactor_eq_prod_eraseFreq]
    refine Finset.prod_pos fun S hS ↦ Nat.mul_pos (Nat.pow_pos ?_) (Nat.factorial_pos _)
    rcases Multiset.mem_map.mp (Multiset.mem_toFinset.mp hS) with ⟨c, hc, rfl⟩
    rw [treeSymFactor_eraseFreq]
    exact ih c hc

end Papers.arxiv_2511_07838
