module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.InterlacingMaya
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Data.ZMod.Basic

/-!
# Conifold Quiver, Bricks, and Pyramid Partitions

Formalization of Section 2.2 of Yijie Lin, *On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex* (`arXiv:2512.24196v2`), together with the canonical
brick grids $\mathbf{S}_k(i, j)$ and $\widetilde{\mathbf{S}}_k(i, j)$ from Section 3.1, under
standard Lean axioms.

## Source correspondence
- `\label{pyramidpartition}`, `\label{brick-relation}`: `ConifoldVertex`,
  `EdgeLabel`, `ConifoldEdge`, `ConifoldPathAlgebra`, `conifoldIdeal`, `ConifoldAlgebra`,
  `conifold_rel_v`, `conifold_rel_w`, `conifold_comm_vw_pow`, `conifold_swap_vw_pow`,
  `conifold_push_v_wv_pow`, `Brick`, `brickPos`, `brickColor`, `PyramidPartition`.
- `\label{interlacing1}`,
  `\label{characteristic-PP}`: `diagBrick`, `diagBrickEquiv`, `diagSliceColor`,
  `PyramidPartition.diagYoungDiagram`, `IsPyramidInterlacingChain`, `antiDiagBrick`,
  `antiDiagBrickEquiv`, `antiDiagSliceColor`, `PyramidPartition.antiDiagYoungDiagram`,
  `PyramidPartition.ofDiagChain`, `diagSlicePyramidEquiv`, `antiDiagSlicePyramidEquiv`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2512_24196

open scoped BigOperators

/-! ### 1. Conifold quiver $P$ and edge labels -/

/-- Vertex set $\{0, a, b, c\}$ of the conifold quiver $P$. -/
inductive ConifoldVertex : Type | v0 | va | vb | vc deriving DecidableEq, Repr
namespace ConifoldVertex
instance instFintype : Fintype ConifoldVertex :=
  ⟨{.v0, .va, .vb, .vc}, fun u ↦ by cases u <;> decide⟩
/-- Color in $\mathbb{Z}_2 \times \mathbb{Z}_2$ of a conifold vertex. -/
def toZ2Z2 : ConifoldVertex → ZMod 2 × ZMod 2
  | .v0 => (0, 0) | .va => (1, 0) | .vb => (0, 1) | .vc => (1, 1)
/-- Inverse map from $\mathbb{Z}_2 \times \mathbb{Z}_2$ to `ConifoldVertex`. -/
def ofZ2Z2 (g : ZMod 2 × ZMod 2) : ConifoldVertex :=
  if g.1 = 0 then (if g.2 = 0 then .v0 else .vb) else (if g.2 = 0 then .va else .vc)
/-- Bijection between `ConifoldVertex` and $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def equivZ2Z2 : ConifoldVertex ≃ ZMod 2 × ZMod 2 := ⟨toZ2Z2, ofZ2Z2, by decide, by decide⟩
theorem toZ2Z2_injective : Function.Injective toZ2Z2 := equivZ2Z2.injective
/-- Bipartite parity: `true` on $\{0, c\}$ and `false` on $\{a, b\}$. -/
def isEven : ConifoldVertex → Bool | .v0 | .vc => true | .va | .vb => false
@[simp] theorem toZ2Z2_v0 : v0.toZ2Z2 = (0, 0) := rfl
@[simp] theorem toZ2Z2_va : va.toZ2Z2 = (1, 0) := rfl
@[simp] theorem toZ2Z2_vb : vb.toZ2Z2 = (0, 1) := rfl
@[simp] theorem toZ2Z2_vc : vc.toZ2Z2 = (1, 1) := rfl
end ConifoldVertex
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
/-- The four edge labels $\{v_1, v_2, w_1, w_2\}$ of the conifold quiver $P$. -/
inductive EdgeLabel : Type | v1 | v2 | w1 | w2 deriving DecidableEq, Repr
namespace EdgeLabel
instance instFintype : Fintype EdgeLabel := ⟨{.v1, .v2, .w1, .w2}, fun x ↦ by cases x <;> decide⟩
/-- Whether an edge label belongs to $\{v_1, v_2\}$ (`true`) or $\{w_1, w_2\}$ (`false`). -/
def isV : EdgeLabel → Bool | .v1 | .v2 => true | .w1 | .w2 => false
/-- Subscript index in `Fin 2` (`0` for subscript $1$, `1` for subscript $2$). -/
def subIdx : EdgeLabel → Fin 2 | .v1 | .w1 => 0 | .v2 | .w2 => 1
/-- Unique edge label of given `isV` parity and `Fin 2` subscript. -/
def ofParityIdx : Bool → Fin 2 → EdgeLabel
  | true, ⟨0, _⟩ => .v1 | true, _ => .v2 | false, ⟨0, _⟩ => .w1 | false, _ => .w2
/-- Edge label $v_{i+1}$ for $i \in \mathrm{Fin}\,2$. -/
def vOfFin (i : Fin 2) : EdgeLabel := ofParityIdx true i
/-- Edge label $w_{j+1}$ for $j \in \mathrm{Fin}\,2$. -/
def wOfFin (j : Fin 2) : EdgeLabel := ofParityIdx false j
/-- Group step in $\mathbb{Z}_2 \times \mathbb{Z}_2$ induced by traversing an edge label. -/
def z2z2Step : EdgeLabel → ZMod 2 × ZMod 2 | .v1 | .w1 => (1, 0) | .v2 | .w2 => (0, 1)
/-- Step vector in $\mathbb{Z}^3$: $v_1=(-1,0,1)$, $v_2=(1,0,1)$, $w_1=(0,-1,1)$, $w_2=(0,1,1)$. -/
def vec3 : EdgeLabel → ℤ × ℤ × ℤ
  | .v1 => (-1, 0, 1) | .v2 => (1, 0, 1) | .w1 => (0, -1, 1) | .w2 => (0, 1, 1)
/-- Involution on `EdgeLabel` exchanging $w_1 \leftrightarrow w_2$ and fixing $v_1, v_2$. -/
def swapW : EdgeLabel → EdgeLabel | .v1 => .v1 | .v2 => .v2 | .w1 => .w2 | .w2 => .w1
@[simp] theorem swapW_swapW (l : EdgeLabel) : l.swapW.swapW = l := by cases l <;> rfl
@[simp] theorem isV_swapW (l : EdgeLabel) : l.swapW.isV = l.isV := by cases l <;> rfl
@[simp] theorem isV_ofParityIdx (b : Bool) (i : Fin 2) : (ofParityIdx b i).isV = b := by
  rcases fin2_cases i with rfl | rfl <;> cases b <;> rfl
@[simp] theorem subIdx_ofParityIdx (b : Bool) (i : Fin 2) : (ofParityIdx b i).subIdx = i := by
  rcases fin2_cases i with rfl | rfl <;> cases b <;> rfl
@[simp] theorem ofParityIdx_isV_subIdx (l : EdgeLabel) : ofParityIdx l.isV l.subIdx = l := by
  cases l <;> rfl
@[simp] theorem ofParityIdx_zero (b : Bool) : ofParityIdx b 0 = if b then .v1 else .w1 := by
  cases b <;> rfl
@[simp] theorem ofParityIdx_one (b : Bool) : ofParityIdx b 1 = if b then .v2 else .w2 := by
  cases b <;> rfl
end EdgeLabel
/-- Target vertex in $P$ reached from `u` along an arrow of subscript `l.subIdx`. -/
def nextVertex : ConifoldVertex → EdgeLabel → ConifoldVertex
  | .v0, .v1 | .v0, .w1 => .va | .v0, .v2 | .v0, .w2 => .vb
  | .va, .v1 | .va, .w1 => .v0 | .va, .v2 | .va, .w2 => .vc
  | .vb, .v1 | .vb, .w1 => .vc | .vb, .v2 | .vb, .w2 => .v0
  | .vc, .v1 | .vc, .w1 => .vb | .vc, .v2 | .vc, .w2 => .va
@[simp] theorem toZ2Z2_nextVertex (u : ConifoldVertex) (l : EdgeLabel) :
    (nextVertex u l).toZ2Z2 = u.toZ2Z2 + l.z2z2Step := by cases u <;> cases l <;> decide
@[simp] theorem isEven_nextVertex (u : ConifoldVertex) (l : EdgeLabel) :
    (nextVertex u l).isEven = !u.isEven := by cases u <;> cases l <;> rfl
/-- Directed arrow from `u` to `v` in the conifold quiver $P$. -/
@[ext] structure ConifoldEdge (u v : ConifoldVertex) : Type where
  /-- Edge label in $\{v_1, v_2, w_1, w_2\}$. -/
  label : EdgeLabel
  /-- Source-vertex parity compatibility (`v` at $\{0, c\}$, `w` at $\{a, b\}$). -/
  valid_source : label.isV = u.isEven
  /-- Target-vertex transition in the conifold quiver diagram. -/
  target_eq : v = nextVertex u label
  deriving DecidableEq
instance instQuiverConifoldVertex : Quiver ConifoldVertex where Hom := ConifoldEdge
instance instDecidableEqHom (u v : ConifoldVertex) : DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (ConifoldEdge u v))
instance instFintypeConifoldEdge (u v : ConifoldVertex) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv {l : EdgeLabel // l.isV = u.isEven ∧ v = nextVertex u l}
    ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2⟩, fun e ↦ ⟨e.label, e.valid_source, e.target_eq⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Arrow $v_1 \colon 0 \to a$ in $P$. -/
def arrow0v1 : ConifoldVertex.v0 ⟶ ConifoldVertex.va := ⟨.v1, rfl, rfl⟩
/-- Arrow $v_2 \colon 0 \to b$ in $P$. -/
def arrow0v2 : ConifoldVertex.v0 ⟶ ConifoldVertex.vb := ⟨.v2, rfl, rfl⟩
/-- Arrow $w_1 \colon a \to 0$ in $P$. -/
def arrowAw1 : ConifoldVertex.va ⟶ ConifoldVertex.v0 := ⟨.w1, rfl, rfl⟩
/-- Arrow $w_2 \colon a \to c$ in $P$. -/
def arrowAw2 : ConifoldVertex.va ⟶ ConifoldVertex.vc := ⟨.w2, rfl, rfl⟩
/-- Arrow $w_1 \colon b \to c$ in $P$. -/
def arrowBw1 : ConifoldVertex.vb ⟶ ConifoldVertex.vc := ⟨.w1, rfl, rfl⟩
/-- Arrow $w_2 \colon b \to 0$ in $P$. -/
def arrowBw2 : ConifoldVertex.vb ⟶ ConifoldVertex.v0 := ⟨.w2, rfl, rfl⟩
/-- Arrow $v_1 \colon c \to b$ in $P$. -/
def arrowCv1 : ConifoldVertex.vc ⟶ ConifoldVertex.vb := ⟨.v1, rfl, rfl⟩
/-- Arrow $v_2 \colon c \to a$ in $P$. -/
def arrowCv2 : ConifoldVertex.vc ⟶ ConifoldVertex.va := ⟨.v2, rfl, rfl⟩
theorem conifoldEdge_mem_eight {u v : ConifoldVertex} (e : u ⟶ v) :
    (⟨u, v, e⟩ : Σ a b : ConifoldVertex, a ⟶ b) ∈
      ([⟨.v0, .va, arrow0v1⟩, ⟨.v0, .vb, arrow0v2⟩, ⟨.va, .v0, arrowAw1⟩, ⟨.va, .vc, arrowAw2⟩,
        ⟨.vb, .vc, arrowBw1⟩, ⟨.vb, .v0, arrowBw2⟩, ⟨.vc, .vb, arrowCv1⟩, ⟨.vc, .va, arrowCv2⟩] :
          List (Σ a b : ConifoldVertex, a ⟶ b)) := by
  rcases e with ⟨lbl, hsrc, rfl⟩; cases u <;> cases lbl <;> cases hsrc <;> decide
theorem card_conifoldEdges : Fintype.card (Σ a b : ConifoldVertex, a ⟶ b) = 8 := by decide
private lemma isEven_flip_of_edge {u v : ConifoldVertex} (e : u ⟶ v) : v.isEven = !u.isEven :=
  e.target_eq ▸ isEven_nextVertex u e.label
/-- Unique outgoing arrow from `u` carrying a valid edge label `l`. -/
def outEdge (u : ConifoldVertex) (l : EdgeLabel) (hl : l.isV = u.isEven) : u ⟶ nextVertex u l :=
  ⟨l, hl, rfl⟩
/-- Target vertex of step `idx ∈ Fin 2` from `u`. -/
def stepVertex (u : ConifoldVertex) (idx : Fin 2) : ConifoldVertex :=
  nextVertex u (EdgeLabel.ofParityIdx u.isEven idx)
/-- Unique outgoing arrow from `u` with subscript `idx ∈ Fin 2`. -/
def stepEdge (u : ConifoldVertex) (idx : Fin 2) : u ⟶ stepVertex u idx :=
  outEdge u (EdgeLabel.ofParityIdx u.isEven idx) (EdgeLabel.isV_ofParityIdx u.isEven idx)
@[simp] theorem isEven_stepVertex (u : ConifoldVertex) (idx : Fin 2) :
    (stepVertex u idx).isEven = !u.isEven := isEven_flip_of_edge (stepEdge u idx)
/-! ### 2. Path algebra $R P$, F-term ideal $\mathcal{I}$, and quotient $A = R P / \mathcal{I}$ -/
/-- Path algebra $R P$ with left-to-right word multiplication $B_1 \cdot B_2 = B_1 B_2$. -/
abbrev ConifoldPathAlgebra (R : Type*) [CommRing R] : Type _ :=
  MulOpposite (TauCeti.pathAlgebra R ConifoldVertex)
/-- Basis element in `ConifoldPathAlgebra R` attached to a directed path `p` in $P$. -/
noncomputable def wordElem (R : Type*) [CommRing R] {u v : ConifoldVertex} (p : Quiver.Path u v) :
    ConifoldPathAlgebra R := MulOpposite.op (TauCeti.PathAlgebra.ofPath ⟨u, v, p⟩)
@[simp] theorem wordElem_mul_of_comp (R : Type*) [CommRing R] {u v w : ConifoldVertex}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    wordElem R p * wordElem R q = wordElem R (p.comp q) := by simp [wordElem, ← MulOpposite.op_mul]
@[simp] theorem wordElem_mul_of_ne (R : Type*) [CommRing R] {u₁ v₁ u₂ v₂ : ConifoldVertex}
    (p : Quiver.Path u₁ v₁) (q : Quiver.Path u₂ v₂) (hne : v₁ ≠ u₂) :
    wordElem R p * wordElem R q = 0 := by
  rw [wordElem, wordElem, ← MulOpposite.op_mul,
    TauCeti.PathAlgebra.ofPath_mul_ofPath_of_not_composable hne, MulOpposite.op_zero]
/-- Sum of all arrows carrying edge label `l` in `ConifoldPathAlgebra R`. -/
noncomputable def labelElem (R : Type*) [CommRing R] : EdgeLabel → ConifoldPathAlgebra R
  | .v1 => wordElem R arrow0v1.toPath + wordElem R arrowCv1.toPath
  | .v2 => wordElem R arrow0v2.toPath + wordElem R arrowCv2.toPath
  | .w1 => wordElem R arrowAw1.toPath + wordElem R arrowBw1.toPath
  | .w2 => wordElem R arrowAw2.toPath + wordElem R arrowBw2.toPath
@[simp] theorem wordElem_cons (R : Type*) [CommRing R] {u v w : ConifoldVertex}
    (p : Quiver.Path u v) (e : v ⟶ w) :
    wordElem R (p.cons e) = wordElem R p * labelElem R e.label := by
  have h10 : ConifoldVertex.v0 ≠ ConifoldVertex.vc := by decide
  have h20 : ConifoldVertex.va ≠ ConifoldVertex.vb := by decide
  rcases e with ⟨lbl, hsrc, rfl⟩; cases v <;> cases lbl <;> cases hsrc <;> (
    dsimp only [labelElem, nextVertex]; rw [mul_add]
    (try rw [wordElem_mul_of_ne R p _ h10, add_zero])
    (try rw [wordElem_mul_of_ne R p _ h10.symm, zero_add])
    (try rw [wordElem_mul_of_ne R p _ h20, add_zero])
    (try rw [wordElem_mul_of_ne R p _ h20.symm, zero_add]); rw [wordElem_mul_of_comp]; rfl)
/-- Generating set of the four cubic F-term elements in `ConifoldPathAlgebra R`. -/
noncomputable def conifoldGeneratorSet (R : Type*) [CommRing R] : Set (ConifoldPathAlgebra R) :=
  (Set.range fun i : Fin 2 ↦ labelElem R .v1 * labelElem R (.wOfFin i) * labelElem R .v2 -
    labelElem R .v2 * labelElem R (.wOfFin i) * labelElem R .v1) ∪
  (Set.range fun j : Fin 2 ↦ labelElem R .w1 * labelElem R (.vOfFin j) * labelElem R .w2 -
    labelElem R .w2 * labelElem R (.vOfFin j) * labelElem R .w1)
/-- Two-sided F-term ideal $\mathcal{I}$ of `ConifoldPathAlgebra R`. -/
noncomputable def conifoldIdeal (R : Type*) [CommRing R] :
    TwoSidedIdeal (ConifoldPathAlgebra R) := TwoSidedIdeal.span (conifoldGeneratorSet R)
/-- Noncommutative conifold quotient algebra $A = R P / \mathcal{I}$. -/
abbrev ConifoldAlgebra (R : Type*) [CommRing R] : Type _ := (conifoldIdeal R).ringCon.Quotient
/-- Canonical $R$-algebra quotient projection $R P \to A = R P / \mathcal{I}$. -/
noncomputable def conifoldQuotMk (R : Type*) [CommRing R] :
    ConifoldPathAlgebra R →ₐ[R] ConifoldAlgebra R := RingCon.mkₐ R (conifoldIdeal R).ringCon
theorem conifoldQuotMk_eq_iff (R : Type*) [CommRing R] {x y : ConifoldPathAlgebra R} :
    conifoldQuotMk R x = conifoldQuotMk R y ↔ x - y ∈ conifoldIdeal R :=
  Quotient.eq''.trans ((conifoldIdeal R).rel_iff x y)
/-- Generator $v_{i+1}$ ($i \in \mathrm{Fin}\,2$) in `ConifoldAlgebra R`. -/
noncomputable def genV (R : Type*) [CommRing R] (i : Fin 2) : ConifoldAlgebra R :=
  conifoldQuotMk R (labelElem R (.vOfFin i))
/-- Generator $w_{j+1}$ ($j \in \mathrm{Fin}\,2$) in `ConifoldAlgebra R`. -/
noncomputable def genW (R : Type*) [CommRing R] (j : Fin 2) : ConifoldAlgebra R :=
  conifoldQuotMk R (labelElem R (.wOfFin j))
/-- Image $[B] \in A$ of a directed path $B$ in `ConifoldAlgebra R`. -/
noncomputable def wordQuot (R : Type*) [CommRing R] {u v : ConifoldVertex} (p : Quiver.Path u v) :
    ConifoldAlgebra R := conifoldQuotMk R (wordElem R p)
@[simp] theorem wordQuot_comp (R : Type*) [CommRing R] {u v w : ConifoldVertex}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    wordQuot R (p.comp q) = wordQuot R p * wordQuot R q := by
  simp [wordQuot, ← wordElem_mul_of_comp]
/-! ### 3. Word commutation relations in `ConifoldAlgebra R` -/

private lemma genV_w_genV_zero_one (R : Type*) [CommRing R] (i : Fin 2) :
    genV R 0 * genW R i * genV R 1 = genV R 1 * genW R i * genV R 0 := by
  simp only [genV, genW, EdgeLabel.vOfFin, EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one,
    ↓reduceIte, ← map_mul]
  exact (conifoldQuotMk_eq_iff R).mpr (TwoSidedIdeal.subset_span (Or.inl ⟨i, rfl⟩))
private lemma genW_v_genW_zero_one (R : Type*) [CommRing R] (j : Fin 2) :
    genW R 0 * genV R j * genW R 1 = genW R 1 * genV R j * genW R 0 := by
  simp only [genV, genW, EdgeLabel.wOfFin, EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one,
    Bool.false_eq_true, ↓reduceIte, ← map_mul]
  exact (conifoldQuotMk_eq_iff R).mpr (TwoSidedIdeal.subset_span (Or.inr ⟨j, rfl⟩))
private lemma genV_swap (R : Type*) [CommRing R] (a i b : Fin 2) :
    genV R a * genW R i * genV R b = genV R b * genW R i * genV R a := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    first | rfl | exact genV_w_genV_zero_one R i | exact (genV_w_genV_zero_one R i).symm
private lemma genW_swap (R : Type*) [CommRing R] (a j b : Fin 2) :
    genW R a * genV R j * genW R b = genW R b * genV R j * genW R a := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    first | rfl | exact genW_v_genW_zero_one R j | exact (genW_v_genW_zero_one R j).symm
private lemma commute_genV_mul_genW (R : Type*) [CommRing R] (i j k l : Fin 2) :
    Commute (genV R i * genW R j) (genV R k * genW R l) := by
  change (genV R i * genW R j) * (genV R k * genW R l) =
    (genV R k * genW R l) * (genV R i * genW R j)
  calc (genV R i * genW R j) * (genV R k * genW R l)
      = (genV R i * genW R j * genV R k) * genW R l := by simp [mul_assoc]
    _ = genV R k * (genW R j * genV R i * genW R l) := by rw [genV_swap]; simp [mul_assoc]
    _ = (genV R k * genW R l) * (genV R i * genW R j) := by rw [genW_swap]; simp [mul_assoc]
private lemma push_genV_pow (R : Type*) [CommRing R] (n i j : Fin 2) :
    ∀ s : ℕ, genV R n * (genW R i * genV R j) ^ s = (genV R j * genW R i) ^ s * genV R n
  | 0 => by simp
  | s + 1 => calc genV R n * (genW R i * genV R j) ^ (s + 1)
      _ = (genV R j * genW R i) ^ s * (genV R n * genW R i * genV R j) := by
            rw [pow_succ, ← mul_assoc, push_genV_pow R n i j s]; simp [mul_assoc]
      _ = (genV R j * genW R i) ^ (s + 1) * genV R n := by
            rw [genV_swap, pow_succ]; simp [mul_assoc]
theorem conifold_rel_v {R : Type*} [CommRing R] (b₁ b₂ : ConifoldAlgebra R) (i : Fin 2) :
    b₁ * (genV R 0 * genW R i * genV R 1) * b₂ = b₁ * (genV R 1 * genW R i * genV R 0) * b₂ :=
  by rw [genV_w_genV_zero_one]
theorem conifold_rel_w {R : Type*} [CommRing R] (b₁ b₂ : ConifoldAlgebra R) (j : Fin 2) :
    b₁ * (genW R 0 * genV R j * genW R 1) * b₂ = b₁ * (genW R 1 * genV R j * genW R 0) * b₂ :=
  by rw [genW_v_genW_zero_one]
theorem conifold_comm_vw_pow {R : Type*} [CommRing R] (b₁ b₂ : ConifoldAlgebra R)
    (i j k l : Fin 2) (s t : ℕ) :
    b₁ * ((genV R i * genW R j) ^ s * (genV R k * genW R l) ^ t) * b₂ =
      b₁ * ((genV R k * genW R l) ^ t * (genV R i * genW R j) ^ s) * b₂ :=
  by rw [(commute_genV_mul_genW R i j k l).pow_pow s t]
theorem conifold_swap_vw_pow {R : Type*} [CommRing R] (b₁ b₂ : ConifoldAlgebra R)
    (i j : Fin 2) (s : ℕ) :
    b₁ * ((genV R i * genW R j) ^ s * (genV R j * genW R i) ^ s) * b₂ =
      b₁ * ((genV R i * genW R i) ^ s * (genV R j * genW R j) ^ s) * b₂ := by
  have h1 : (genV R i * genW R j) * (genV R j * genW R i) =
      (genV R i * genW R i) * (genV R j * genW R j) := calc
    (genV R i * genW R j) * (genV R j * genW R i)
      = genV R i * (genW R j * genV R j * genW R i) := by simp [mul_assoc]
    _ = (genV R i * genW R i) * (genV R j * genW R j) := by rw [genW_swap]; simp [mul_assoc]
  rw [← (commute_genV_mul_genW R i j j i).mul_pow, ← (commute_genV_mul_genW R i i j j).mul_pow, h1]
theorem conifold_push_v_wv_pow {R : Type*} [CommRing R] (b₁ b₂ : ConifoldAlgebra R)
    (n i j k l : Fin 2) (s t : ℕ) :
    b₁ * (genV R n * (genW R i * genV R j) ^ s * (genW R k * genV R l) ^ t) * b₂ =
      b₁ * ((genV R j * genW R i) ^ s * (genV R l * genW R k) ^ t * genV R n) * b₂ := by
  have hmid : genV R n * (genW R i * genV R j) ^ s * (genW R k * genV R l) ^ t =
      (genV R j * genW R i) ^ s * (genV R l * genW R k) ^ t * genV R n := by
    rw [push_genV_pow R n i j s, mul_assoc, push_genV_pow R n k l t, mul_assoc]
  rw [hmid]

/-! ### 4. Path F-term equivalence, bricks $\mathfrak{B}$, and $\mathbb{Z}^3$ lattice positions -/

/-- Terminal vertex of a cubic relation starting at `u` with middle subscript `m`. -/
def cubicTarget (u : ConifoldVertex) (m : Fin 2) : ConifoldVertex :=
  stepVertex (stepVertex (stepVertex u 0) m) 1
theorem cubicTarget_eq_swap (u : ConifoldVertex) (m : Fin 2) :
    cubicTarget u m = stepVertex (stepVertex (stepVertex u 1) m) 0 := by
  cases u <;> rcases fin2_cases m with rfl | rfl <;> rfl
/-- Cubic path $1 \cdot m \cdot 2$ ($v_1 w_{m+1} v_2$ at even `u`, $w_1 v_{m+1} w_2$ at odd `u`). -/
def cubicPath12 (u : ConifoldVertex) (m : Fin 2) : Quiver.Path u (cubicTarget u m) :=
  ((Quiver.Path.nil.cons (stepEdge u 0)).cons (stepEdge _ m)).cons (stepEdge _ 1)
/-- Cubic path $2 \cdot m \cdot 1$ ($v_2 w_{m+1} v_1$ at even `u`, $w_2 v_{m+1} w_1$ at odd `u`). -/
def cubicPath21 (u : ConifoldVertex) (m : Fin 2) : Quiver.Path u (cubicTarget u m) :=
  ((Quiver.Path.nil.cons (stepEdge u 1)).cons (stepEdge _ m)).cons
    ⟨EdgeLabel.ofParityIdx (stepVertex (stepVertex u 1) m).isEven 0,
     EdgeLabel.isV_ofParityIdx _ 0, cubicTarget_eq_swap u m⟩
/-- Equivalence relation on coterminal directed paths in $P$ generated by cubic F-term swaps. -/
inductive PathEquiv : ∀ {u v : ConifoldVertex}, Quiver.Path u v → Quiver.Path u v → Prop
  | cubic (u : ConifoldVertex) (m : Fin 2) : PathEquiv (cubicPath12 u m) (cubicPath21 u m)
  | refl {u v : ConifoldVertex} (p : Quiver.Path u v) : PathEquiv p p
  | symm {u v : ConifoldVertex} {p q : Quiver.Path u v} : PathEquiv p q → PathEquiv q p
  | trans {u v : ConifoldVertex} {p q r : Quiver.Path u v} :
      PathEquiv p q → PathEquiv q r → PathEquiv p r
  | comp_left {w u v : ConifoldVertex} (r : Quiver.Path w u) {p q : Quiver.Path u v} :
      PathEquiv p q → PathEquiv (r.comp p) (r.comp q)
  | comp_right {u v w : ConifoldVertex} {p q : Quiver.Path u v} (r : Quiver.Path v w) :
      PathEquiv p q → PathEquiv (p.comp r) (q.comp r)
/-- Setoid of `PathEquiv` on coterminal paths from `u` to `v`. -/
def pathEquivSetoid (u v : ConifoldVertex) : Setoid (Quiver.Path u v) :=
  ⟨@PathEquiv u v, ⟨PathEquiv.refl, PathEquiv.symm, PathEquiv.trans⟩⟩
private lemma pathEquiv_cons {u v w : ConifoldVertex} {p q : Quiver.Path u v} (e : v ⟶ w)
    (h : PathEquiv p q) : PathEquiv (p.cons e) (q.cons e) := PathEquiv.comp_right e.toPath h
private lemma wordQuot_cubicPath_eq (R : Type*) [CommRing R] (u : ConifoldVertex) (m : Fin 2) :
    wordQuot R (cubicPath12 u m) = wordQuot R (cubicPath21 u m) := by
  have h12 (a b c : EdgeLabel) :
      conifoldQuotMk R (wordElem R (.nil : Quiver.Path u u) * labelElem R a * labelElem R b *
        labelElem R c) = wordQuot R (.nil : Quiver.Path u u) *
        (conifoldQuotMk R (labelElem R a) * conifoldQuotMk R (labelElem R b) *
          conifoldQuotMk R (labelElem R c)) := by simp only [wordQuot, map_mul, mul_assoc]
  have hv0 : genV R 0 = conifoldQuotMk R (labelElem R .v1) := rfl
  have hv1 : genV R 1 = conifoldQuotMk R (labelElem R .v2) := rfl
  have hw0 : genW R 0 = conifoldQuotMk R (labelElem R .w1) := rfl
  have hw1 : genW R 1 = conifoldQuotMk R (labelElem R .w2) := rfl
  cases u <;> rcases fin2_cases m with rfl | rfl <;> (
    dsimp only [wordQuot, cubicPath12, cubicPath21, cubicTarget, stepEdge, outEdge, stepVertex,
      nextVertex, ConifoldVertex.isEven]
    rw [wordElem_cons, wordElem_cons, wordElem_cons, wordElem_cons, wordElem_cons, wordElem_cons,
      h12, h12]; simp only [EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one,
      Bool.false_eq_true, ↓reduceIte]
    (try rw [← hv0]); (try rw [← hv1]); (try rw [← hw0]); (try rw [← hw1])
    first | rw [genV_w_genV_zero_one] | rw [genW_v_genW_zero_one])
theorem PathEquiv.wordQuot_eq (R : Type*) [CommRing R] {u v : ConifoldVertex}
    {p q : Quiver.Path u v} (h : PathEquiv p q) : wordQuot R p = wordQuot R q := by
  induction h with
  | cubic u m => exact wordQuot_cubicPath_eq R u m | refl _ => rfl | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2 | comp_left _ _ ih => simp [ih]
  | comp_right _ _ ih => simp [ih]
/-- Lattice position in $\mathbb{Z}^3$ of a directed path in $P$. -/
def pathPos {u : ConifoldVertex} : ∀ {v : ConifoldVertex}, Quiver.Path u v → ℤ × ℤ × ℤ
  | _, .nil => (0, 0, 0) | _, .cons p e => pathPos p + e.label.vec3
@[simp] theorem pathPos_nil (u : ConifoldVertex) :
    pathPos (Quiver.Path.nil : Quiver.Path u u) = (0, 0, 0) := rfl
@[simp] theorem pathPos_cons {u v w : ConifoldVertex} (p : Quiver.Path u v) (e : v ⟶ w) :
    pathPos (p.cons e) = pathPos p + e.label.vec3 := rfl
@[simp] theorem pathPos_comp {u v w : ConifoldVertex} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    pathPos (p.comp q) = pathPos p + pathPos q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Quiver.Path.comp_cons, pathPos_cons, pathPos_cons, ih, add_assoc]
theorem PathEquiv.pathPos_eq {u v : ConifoldVertex} {p q : Quiver.Path u v} (h : PathEquiv p q) :
    pathPos p = pathPos q := by
  induction h with
  | cubic u m => cases u <;> rcases fin2_cases m with rfl | rfl <;> decide
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp_left _ _ ih => simp [ih] | comp_right _ _ ih => simp [ih]
private abbrev SiteIdx : Type := ConifoldVertex × ConifoldVertex × (ℤ × ℤ × ℤ)
private noncomputable def siteCoeff (R : Type*) [CommRing R] (s : SiteIdx) :
    ConifoldPathAlgebra R →+ R :=
  (TauCeti.PathAlgebra.liftLinear R fun x : TauCeti.Quiver.TotalPath ConifoldVertex ↦
    if (x.1, x.2.1, pathPos x.2.2) = s then (1 : R) else 0).toAddMonoidHom.comp
    MulOpposite.opAddEquiv.symm.toAddMonoidHom
@[simp] private lemma siteCoeff_single (R : Type*) [CommRing R] (s : SiteIdx)
    (x : TauCeti.Quiver.TotalPath ConifoldVertex) (r : R) :
    siteCoeff R s (MulOpposite.op (TauCeti.PathAlgebra.single x r)) =
      if (x.1, x.2.1, pathPos x.2.2) = s then r else 0 := by simp [siteCoeff]
@[simp] private lemma siteCoeff_wordElem (R : Type*) [CommRing R] (s : SiteIdx)
    {u v : ConifoldVertex} (p : Quiver.Path u v) :
    siteCoeff R s (wordElem R p) = if (u, v, pathPos p) = s then 1 else 0 := by
  simp [siteCoeff, wordElem]
private lemma siteCoeff_mul_left_single (R : Type*) [CommRing R] (s : SiteIdx)
    (a : TauCeti.Quiver.TotalPath ConifoldVertex) (r : R) (x : ConifoldPathAlgebra R) :
    siteCoeff R s (MulOpposite.op (TauCeti.PathAlgebra.single a r) * x) =
      if a.1 = s.1 then r * siteCoeff R (a.2.1, s.2.1, s.2.2 - pathPos a.2.2) x else 0 := by
  induction x using MulOpposite.rec' with | h x =>
  induction x using TauCeti.PathAlgebra.induction_linear with
  | zero => simp | add f g ihf ihg =>
    rw [MulOpposite.op_add, mul_add, map_add, map_add, ihf, ihg]; split_ifs <;> ring
  | single b c =>
    rcases s with ⟨us, vs, ps⟩; rcases a with ⟨u₁, v₁, p⟩; rcases b with ⟨u₂, v₂, q⟩
    rw [← MulOpposite.op_mul, siteCoeff_single]; by_cases h : v₁ = u₂
    · subst h; rw [TauCeti.PathAlgebra.single_mul_single_of_comp q p c r, siteCoeff_single]
      simp only [pathPos_comp, Prod.mk.injEq, eq_sub_iff_add_eq']; split_ifs <;> simp_all [mul_comm]
    · rw [TauCeti.PathAlgebra.single_mul_single_of_not_composable h c r, MulOpposite.op_zero,
        map_zero]; split_ifs <;> simp_all
private lemma siteCoeff_mul_right_single (R : Type*) [CommRing R] (s : SiteIdx)
    (b : TauCeti.Quiver.TotalPath ConifoldVertex) (c : R) (x : ConifoldPathAlgebra R) :
    siteCoeff R s (x * MulOpposite.op (TauCeti.PathAlgebra.single b c)) =
      if b.2.1 = s.2.1 then siteCoeff R (s.1, b.1, s.2.2 - pathPos b.2.2) x * c else 0 := by
  induction x using MulOpposite.rec' with | h x =>
  induction x using TauCeti.PathAlgebra.induction_linear with
  | zero => simp | add f g ihf ihg =>
    rw [MulOpposite.op_add, add_mul, map_add, map_add, ihf, ihg]; split_ifs <;> ring
  | single a r =>
    rcases s with ⟨us, vs, ps⟩; rcases a with ⟨u₁, v₁, p⟩; rcases b with ⟨u₂, v₂, q⟩
    rw [← MulOpposite.op_mul, siteCoeff_single]; by_cases h : v₁ = u₂
    · subst h; rw [TauCeti.PathAlgebra.single_mul_single_of_comp q p c r, siteCoeff_single]
      simp only [pathPos_comp, Prod.mk.injEq, eq_sub_iff_add_eq]; split_ifs <;> simp_all [mul_comm]
    · rw [TauCeti.PathAlgebra.single_mul_single_of_not_composable h c r, MulOpposite.op_zero,
        map_zero]; split_ifs <;> simp_all
private lemma siteCoeff_eq_zero_of_mem_ideal (R : Type*) [CommRing R]
    {x : ConifoldPathAlgebra R} (hx : x ∈ conifoldIdeal R) (s : SiteIdx) : siteCoeff R s x = 0 := by
  revert s; refine TwoSidedIdeal.span_induction (p := fun y _ ↦ ∀ s, siteCoeff R s y = 0)
    (fun g hg s ↦ ?_) (fun _ ↦ map_zero _) (fun a b _ _ ha hb s ↦ by rw [map_add, ha, hb, add_zero])
    (fun a _ ha s ↦ by rw [map_neg, ha, neg_zero]) (fun a y _ hy s ↦ ?_) (fun b y _ hy s ↦ ?_) hx
  · rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin2_cases i with rfl | rfl <;> (
      simp only [EdgeLabel.vOfFin, EdgeLabel.wOfFin, EdgeLabel.ofParityIdx_zero,
        EdgeLabel.ofParityIdx_one, Bool.false_eq_true, ↓reduceIte, labelElem, add_mul, mul_add,
        map_sub, map_add]
      repeat first
        | rw [wordElem_mul_of_comp] | rw [wordElem_mul_of_ne _ _ _ (by decide)] | rw [zero_mul]
      simp only [map_zero, add_zero, zero_add, siteCoeff_wordElem, Quiver.Hom.toPath, pathPos_comp,
        pathPos_cons, pathPos_nil]
      dsimp only [arrow0v1, arrow0v2, arrowAw1, arrowAw2, arrowBw1, arrowBw2, arrowCv1, arrowCv2,
        EdgeLabel.vec3]; norm_num; abel)
  · induction a using MulOpposite.rec' with | h a =>
    induction a using TauCeti.PathAlgebra.induction_linear with
    | zero => simp | single p r => rw [siteCoeff_mul_left_single, hy]; simp
    | add f g ihf ihg => rw [MulOpposite.op_add, add_mul, map_add, ihf, ihg, add_zero]
  · induction b using MulOpposite.rec' with | h b =>
    induction b using TauCeti.PathAlgebra.induction_linear with
    | zero => simp | single q c => rw [siteCoeff_mul_right_single, hy]; simp
    | add f g ihf ihg => rw [MulOpposite.op_add, mul_add, map_add, ihf, ihg, add_zero]
private inductive StepEdgeSpec (u : ConifoldVertex) : ∀ {v : ConifoldVertex}, (u ⟶ v) → Prop
  | mk (idx : Fin 2) : StepEdgeSpec u (stepEdge u idx)
private lemma stepEdgeSpec {u v : ConifoldVertex} (e : u ⟶ v) : StepEdgeSpec u e := by
  rcases e with ⟨lbl, hsrc, rfl⟩
  cases u <;> cases lbl <;> cases hsrc <;> first | exact StepEdgeSpec.mk 0 | exact StepEdgeSpec.mk 1
private def pathLabelCount (l : EdgeLabel) {u : ConifoldVertex} :
    ∀ {v : ConifoldVertex}, Quiver.Path u v → ℕ
  | _, .nil => 0 | _, .cons p e => pathLabelCount l p + if e.label = l then 1 else 0
private lemma pathLabelCount_comp (l : EdgeLabel) {u v w : ConifoldVertex}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    pathLabelCount l (p.comp q) = pathLabelCount l p + pathLabelCount l q := by
  induction q with
  | nil => simp [pathLabelCount]
  | cons q e ih => rw [Quiver.Path.comp_cons, pathLabelCount, pathLabelCount, ih, Nat.add_assoc]
private lemma PathEquiv.pathLabelCount_eq (l : EdgeLabel) {u v : ConifoldVertex}
    {p q : Quiver.Path u v} (h : PathEquiv p q) : pathLabelCount l p = pathLabelCount l q := by
  induction h with
  | cubic u m => cases u <;> rcases fin2_cases m with rfl | rfl <;> cases l <;> decide
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp_left _ _ ih => simp [pathLabelCount_comp, ih]
  | comp_right _ _ ih => simp [pathLabelCount_comp, ih]
private lemma pathPos_eq_of_counts {u v : ConifoldVertex} (p : Quiver.Path u v) :
    pathPos p = ((pathLabelCount .v2 p : ℤ) - (pathLabelCount .v1 p : ℤ),
       (pathLabelCount .w2 p : ℤ) - (pathLabelCount .w1 p : ℤ), (p.length : ℤ)) := by
  induction p with
  | nil => simp [pathLabelCount]
  | cons p e ih => rw [pathPos_cons, Quiver.Path.length_cons, ih]; cases h : e.label <;>
      simp [pathLabelCount, h, EdgeLabel.vec3, Prod.ext_iff] <;> omega
private lemma pathLength_eq_sum_counts {u v : ConifoldVertex} (p : Quiver.Path u v) :
    p.length = pathLabelCount .v1 p + pathLabelCount .v2 p +
      pathLabelCount .w1 p + pathLabelCount .w2 p := by
  induction p with
  | nil => simp [pathLabelCount]
  | cons p e ih =>
    rw [Quiver.Path.length_cons, ih]; cases h : e.label <;> simp [pathLabelCount, h] <;> omega
private lemma isEven_target_of_length {u v : ConifoldVertex} (p : Quiver.Path u v) :
    v.isEven = (if p.length % 2 = 0 then u.isEven else !u.isEven) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [isEven_flip_of_edge e, ih, Quiver.Path.length_cons]; by_cases h : p.length % 2 = 0
    · simp [h, show (p.length + 1) % 2 ≠ 0 by omega]
    · simp [h, show (p.length + 1) % 2 = 0 by omega]
private lemma vCount_add_eq_of_length {u v₁ v₂ : ConifoldVertex}
    (p : Quiver.Path u v₁) (q : Quiver.Path u v₂) (hlen : p.length = q.length) :
    pathLabelCount .v1 p + pathLabelCount .v2 p = pathLabelCount .v1 q + pathLabelCount .v2 q ∧
    pathLabelCount .w1 p + pathLabelCount .w2 p = pathLabelCount .w1 q + pathLabelCount .w2 q := by
  induction p generalizing v₂ with
  | nil => cases q with | nil => simp [pathLabelCount] | cons _ _ => simp at hlen
  | cons p ep ih => cases q with
    | nil => simp at hlen
    | cons q eq =>
      simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨ihv, ihw⟩ := ih q hlen
      have hpar : ep.label.isV = eq.label.isV := by
        rw [ep.valid_source, eq.valid_source, isEven_target_of_length p,
          isEven_target_of_length q, hlen]
      cases hp : ep.label <;> cases hq : eq.label <;> rw [hp, hq] at hpar <;> cases hpar <;>
        simp only [pathLabelCount, hp, hq, reduceCtorEq, ↓reduceIte] <;> omega
private lemma target_toZ2Z2_of_counts {u v : ConifoldVertex} (p : Quiver.Path u v) :
    v.toZ2Z2 = u.toZ2Z2 + (((pathLabelCount .v1 p + pathLabelCount .w1 p : ℕ) : ZMod 2),
       ((pathLabelCount .v2 p + pathLabelCount .w2 p : ℕ) : ZMod 2)) := by
  induction p with
  | nil => simp [pathLabelCount]
  | cons p e ih =>
    rcases e with ⟨lbl, hsrc, rfl⟩; simp only [pathLabelCount, toZ2Z2_nextVertex, ih]; cases lbl <;>
    · simp only [EdgeLabel.z2z2Step, reduceCtorEq, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one]
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
private lemma swap_three_edges (a : ConifoldVertex) (i₃ i₂ i₁ : Fin 2) (hne : i₃ ≠ i₁) :
    ∃ (b' c' : ConifoldVertex) (f₃ : a ⟶ b') (f₂ : b' ⟶ c')
      (f₁ : c' ⟶ stepVertex (stepVertex (stepVertex a i₃) i₂) i₁),
      f₁.label = (stepEdge a i₃).label ∧ PathEquiv
        (((Quiver.Path.nil.cons (stepEdge a i₃)).cons (stepEdge _ i₂)).cons (stepEdge _ i₁))
        (((Quiver.Path.nil.cons f₃).cons f₂).cons f₁) := by
  rcases fin2_cases i₃ with rfl | rfl <;> rcases fin2_cases i₁ with rfl | rfl
  · exact absurd rfl hne
  · rcases fin2_cases i₂ with rfl | rfl
    · cases a <;> exact ⟨_, _, stepEdge _ 1, stepEdge _ 0, stepEdge _ 0, rfl, .cubic _ 0⟩
    · cases a <;> exact ⟨_, _, stepEdge _ 1, stepEdge _ 1, stepEdge _ 0, rfl, .cubic _ 1⟩
  · rcases fin2_cases i₂ with rfl | rfl
    · cases a <;> exact ⟨_, _, stepEdge _ 0, stepEdge _ 0, stepEdge _ 1, rfl,
        (PathEquiv.cubic _ 0).symm⟩
    · cases a <;> exact ⟨_, _, stepEdge _ 0, stepEdge _ 1, stepEdge _ 1, rfl,
        (PathEquiv.cubic _ 1).symm⟩
  · exact absurd rfl hne
private lemma pull_label_to_end {u v : ConifoldVertex} (lbl : EdgeLabel) :
    ∀ (p : Quiver.Path u v) {w : ConifoldVertex} (e₁ : v ⟶ w),
      lbl.isV = e₁.label.isV → 1 ≤ pathLabelCount lbl (p.cons e₁) →
      ∃ (v' : ConifoldVertex) (p' : Quiver.Path u v') (e' : v' ⟶ w),
        e'.label = lbl ∧ PathEquiv (p.cons e₁) (p'.cons e')
  | p, w, e₁, hpar, hcnt => by
    by_cases heq : e₁.label = lbl
    · exact ⟨v, p, e₁, heq, .refl _⟩
    · have hcnt1 : 1 ≤ pathLabelCount lbl p := by
        simpa only [pathLabelCount, heq, ↓reduceIte, add_zero] using hcnt
      cases p with
      | nil => simp [pathLabelCount] at hcnt1
      | cons p₂ e₂ =>
        have hpar2 : e₂.label.isV = !lbl.isV := by
          rw [e₂.valid_source, hpar, e₁.valid_source, isEven_flip_of_edge e₂, Bool.not_not]
        have hne2 : e₂.label ≠ lbl := fun h ↦ by rw [h] at hpar2; cases lbl.isV <;> simp at hpar2
        have hcnt2 : 1 ≤ pathLabelCount lbl p₂ := by
          simpa only [pathLabelCount, hne2, ↓reduceIte, add_zero] using hcnt1
        cases p₂ with
        | nil => simp [pathLabelCount] at hcnt2
        | cons p₃ e₃ =>
          have hpar3 : lbl.isV = e₃.label.isV := by
            rw [e₃.valid_source, hpar, e₁.valid_source, isEven_flip_of_edge e₂,
              isEven_flip_of_edge e₃, Bool.not_not]
          obtain ⟨a, p', e₃', he₃', hp₃⟩ := pull_label_to_end lbl p₃ e₃ hpar3 hcnt2
          have hstep1 := pathEquiv_cons e₁ (pathEquiv_cons e₂ hp₃)
          rcases stepEdgeSpec e₃' with ⟨i₃⟩; rcases stepEdgeSpec e₂ with ⟨i₂⟩
          rcases stepEdgeSpec e₁ with ⟨i₁⟩
          have hi : i₃ ≠ i₁ := fun h ↦ heq (by subst h; rw [← he₃']; simp [stepEdge, outEdge])
          obtain ⟨b', c', f₃, f₂, f₁, hf₁, hswap⟩ := swap_three_edges a i₃ i₂ i₁ hi
          refine ⟨c', (p'.cons f₃).cons f₂, f₁, hf₁.trans he₃', hstep1.trans ?_⟩
          simpa only [Quiver.Path.comp_cons, Quiver.Path.comp_nil] using
            PathEquiv.comp_left p' hswap
private lemma pathEquiv_of_counts_eq {u : ConifoldVertex} :
    ∀ (n : ℕ) {v : ConifoldVertex} (p q : Quiver.Path u v),
      p.length = n → (∀ l : EdgeLabel, pathLabelCount l p = pathLabelCount l q) → PathEquiv p q
  | 0, _, p, q, hp, hcnt => by
    cases p with
    | nil => cases q with
      | nil => exact .refl _ | cons _ e => have hc := hcnt e.label; simp [pathLabelCount] at hc
    | cons _ _ => simp at hp
  | n + 1, _, p, q, hp, hcnt => by
    cases p with
    | nil => simp at hp
    | @cons vp _ p₁ e₁ => cases q with
      | nil => have hc := hcnt e₁.label; simp [pathLabelCount] at hc
      | @cons vq _ q₁ f₁ =>
        have hpar : f₁.label.isV = e₁.label.isV := by
          have hv1 := isEven_flip_of_edge e₁; have hv2 := isEven_flip_of_edge f₁
          rw [f₁.valid_source, e₁.valid_source]
          cases hvp : vp.isEven <;> cases hvq : vq.isEven <;> simp_all
        have hpos : 1 ≤ pathLabelCount f₁.label (p₁.cons e₁) := by
          rw [hcnt f₁.label]; simp [pathLabelCount]
        obtain ⟨v', p', e', he', hp'⟩ := pull_label_to_end f₁.label p₁ e₁ hpar hpos
        have hv' : v' = vq := by
          have h1 := congrArg ConifoldVertex.toZ2Z2 e'.target_eq
          have h2 := congrArg ConifoldVertex.toZ2Z2 f₁.target_eq
          rw [toZ2Z2_nextVertex, he'] at h1; rw [toZ2Z2_nextVertex] at h2
          exact ConifoldVertex.toZ2Z2_injective (add_right_cancel (h1.symm.trans h2))
        subst hv'; obtain rfl : e' = f₁ := ConifoldEdge.ext he'
        have hcnt' (l : EdgeLabel) : pathLabelCount l p' = pathLabelCount l q₁ := by
          have hc := (hp'.symm.pathLabelCount_eq l).trans (hcnt l); simp only [pathLabelCount] at hc
          omega
        have hlen' : p'.length = n := by
          have hpos_eq := hp'.symm.pathPos_eq
          rw [pathPos_eq_of_counts, pathPos_eq_of_counts] at hpos_eq
          have hz := congrArg (·.2.2) hpos_eq; dsimp only at hz
          have hl : (p'.cons e').length = (p₁.cons e₁).length := by exact_mod_cast hz
          simp only [Quiver.Path.length_cons] at hl hp; omega
        exact hp'.trans (pathEquiv_cons e' (pathEquiv_of_counts_eq n p' q₁ hlen' hcnt'))
theorem pathPos_eq_iff_pathEquiv {u v₁ v₂ : ConifoldVertex}
    (p : Quiver.Path u v₁) (q : Quiver.Path u v₂) :
    pathPos p = pathPos q ↔ ∃ hv : v₁ = v₂, PathEquiv (hv ▸ p) q := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hv, hpq⟩ ↦ by subst hv; exact hpq.pathPos_eq⟩
  rw [pathPos_eq_of_counts p, pathPos_eq_of_counts q, Prod.ext_iff, Prod.ext_iff] at hpos
  obtain ⟨hx, hy, hz⟩ := hpos; dsimp only at hx hy hz
  have hlen : p.length = q.length := by exact_mod_cast hz
  obtain ⟨hsumV, hsumW⟩ := vCount_add_eq_of_length p q hlen
  have hcnt (l : EdgeLabel) : pathLabelCount l p = pathLabelCount l q := by cases l <;> omega
  have hv : v₁ = v₂ := by
    have ht1 := target_toZ2Z2_of_counts p; have ht2 := target_toZ2Z2_of_counts q
    rw [hcnt .v1, hcnt .v2, hcnt .w1, hcnt .w2] at ht1
    exact ConifoldVertex.toZ2Z2_injective (ht1.trans ht2.symm)
  subst hv; exact ⟨rfl, pathEquiv_of_counts_eq p.length p q rfl hcnt⟩
theorem wordQuot_eq_iff_pathEquiv (R : Type*) [CommRing R] [Nontrivial R]
    {u₁ v₁ u₂ v₂ : ConifoldVertex} (p : Quiver.Path u₁ v₁) (q : Quiver.Path u₂ v₂) :
    wordQuot R p = wordQuot R q ↔ ∃ (hu : u₁ = u₂) (hv : v₁ = v₂), PathEquiv (hu ▸ hv ▸ p) q := by
  refine ⟨fun heq ↦ ?_, fun ⟨hu, hv, hpq⟩ ↦ by subst hu; subst hv; exact hpq.wordQuot_eq R⟩
  have hproj := siteCoeff_eq_zero_of_mem_ideal R ((conifoldQuotMk_eq_iff R).mp heq)
    (u₁, v₁, pathPos p)
  rw [map_sub, sub_eq_zero, siteCoeff_wordElem, siteCoeff_wordElem] at hproj
  have hinj : (u₁, v₁, pathPos p) = (u₂, v₂, pathPos q) := by
    by_contra hne; simp [Ne.symm hne] at hproj
  rcases Prod.mk.inj hinj with ⟨rfl, hinj2⟩; rcases Prod.mk.inj hinj2 with ⟨rfl, hpos⟩
  obtain ⟨_, hpq⟩ := (pathPos_eq_iff_pathEquiv p q).mp hpos; exact ⟨rfl, rfl, hpq⟩
theorem PathEquiv.of_wordQuot_eq_int {u v : ConifoldVertex} {p q : Quiver.Path u v}
    (h : wordQuot ℤ p = wordQuot ℤ q) : PathEquiv p q := by
  obtain ⟨hu, hv, hpq⟩ := (wordQuot_eq_iff_pathEquiv ℤ p q).mp h; cases hu; cases hv; exact hpq
/-- A **brick** in $\mathfrak{B}$: an F-term class $[B]$ of directed paths in $P$ based at $0$. -/
def Brick : Type := Σ t : ConifoldVertex, Quotient (pathEquivSetoid ConifoldVertex.v0 t)
/-- Form the brick $[p] \in \mathfrak{B}$ represented by a path $p$ starting at $0$. -/
def mkBrick {t : ConifoldVertex} (p : Quiver.Path ConifoldVertex.v0 t) : Brick :=
  ⟨t, Quotient.mk (pathEquivSetoid ConifoldVertex.v0 t) p⟩
/-- The empty brick $[\,]$ at $(0, 0, 0)$ represented by the trivial path at $0$. -/
def emptyBrick : Brick := mkBrick Quiver.Path.nil
@[elab_as_elim] private theorem Brick.ind {motive : Brick → Prop}
    (mk : ∀ {t : ConifoldVertex} (p : Quiver.Path ConifoldVertex.v0 t), motive (mkBrick p)) :
    ∀ b : Brick, motive b | ⟨t, q⟩ => Quotient.ind (motive := fun c ↦ motive ⟨t, c⟩) mk q
theorem mkBrick_eq_iff {t₁ t₂ : ConifoldVertex}
    {p : Quiver.Path ConifoldVertex.v0 t₁} {q : Quiver.Path ConifoldVertex.v0 t₂} :
    mkBrick p = mkBrick q ↔ ∃ ht : t₁ = t₂, PathEquiv (ht ▸ p) q := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hpq⟩ ↦ by
    subst ht; exact congrArg (Sigma.mk t₁) (Quotient.sound hpq)⟩
  have ht : t₁ = t₂ := congrArg Sigma.fst h; subst ht
  exact ⟨rfl, Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)⟩
/-- Canonical map embedding $\mathfrak{B}$ into the quotient algebra $A = R P / \mathcal{I}$. -/
noncomputable def brickToAlgebra (R : Type*) [CommRing R] : Brick → ConifoldAlgebra R
  | ⟨_, q⟩ => Quotient.lift (wordQuot R) (fun _ _ (hpq : PathEquiv _ _) ↦ hpq.wordQuot_eq R) q
@[simp] theorem brickToAlgebra_mkBrick (R : Type*) [CommRing R] {t : ConifoldVertex}
    (p : Quiver.Path ConifoldVertex.v0 t) : brickToAlgebra R (mkBrick p) = wordQuot R p := rfl
theorem brickToAlgebra_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (brickToAlgebra R) := fun b₁ b₂ ↦ by
  induction b₁ using Brick.ind with | mk p => induction b₂ using Brick.ind with | mk q =>
  rw [brickToAlgebra_mkBrick, brickToAlgebra_mkBrick, wordQuot_eq_iff_pathEquiv]
  rintro ⟨_, ht, hpq⟩; exact mkBrick_eq_iff.mpr ⟨ht, hpq⟩
theorem range_brickToAlgebra (R : Type*) [CommRing R] :
    Set.range (brickToAlgebra R) = {x : ConifoldAlgebra R |
      ∃ (t : ConifoldVertex) (p : Quiver.Path ConifoldVertex.v0 t), wordQuot R p = x} := by
  ext x; refine ⟨?_, fun ⟨_, p, hp⟩ ↦ ⟨mkBrick p, hp⟩⟩
  rintro ⟨b, rfl⟩; induction b using Brick.ind with | mk p => exact ⟨_, p, rfl⟩
/-- Lattice position in $\mathbb{Z}^3$ of a brick $[B] \in \mathfrak{B}$. -/
def brickPos : Brick → ℤ × ℤ × ℤ
  | ⟨_, q⟩ => Quotient.lift pathPos (fun _ _ (hpq : PathEquiv _ _) ↦ hpq.pathPos_eq) q
@[simp] theorem brickPos_mkBrick {t : ConifoldVertex} (p : Quiver.Path ConifoldVertex.v0 t) :
    brickPos (mkBrick p) = pathPos p := rfl
@[simp] theorem brickPos_emptyBrick : brickPos emptyBrick = (0, 0, 0) := rfl
theorem brickPos_injective : Function.Injective brickPos := fun b₁ b₂ ↦ by
  induction b₁ using Brick.ind with | mk p => induction b₂ using Brick.ind with | mk q =>
  rw [brickPos_mkBrick, brickPos_mkBrick, pathPos_eq_iff_pathEquiv, mkBrick_eq_iff]; exact id
@[simp] theorem brickPos_inj {b₁ b₂ : Brick} : brickPos b₁ = brickPos b₂ ↔ b₁ = b₂ :=
  brickPos_injective.eq_iff
instance instDecidableEqBrick : DecidableEq Brick :=
  fun b₁ b₂ ↦ decidable_of_iff (brickPos b₁ = brickPos b₂) brickPos_inj
/-- Coloring $K_{\mathfrak{P}} \colon \mathfrak{B} \to \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def brickColor (b : Brick) : ZMod 2 × ZMod 2 := b.1.toZ2Z2
@[simp] theorem brickColor_mkBrick {t : ConifoldVertex} (p : Quiver.Path ConifoldVertex.v0 t) :
    brickColor (mkBrick p) = t.toZ2Z2 := rfl
@[simp] theorem brickColor_emptyBrick : brickColor emptyBrick = (0, 0) := rfl
theorem brickColor_eq_of_brickPos (b : Brick) :
    brickColor b =
      (((((brickPos b).2.2 - (brickPos b).1 - (brickPos b).2.1) / 2 : ℤ) : ZMod 2),
       ((((brickPos b).2.2 + (brickPos b).1 + (brickPos b).2.1) / 2 : ℤ) : ZMod 2)) := by
  induction b using Brick.ind with | mk p =>
  rw [brickColor_mkBrick, target_toZ2Z2_of_counts p, ConifoldVertex.toZ2Z2_v0, Prod.mk_zero_zero,
    zero_add, brickPos_mkBrick, pathPos_eq_of_counts p, pathLength_eq_sum_counts p]
  let c := fun l ↦ pathLabelCount l p
  have h1 : (((c .v1 + c .v2 + c .w1 + c .w2 : ℕ) : ℤ) - ((c .v2 : ℤ) - c .v1) -
      ((c .w2 : ℤ) - c .w1)) / 2 = ((c .v1 + c .w1 : ℕ) : ℤ) := by omega
  have h2 : (((c .v1 + c .v2 + c .w1 + c .w2 : ℕ) : ℤ) + ((c .v2 : ℤ) - c .v1) +
      ((c .w2 : ℤ) - c .w1)) / 2 = ((c .v2 + c .w2 : ℕ) : ℤ) := by omega
  dsimp only; rw [h1, h2]; simp [c]
/-- Finite prefix-closed subset $\pi \subseteq \mathfrak{B}$ forming a pyramid partition. -/
@[ext] structure PyramidPartition : Type where
  /-- Underlying finite set of bricks in $\pi$. -/
  bricks : Finset Brick
  /-- Prefix closure across all representing paths $B = B_1 B_2$ starting at $0$. -/
  prefix_closed : ∀ ⦃u t : ConifoldVertex⦄ (p : Quiver.Path ConifoldVertex.v0 u)
    (q : Quiver.Path u t), mkBrick (p.comp q) ∈ bricks → mkBrick p ∈ bricks
  deriving DecidableEq
namespace PyramidPartition
instance instSetLike : SetLike PyramidPartition Brick :=
  ⟨fun π ↦ π.bricks, fun _ _ h ↦ by ext b; simpa using Set.ext_iff.mp h b⟩
instance instPartialOrder : PartialOrder PyramidPartition := PartialOrder.ofSetLike PyramidPartition
@[simp] theorem mem_bricks {π : PyramidPartition} {b : Brick} : b ∈ π.bricks ↔ b ∈ π := Iff.rfl
instance instOrderBot : OrderBot PyramidPartition where
  bot := ⟨∅, fun _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  bot_le _ _ h := False.elim (Finset.notMem_empty _ h)
@[simp] theorem bricks_bot : (⊥ : PyramidPartition).bricks = ∅ := rfl
/-- Single-edge prefix closure implies full path-prefix closure. -/
def ofConsClosed (bricks : Finset Brick)
    (hcons : ∀ ⦃u t : ConifoldVertex⦄ (p : Quiver.Path ConifoldVertex.v0 u) (e : u ⟶ t),
      mkBrick (p.cons e) ∈ bricks → mkBrick p ∈ bricks) : PyramidPartition :=
  ⟨bricks, fun _ _ p q hpq ↦ by induction q with
    | nil => simpa using hpq
    | cons q e ih => rw [Quiver.Path.comp_cons] at hpq; exact ih (hcons (p.comp q) e hpq)⟩
theorem mem_of_cons {π : PyramidPartition} {u t : ConifoldVertex}
    (p : Quiver.Path ConifoldVertex.v0 u) (e : u ⟶ t) (h : mkBrick (p.cons e) ∈ π) :
    mkBrick p ∈ π := π.prefix_closed p e.toPath h
theorem emptyBrick_mem_of_nonempty {π : PyramidPartition} (hne : π.bricks.Nonempty) :
    emptyBrick ∈ π := by
  obtain ⟨b, hb⟩ := hne; induction b using Brick.ind with | mk p =>
  exact π.prefix_closed Quiver.Path.nil p (by simpa using hb)
end PyramidPartition
/-! ### 5. Diagonal and antidiagonal brick grids -/
/-- Directed path in $P$ starting at vertex $0$, bundled with its terminal vertex. -/
abbrev BasedPath : Type := Σ t : ConifoldVertex, Quiver.Path ConifoldVertex.v0 t
/-- Empty path based at vertex $0$. -/
def bpNil : BasedPath := ⟨.v0, .nil⟩
/-- Append one outgoing arrow of subscript `idx ∈ Fin 2` to a path based at $0$. -/
def bpStep (bp : BasedPath) (idx : Fin 2) : BasedPath :=
  ⟨stepVertex bp.1 idx, bp.2.cons (stepEdge bp.1 idx)⟩
/-- Append the two-step block `(a, b)` to a path based at $0$. -/
def bpPair (bp : BasedPath) (a b : Fin 2) : BasedPath := bpStep (bpStep bp a) b
/-- Iterate a two-step block `(a, b)` `s` times on a path based at $0$. -/
def bpIterPair (bp : BasedPath) (a b : Fin 2) : ℕ → BasedPath
  | 0 => bp | s + 1 => bpPair (bpIterPair bp a b s) a b
/-- Append a word `w` in two 2-step blocks `(a₀, b₀)` (`false`) and `(a₁, b₁)` (`true`). -/
def bpAppendWord (bp : BasedPath) (a₀ b₀ a₁ b₁ : Fin 2) : List Bool → BasedPath
  | [] => bp | false :: ws => bpAppendWord (bpPair bp a₀ b₀) a₀ b₀ a₁ b₁ ws
  | true :: ws => bpAppendWord (bpPair bp a₁ b₁) a₀ b₀ a₁ b₁ ws
private def bpPos (bp : BasedPath) : ℤ × ℤ × ℤ := pathPos bp.2
private def pairVec (even : Bool) (a b : Fin 2) : ℤ × ℤ × ℤ :=
  (EdgeLabel.ofParityIdx even a).vec3 + (EdgeLabel.ofParityIdx (!even) b).vec3
private lemma vec3_simps :
    EdgeLabel.v1.vec3 = (-1, 0, 1) ∧ EdgeLabel.v2.vec3 = (1, 0, 1) ∧
    EdgeLabel.w1.vec3 = (0, -1, 1) ∧ EdgeLabel.w2.vec3 = (0, 1, 1) := ⟨rfl, rfl, rfl, rfl⟩
private lemma zsmul_vec3 (n : ℤ) (v : ℤ × ℤ × ℤ) :
    n • v = (n * v.1, n * v.2.1, n * v.2.2) := by rcases v with ⟨x, y, z⟩; ext <;> simp
@[simp] private lemma isEven_bpNil : bpNil.1.isEven = true := rfl
@[simp] private lemma isEven_bpStep (bp : BasedPath) (idx : Fin 2) :
    (bpStep bp idx).1.isEven = !bp.1.isEven := isEven_stepVertex bp.1 idx
@[simp] private lemma isEven_bpPair (bp : BasedPath) (a b : Fin 2) :
    (bpPair bp a b).1.isEven = bp.1.isEven := by simp [bpPair]
@[simp] private lemma isEven_bpIterPair (bp : BasedPath) (a b : Fin 2) (s : ℕ) :
    (bpIterPair bp a b s).1.isEven = bp.1.isEven := by
  induction s with | zero => rfl | succ s ih => simp [bpIterPair, ih]
@[simp] private lemma bpPos_bpNil : bpPos bpNil = (0, 0, 0) := rfl
@[simp] private lemma bpPos_bpStep (bp : BasedPath) (idx : Fin 2) :
    bpPos (bpStep bp idx) = bpPos bp + (EdgeLabel.ofParityIdx bp.1.isEven idx).vec3 := rfl
@[simp] private lemma bpPos_bpPair (bp : BasedPath) (a b : Fin 2) :
    bpPos (bpPair bp a b) = bpPos bp + pairVec bp.1.isEven a b := by
  simp [bpPair, pairVec, add_assoc]
@[simp] private lemma bpPos_bpIterPair (bp : BasedPath) (a b : Fin 2) (s : ℕ) :
    bpPos (bpIterPair bp a b s) = bpPos bp + (s : ℤ) • pairVec bp.1.isEven a b := by
  induction s with | zero => simp [bpIterPair] | succ s ih =>
    rw [bpIterPair, bpPos_bpPair, isEven_bpIterPair, ih, Nat.cast_add, Nat.cast_one, add_smul,
      one_smul, add_assoc]
private lemma bpPos_bpAppendWord (bp : BasedPath) (a₀ b₀ a₁ b₁ : Fin 2) (w : List Bool) :
    bpPos (bpAppendWord bp a₀ b₀ a₁ b₁ w) = bpPos bp +
      (w.count false : ℤ) • pairVec bp.1.isEven a₀ b₀ +
      (w.count true : ℤ) • pairVec bp.1.isEven a₁ b₁ := by
  induction w generalizing bp with
  | nil => simp [bpAppendWord]
  | cons bit ws ih => cases bit <;> rw [bpAppendWord, ih] <;> simp only [isEven_bpPair,
      bpPos_bpPair, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false), Nat.cast_add, Nat.cast_one, add_smul,
      one_smul] <;> abel
/-- Canonical representing path for the diagonal brick $\mathbf{S}_m(i, j)$. -/
def diagPath (m : ℤ) (i j : ℕ) : BasedPath :=
  if m % 2 = 0 then
    bpIterPair (bpIterPair (if m / 2 ≤ 0 then bpIterPair bpNil 0 1 (-(m / 2)).toNat
      else bpIterPair bpNil 1 0 (m / 2).toNat) 0 0 j) 1 1 i
  else
    bpIterPair (bpIterPair (if (m + 1) / 2 ≤ 0 then
      bpStep (bpIterPair bpNil 0 1 (-((m + 1) / 2)).toNat) 0
      else bpStep (bpIterPair bpNil 1 0 ((m + 1) / 2 - 1).toNat) 1) 0 0 j) 1 1 i
/-- Canonical diagonal brick $\mathbf{S}_m(i, j) \in \mathfrak{B}$. -/
def diagBrick (m : ℤ) (i j : ℕ) : Brick := mkBrick (diagPath m i j).2
/-- Parity sign of a slice index: $0$ for even $m$, $1$ for odd $m > 0$, $-1$ for odd $m < 0$. -/
def sliceParitySign (m : ℤ) : ℤ := if m % 2 = 0 then 0 else if 0 < m then 1 else -1
theorem brickPos_diagBrick (m : ℤ) (i j : ℕ) :
    brickPos (diagBrick m i j) =
      ((m + sliceParitySign m) / 2 + (i : ℤ) - (j : ℤ),
       (sliceParitySign m - m) / 2 + (i : ℤ) - (j : ℤ),
       (m.natAbs : ℤ) + 2 * (i : ℤ) + 2 * (j : ℤ)) := by
  change bpPos (diagPath m i j) = _; rw [diagPath, sliceParitySign]; split_ifs <;>
    (rw [Prod.ext_iff, Prod.ext_iff]
     simp only [bpPos_bpIterPair, bpPos_bpStep, bpPos_bpNil, isEven_bpIterPair, isEven_bpStep,
       isEven_bpNil, pairVec, EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one,
       Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, vec3_simps, zsmul_vec3,
       Prod.fst_add, Prod.snd_add]
     exact ⟨by omega, by omega, by omega⟩)
@[simp] theorem brickPos_diagBrick_sub (m : ℤ) (i j : ℕ) :
    (brickPos (diagBrick m i j)).1 - (brickPos (diagBrick m i j)).2.1 = m := by
  rw [brickPos_diagBrick]; dsimp only [sliceParitySign]; split_ifs <;> omega
@[simp] theorem brickPos_diagBrick_add (m : ℤ) (i j : ℕ) :
    (brickPos (diagBrick m i j)).1 + (brickPos (diagBrick m i j)).2.1 =
      sliceParitySign m + 2 * (i : ℤ) - 2 * (j : ℤ) := by
  rw [brickPos_diagBrick]; dsimp only [sliceParitySign]; split_ifs <;> omega
@[simp] theorem brickPos_diagBrick_z (m : ℤ) (i j : ℕ) :
    (brickPos (diagBrick m i j)).2.2 = (m.natAbs : ℤ) + 2 * (i : ℤ) + 2 * (j : ℤ) := by
  rw [brickPos_diagBrick]
theorem diagBrick_two_mul (k : ℤ) (i j : ℕ) :
    diagBrick (2 * k) i j = mkBrick
      (bpIterPair (bpIterPair (if k ≤ 0 then bpIterPair bpNil 0 1 (-k).toNat
        else bpIterPair bpNil 1 0 k.toNat) 0 0 j) 1 1 i).2 := by
  dsimp only [diagBrick, diagPath]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, show (2 * k) / 2 = k by omega]
theorem diagBrick_two_mul_sub_one (k : ℤ) (i j : ℕ) :
    diagBrick (2 * k - 1) i j = mkBrick
      (bpIterPair (bpIterPair (if k ≤ 0 then bpStep (bpIterPair bpNil 0 1 (-k).toNat) 0
        else bpStep (bpIterPair bpNil 1 0 (k - 1).toNat) 1) 0 0 j) 1 1 i).2 := by
  dsimp only [diagBrick, diagPath]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show (2 * k - 1 + 1) / 2 = k by omega]
private lemma vCount_sum_eq {u v : ConifoldVertex} (p : Quiver.Path u v) :
    pathLabelCount .v1 p + pathLabelCount .v2 p = (p.length + if u.isEven then 1 else 0) / 2 := by
  induction p with
  | nil => cases u.isEven <;> simp [pathLabelCount]
  | cons p e ih =>
    have hstep : pathLabelCount .v1 (p.cons e) + pathLabelCount .v2 (p.cons e) =
        pathLabelCount .v1 p + pathLabelCount .v2 p + if e.label.isV then 1 else 0 := by
      cases h : e.label <;> simp [pathLabelCount, h, EdgeLabel.isV] <;> omega
    rw [hstep, ih, Quiver.Path.length_cons, e.valid_source, isEven_target_of_length p]
    cases u.isEven <;> by_cases hp : p.length % 2 = 0 <;> simp [hp] <;> omega
/-- Inverse coordinate map extracting `(m, i, j)` from the $\mathbb{Z}^3$ position of a brick. -/
def diagCoords (b : Brick) : ℤ × ℕ × ℕ :=
  let (x, y, z) := brickPos b; let m := x - y; let δ := sliceParitySign m
  (m, ((z - (m.natAbs : ℤ) + (x + y - δ)) / 4).toNat,
      ((z - (m.natAbs : ℤ) - (x + y - δ)) / 4).toNat)
@[simp] theorem diagCoords_diagBrick (m : ℤ) (i j : ℕ) :
    diagCoords (diagBrick m i j) = (m, i, j) := by
  dsimp only [diagCoords]; rw [brickPos_diagBrick]; dsimp only [sliceParitySign]
  rw [Prod.ext_iff, Prod.ext_iff]; dsimp only; split_ifs <;> exact ⟨by omega, by omega, by omega⟩
/-- Bijection `(m, i, j) ↦ diagBrick m i j` between $\mathbb{Z} \times \mathbb{N}^2$ and `Brick`. -/
def diagBrickEquiv : ℤ × ℕ × ℕ ≃ Brick :=
  ⟨fun x ↦ diagBrick x.1 x.2.1 x.2.2, diagCoords, fun ⟨m, i, j⟩ ↦ diagCoords_diagBrick m i j,
   fun b ↦ by
     induction b using Brick.ind with | mk p =>
     apply brickPos_injective; have hv := vCount_sum_eq p; have hl := pathLength_eq_sum_counts p
     simp only [ConifoldVertex.isEven, ↓reduceIte] at hv
     dsimp only [diagCoords]; rw [brickPos_diagBrick, brickPos_mkBrick, pathPos_eq_of_counts p]
     dsimp only [sliceParitySign]; rw [Prod.ext_iff, Prod.ext_iff]; dsimp only
     split_ifs <;> exact ⟨by omega, by omega, by omega⟩⟩
@[simp] theorem diagBrickEquiv_apply (x : ℤ × ℕ × ℕ) :
    diagBrickEquiv x = diagBrick x.1 x.2.1 x.2.2 := rfl
@[simp] theorem diagBrickEquiv_symm_apply (b : Brick) : diagBrickEquiv.symm b = diagCoords b := rfl
/-- Target vertex of the $w_1 \leftrightarrow w_2$ involution on paths from `u` lifted to `u'`. -/
def swapWTarget (u' : ConifoldVertex) {u : ConifoldVertex} :
    ∀ {v : ConifoldVertex}, Quiver.Path u v → ConifoldVertex
  | _, .nil => u' | _, .cons p e => nextVertex (swapWTarget u' p) e.label.swapW
theorem isEven_swapWTarget (u' : ConifoldVertex) {u v : ConifoldVertex}
    (hu : u'.isEven = u.isEven) (p : Quiver.Path u v) : (swapWTarget u' p).isEven = v.isEven := by
  induction p with | nil => exact hu | cons p e ih =>
    rw [swapWTarget, isEven_nextVertex, ih, isEven_flip_of_edge e]
/-- Directed path obtained by applying `EdgeLabel.swapW` ($w_1 \leftrightarrow w_2$) to `p`. -/
def swapWPath (u' : ConifoldVertex) {u : ConifoldVertex} (hu : u'.isEven = u.isEven) :
    ∀ {v : ConifoldVertex} (p : Quiver.Path u v), Quiver.Path u' (swapWTarget u' p)
  | _, .nil => .nil
  | _, .cons p e => (swapWPath u' hu p).cons (outEdge _ e.label.swapW (by
      rw [EdgeLabel.isV_swapW, e.valid_source, isEven_swapWTarget u' hu p]))
private lemma pathPos_swapWPath (u' : ConifoldVertex) {u v : ConifoldVertex}
    (hu : u'.isEven = u.isEven) (p : Quiver.Path u v) :
    pathPos (swapWPath u' hu p) = ((pathPos p).1, -(pathPos p).2.1, (pathPos p).2.2) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    let r := pathPos p + e.label.vec3
    change pathPos (swapWPath u' hu p) + e.label.swapW.vec3 = (r.1, -r.2.1, r.2.2)
    rw [ih]; dsimp only [r]; cases e.label <;> simp [EdgeLabel.swapW, EdgeLabel.vec3, Prod.ext_iff]
      <;> omega
/-- Map on `Brick` induced by exchanging $w_1 \leftrightarrow w_2$ along paths from $0$. -/
def brickSwapWFun : Brick → Brick
  | ⟨_, q⟩ => Quotient.lift (fun p ↦ mkBrick (swapWPath .v0 rfl p))
      (fun p₁ p₂ (hpq : PathEquiv p₁ p₂) ↦ brickPos_injective (by
        simp [pathPos_swapWPath, hpq.pathPos_eq])) q
private lemma brickPos_brickSwapWFun (b : Brick) :
    brickPos (brickSwapWFun b) = ((brickPos b).1, -(brickPos b).2.1, (brickPos b).2.2) := by
  induction b using Brick.ind with | mk p => exact pathPos_swapWPath .v0 rfl p
/-- Involution on `Brick` induced by exchanging $w_1 \leftrightarrow w_2$. -/
def brickSwapW : Brick ≃ Brick :=
  ⟨brickSwapWFun, brickSwapWFun, fun b ↦ brickPos_injective (by simp [brickPos_brickSwapWFun]),
   fun b ↦ brickPos_injective (by simp [brickPos_brickSwapWFun])⟩
@[simp] theorem brickPos_brickSwapW (b : Brick) :
    brickPos (brickSwapW b) = ((brickPos b).1, -(brickPos b).2.1, (brickPos b).2.2) :=
  brickPos_brickSwapWFun b
@[simp] theorem brickSwapW_symm : brickSwapW.symm = brickSwapW := rfl
@[simp] theorem brickSwapW_brickSwapW (b : Brick) :
    brickSwapW (brickSwapW b) = b := brickSwapW.left_inv b
/-- Brick-set map of `pyramidSwapW`. -/
def pyramidSwapWFun (π : PyramidPartition) : PyramidPartition where
  bricks := π.bricks.map brickSwapW.toEmbedding
  prefix_closed u t p q hpq := by
    rw [Finset.mem_map_equiv, brickSwapW_symm] at hpq ⊢
    have hcomp : brickSwapW (mkBrick (p.comp q)) =
        mkBrick ((swapWPath .v0 rfl p).comp (swapWPath _ (isEven_swapWTarget .v0 rfl p) q)) :=
      brickPos_injective (by simp [brickPos_brickSwapW, pathPos_swapWPath, Prod.ext_iff]; omega)
    exact π.prefix_closed (swapWPath .v0 rfl p) _ (hcomp ▸ hpq)
private lemma pyramidSwapWFun_invol (π : PyramidPartition) :
    pyramidSwapWFun (pyramidSwapWFun π) = π := by
  ext b; change b ∈ (π.bricks.map brickSwapW.toEmbedding).map _ ↔ b ∈ π.bricks
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv]; simp
private lemma pyramidSwapWFun_mono {π₁ π₂ : PyramidPartition} (h : π₁ ≤ π₂) :
    pyramidSwapWFun π₁ ≤ pyramidSwapWFun π₂ := fun b hb ↦ by
  change b ∈ π₁.bricks.map _ at hb; change b ∈ π₂.bricks.map _
  rw [Finset.mem_map_equiv] at hb ⊢; exact h hb
/-- Order-preserving involution on `PyramidPartition` induced by `brickSwapW`. -/
def pyramidSwapW : PyramidPartition ≃o PyramidPartition :=
  ⟨⟨pyramidSwapWFun, pyramidSwapWFun, by exact pyramidSwapWFun_invol,
    by exact pyramidSwapWFun_invol⟩, by exact ⟨fun h ↦ by
      simpa [pyramidSwapWFun_invol] using pyramidSwapWFun_mono h, pyramidSwapWFun_mono⟩⟩
@[simp] theorem mem_pyramidSwapW {π : PyramidPartition} {b : Brick} :
    b ∈ pyramidSwapW π ↔ brickSwapW b ∈ π := by
  change b ∈ π.bricks.map brickSwapW.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, brickSwapW_symm]; rfl
@[simp] theorem pyramidSwapW_pyramidSwapW (π : PyramidPartition) :
    pyramidSwapW (pyramidSwapW π) = π := pyramidSwapW.left_inv π
/-- Canonical representing path for the antidiagonal brick $\widetilde{\mathbf{S}}_m(i, j)$. -/
def antiDiagPath (m : ℤ) (i j : ℕ) : BasedPath :=
  if m % 2 = 0 then
    bpIterPair (bpIterPair (if m / 2 ≤ 0 then bpIterPair bpNil 0 0 (-(m / 2)).toNat
      else bpIterPair bpNil 1 1 (m / 2).toNat) 0 1 j) 1 0 i
  else
    bpIterPair (bpIterPair (if (m + 1) / 2 ≤ 0 then
      bpStep (bpIterPair bpNil 0 0 (-((m + 1) / 2)).toNat) 0
      else bpStep (bpIterPair bpNil 1 1 ((m + 1) / 2 - 1).toNat) 1) 1 0 j) 0 1 i
/-- Canonical antidiagonal brick $\widetilde{\mathbf{S}}_m(i, j) \in \mathfrak{B}$. -/
def antiDiagBrick (m : ℤ) (i j : ℕ) : Brick := mkBrick (antiDiagPath m i j).2
theorem brickPos_antiDiagBrick (m : ℤ) (i j : ℕ) :
    brickPos (antiDiagBrick m i j) =
      ((m + sliceParitySign m) / 2 + (i : ℤ) - (j : ℤ),
       (m - sliceParitySign m) / 2 - (i : ℤ) + (j : ℤ),
       (m.natAbs : ℤ) + 2 * (i : ℤ) + 2 * (j : ℤ)) := by
  change bpPos (antiDiagPath m i j) = _; rw [antiDiagPath, sliceParitySign]; split_ifs <;>
    (rw [Prod.ext_iff, Prod.ext_iff]
     simp only [bpPos_bpIterPair, bpPos_bpStep, bpPos_bpNil, isEven_bpIterPair, isEven_bpStep,
       isEven_bpNil, pairVec, EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one,
       Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, vec3_simps, zsmul_vec3,
       Prod.fst_add, Prod.snd_add]
     exact ⟨by omega, by omega, by omega⟩)
@[simp] theorem brickSwapW_diagBrick (m : ℤ) (i j : ℕ) :
    brickSwapW (diagBrick m i j) = antiDiagBrick m i j := by
  apply brickPos_injective; rw [brickPos_brickSwapW, brickPos_diagBrick, brickPos_antiDiagBrick]
  dsimp only [sliceParitySign]; rw [Prod.ext_iff, Prod.ext_iff]; dsimp only
  split_ifs <;> exact ⟨rfl, by omega, rfl⟩
@[simp] theorem brickSwapW_antiDiagBrick (m : ℤ) (i j : ℕ) :
    brickSwapW (antiDiagBrick m i j) = diagBrick m i j := by
  rw [← brickSwapW_diagBrick, brickSwapW_brickSwapW]
@[simp] theorem brickPos_antiDiagBrick_add (m : ℤ) (i j : ℕ) :
    (brickPos (antiDiagBrick m i j)).1 + (brickPos (antiDiagBrick m i j)).2.1 = m := by
  rw [← brickSwapW_diagBrick, brickPos_brickSwapW]
  simpa [sub_eq_add_neg] using brickPos_diagBrick_sub m i j
@[simp] theorem brickPos_antiDiagBrick_sub (m : ℤ) (i j : ℕ) :
    (brickPos (antiDiagBrick m i j)).1 - (brickPos (antiDiagBrick m i j)).2.1 =
      sliceParitySign m + 2 * (i : ℤ) - 2 * (j : ℤ) := by
  rw [← brickSwapW_diagBrick, brickPos_brickSwapW, sub_neg_eq_add, brickPos_diagBrick_add]
@[simp] theorem brickPos_antiDiagBrick_z (m : ℤ) (i j : ℕ) :
    (brickPos (antiDiagBrick m i j)).2.2 = (m.natAbs : ℤ) + 2 * (i : ℤ) + 2 * (j : ℤ) := by
  rw [← brickSwapW_diagBrick, brickPos_brickSwapW, brickPos_diagBrick_z]
theorem antiDiagBrick_two_mul (k : ℤ) (i j : ℕ) :
    antiDiagBrick (2 * k) i j = mkBrick
      (bpIterPair (bpIterPair (if k ≤ 0 then bpIterPair bpNil 0 0 (-k).toNat
        else bpIterPair bpNil 1 1 k.toNat) 0 1 j) 1 0 i).2 := by
  dsimp only [antiDiagBrick, antiDiagPath]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, show (2 * k) / 2 = k by omega]
theorem antiDiagBrick_two_mul_sub_one (k : ℤ) (i j : ℕ) :
    antiDiagBrick (2 * k - 1) i j = mkBrick
      (bpIterPair (bpIterPair (if k ≤ 0 then bpStep (bpIterPair bpNil 0 0 (-k).toNat) 0
        else bpStep (bpIterPair bpNil 1 1 (k - 1).toNat) 1) 1 0 j) 0 1 i).2 := by
  dsimp only [antiDiagBrick, antiDiagPath]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show (2 * k - 1 + 1) / 2 = k by omega]
/-- Bijection `(m, i, j) ↦ antiDiagBrick m i j` from $\mathbb{Z} \times \mathbb{N}^2$ to `Brick`. -/
def antiDiagBrickEquiv : ℤ × ℕ × ℕ ≃ Brick := diagBrickEquiv.trans brickSwapW
@[simp] theorem antiDiagBrickEquiv_apply (x : ℤ × ℕ × ℕ) :
    antiDiagBrickEquiv x = antiDiagBrick x.1 x.2.1 x.2.2 := brickSwapW_diagBrick x.1 x.2.1 x.2.2
/-! ### 6. Diagonal slicing, monochromatic mod-$4$ colors, and alternating interlacing chains -/
/-- The $k$-th diagonal slice $\pi_k = \{b \in \pi \mid x - y = k\}$ of $\pi$. -/
def PyramidPartition.diagSliceSet (π : PyramidPartition) (k : ℤ) : Finset Brick :=
  π.bricks.filter fun b ↦ (brickPos b).1 - (brickPos b).2.1 = k
@[simp] theorem PyramidPartition.mem_diagSliceSet {π : PyramidPartition} {k : ℤ} {b : Brick} :
    b ∈ π.diagSliceSet k ↔ b ∈ π ∧ (brickPos b).1 - (brickPos b).2.1 = k := Finset.mem_filter
private lemma bpAppendWord_replicate (bp : BasedPath) (a₀ b₀ a₁ b₁ : Fin 2) (i j : ℕ) :
    mkBrick (bpAppendWord bp a₀ b₀ a₁ b₁ (List.replicate j false ++ List.replicate i true)).2 =
      mkBrick (bpIterPair (bpIterPair bp a₀ b₀ j) a₁ b₁ i).2 :=
  brickPos_injective (by change bpPos _ = bpPos _; simp [bpPos_bpAppendWord, List.count_append,
    List.count_replicate, add_assoc])
private lemma diagSliceSet_eq_wordSet (π : PyramidPartition) (m : ℤ) (base : BasedPath)
    (hbase : bpPos base = brickPos (diagBrick m 0 0)) :
    (π.diagSliceSet m : Set Brick) =
      {b | ∃ w : List Bool, b = mkBrick (bpAppendWord base 0 0 1 1 w).2} ∩ π := by
  have hp0 : pairVec base.1.isEven 0 0 = (-1, -1, 2) := by cases base.1.isEven <;> decide
  have hp1 : pairVec base.1.isEven 1 1 = (1, 1, 2) := by cases base.1.isEven <;> decide
  ext b; change b ∈ π.diagSliceSet m ↔
    (∃ w : List Bool, b = mkBrick (bpAppendWord base 0 0 1 1 w).2) ∧ b ∈ π
  rw [PyramidPartition.mem_diagSliceSet]; refine ⟨fun ⟨hb, hm⟩ ↦ ⟨?_, hb⟩, ?_⟩
  · obtain ⟨⟨m', i, j⟩, rfl⟩ := diagBrickEquiv.surjective b
    rw [diagBrickEquiv_apply] at hm ⊢; rw [brickPos_diagBrick_sub] at hm; subst hm
    refine ⟨List.replicate j false ++ List.replicate i true,
      ((bpAppendWord_replicate base 0 0 1 1 i j).trans (brickPos_injective ?_)).symm⟩
    change bpPos _ = brickPos (diagBrick m' i j)
    rw [bpPos_bpIterPair, isEven_bpIterPair, bpPos_bpIterPair, hp0, hp1, hbase, brickPos_diagBrick,
      brickPos_diagBrick, Prod.ext_iff, Prod.ext_iff]
    simp only [zsmul_vec3, Prod.fst_add, Prod.snd_add]; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨⟨w, rfl⟩, hb⟩; refine ⟨hb, ?_⟩
    change (bpPos (bpAppendWord base 0 0 1 1 w)).1 - (bpPos (bpAppendWord base 0 0 1 1 w)).2.1 = m
    have hm0 := brickPos_diagBrick_sub m 0 0
    rw [bpPos_bpAppendWord, hp0, hp1, hbase]; simp only [zsmul_vec3, Prod.fst_add, Prod.snd_add]
    omega
private lemma diagSliceSet_four (π : PyramidPartition) (k : ℕ) :
    ((π.diagSliceSet (-2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w, b = mkBrick (bpAppendWord (bpIterPair bpNil 0 1 k) 0 0 1 1 w).2} ∩ π) ∧
    ((π.diagSliceSet (2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w, b = mkBrick (bpAppendWord (bpIterPair bpNil 1 0 k) 0 0 1 1 w).2} ∩ π) ∧
    ((π.diagSliceSet (-2 * (k : ℤ) - 1) : Set Brick) =
      {b | ∃ w, b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 0 1 k) 0) 0 0 1 1 w).2} ∩ π) ∧
    ((π.diagSliceSet (2 * (k : ℤ) + 1) : Set Brick) = {b | ∃ w,
      b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 1 0 k) 1) 0 0 1 1 w).2} ∩ π) := by
  refine ⟨diagSliceSet_eq_wordSet π _ _ ?_, diagSliceSet_eq_wordSet π _ _ ?_,
    diagSliceSet_eq_wordSet π _ _ ?_, diagSliceSet_eq_wordSet π _ _ ?_⟩
  all_goals
    rw [brickPos_diagBrick, sliceParitySign]; split_ifs <;>
      (rw [Prod.ext_iff, Prod.ext_iff]
       simp only [bpPos_bpStep, bpPos_bpIterPair, bpPos_bpNil, isEven_bpIterPair, isEven_bpNil,
         pairVec, EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one, Bool.not_true,
         Bool.false_eq_true, ↓reduceIte, vec3_simps, zsmul_vec3, Prod.fst_add, Prod.snd_add]
       exact ⟨by omega, by omega, by omega⟩)
theorem PyramidPartition.diagSliceSet_neg_two_mul (π : PyramidPartition) (k : ℕ) :
    (π.diagSliceSet (-2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w : List Bool, b = mkBrick (bpAppendWord (bpIterPair bpNil 0 1 k) 0 0 1 1 w).2} ∩ π :=
  (diagSliceSet_four π k).1
theorem PyramidPartition.diagSliceSet_two_mul (π : PyramidPartition) (k : ℕ) :
    (π.diagSliceSet (2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w : List Bool, b = mkBrick (bpAppendWord (bpIterPair bpNil 1 0 k) 0 0 1 1 w).2} ∩ π :=
  (diagSliceSet_four π k).2.1
theorem PyramidPartition.diagSliceSet_neg_two_mul_sub_one (π : PyramidPartition) (k : ℕ) :
    (π.diagSliceSet (-2 * (k : ℤ) - 1) : Set Brick) = {b | ∃ w : List Bool,
      b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 0 1 k) 0) 0 0 1 1 w).2} ∩ π :=
  (diagSliceSet_four π k).2.2.1
theorem PyramidPartition.diagSliceSet_two_mul_add_one (π : PyramidPartition) (k : ℕ) :
    (π.diagSliceSet (2 * (k : ℤ) + 1) : Set Brick) = {b | ∃ w : List Bool,
      b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 1 0 k) 1) 0 0 1 1 w).2} ∩ π :=
  (diagSliceSet_four π k).2.2.2
private lemma zmod2_intCast_emod (n : ℤ) : (n : ZMod 2) = ((n % 2 : ℤ) : ZMod 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega]
  push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
/-- Monochromatic $\mathbb{Z}_2 \times \mathbb{Z}_2$ color of the $k$-th diagonal slice. -/
def diagSliceColor (k : ℤ) : ZMod 2 × ZMod 2 :=
  if k % 4 = 0 then (0, 0) else if k % 4 = 1 then (0, 1) else if k % 4 = 2 then (1, 1) else (1, 0)
theorem brickColor_of_diagSlice {b : Brick} {k : ℤ} (hk : (brickPos b).1 - (brickPos b).2.1 = k) :
    brickColor b = diagSliceColor k := by
  obtain ⟨⟨m, i, j⟩, rfl⟩ := diagBrickEquiv.surjective b
  simp only [diagBrickEquiv_apply, brickPos_diagBrick_sub] at hk; subst hk
  change brickColor (diagBrick m i j) = diagSliceColor m
  rw [brickColor_eq_of_brickPos]; dsimp only [diagSliceColor]
  have hadd := brickPos_diagBrick_add m i j; have hz := brickPos_diagBrick_z m i j
  dsimp only [sliceParitySign] at hadd; set r : ℤ := m % 4
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have h1 : (((brickPos (diagBrick m i j)).2.2 - (brickPos (diagBrick m i j)).1 -
      (brickPos (diagBrick m i j)).2.1) / 2) % 2 = if r = 2 ∨ r = 3 then 1 else 0 := by
    split_ifs at hadd ⊢ <;> omega
  have h2 : (((brickPos (diagBrick m i j)).2.2 + (brickPos (diagBrick m i j)).1 +
      (brickPos (diagBrick m i j)).2.1) / 2) % 2 = if r = 1 ∨ r = 2 then 1 else 0 := by
    split_ifs at hadd ⊢ <;> omega
  refine Prod.ext
    (by dsimp only; rw [zmod2_intCast_emod, h1]; rcases hr with h | h | h | h <;> simp [h])
    (by dsimp only; rw [zmod2_intCast_emod, h2]; rcases hr with h | h | h | h <;> simp [h])
@[simp] theorem brickColor_diagBrick (k : ℤ) (i j : ℕ) :
    brickColor (diagBrick k i j) = diagSliceColor k :=
  brickColor_of_diagSlice (brickPos_diagBrick_sub k i j)
private def brickStep : Brick → Fin 2 → Brick
  | ⟨u, q⟩, idx => Quotient.lift (fun p ↦ mkBrick (p.cons (stepEdge u idx)))
      (fun _ _ hpq ↦ congrArg (Sigma.mk _) (Quotient.sound (pathEquiv_cons (stepEdge u idx) hpq))) q
private lemma brickStep_mkBrick {u : ConifoldVertex} (p : Quiver.Path ConifoldVertex.v0 u)
    (idx : Fin 2) : brickStep (mkBrick p) idx = mkBrick (p.cons (stepEdge u idx)) := rfl
private lemma mem_of_brickStep {π : PyramidPartition} {b : Brick} {idx : Fin 2}
    (h : brickStep b idx ∈ π) : b ∈ π := by
  induction b using Brick.ind with | mk p => exact π.mem_of_cons p _ h
private lemma brickPos_brickStep (b : Brick) (idx : Fin 2) :
    brickPos (brickStep b idx) =
      brickPos b + (EdgeLabel.ofParityIdx (decide ((brickPos b).2.2 % 2 = 0)) idx).vec3 := by
  induction b using Brick.ind with | @mk u p =>
  have hev : u.isEven = decide ((brickPos (mkBrick p)).2.2 % 2 = 0) := by
    rw [isEven_target_of_length p, brickPos_mkBrick, pathPos_eq_of_counts p]
    dsimp only [ConifoldVertex.isEven]; by_cases h : p.length % 2 = 0 <;> simp [h] <;> omega
  have hlbl : (stepEdge u idx).label =
      EdgeLabel.ofParityIdx (decide ((brickPos (mkBrick p)).2.2 % 2 = 0)) idx := by
    dsimp only [stepEdge, outEdge]; rw [hev]
  rw [brickStep_mkBrick, brickPos_mkBrick, pathPos_cons, hlbl, brickPos_mkBrick]
private lemma brickStep_diagBrick_eq {m₁ m₂ : ℤ} {i₁ j₁ i₂ j₂ : ℕ}
    (even : Bool) (idx : Fin 2) (l : EdgeLabel) (hl : EdgeLabel.ofParityIdx even idx = l)
    (hd : decide (((m₁.natAbs : ℤ) + 2 * (i₁ : ℤ) + 2 * (j₁ : ℤ)) % 2 = 0) = even)
    (hxyz : (m₁ + sliceParitySign m₁) / 2 + (i₁ : ℤ) - (j₁ : ℤ) + l.vec3.1 =
        (m₂ + sliceParitySign m₂) / 2 + (i₂ : ℤ) - (j₂ : ℤ) ∧
      (sliceParitySign m₁ - m₁) / 2 + (i₁ : ℤ) - (j₁ : ℤ) + l.vec3.2.1 =
        (sliceParitySign m₂ - m₂) / 2 + (i₂ : ℤ) - (j₂ : ℤ) ∧
      (m₁.natAbs : ℤ) + 2 * (i₁ : ℤ) + 2 * (j₁ : ℤ) + 1 =
        (m₂.natAbs : ℤ) + 2 * (i₂ : ℤ) + 2 * (j₂ : ℤ)) :
    brickStep (diagBrick m₁ i₁ j₁) idx = diagBrick m₂ i₂ j₂ := by
  apply brickPos_injective; have hlz : l.vec3.2.2 = 1 := by cases l <;> rfl
  rw [brickPos_brickStep, brickPos_diagBrick_z, hd, hl, brickPos_diagBrick, brickPos_diagBrick,
    Prod.ext_iff, Prod.ext_iff]
  dsimp only [Prod.fst_add, Prod.snd_add]; rw [hlz]; exact hxyz
private lemma step_diag_pos (k i j : ℕ) :
    brickStep (diagBrick (2 * (k : ℤ)) i j) 1 = diagBrick (2 * (k : ℤ) + 1) i j ∧
    brickStep (diagBrick (2 * (k : ℤ) + 1) i j) 1 = diagBrick (2 * (k : ℤ)) (i + 1) j ∧
    brickStep (diagBrick (2 * (k : ℤ) + 2) i j) 0 = diagBrick (2 * (k : ℤ) + 1) i (j + 1) ∧
    brickStep (diagBrick (2 * (k : ℤ) + 1) i j) 0 = diagBrick (2 * (k : ℤ) + 2) i j := by
  refine ⟨brickStep_diagBrick_eq true 1 .v2 rfl (decide_eq_true_eq.mpr (by omega)) ?_,
    brickStep_diagBrick_eq false 1 .w2 rfl (decide_eq_false_iff_not.mpr (by omega)) ?_,
    brickStep_diagBrick_eq true 0 .v1 rfl (decide_eq_true_eq.mpr (by omega)) ?_,
    brickStep_diagBrick_eq false 0 .w1 rfl (decide_eq_false_iff_not.mpr (by omega)) ?_⟩ <;>
    (dsimp only [sliceParitySign, EdgeLabel.vec3]; split_ifs <;>
      exact ⟨by omega, by omega, by omega⟩)
private lemma step_diag_neg (k i j : ℕ) :
    brickStep (diagBrick (-2 * (k : ℤ)) i j) 0 = diagBrick (-2 * (k : ℤ) - 1) i j ∧
    brickStep (diagBrick (-2 * (k : ℤ) - 1) i j) 0 = diagBrick (-2 * (k : ℤ)) i (j + 1) ∧
    brickStep (diagBrick (-2 * (k : ℤ) - 2) i j) 1 = diagBrick (-2 * (k : ℤ) - 1) (i + 1) j ∧
    brickStep (diagBrick (-2 * (k : ℤ) - 1) i j) 1 = diagBrick (-2 * (k : ℤ) - 2) i j := by
  refine ⟨brickStep_diagBrick_eq true 0 .v1 rfl (decide_eq_true_eq.mpr (by omega)) ?_,
    brickStep_diagBrick_eq false 0 .w1 rfl (decide_eq_false_iff_not.mpr (by omega)) ?_,
    brickStep_diagBrick_eq true 1 .v2 rfl (decide_eq_true_eq.mpr (by omega)) ?_,
    brickStep_diagBrick_eq false 1 .w2 rfl (decide_eq_false_iff_not.mpr (by omega)) ?_⟩ <;>
    (dsimp only [sliceParitySign, EdgeLabel.vec3]; split_ifs <;>
      exact ⟨by omega, by omega, by omega⟩)
private lemma int_mod2_cases (m : ℤ) :
    (∃ k : ℕ, m = 2 * (k : ℤ)) ∨ (∃ k : ℕ, m = -2 * (k : ℤ) - 2) ∨
    (∃ k : ℕ, m = 2 * (k : ℤ) + 1) ∨ (∃ k : ℕ, m = -2 * (k : ℤ) - 1) :=
  if h1 : m % 2 = 0 then if h2 : 0 ≤ m then .inl ⟨(m / 2).toNat, by omega⟩
    else .inr (.inl ⟨((-m) / 2 - 1).toNat, by omega⟩)
  else if h2 : 0 ≤ m then .inr (.inr (.inl ⟨(m / 2).toNat, by omega⟩))
    else .inr (.inr (.inr ⟨((-m - 1) / 2).toNat, by omega⟩))
private lemma int_mod2_cases' (m : ℤ) :
    (∃ k : ℕ, m = 2 * (k : ℤ) + 2) ∨ (∃ k : ℕ, m = -2 * (k : ℤ)) ∨
    (∃ k : ℕ, m = 2 * (k : ℤ) + 1) ∨ (∃ k : ℕ, m = -2 * (k : ℤ) - 1) :=
  if h1 : m % 2 = 0 then if h2 : 0 < m then .inl ⟨(m / 2 - 1).toNat, by omega⟩
    else .inr (.inl ⟨((-m) / 2).toNat, by omega⟩)
  else if h2 : 0 < m then .inr (.inr (.inl ⟨(m / 2).toNat, by omega⟩))
    else .inr (.inr (.inr ⟨((-m - 1) / 2).toNat, by omega⟩))
private lemma diagBrick_up_left_mem (π : PyramidPartition) (m : ℤ) :
    ∀ {i₁ i₂ j₁ j₂ : ℕ}, i₁ ≤ i₂ → j₁ ≤ j₂ → diagBrick m i₂ j₂ ∈ π → diagBrick m i₁ j₁ ∈ π := by
  have up := @mem_of_brickStep π
  have hrow (i j : ℕ) (h : diagBrick m (i + 1) j ∈ π) : diagBrick m i j ∈ π := by
    rcases int_mod2_cases m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact up ((step_diag_pos k i j).1.symm ▸ up ((step_diag_pos k i j).2.1.symm ▸ h))
    · exact up ((step_diag_neg k i j).2.2.1.symm ▸ up ((step_diag_neg k (i + 1) j).2.2.2.symm ▸ h))
    · exact up ((step_diag_pos k i j).2.1.symm ▸ up ((step_diag_pos k (i + 1) j).1.symm ▸ h))
    · exact up ((step_diag_neg k i j).2.2.2.symm ▸ up ((step_diag_neg k i j).2.2.1.symm ▸ h))
  have hcol (i j : ℕ) (h : diagBrick m i (j + 1) ∈ π) : diagBrick m i j ∈ π := by
    rcases int_mod2_cases' m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact up ((step_diag_pos k i j).2.2.1.symm ▸ up ((step_diag_pos k i (j + 1)).2.2.2.symm ▸ h))
    · exact up ((step_diag_neg k i j).1.symm ▸ up ((step_diag_neg k i j).2.1.symm ▸ h))
    · exact up ((step_diag_pos k i j).2.2.2.symm ▸ up ((step_diag_pos k i j).2.2.1.symm ▸ h))
    · exact up ((step_diag_neg k i j).2.1.symm ▸ up ((step_diag_neg k i (j + 1)).1.symm ▸ h))
  intro i₁ i₂ j₁ j₂ hi hj h
  obtain ⟨di, rfl⟩ := Nat.exists_eq_add_of_le hi; obtain ⟨dj, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hi hj; induction di with
  | zero => simp only [Nat.add_zero] at h ⊢; induction dj with
    | zero => simpa using h | succ dj ihj => exact ihj (hcol i₁ (j₁ + dj) h)
  | succ di ihi => exact ihi (hrow (i₁ + di) (j₁ + dj) h)
private lemma diagBrick_diagCoords_of_mem {π : PyramidPartition} {k : ℤ} {b : Brick}
    (hb : b ∈ π.diagSliceSet k) : diagBrick k (diagCoords b).2.1 (diagCoords b).2.2 = b := by
  have hk : (diagCoords b).1 = k := (PyramidPartition.mem_diagSliceSet.mp hb).2
  simpa [hk] using diagBrickEquiv.apply_symm_apply b
private lemma mem_image_diagCoords {π : PyramidPartition} {k : ℤ} {c : ℕ × ℕ} :
    c ∈ (π.diagSliceSet k).image (fun b ↦ (diagCoords b).2) ↔ diagBrick k c.1 c.2 ∈ π := by
  rw [Finset.mem_image]; refine ⟨fun ⟨b, hb, hc⟩ ↦ ?_, fun hb ↦ ⟨diagBrick k c.1 c.2,
    PyramidPartition.mem_diagSliceSet.mpr ⟨hb, brickPos_diagBrick_sub k c.1 c.2⟩,
    by rw [diagCoords_diagBrick]⟩⟩
  have hr := diagBrick_diagCoords_of_mem hb; rw [hc] at hr
  exact hr.symm ▸ (PyramidPartition.mem_diagSliceSet.mp hb).1
/-- The 2D Young diagram formed by the $k$-th diagonal slice $\pi_k$ of $\pi$. -/
def PyramidPartition.diagYoungDiagram (π : PyramidPartition) (k : ℤ) : YoungDiagram where
  cells := (π.diagSliceSet k).image fun b ↦ (diagCoords b).2
  isLowerSet := fun ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ h₂ ↦ by
    rw [Finset.mem_coe, mem_image_diagCoords] at h₂ ⊢; exact diagBrick_up_left_mem π k hi hj h₂
@[simp] theorem PyramidPartition.mem_diagYoungDiagram {π : PyramidPartition} {k : ℤ} {c : ℕ × ℕ} :
    c ∈ π.diagYoungDiagram k ↔ diagBrick k c.1 c.2 ∈ π := mem_image_diagCoords
/-- Bijection between the boxes of `π.diagYoungDiagram k` and `π.diagSliceSet k`. -/
def PyramidPartition.diagCellsEquivSliceSet (π : PyramidPartition) (k : ℤ) :
    (π.diagYoungDiagram k).cells ≃ π.diagSliceSet k where
  toFun c := ⟨diagBrick k c.1.1 c.1.2,
    mem_diagSliceSet.mpr ⟨mem_diagYoungDiagram.mp c.2, brickPos_diagBrick_sub k _ _⟩⟩
  invFun b := ⟨(diagCoords b.1).2, mem_diagYoungDiagram.mpr <| by
    rw [diagBrick_diagCoords_of_mem b.2]; exact (mem_diagSliceSet.mp b.2).1⟩
  left_inv c := by ext <;> simp [diagCoords_diagBrick]
  right_inv b := by ext; exact diagBrick_diagCoords_of_mem b.2
private lemma interlacedBy_iff_mem {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ (∀ i j : ℕ, (i, j) ∈ ν → (i, j) ∈ μ) ∧
      ∀ i j : ℕ, (i + 1, j) ∈ μ → (i, j) ∈ ν := by
  rw [YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one]
  refine and_congr ⟨fun h i j hij ↦ h hij, fun h ⟨i, j⟩ hij ↦ h i j hij⟩
    ⟨fun h i j hij ↦ ?_, fun h j ↦ ?_⟩
  · rw [YoungDiagram.mem_iff_lt_colLen] at hij ⊢; have := h j; omega
  · by_contra hgt; exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp
      (h (ν.colLen j) j (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))))
private lemma isVerticalStrip_iff_mem {μ ν : YoungDiagram} :
    μ.IsVerticalStrip ν ↔ (∀ i j : ℕ, (i, j) ∈ ν → (i, j) ∈ μ) ∧
      ∀ i j : ℕ, (i, j + 1) ∈ μ → (i, j) ∈ ν := by
  rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, interlacedBy_iff_mem]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j h ↦ by simpa using h1 j i (by simpa using h),
      fun i j h ↦ by simpa using h2 j i (by simpa using h)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j h ↦ by simpa using h1 j i (by simpa using h),
      fun i j h ↦ by simpa using h2 j i (by simpa using h)⟩⟩
/-- Alternating pyramid-partition interlacing chain on $\mathbb{Z}$-indexed Young diagrams. -/
def IsPyramidInterlacingChain (η : ℤ → YoungDiagram) : Prop :=
  ∀ k : ℕ, (η (2 * (k : ℤ))).InterlacedBy (η (2 * (k : ℤ) + 1)) ∧
    (η (2 * (k : ℤ) + 1)).IsVerticalStrip (η (2 * (k : ℤ) + 2)) ∧
    (η (-2 * (k : ℤ))).IsVerticalStrip (η (-2 * (k : ℤ) - 1)) ∧
    (η (-2 * (k : ℤ) - 1)).InterlacedBy (η (-2 * (k : ℤ) - 2))
theorem isPyramidInterlacingChain_iff_transpose (η : ℤ → YoungDiagram) :
    IsPyramidInterlacingChain η ↔ ∀ k : ℕ,
      (η (2 * (k : ℤ))).InterlacedBy (η (2 * (k : ℤ) + 1)) ∧
      (η (-2 * (k : ℤ))).transpose.InterlacedBy (η (-2 * (k : ℤ) - 1)).transpose ∧
      (η (2 * (k : ℤ) + 1)).transpose.InterlacedBy (η (2 * (k : ℤ) + 2)).transpose ∧
      (η (-2 * (k : ℤ) - 1)).InterlacedBy (η (-2 * (k : ℤ) - 2)) :=
  forall_congr' fun _ ↦ by
    simp only [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]; tauto
private lemma edgeSeq_bot_pos {n : ℤ} (hn : n < 0) : (⊥ : YoungDiagram).edgeSeq n = 1 := by
  rw [YoungDiagram.edgeSeq_bot, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
private lemma edgeSeq_bot_neg {n : ℤ} (hn : 0 ≤ n) : (⊥ : YoungDiagram).edgeSeq n = -1 := by
  rw [YoungDiagram.edgeSeq_bot, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)]
theorem isPyramidInterlacingChain_iff_signedInterlaced_bot (η : ℤ → YoungDiagram) :
    IsPyramidInterlacingChain η ↔ ∀ k : ℤ,
      YoungDiagram.SignedColInterlaced ((⊥ : YoungDiagram).edgeSeq (-2 * k))
        (η (2 * k)) (η (2 * k - 1)) ∧
      YoungDiagram.SignedInterlaced ((⊥ : YoungDiagram).edgeSeq (-2 * k - 1))
        (η (2 * k + 1)) (η (2 * k)) := by
  refine ⟨fun h k ↦ ⟨?_, ?_⟩, fun h k ↦ ?_⟩
  · by_cases hk : 0 < k
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = (r : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      rw [edgeSeq_bot_pos (by omega), YoungDiagram.signedColInterlaced_one]
      simpa [mul_add, add_sub_assoc] using (h r).2.1
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -(r : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [edgeSeq_bot_neg (by omega), YoungDiagram.signedColInterlaced_neg_one]
      simpa using (h r).2.2.1
  · by_cases hk : 0 ≤ k
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = (r : ℤ) := ⟨k.toNat, by omega⟩
      rw [edgeSeq_bot_pos (by omega), YoungDiagram.signedInterlaced_one]; exact (h r).1
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -(r : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
      rw [edgeSeq_bot_neg (by omega), YoungDiagram.signedInterlaced_neg_one]
      convert (h r).2.2.2 using 2 <;> ring
  · have h1 := (h k).2; have h2 := (h (k + 1)).1; have h3 := (h (-(k : ℤ))).1
    have h4 := (h (-(k : ℤ) - 1)).2
    rw [edgeSeq_bot_pos (by omega), YoungDiagram.signedInterlaced_one] at h1
    rw [edgeSeq_bot_pos (by omega), YoungDiagram.signedColInterlaced_one] at h2
    rw [edgeSeq_bot_neg (by omega), YoungDiagram.signedColInterlaced_neg_one] at h3
    rw [edgeSeq_bot_neg (by omega), YoungDiagram.signedInterlaced_neg_one] at h4
    exact ⟨h1, by convert h2 using 2 <;> ring, by simpa using h3, by convert h4 using 2 <;> ring⟩
theorem PyramidPartition.isPyramidInterlacingChain_diagYoungDiagram (π : PyramidPartition) :
    IsPyramidInterlacingChain π.diagYoungDiagram := fun k ↦ by
  simp only [interlacedBy_iff_mem, isVerticalStrip_iff_mem, mem_diagYoungDiagram]
  have up := @mem_of_brickStep π; have hp := step_diag_pos k; have hn := step_diag_neg k
  exact ⟨⟨fun i j h ↦ up ((hp i j).1.symm ▸ h), fun i j h ↦ up ((hp i j).2.1.symm ▸ h)⟩,
         ⟨fun i j h ↦ up ((hp i j).2.2.2.symm ▸ h), fun i j h ↦ up ((hp i j).2.2.1.symm ▸ h)⟩,
         ⟨fun i j h ↦ up ((hn i j).1.symm ▸ h), fun i j h ↦ up ((hn i j).2.1.symm ▸ h)⟩,
         ⟨fun i j h ↦ up ((hn i j).2.2.2.symm ▸ h), fun i j h ↦ up ((hn i j).2.2.1.symm ▸ h)⟩⟩
/-! ### 7. Antidiagonal slicing, checkerboard coloring, and chain realization bijections -/
/-- The $k$-th antidiagonal slice $\widetilde{\pi}_k = \{b \in \pi \mid x + y = k\}$ of $\pi$. -/
def PyramidPartition.antiDiagSliceSet (π : PyramidPartition) (k : ℤ) : Finset Brick :=
  π.bricks.filter fun b ↦ (brickPos b).1 + (brickPos b).2.1 = k
@[simp] theorem PyramidPartition.mem_antiDiagSliceSet {π : PyramidPartition} {k : ℤ} {b : Brick} :
    b ∈ π.antiDiagSliceSet k ↔ b ∈ π ∧ (brickPos b).1 + (brickPos b).2.1 = k := Finset.mem_filter
theorem PyramidPartition.mem_diagSliceSet_pyramidSwapW {π : PyramidPartition} {k : ℤ}
    {b : Brick} : b ∈ (pyramidSwapW π).diagSliceSet k ↔ brickSwapW b ∈ π.antiDiagSliceSet k := by
  simp [mem_diagSliceSet, mem_antiDiagSliceSet, brickPos_brickSwapW, sub_eq_add_neg]
private lemma antiDiagSliceSet_eq_wordSet (π : PyramidPartition) (m : ℤ) (base : BasedPath)
    (a₀ b₀ a₁ b₁ : Fin 2) (hp0 : pairVec base.1.isEven a₀ b₀ = (-1, 1, 2))
    (hp1 : pairVec base.1.isEven a₁ b₁ = (1, -1, 2))
    (hbase : bpPos base = brickPos (antiDiagBrick m 0 0)) :
    (π.antiDiagSliceSet m : Set Brick) =
      {b | ∃ w : List Bool, b = mkBrick (bpAppendWord base a₀ b₀ a₁ b₁ w).2} ∩ π := by
  ext b; change b ∈ π.antiDiagSliceSet m ↔
    (∃ w : List Bool, b = mkBrick (bpAppendWord base a₀ b₀ a₁ b₁ w).2) ∧ b ∈ π
  rw [PyramidPartition.mem_antiDiagSliceSet]; refine ⟨fun ⟨hb, hm⟩ ↦ ⟨?_, hb⟩, ?_⟩
  · obtain ⟨⟨m', i, j⟩, rfl⟩ := antiDiagBrickEquiv.surjective b
    rw [antiDiagBrickEquiv_apply] at hm ⊢; rw [brickPos_antiDiagBrick_add] at hm; subst hm
    refine ⟨List.replicate j false ++ List.replicate i true,
      ((bpAppendWord_replicate base a₀ b₀ a₁ b₁ i j).trans (brickPos_injective ?_)).symm⟩
    change bpPos _ = brickPos (antiDiagBrick m' i j)
    rw [bpPos_bpIterPair, isEven_bpIterPair, bpPos_bpIterPair, hp0, hp1, hbase,
      brickPos_antiDiagBrick, brickPos_antiDiagBrick, Prod.ext_iff, Prod.ext_iff]
    simp only [zsmul_vec3, Prod.fst_add, Prod.snd_add]; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨⟨w, rfl⟩, hb⟩; refine ⟨hb, ?_⟩
    change (bpPos (bpAppendWord base a₀ b₀ a₁ b₁ w)).1 +
      (bpPos (bpAppendWord base a₀ b₀ a₁ b₁ w)).2.1 = m
    have hm0 := brickPos_antiDiagBrick_add m 0 0; rw [bpPos_bpAppendWord, hp0, hp1, hbase]
    simp only [zsmul_vec3, Prod.fst_add, Prod.snd_add]; omega
private lemma antiDiagSliceSet_four (π : PyramidPartition) (k : ℕ) :
    ((π.antiDiagSliceSet (-2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w, b = mkBrick (bpAppendWord (bpIterPair bpNil 0 0 k) 0 1 1 0 w).2} ∩ π) ∧
    ((π.antiDiagSliceSet (2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w, b = mkBrick (bpAppendWord (bpIterPair bpNil 1 1 k) 0 1 1 0 w).2} ∩ π) ∧
    ((π.antiDiagSliceSet (-2 * (k : ℤ) - 1) : Set Brick) =
      {b | ∃ w, b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 0 0 k) 0) 1 0 0 1 w).2} ∩ π) ∧
    ((π.antiDiagSliceSet (2 * (k : ℤ) + 1) : Set Brick) = {b | ∃ w,
      b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 1 1 k) 1) 1 0 0 1 w).2} ∩ π) := by
  refine ⟨antiDiagSliceSet_eq_wordSet π _ _ 0 1 1 0 ?_ ?_ ?_,
    antiDiagSliceSet_eq_wordSet π _ _ 0 1 1 0 ?_ ?_ ?_,
    antiDiagSliceSet_eq_wordSet π _ _ 1 0 0 1 ?_ ?_ ?_,
    antiDiagSliceSet_eq_wordSet π _ _ 1 0 0 1 ?_ ?_ ?_⟩
  all_goals first
    | (simp only [isEven_bpStep, isEven_bpIterPair, isEven_bpNil, Bool.not_true]; decide)
    | (rw [brickPos_antiDiagBrick, sliceParitySign]; split_ifs <;>
        (rw [Prod.ext_iff, Prod.ext_iff]
         simp only [bpPos_bpStep, bpPos_bpIterPair, bpPos_bpNil, isEven_bpIterPair, isEven_bpNil,
           pairVec, EdgeLabel.ofParityIdx_zero, EdgeLabel.ofParityIdx_one, Bool.not_true,
           Bool.false_eq_true, ↓reduceIte, vec3_simps, zsmul_vec3, Prod.fst_add, Prod.snd_add]
         exact ⟨by omega, by omega, by omega⟩))
theorem PyramidPartition.antiDiagSliceSet_neg_two_mul (π : PyramidPartition) (k : ℕ) :
    (π.antiDiagSliceSet (-2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w : List Bool, b = mkBrick (bpAppendWord (bpIterPair bpNil 0 0 k) 0 1 1 0 w).2} ∩ π :=
  (antiDiagSliceSet_four π k).1
theorem PyramidPartition.antiDiagSliceSet_two_mul (π : PyramidPartition) (k : ℕ) :
    (π.antiDiagSliceSet (2 * (k : ℤ)) : Set Brick) =
      {b | ∃ w : List Bool, b = mkBrick (bpAppendWord (bpIterPair bpNil 1 1 k) 0 1 1 0 w).2} ∩ π :=
  (antiDiagSliceSet_four π k).2.1
theorem PyramidPartition.antiDiagSliceSet_neg_two_mul_sub_one (π : PyramidPartition) (k : ℕ) :
    (π.antiDiagSliceSet (-2 * (k : ℤ) - 1) : Set Brick) = {b | ∃ w : List Bool,
      b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 0 0 k) 0) 1 0 0 1 w).2} ∩ π :=
  (antiDiagSliceSet_four π k).2.2.1
theorem PyramidPartition.antiDiagSliceSet_two_mul_add_one (π : PyramidPartition) (k : ℕ) :
    (π.antiDiagSliceSet (2 * (k : ℤ) + 1) : Set Brick) = {b | ∃ w : List Bool,
      b = mkBrick (bpAppendWord (bpStep (bpIterPair bpNil 1 1 k) 1) 1 0 0 1 w).2} ∩ π :=
  (antiDiagSliceSet_four π k).2.2.2
/-- Checkerboard $\mathbb{Z}_2 \times \mathbb{Z}_2$ color of box $(i, j)$ in $\widetilde{\pi}_k$. -/
def antiDiagSliceColor (k : ℤ) (i j : ℕ) : ZMod 2 × ZMod 2 :=
  if k % 2 = 0 then (if (i + j) % 2 = 0 then (0, 0) else (1, 1))
  else if 0 < k then (if (i + j) % 2 = 0 then (0, 1) else (1, 0))
  else (if (i + j) % 2 = 0 then (1, 0) else (0, 1))
@[simp] theorem brickColor_antiDiagBrick (k : ℤ) (i j : ℕ) :
    brickColor (antiDiagBrick k i j) = antiDiagSliceColor k i j := by
  rw [brickColor_eq_of_brickPos]; dsimp only [antiDiagSliceColor]
  have hadd := brickPos_antiDiagBrick_add k i j; have hz := brickPos_antiDiagBrick_z k i j
  set p := ((i + j) % 2 : ℕ) with hp_def; have hp : p = 0 ∨ p = 1 := by omega
  have h1 : (((brickPos (antiDiagBrick k i j)).2.2 - (brickPos (antiDiagBrick k i j)).1 -
      (brickPos (antiDiagBrick k i j)).2.1) / 2) % 2 =
      ((p : ℤ) + if k % 2 ≠ 0 ∧ ¬(0 < k) then 1 else 0) % 2 := by split_ifs <;> omega
  have h2 : (((brickPos (antiDiagBrick k i j)).2.2 + (brickPos (antiDiagBrick k i j)).1 +
      (brickPos (antiDiagBrick k i j)).2.1) / 2) % 2 =
      ((p : ℤ) + if k % 2 ≠ 0 ∧ 0 < k then 1 else 0) % 2 := by split_ifs <;> omega
  refine Prod.ext
    (by dsimp only; rw [zmod2_intCast_emod, h1]; by_cases hk : k % 2 = 0 <;>
        by_cases hpos : 0 < k <;> (rcases hp with h | h <;> simp [hk, hpos, h]))
    (by dsimp only; rw [zmod2_intCast_emod, h2]; by_cases hk : k % 2 = 0 <;>
        by_cases hpos : 0 < k <;> (rcases hp with h | h <;> simp [hk, hpos, h]))
theorem antiDiagSliceColor_adj_ne (k : ℤ) (i j : ℕ) :
    antiDiagSliceColor k (i + 1) j ≠ antiDiagSliceColor k i j ∧
      antiDiagSliceColor k i (j + 1) ≠ antiDiagSliceColor k i j := by
  dsimp only [antiDiagSliceColor]; by_cases hij : (i + j) % 2 = 0
  · have h1 : (i + 1 + j) % 2 ≠ 0 := by omega
    (have h2 : (i + (j + 1)) % 2 ≠ 0 := by omega); split_ifs <;> simp_all
  · have h1 : (i + 1 + j) % 2 = 0 := by omega
    (have h2 : (i + (j + 1)) % 2 = 0 := by omega); split_ifs <;> simp_all
/-- The 2D Young diagram formed by the $k$-th antidiagonal slice $\widetilde{\pi}_k$ of $\pi$. -/
def PyramidPartition.antiDiagYoungDiagram (π : PyramidPartition) (k : ℤ) : YoungDiagram :=
  (pyramidSwapW π).diagYoungDiagram k
@[simp] theorem PyramidPartition.mem_antiDiagYoungDiagram {π : PyramidPartition} {k : ℤ}
    {c : ℕ × ℕ} : c ∈ π.antiDiagYoungDiagram k ↔ antiDiagBrick k c.1 c.2 ∈ π := by
  simp [antiDiagYoungDiagram]
/-- Bijection between the boxes of `π.antiDiagYoungDiagram k` and `π.antiDiagSliceSet k`. -/
def PyramidPartition.antiDiagCellsEquivSliceSet (π : PyramidPartition) (k : ℤ) :
    (π.antiDiagYoungDiagram k).cells ≃ π.antiDiagSliceSet k :=
  ((pyramidSwapW π).diagCellsEquivSliceSet k).trans
    ⟨fun b ↦ ⟨brickSwapW b.1, mem_diagSliceSet_pyramidSwapW.mp b.2⟩,
     fun b ↦ ⟨brickSwapW b.1, mem_diagSliceSet_pyramidSwapW.mpr (by simp)⟩,
     fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
theorem PyramidPartition.isPyramidInterlacingChain_antiDiagYoungDiagram (π : PyramidPartition) :
    IsPyramidInterlacingChain π.antiDiagYoungDiagram :=
  (pyramidSwapW π).isPyramidInterlacingChain_diagYoungDiagram
/-- Finite set of diagonal bricks assembled from a support-bounded family of Young diagrams. -/
def PyramidPartition.ofDiagChainBricks (η : ℤ → YoungDiagram) (N : ℕ) : Finset Brick :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion fun k ↦
    (η k).cells.map ⟨fun c ↦ diagBrick k c.1 c.2, fun c₁ c₂ h ↦ by
      have hinj := diagBrickEquiv.injective (a₁ := (k, c₁.1, c₁.2)) (a₂ := (k, c₂.1, c₂.2)) h
      cases c₁; cases c₂; cases hinj; rfl⟩
private lemma mem_ofDiagChainBricks {η : ℤ → YoungDiagram} {N : ℕ}
    (hsupp : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) (m : ℤ) (i j : ℕ) :
    diagBrick m i j ∈ PyramidPartition.ofDiagChainBricks η N ↔ (i, j) ∈ η m := by
  simp only [PyramidPartition.ofDiagChainBricks, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
    YoungDiagram.mem_cells]; refine ⟨fun ⟨k, _, ⟨i', j'⟩, hc, heq⟩ ↦ ?_, fun hm ↦ ?_⟩
  · have hinj := diagBrickEquiv.injective (a₁ := (k, i', j')) (a₂ := (m, i, j)) heq
    rcases Prod.mk.inj hinj with ⟨rfl, hinj2⟩; rcases Prod.mk.inj hinj2 with ⟨rfl, rfl⟩; exact hc
  · have hlt : m.natAbs < N := by
      by_contra hge; rw [hsupp m (not_lt.mp hge)] at hm; exact YoungDiagram.notMem_bot _ hm
    exact ⟨m, ⟨by omega, by omega⟩, (i, j), hm, rfl⟩
/-- Realization of an eventually-empty diagonal interlacing chain as a `PyramidPartition`. -/
def PyramidPartition.ofDiagChain (η : ℤ → YoungDiagram) (hchain : IsPyramidInterlacingChain η)
    (N : ℕ) (hsupp : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) : PyramidPartition :=
  ofConsClosed (ofDiagChainBricks η N) fun u t p e hp ↦ by
    have hm' := mem_ofDiagChainBricks hsupp
    let sp := step_diag_pos; let sn := step_diag_neg
    rcases stepEdgeSpec e with ⟨idx⟩; change brickStep (mkBrick p) idx ∈ _ at hp
    obtain ⟨⟨m, i, j⟩, hm⟩ := diagBrickEquiv.surjective (mkBrick p)
    simp only [diagBrickEquiv_apply] at hm; rw [← hm] at hp ⊢; rw [hm']
    rcases fin2_cases idx with rfl | rfl
    · rcases int_mod2_cases' m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [(sp k i j).2.2.1, hm'] at hp; exact (isVerticalStrip_iff_mem.mp (hchain k).2.1).2 i j hp
      · rw [(sn k i j).1, hm'] at hp; exact (isVerticalStrip_iff_mem.mp (hchain k).2.2.1).1 i j hp
      · rw [(sp k i j).2.2.2, hm'] at hp; exact (isVerticalStrip_iff_mem.mp (hchain k).2.1).1 i j hp
      · rw [(sn k i j).2.1, hm'] at hp; exact (isVerticalStrip_iff_mem.mp (hchain k).2.2.1).2 i j hp
    · rcases int_mod2_cases m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [(sp k i j).1, hm'] at hp; exact (interlacedBy_iff_mem.mp (hchain k).1).1 i j hp
      · rw [(sn k i j).2.2.1, hm'] at hp; exact (interlacedBy_iff_mem.mp (hchain k).2.2.2).2 i j hp
      · rw [(sp k i j).2.1, hm'] at hp; exact (interlacedBy_iff_mem.mp (hchain k).1).2 i j hp
      · rw [(sn k i j).2.2.2, hm'] at hp; exact (interlacedBy_iff_mem.mp (hchain k).2.2.2).1 i j hp
@[simp] theorem PyramidPartition.diagYoungDiagram_ofDiagChain (η : ℤ → YoungDiagram)
    (hchain : IsPyramidInterlacingChain η) (N : ℕ) (hsupp : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥)
    (m : ℤ) : (ofDiagChain η hchain N hsupp).diagYoungDiagram m = η m := by
  ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, mem_diagYoungDiagram]
  exact mem_ofDiagChainBricks hsupp m i j
/-- Realization of an eventually-empty antidiagonal interlacing chain as a `PyramidPartition`. -/
def PyramidPartition.ofAntiDiagChain (η : ℤ → YoungDiagram) (hchain : IsPyramidInterlacingChain η)
    (N : ℕ) (hsupp : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) : PyramidPartition :=
  pyramidSwapW (ofDiagChain η hchain N hsupp)
@[simp] theorem PyramidPartition.antiDiagYoungDiagram_ofAntiDiagChain (η : ℤ → YoungDiagram)
    (hchain : IsPyramidInterlacingChain η) (N : ℕ) (hsupp : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥)
    (m : ℤ) : (ofAntiDiagChain η hchain N hsupp).antiDiagYoungDiagram m = η m := by
  simp [ofAntiDiagChain, antiDiagYoungDiagram]
theorem PyramidPartition.diagYoungDiagram_eq_bot_of_gt (π : PyramidPartition) (k : ℤ)
    (hk : (π.bricks.sup fun b ↦ ((brickPos b).1 - (brickPos b).2.1).natAbs) + 1 ≤ k.natAbs) :
    π.diagYoungDiagram k = ⊥ := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, mem_diagYoungDiagram, YoungDiagram.notMem_bot,
    iff_false]; intro hb
  have hle := Finset.le_sup (f := fun b ↦ ((brickPos b).1 - (brickPos b).2.1).natAbs) hb
  rw [brickPos_diagBrick_sub] at hle; omega
/-- Bijection between `PyramidPartition` and eventually-empty diagonal interlacing chains. -/
noncomputable def diagSlicePyramidEquiv :
    PyramidPartition ≃ {η : ℤ → YoungDiagram //
      IsPyramidInterlacingChain η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} :=
  ⟨fun π ↦ ⟨π.diagYoungDiagram, π.isPyramidInterlacingChain_diagYoungDiagram,
      _, π.diagYoungDiagram_eq_bot_of_gt⟩,
   fun η ↦ PyramidPartition.ofDiagChain η.1 η.2.1 η.2.2.choose η.2.2.choose_spec,
   fun π ↦ by
     let hex : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → π.diagYoungDiagram k = ⊥ :=
       ⟨_, π.diagYoungDiagram_eq_bot_of_gt⟩
     ext b; obtain ⟨⟨m, i, j⟩, rfl⟩ := diagBrickEquiv.surjective b; rw [diagBrickEquiv_apply]
     exact (mem_ofDiagChainBricks hex.choose_spec m i j).trans
       (PyramidPartition.mem_diagYoungDiagram.trans PyramidPartition.mem_bricks.symm),
   fun η ↦ Subtype.ext (funext fun m ↦
     PyramidPartition.diagYoungDiagram_ofDiagChain η.1 η.2.1 _ _ m)⟩
/-- Bijection between `PyramidPartition` and eventually-empty antidiagonal interlacing chains. -/
noncomputable def antiDiagSlicePyramidEquiv :
    PyramidPartition ≃ {η : ℤ → YoungDiagram //
      IsPyramidInterlacingChain η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} :=
  pyramidSwapW.toEquiv.trans diagSlicePyramidEquiv
@[simp] theorem antiDiagSlicePyramidEquiv_apply_coe (π : PyramidPartition) :
    (antiDiagSlicePyramidEquiv π).1 = π.antiDiagYoungDiagram := funext fun _ ↦ rfl
private lemma interlacedBy_iff_cells {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ ν.cells ⊆ μ.cells ∧ ∀ c ∈ μ.cells, 0 < c.1 → (c.1 - 1, c.2) ∈ ν.cells := by
  rw [interlacedBy_iff_mem]; refine and_congr ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ @h (i, j)⟩
    ⟨fun h ⟨i, j⟩ hm hi ↦ ?_, fun h i j hm ↦ h (i + 1, j) hm (Nat.succ_pos i)⟩
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩; exact h r j hm
private lemma isVerticalStrip_iff_cells {μ ν : YoungDiagram} :
    μ.IsVerticalStrip ν ↔
      ν.cells ⊆ μ.cells ∧ ∀ c ∈ μ.cells, 0 < c.2 → (c.1, c.2 - 1) ∈ ν.cells := by
  rw [isVerticalStrip_iff_mem]; refine and_congr ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ @h (i, j)⟩
    ⟨fun h ⟨i, j⟩ hm hj ↦ ?_, fun h i j hm ↦ h (i, j + 1) hm (Nat.succ_pos j)⟩
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩; exact h i r hm
theorem exists_nontrivial_multiSlice_pyramidPartition :
    ∃ π : PyramidPartition, 5 ≤ π.bricks.card ∧
      (π.diagYoungDiagram 0).card = 2 ∧ (π.diagYoungDiagram 1).card = 1 ∧
      (π.diagYoungDiagram (-1)).card = 1 ∧ (π.diagYoungDiagram 2).card = 1 := by
  let η : ℤ → YoungDiagram := fun k ↦ if k = 0 then YoungDiagram.ofRowLens [2] (by decide)
    else if k = 1 ∨ k = -1 ∨ k = 2 then YoungDiagram.ofRowLens [1] (by decide) else ⊥
  have hout (m : ℤ) (hm : 3 ≤ m.natAbs) : η m = ⊥ := by
    dsimp only [η]; split_ifs with h1 h2
    · subst h1; simp at hm
    · rcases h2 with rfl | rfl | rfl <;> simp at hm
    · rfl
  have hchain : IsPyramidInterlacingChain η := fun k ↦ by
    match k with
    | 0 | 1 => simp only [η, interlacedBy_iff_cells, isVerticalStrip_iff_cells]; decide
    | k + 2 =>
      rw [hout (2 * ((k + 2 : ℕ) : ℤ)) (by omega), hout (2 * ((k + 2 : ℕ) : ℤ) + 1) (by omega),
        hout (2 * ((k + 2 : ℕ) : ℤ) + 2) (by omega), hout (-2 * ((k + 2 : ℕ) : ℤ)) (by omega),
        hout (-2 * ((k + 2 : ℕ) : ℤ) - 1) (by omega), hout (-2 * ((k + 2 : ℕ) : ℤ) - 2) (by omega)]
      simp only [interlacedBy_iff_cells, isVerticalStrip_iff_cells]; decide
  refine ⟨PyramidPartition.ofDiagChain η hchain 3 hout, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (by decide) (Finset.card_le_card (s := {diagBrick 0 0 0, diagBrick 0 0 1,
      diagBrick 1 0 0, diagBrick (-1) 0 0, diagBrick 2 0 0}) fun b hb ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      exact (mem_ofDiagChainBricks hout _ _ _).mpr (by dsimp only [η]; decide)
  all_goals rw [PyramidPartition.diagYoungDiagram_ofDiagChain]; dsimp only [η]; decide
end Papers.arxiv_2512_24196
