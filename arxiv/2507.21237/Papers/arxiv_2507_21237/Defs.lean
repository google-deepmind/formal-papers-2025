module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.Codespace
public import PaperLib.LinearAlgebra.QuantumInformation.CSSCode
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Core Definitions: Canonical CSS Codes, Cayley Multigraphs, and Surface Lattices

This module defines the foundational objects from Section 2 of *"(2,2)-GB Codes: Classification
and Comparison With Weight-4 Surface Codes"* (`arXiv:2507.21237v1`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

1. Canonical CSS code wrapper `cssCode` on `QuantumCoding.CSSCode`, together with `pauliXProd`,
   `pauliZProd`, and `cssCodespace`.
2. Unoriented 4-regular Cayley multigraphs `(G, g₁, g₂)` on `Graph G (G ⊕ G)`, their cocycles,
   faces, binary incidence matrices `cayleyHX` and `cayleyHZ`, and `cayleyCSSCode`.
3. Bombin–Delgado 2D periodic lattices (`bd07OddLattice`, `bd07OddLatticeAlt`, `bd07EvenLattice`,
   `bd07EvenLatticeAlt`, `kitaevLattice`) and their quotient Cayley CSS codes `torusCSSCode`.
-/

public section

namespace Papers.arxiv_2507_21237

open QuantumInformation Matrix
open scoped Graph

/-! ### 1. Canonical CSS Code Carrier Wrapper -/

section CanonicalCSS

/-- Construct a `QuantumCoding.CSSCode` over $\mathbb{F}_2$ from parity-check matrices `H_X` and
`H_Z` (`L263–270`). -/
@[expose]
def cssCode {mX mZ ι : Type*} (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    QuantumCoding.CSSCode ι mX mZ :=
  ⟨H_X, H_Z⟩

@[simp]
lemma cssCode_hX {mX mZ ι : Type*} (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).hX = H_X := rfl

@[simp]
lemma cssCode_hZ {mX mZ ι : Type*} (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) :
    (cssCode H_X H_Z).hZ = H_Z := rfl

end CanonicalCSS

/-! ### 2. Unoriented 4-Regular Cayley Multigraphs and CSS Codes (`L277–335`) -/

section CayleyMultigraph

/-- The unoriented $4$-regular Cayley multigraph `(G, g₁, g₂)` on an abelian group `G` with edge
type `G ⊕ G`, where `Sum.inl h` links `h` to `h + g₁` and `Sum.inr h` links `h` to `h + g₂`. -/
@[expose]
def cayleyMultigraph (G : Type*) [AddCommGroup G] (g₁ g₂ : G) : Graph G (G ⊕ G) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | Sum.inl h => s(x, y) = s(h, h + g₁)
    | Sum.inr h => s(x, y) = s(h, h + g₂)
  isLink_symm e _ := by
    cases e with
    | inl h₀ => exact ⟨fun x y h ↦ by simpa [Sym2.eq_swap] using h⟩
    | inr h₀ => exact ⟨fun x y h ↦ by simpa [Sym2.eq_swap] using h⟩
  eq_or_eq_of_isLink_of_isLink e x y v w hxy hvw := by
    cases e with
    | inl h₀ =>
      have heq : s(x, y) = s(v, w) := hxy.trans hvw.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    | inr h₀ =>
      have heq : s(x, y) = s(v, w) := hxy.trans hvw.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    cases e with
    | inl h₀ => exact ⟨fun _ ↦ ⟨h₀, h₀ + g₁, rfl⟩, fun _ ↦ Set.mem_univ _⟩
    | inr h₀ => exact ⟨fun _ ↦ ⟨h₀, h₀ + g₂, rfl⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The $4$-element edge multiset (cocycle) incident to vertex `g` in `(G, g₁, g₂)` (`L293`). -/
@[expose]
def cayleyCocycle {G : Type*} [AddCommGroup G] (g₁ g₂ g : G) : Multiset (G ⊕ G) :=
  {Sum.inl g, Sum.inl (g - g₁), Sum.inr g, Sum.inr (g - g₂)}

lemma cayleyCocycle_def {G : Type*} [AddCommGroup G] (g₁ g₂ g : G) :
    cayleyCocycle g₁ g₂ g = {Sum.inl g, Sum.inl (g - g₁), Sum.inr g, Sum.inr (g - g₂)} := rfl

/-- The $4$-element edge multiset of the face $g \to g+g_1 \to g+g_1+g_2 \to g+g_2 \to g$ in
`(G, g₁, g₂)` (`L297`). -/
@[expose]
def cayleyFace {G : Type*} [AddCommGroup G] (g₁ g₂ g : G) : Multiset (G ⊕ G) :=
  {Sum.inl g, Sum.inr (g + g₁), Sum.inl (g + g₂), Sum.inr g}

lemma cayleyFace_def {G : Type*} [AddCommGroup G] (g₁ g₂ g : G) :
    cayleyFace g₁ g₂ g = {Sum.inl g, Sum.inr (g + g₁), Sum.inl (g + g₂), Sum.inr g} := rfl

/-- Binary vertex-edge incidence matrix $\mathbf{H}_X(G, g_1, g_2)$ over $\mathbb{F}_2$
(`L312`). -/
@[expose]
def cayleyHX (G : Type*) [AddCommGroup G] [DecidableEq G] (g₁ g₂ : G) :
    Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of fun v e ↦ match e with
    | Sum.inl h => (if v = h then 1 else 0) + (if v = h + g₁ then 1 else 0)
    | Sum.inr h => (if v = h then 1 else 0) + (if v = h + g₂ then 1 else 0)

/-- Binary face-edge incidence matrix $\mathbf{H}_Z(G, g_1, g_2)$ over $\mathbb{F}_2$ (`L313`). -/
@[expose]
def cayleyHZ (G : Type*) [AddCommGroup G] [DecidableEq G] (g₁ g₂ : G) :
    Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of fun p e ↦ match e with
    | Sum.inl h => (if h = p then 1 else 0) + (if h = p + g₂ then 1 else 0)
    | Sum.inr h => (if h = p then 1 else 0) + (if h = p + g₁ then 1 else 0)

/-- The CSS code $CSS(G, g_1, g_2)$ associated with `(G, g₁, g₂)` (`L322–328`). -/
@[expose]
def cayleyCSSCode (G : Type*) [AddCommGroup G] [DecidableEq G] (g₁ g₂ : G) :
    QuantumCoding.CSSCode (G ⊕ G) G G :=
  cssCode (cayleyHX G g₁ g₂) (cayleyHZ G g₁ g₂)

lemma cayleyCSSCode_def (G : Type*) [AddCommGroup G] [DecidableEq G] (g₁ g₂ : G) :
    cayleyCSSCode G g₁ g₂ = cssCode (cayleyHX G g₁ g₂) (cayleyHZ G g₁ g₂) := rfl

end CayleyMultigraph

/-! ### 3. 2D Integer Lattices and Bombin–Delgado Surface Codes (`L342–385`) -/

section SurfaceLattices

/-- Construct an integer vector `Fin 2 → ℤ` from its $x$- and $y$-coordinates. -/
@[expose] def vec2 (x y : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then x else y
@[simp] lemma vec2_zero_idx (x y : ℤ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one_idx (x y : ℤ) : vec2 x y 1 = y := rfl

/-- The $\mathbb{Z}$-span $\mathbb{Z} v_1 + \mathbb{Z} v_2 \subseteq \mathbb{Z}^2$ as an
`AddSubgroup (Fin 2 → ℤ)`. -/
@[expose]
def latticeSpan (v₁ v₂ : Fin 2 → ℤ) : AddSubgroup (Fin 2 → ℤ) := AddSubgroup.closure {v₁, v₂}
lemma latticeSpan_def (v₁ v₂ : Fin 2 → ℤ) :
    latticeSpan v₁ v₂ = AddSubgroup.closure {v₁, v₂} := rfl

/-- Determinant $|\det(e_1, e_2)|$ of the integer basis `(e₁, e₂)` in $\mathbb{Z}^2$ (`L343`). -/
@[expose]
def latticeDet (e₁ e₂ : Fin 2 → ℤ) : ℕ := (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0).natAbs
lemma latticeDet_def (e₁ e₂ : Fin 2 → ℤ) :
    latticeDet e₁ e₂ = (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0).natAbs := rfl

/-- Shortest Manhattan norm $\lambda(L) = \min \{ \|u\|_1 \mid u \in L \setminus \{0\} \}$ of a
non-zero vector in a sublattice $L \subseteq \mathbb{Z}^2$ (`L532`). -/
@[expose] noncomputable def minManhattanNorm (L : AddSubgroup (Fin 2 → ℤ)) : ℕ :=
  sInf ({d : ℕ | ∃ u ∈ L, u ≠ 0 ∧ Combinatorics.Grid.intL1Norm u = d} : Set ℕ)
lemma minManhattanNorm_def (L : AddSubgroup (Fin 2 → ℤ)) :
    minManhattanNorm L =
      sInf ({d : ℕ | ∃ u ∈ L, u ≠ 0 ∧ Combinatorics.Grid.intL1Norm u = d} : Set ℕ) := rfl

/-- Standard Kitaev toric-code lattice $\mathbb{Z}(n, 0) \oplus \mathbb{Z}(0, n)$ (`L1988`). -/
@[expose] def kitaevLattice (n : ℕ) : AddSubgroup (Fin 2 → ℤ) :=
  latticeSpan (vec2 n 0) (vec2 0 n)
lemma kitaevLattice_def (n : ℕ) : kitaevLattice n = latticeSpan (vec2 n 0) (vec2 0 n) := rfl
/-- Optimal odd-distance Bombin–Delgado lattice
$\mathbb{Z}(t + 1, t) \oplus \mathbb{Z}(-t, t + 1)$ (`L367–371`). -/
@[expose] def bd07OddLattice (t : ℕ) : AddSubgroup (Fin 2 → ℤ) :=
  latticeSpan (vec2 (t + 1) t) (vec2 (-t) (t + 1))
lemma bd07OddLattice_def (t : ℕ) :
    bd07OddLattice t = latticeSpan (vec2 (t + 1) t) (vec2 (-t) (t + 1)) := rfl
/-- Alternate sign convention $\mathbb{Z}(t, t + 1) \oplus \mathbb{Z}(t + 1, -t)$ for the optimal
odd-distance Bombin–Delgado lattice (`L2061–2065`). -/
@[expose] def bd07OddLatticeAlt (t : ℕ) : AddSubgroup (Fin 2 → ℤ) :=
  latticeSpan (vec2 t (t + 1)) (vec2 (t + 1) (-t))
lemma bd07OddLatticeAlt_def (t : ℕ) :
    bd07OddLatticeAlt t = latticeSpan (vec2 t (t + 1)) (vec2 (t + 1) (-t)) := rfl
/-- Optimal even-distance $45^\circ$-rotated Bombin–Delgado lattice
$\mathbb{Z}(r, r) \oplus \mathbb{Z}(r, -r)$ (`L378–382`). -/
@[expose] def bd07EvenLattice (r : ℕ) : AddSubgroup (Fin 2 → ℤ) :=
  latticeSpan (vec2 r r) (vec2 r (-r))
lemma bd07EvenLattice_def (r : ℕ) :
    bd07EvenLattice r = latticeSpan (vec2 r r) (vec2 r (-r)) := rfl
/-- Equivalent upper-triangular basis $\mathbb{Z}(r, r) \oplus \mathbb{Z}(2r, 0)$ for
`bd07EvenLattice r` (`L1281`). -/
@[expose] def bd07EvenLatticeAlt (r : ℕ) : AddSubgroup (Fin 2 → ℤ) :=
  latticeSpan (vec2 r r) (vec2 (2 * r) 0)
lemma bd07EvenLatticeAlt_def (r : ℕ) :
    bd07EvenLatticeAlt r = latticeSpan (vec2 r r) (vec2 (2 * r) 0) := rfl

/-- Generator $e_1 = (1, 0) \bmod L$ in the torus quotient group $\mathbb{Z}^2 / L$. -/
@[expose] def torusGen1 (L : AddSubgroup (Fin 2 → ℤ)) : (Fin 2 → ℤ) ⧸ L :=
  QuotientAddGroup.mk (vec2 1 0)
lemma torusGen1_def (L : AddSubgroup (Fin 2 → ℤ)) :
    torusGen1 L = QuotientAddGroup.mk (vec2 1 0) := rfl
/-- Generator $e_2 = (0, 1) \bmod L$ in the torus quotient group $\mathbb{Z}^2 / L$. -/
@[expose] def torusGen2 (L : AddSubgroup (Fin 2 → ℤ)) : (Fin 2 → ℤ) ⧸ L :=
  QuotientAddGroup.mk (vec2 0 1)
lemma torusGen2_def (L : AddSubgroup (Fin 2 → ℤ)) :
    torusGen2 L = QuotientAddGroup.mk (vec2 0 1) := rfl
/-- The Cayley multigraph $(\mathbb{Z}^2 / L, e_1 \bmod L, e_2 \bmod L)$ underlying a periodic 2D
surface code. -/
@[expose] def torusCayleyGraph (L : AddSubgroup (Fin 2 → ℤ)) :
    Graph ((Fin 2 → ℤ) ⧸ L) (((Fin 2 → ℤ) ⧸ L) ⊕ ((Fin 2 → ℤ) ⧸ L)) :=
  cayleyMultigraph ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L)
lemma torusCayleyGraph_def (L : AddSubgroup (Fin 2 → ℤ)) :
    torusCayleyGraph L = cayleyMultigraph ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L) := rfl
/-- The vertex-edge incidence matrix $\mathbf{H}_X$ of a periodic 2D surface code on lattice $L$. -/
@[expose] noncomputable def torusHX (L : AddSubgroup (Fin 2 → ℤ)) :
    Matrix ((Fin 2 → ℤ) ⧸ L) (((Fin 2 → ℤ) ⧸ L) ⊕ ((Fin 2 → ℤ) ⧸ L)) (ZMod 2) := by
  classical exact cayleyHX ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L)
lemma torusHX_def (L : AddSubgroup (Fin 2 → ℤ)) :
    torusHX L = by classical exact cayleyHX ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L) := rfl
/-- The face-edge incidence matrix $\mathbf{H}_Z$ of a periodic 2D surface code on lattice $L$. -/
@[expose] noncomputable def torusHZ (L : AddSubgroup (Fin 2 → ℤ)) :
    Matrix ((Fin 2 → ℤ) ⧸ L) (((Fin 2 → ℤ) ⧸ L) ⊕ ((Fin 2 → ℤ) ⧸ L)) (ZMod 2) := by
  classical exact cayleyHZ ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L)
lemma torusHZ_def (L : AddSubgroup (Fin 2 → ℤ)) :
    torusHZ L = by classical exact cayleyHZ ((Fin 2 → ℤ) ⧸ L) (torusGen1 L) (torusGen2 L) := rfl
/-- The periodic 2D surface CSS code on lattice $L \subseteq \mathbb{Z}^2$ (`L362–384`). -/
@[expose] noncomputable def torusCSSCode (L : AddSubgroup (Fin 2 → ℤ)) :
    QuantumCoding.CSSCode (((Fin 2 → ℤ) ⧸ L) ⊕ ((Fin 2 → ℤ) ⧸ L))
      ((Fin 2 → ℤ) ⧸ L) ((Fin 2 → ℤ) ⧸ L) :=
  cssCode (torusHX L) (torusHZ L)
lemma torusCSSCode_def (L : AddSubgroup (Fin 2 → ℤ)) :
    torusCSSCode L = cssCode (torusHX L) (torusHZ L) := rfl

end SurfaceLattices

end Papers.arxiv_2507_21237
