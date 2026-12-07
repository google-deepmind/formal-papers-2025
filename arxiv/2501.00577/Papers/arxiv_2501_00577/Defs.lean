module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natália Bátorová, Stevan Gajović,
   "Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
   $q\equiv5\pmod{8}$", arXiv:2501.00577, https://arxiv.org/abs/2501.00577v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Arithmetic-Geometric Mean Digraphs over Finite Fields

This module formalizes the foundational definitions and general odd-characteristic results on
arithmetic-geometric mean (AGM) directed graphs over finite fields from Natália Bátorová and
Stevan Gajović, *Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
$q \equiv 5 \pmod{8}$* (`arXiv:2501.00577v2`), under standard Lean axioms.

## Main declarations

* `ringChar_ne_two_of_odd_card`, `two_ne_zero_of_odd_card`, `IsQuadraticResidue`,
  `IsQuadraticNonResidue`, `quadCharHom`: odd-cardinality characteristic helpers, quadratic
  residues on `Fˣ`, and the multiplicative quadratic character homomorphism
  $\phi_q : \mathbb{F}_q^\times \to \{\pm 1\}$ valued in `ℤˣ`, together with `quadraticChar`
  compatibility.
* `IsParent`, `IsChild`, `HasParent`, `HasChild`: parent and child predicates in `Digraph V`.
* `IsAgmVertexPair`, `AgmVertex`, `agmDigraph`, `agmUnderlyingGraph`, `numAgmComponents`: the AGM
  directed graph $\mathcal{J}_{\mathbb{F}_q}$ on pairs $(a, b) \in (\mathbb{F}_q^\times)^2$ with
  $\phi_q(ab) = 1$ and $a \neq \pm b$, its underlying `SimpleGraph`, and its connected component
  count $d(\mathbb{F}_q)$, together with irreflexivity and absence of $2$-cycles.
* `hasParent_agmDigraph_iff_quadCharHom`, `hasParent_agmDigraph_iff_isSquare`, `parentPlus`,
  `parentMinus`, `parentsFinset`, `ncard_parents_eq_two`: characterization and explicit formulas
  $(a + S, a - S)$ and $(a - S, a + S)$ ($S^2 = a^2 - b^2$) for the two parents of an AGM vertex.
* `agmScaleAut`, `agmAutHom`, `agmAutHom_injective_iff_nonempty`, `nonempty_agmVertex_iff`,
  `agmAutGroupEquiv`: the diagonal scaling automorphism action of $\mathbb{F}_q^\times$ on
  $\mathcal{J}_{\mathbb{F}_q}$ and the isomorphism of its image with $\mathbb{F}_q^\times$ for odd
  $q > 5$.
* `RootedDirectedCycle`, `DirectedCycle`, `numDirectedCycles`, `length_gt_two_of_directedCycle`,
  `card_sub_one_dvd_mul_numDirectedCycles`: oriented simple cycles of length $n$, unrooted cycles
  modulo cyclic rotation, cycle counts $M_n$, absence of cycles of length $\le 2$, and the
  divisibility $(q - 1) \mid n M_n$.
* `AgmVertex.IsSquareVertex`, `AgmVertex.IsNonSquareVertex`, `isSquareVertex_iff_of_two_step`,
  `isSquareVertex_iff_of_two_step_undirected`, `isSquareVertex_of_mem_component_of_adj`,
  `isNonSquareVertex_of_mem_component_of_adj`, `alternating_of_mem_component_of_adj`,
  `even_numDirectedCycles_of_odd`: square/non-square vertex classification across two-step paths,
  connected components, and odd-length oriented cycles.

## Source correspondence

* Section 3 (`\ref{secAGMGraph}`, lines 209–338 of `main.tex`):
  - Definitions on lines 215–233 -> `IsQuadraticResidue`, `IsQuadraticNonResidue`, `quadCharHom`
  - Definition on lines 237–239 -> `IsParent`, `IsChild`, `HasParent`, `HasChild`
  - Definition 3.4 -> `IsAgmVertexPair`, `AgmVertex`, `agmDigraph`,
    `agmUnderlyingGraph`, `numAgmComponents`
  - Lemma 3.5 -> `hasParent_agmDigraph_iff_quadCharHom`,
    `hasParent_agmDigraph_iff_isSquare`, `parentPlus`, `parentMinus`,
    `agmDigraph_adj_iff_eq_parentPlus_or_parentMinus`, `ncard_parents_eq_two`,
    `card_parentsFinset_eq_two`
  - Lemma 3.6 -> `agmScaleAut`, `agmAutHom`,
    `agmAutHom_injective`, `agmAutGroupEquiv`
  - Theorem 3.7 -> `card_sub_one_dvd_mul_numDirectedCycles`
  - Definition 3.8 -> `AgmVertex.IsSquareVertex`,
    `AgmVertex.IsNonSquareVertex`
  - Theorem 3.9 ->
    `isSquareVertex_of_mem_component_of_adj`, `isNonSquareVertex_of_mem_component_of_adj`,
    `alternating_of_mem_component_of_adj`, `alternating_of_mem_component_of_underlyingAdj`
  - Lemma 3.10 -> `isSquareVertex_iff_of_two_step`
  - Corollary 3.11 -> `even_numDirectedCycles_of_odd`,
    `forall_isSquareVertex_or_forall_isNonSquareVertex_of_odd_cycle`
* Section 5 (`\ref{chap5mod8}`, lines 445–460 of `main.tex`):
  - Theorem 5.4 -> `not_agmDigraph_adj_symm`,
    `DirectedCycle.two_lt_length`, `length_gt_two_of_directedCycle`

## Formalization Notes

* In Lemma 3.6 (`\label{lemmagroupautomorphisms}`, lines 269–276 of `arXiv:2501.00577v2`), under
  the standing assumption that $q$ is an odd prime power, the vertex set of
  $\mathcal{J}_{\mathbb{F}_q}$ is empty for $q = 3$ and $q = 5$ (`isEmpty_agmVertex_zmod_three`,
  `isEmpty_agmVertex_zmod_five`), so every $\alpha \in \mathbb{F}_q^\times$ induces the same empty
  automorphism and the automorphism group has cardinality $1$ rather than $q - 1$
  (`not_injective_agmAutHom_zmod_three`, `not_injective_agmAutHom_zmod_five`,
  `not_nonempty_agmAutGroupEquiv_zmod_three`, `not_nonempty_agmAutGroupEquiv_zmod_five`). The
  distinctness of $\varphi_\alpha$ and the isomorphism $G \simeq \mathbb{F}_q^\times$ hold if and
  only if $\mathcal{J}_{\mathbb{F}_q}$ is nonempty, i.e., $q > 5$
  (`agmAutHom_injective_iff_nonempty`, `nonempty_agmVertex_iff`, `agmAutGroupEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2501_00577

/-! ### Odd-cardinality finite field helpers -/

/-- A finite field of odd cardinality has characteristic different from `2`. -/
theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  obtain ⟨k, hk⟩ := hq
  omega

/-- In a finite field of odd cardinality, `(2 : F)` is nonzero. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two_of_odd_card hq)

/-! ### Quadratic residues and the quadratic character homomorphism -/

/-- A unit `x : Fˣ` is a quadratic residue if its coercion `(x : F)` is a square in `F`. -/
def IsQuadraticResidue {F : Type*} [Field F] (x : Fˣ) : Prop := IsSquare (x : F)

theorem isQuadraticResidue_def {F : Type*} [Field F] (x : Fˣ) :
    IsQuadraticResidue x = IsSquare (x : F) := rfl
@[simp, grind =] theorem isQuadraticResidue_iff {F : Type*} [Field F] (x : Fˣ) :
    IsQuadraticResidue x ↔ IsSquare (x : F) := Iff.rfl
theorem isQuadraticResidue_iff_isSquare_units {F : Type*} [Field F] (x : Fˣ) :
    IsQuadraticResidue x ↔ IsSquare x := by
  refine ⟨?_, fun ⟨u, hu⟩ => ⟨u, congrArg Units.val hu⟩⟩
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩

/-- A unit `x : Fˣ` is a quadratic non-residue if its coercion `(x : F)` is not a square in `F`. -/
def IsQuadraticNonResidue {F : Type*} [Field F] (x : Fˣ) : Prop := ¬IsSquare (x : F)

theorem isQuadraticNonResidue_def {F : Type*} [Field F] (x : Fˣ) :
    IsQuadraticNonResidue x = ¬IsSquare (x : F) := rfl
@[simp, grind =] theorem isQuadraticNonResidue_iff {F : Type*} [Field F] (x : Fˣ) :
    IsQuadraticNonResidue x ↔ ¬IsSquare (x : F) := Iff.rfl
theorem isQuadraticNonResidue_iff_not_isQuadraticResidue {F : Type*} [Field F] (x : Fˣ) :
    IsQuadraticNonResidue x ↔ ¬IsQuadraticResidue x := Iff.rfl

/-- Auxiliary value of the quadratic character on `Fˣ`, taking `1` on squares and `-1` on
non-squares. -/
noncomputable def quadCharVal {F : Type*} [Field F] (u : Fˣ) : ℤˣ :=
  @ite _ (IsSquare (u : F)) (Classical.propDecidable _) 1 (-1)

/-- The quadratic character homomorphism $\phi_q : \mathbb{F}_q^\times \to \{\pm 1\}$ valued in
`ℤˣ`, sending quadratic residues to `1` and quadratic non-residues to `-1`. -/
noncomputable def quadCharHom (F : Type*) [Field F] [Fintype F] : Fˣ →* ℤˣ where
  toFun := quadCharVal
  map_one' := by
    dsimp [quadCharVal]
    split_ifs with h
    · rfl
    · exact absurd IsSquare.one h
  map_mul' u v := by
    classical
    have hval : ∀ w : Fˣ, (quadCharVal w : ℤ) = quadraticChar F (w : F) := fun w => by
      simp only [quadCharVal, quadraticChar_apply, quadraticCharFun, w.ne_zero, ↓reduceIte]
      split_ifs <;> rfl
    apply Units.ext
    rw [Units.val_mul, hval (u * v), hval u, hval v, Units.val_mul]
    exact map_mul (quadraticChar F) (u : F) (v : F)

theorem quadCharHom_def (F : Type*) [Field F] [Fintype F]
    [DecidablePred (IsSquare : F → Prop)] (u : Fˣ) :
    quadCharHom F u = if IsSquare (u : F) then 1 else -1 := by
  change quadCharVal u = _; dsimp [quadCharVal]; split_ifs <;> rfl

@[simp, grind =] theorem quadCharHom_eq_one_iff {F : Type*} [Field F] [Fintype F] (u : Fˣ) :
    quadCharHom F u = 1 ↔ IsSquare (u : F) := by
  change quadCharVal u = 1 ↔ _; dsimp [quadCharVal]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem quadCharHom_eq_neg_one_iff {F : Type*} [Field F] [Fintype F] (u : Fˣ) :
    quadCharHom F u = -1 ↔ ¬IsSquare (u : F) := by
  change quadCharVal u = -1 ↔ _; dsimp [quadCharVal]; split_ifs with h <;> simp [h]

theorem quadCharHom_dichotomy {F : Type*} [Field F] [Fintype F] (u : Fˣ) :
    quadCharHom F u = 1 ∨ quadCharHom F u = -1 := by
  change quadCharVal u = 1 ∨ quadCharVal u = -1
  dsimp [quadCharVal]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-- Every value of `quadCharHom F` squares to `1` in `ℤˣ`. -/
theorem quadCharHom_sq {F : Type*} [Field F] [Fintype F] (u : Fˣ) :
    quadCharHom F u ^ 2 = 1 :=
  Int.units_sq (quadCharHom F u)

@[simp] theorem quadCharHom_apply_sq {F : Type*} [Field F] [Fintype F] (u : Fˣ) :
    quadCharHom F (u ^ 2) = 1 := by rw [map_pow, quadCharHom_sq]

/-- Coercing `quadCharHom F u` to `ℤ` agrees with Mathlib's `quadraticChar F (u : F)`. -/
theorem coe_quadCharHom_eq_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : Fˣ) : (quadCharHom F u : ℤ) = quadraticChar F (u : F) := by
  change (quadCharVal u : ℤ) = _
  simp only [quadCharVal, quadraticChar_apply, quadraticCharFun, u.ne_zero, ↓reduceIte]
  split_ifs <;> rfl

/-! ### Directed graph parents and children -/

/-- In a directed graph `G`, `u` is a parent of `v` if there is a directed edge `u → v`. -/
def IsParent {V : Type*} (G : Digraph V) (u v : V) : Prop := G.Adj u v

theorem isParent_def {V : Type*} (G : Digraph V) (u v : V) : IsParent G u v = G.Adj u v := rfl
@[simp, grind =] theorem isParent_iff {V : Type*} (G : Digraph V) (u v : V) :
    IsParent G u v ↔ G.Adj u v := Iff.rfl

/-- In a directed graph `G`, `u` is a child of `v` if there is a directed edge `v → u`. -/
def IsChild {V : Type*} (G : Digraph V) (u v : V) : Prop := G.Adj v u

theorem isChild_def {V : Type*} (G : Digraph V) (u v : V) : IsChild G u v = G.Adj v u := rfl
@[simp, grind =] theorem isChild_iff {V : Type*} (G : Digraph V) (u v : V) :
    IsChild G u v ↔ G.Adj v u := Iff.rfl
theorem isChild_iff_isParent {V : Type*} (G : Digraph V) (u v : V) :
    IsChild G u v ↔ IsParent G v u := Iff.rfl

/-- Predicate that a vertex `v` in a directed graph `G` has at least one parent. -/
def HasParent {V : Type*} (G : Digraph V) (v : V) : Prop := ∃ u, G.Adj u v

theorem hasParent_def {V : Type*} (G : Digraph V) (v : V) : HasParent G v = ∃ u, G.Adj u v := rfl
@[simp, grind =] theorem hasParent_iff {V : Type*} (G : Digraph V) (v : V) :
    HasParent G v ↔ ∃ u, G.Adj u v := Iff.rfl

/-- Predicate that a vertex `v` in a directed graph `G` has at least one child. -/
def HasChild {V : Type*} (G : Digraph V) (v : V) : Prop := ∃ u, G.Adj v u

theorem hasChild_def {V : Type*} (G : Digraph V) (v : V) : HasChild G v = ∃ u, G.Adj v u := rfl
@[simp, grind =] theorem hasChild_iff {V : Type*} (G : Digraph V) (v : V) :
    HasChild G v ↔ ∃ u, G.Adj v u := Iff.rfl

/-! ### The AGM directed graph $\mathcal{J}_{\mathbb{F}_q}$ and its underlying undirected graph -/

/-- Defining predicate for vertex pairs `(a, b)` of the AGM directed graph over a field `F`:
both coordinates are nonzero, `a * b` is a square in `F`, `a ≠ b`, and `a ≠ -b`. -/
def IsAgmVertexPair {F : Type*} [Field F] (p : F × F) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsSquare (p.1 * p.2) ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2

theorem isAgmVertexPair_def {F : Type*} [Field F] (p : F × F) :
    IsAgmVertexPair p = (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsSquare (p.1 * p.2) ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2) := rfl
@[simp, grind =] theorem isAgmVertexPair_iff {F : Type*} [Field F] (p : F × F) :
    IsAgmVertexPair p ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsSquare (p.1 * p.2) ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2 :=
  Iff.rfl

/-- Vertex type of the AGM directed graph over a field `F`, consisting of ordered pairs
`(a, b) : F × F` satisfying `IsAgmVertexPair`. -/
def AgmVertex (F : Type*) [Field F] : Type _ := {p : F × F // IsAgmVertexPair p}

namespace AgmVertex

section Field

variable {F : Type*} [Field F]

/-- First coordinate of an AGM vertex. -/
def fst (v : AgmVertex F) : F := v.1.1

/-- Second coordinate of an AGM vertex. -/
def snd (v : AgmVertex F) : F := v.1.2

@[simp] theorem val_eq (v : AgmVertex F) : v.1 = (v.fst, v.snd) := rfl

@[ext] theorem ext {u v : AgmVertex F} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  Subtype.ext (Prod.ext h1 h2)

/-- Explicit coordinate constructor for `AgmVertex F`. -/
def mk' (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (a * b)) (hne : a ≠ b)
    (hneg : a ≠ -b) : AgmVertex F :=
  ⟨(a, b), by exact ⟨ha, hb, hsq, hne, hneg⟩⟩

@[simp, grind =] theorem fst_mk' (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (a * b))
    (hne : a ≠ b) (hneg : a ≠ -b) : (mk' a b ha hb hsq hne hneg).fst = a := rfl
@[simp, grind =] theorem snd_mk' (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (a * b))
    (hne : a ≠ b) (hneg : a ≠ -b) : (mk' a b ha hb hsq hne hneg).snd = b := rfl
@[simp] theorem fst_ne_zero (v : AgmVertex F) : v.fst ≠ 0 := v.2.1
@[simp] theorem snd_ne_zero (v : AgmVertex F) : v.snd ≠ 0 := v.2.2.1

theorem mul_ne_zero' (v : AgmVertex F) : v.fst * v.snd ≠ 0 :=
  mul_ne_zero v.fst_ne_zero v.snd_ne_zero

theorem isSquare_mul (v : AgmVertex F) : IsSquare (v.fst * v.snd) := v.2.2.2.1
theorem fst_ne_snd (v : AgmVertex F) : v.fst ≠ v.snd := v.2.2.2.2.1
theorem fst_ne_neg_snd (v : AgmVertex F) : v.fst ≠ -v.snd := v.2.2.2.2.2

/-- For every AGM vertex `v = (a, b)`, `a ^ 2 - b ^ 2 ≠ 0` since `a ≠ ±b`. -/
theorem sq_fst_ne_sq_snd (v : AgmVertex F) : v.fst ^ 2 - v.snd ^ 2 ≠ 0 := by
  have hfac : v.fst ^ 2 - v.snd ^ 2 = (v.fst - v.snd) * (v.fst + v.snd) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr v.fst_ne_snd) (add_eq_zero_iff_eq_neg.not.mpr v.fst_ne_neg_snd)

/-- Coordinate swap involution `(a, b) ↦ (b, a)` on `AgmVertex F`. -/
def swap (v : AgmVertex F) : AgmVertex F :=
  mk' v.snd v.fst (by exact v.snd_ne_zero) (by exact v.fst_ne_zero)
    (by rw [mul_comm]; exact v.isSquare_mul) (by exact v.fst_ne_snd.symm)
    (by intro h; exact v.fst_ne_neg_snd (by linear_combination h))

@[simp, grind =] theorem fst_swap (v : AgmVertex F) : v.swap.fst = v.snd := rfl
@[simp, grind =] theorem snd_swap (v : AgmVertex F) : v.swap.snd = v.fst := rfl
@[simp] theorem swap_swap (v : AgmVertex F) : v.swap.swap = v := rfl
theorem swap_ne_self (v : AgmVertex F) : v.swap ≠ v :=
  fun h => v.fst_ne_snd (congrArg fst h).symm

/-- Diagonal scaling of an AGM vertex `(a, b)` by a unit `α : Fˣ`, yielding `(α * a, α * b)`. -/
def scale (α : Fˣ) (v : AgmVertex F) : AgmVertex F :=
  mk' ((α : F) * v.fst) ((α : F) * v.snd)
    (by exact mul_ne_zero α.ne_zero v.fst_ne_zero)
    (by exact mul_ne_zero α.ne_zero v.snd_ne_zero)
    (by
      rcases v.isSquare_mul with ⟨r, hr⟩
      exact ⟨(α : F) * r, by linear_combination (α : F) ^ 2 * hr⟩)
    (by exact fun h => v.fst_ne_snd (mul_left_cancel₀ α.ne_zero h))
    (by exact fun h => v.fst_ne_neg_snd (mul_left_cancel₀ α.ne_zero (by linear_combination h)))

@[simp, grind =] theorem fst_scale (α : Fˣ) (v : AgmVertex F) :
    (v.scale α).fst = (α : F) * v.fst := rfl
@[simp, grind =] theorem snd_scale (α : Fˣ) (v : AgmVertex F) :
    (v.scale α).snd = (α : F) * v.snd := rfl

end Field

noncomputable instance instFintype {F : Type*} [Field F] [Fintype F] : Fintype (AgmVertex F) :=
  Fintype.ofFinite {p : F × F // IsAgmVertexPair p}

/-- Equivalence between `AgmVertex F` and pairs `(a, b) : Fˣ × Fˣ` satisfying
`quadCharHom F (a * b) = 1`, `(a : F) ≠ b`, and `(a : F) ≠ -b`. -/
noncomputable def equivUnitsSubtype (F : Type*) [Field F] [Fintype F] : AgmVertex F ≃
      {u : Fˣ × Fˣ // quadCharHom F (u.1 * u.2) = 1 ∧ (u.1 : F) ≠ u.2 ∧ (u.1 : F) ≠ -u.2} where
  toFun v :=
    ⟨(Units.mk0 v.fst (by exact v.fst_ne_zero), Units.mk0 v.snd (by exact v.snd_ne_zero)), by
      refine ⟨?_, v.fst_ne_snd, v.fst_ne_neg_snd⟩
      rw [quadCharHom_eq_one_iff, Units.val_mul, Units.val_mk0, Units.val_mk0]
      exact v.isSquare_mul⟩
  invFun u :=
    mk' u.1.1 u.1.2 (by exact u.1.1.ne_zero) (by exact u.1.2.ne_zero)
      (by exact (quadCharHom_eq_one_iff (u.1.1 * u.1.2)).mp u.2.1)
      (by exact u.2.2.1) (by exact u.2.2.2)
  left_inv v := by ext <;> rfl
  right_inv u := by apply Subtype.ext; apply Prod.ext <;> apply Units.ext <;> rfl

end AgmVertex

/-- The AGM directed graph $\mathcal{J}_F$ on `AgmVertex F`, with directed edges
`(a, b) → (c, d)` iff `c = (a + b) / 2` and `d ^ 2 = a * b`. -/
def agmDigraph (F : Type*) [Field F] : Digraph (AgmVertex F) where
  Adj u v := v.fst = (u.fst + u.snd) / 2 ∧ v.snd ^ 2 = u.fst * u.snd

theorem agmDigraph_adj_def {F : Type*} [Field F] (u v : AgmVertex F) :
    (agmDigraph F).Adj u v = (v.fst = (u.fst + u.snd) / 2 ∧ v.snd ^ 2 = u.fst * u.snd) := rfl
@[simp, grind =] theorem agmDigraph_adj {F : Type*} [Field F] (u v : AgmVertex F) :
    (agmDigraph F).Adj u v ↔ v.fst = (u.fst + u.snd) / 2 ∧ v.snd ^ 2 = u.fst * u.snd := Iff.rfl
/-- Swapping the coordinates of a parent vertex preserves adjacency in `agmDigraph F`. -/
theorem agmDigraph_adj_swap_left {F : Type*} [Field F] (u v : AgmVertex F) :
    (agmDigraph F).Adj u.swap v ↔ (agmDigraph F).Adj u v := by simp [add_comm, mul_comm]

/-- The AGM directed graph has no self-loops over any field of characteristic different from `2`. -/
theorem agmDigraph_irrefl {F : Type*} [Field F] (hchar : ringChar F ≠ 2) (v : AgmVertex F) :
    ¬(agmDigraph F).Adj v v := by
  rintro ⟨hfst, -⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  field_simp [h2] at hfst
  exact v.fst_ne_snd (by linear_combination hfst)

/-- The AGM directed graph has no self-loops over a finite field of odd cardinality. -/
theorem agmDigraph_irrefl_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (v : AgmVertex F) : ¬(agmDigraph F).Adj v v :=
  agmDigraph_irrefl (ringChar_ne_two_of_odd_card hq) v

/-- The AGM directed graph is asymmetric (has no oriented `2`-cycles) over any field of
characteristic different from `2`, proved via Vieta's relations on `u` and `v`. -/
theorem not_agmDigraph_adj_symm {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {u v : AgmVertex F} (huv : (agmDigraph F).Adj u v) : ¬(agmDigraph F).Adj v u := by
  rintro ⟨ha, hb2⟩
  rcases huv with ⟨hc, hd2⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hc' : 2 * v.fst = u.fst + u.snd := by field_simp [h2] at hc; linear_combination hc
  have ha' : 2 * u.fst = v.fst + v.snd := by field_simp [h2] at ha; linear_combination ha
  have hsum : u.fst + v.fst = u.snd + v.snd := by linear_combination ha' + hc'
  have hprod : u.fst * v.fst = u.snd * v.snd := mul_right_cancel₀
    (mul_ne_zero u.snd_ne_zero v.snd_ne_zero)
    (by linear_combination -v.fst * v.snd * hd2 - v.snd ^ 2 * hb2)
  have hvieta : (u.fst - u.snd) * (u.fst - v.snd) = 0 := by
    linear_combination u.fst * hsum - hprod
  rcases mul_eq_zero.mp hvieta with hab | had
  · exact u.fst_ne_snd (sub_eq_zero.mp hab)
  · have had' : u.fst = v.snd := sub_eq_zero.mp had
    have hbc' : v.fst = u.snd := by linear_combination hsum - had'
    exact u.fst_ne_snd (by linear_combination -hc' + 2 * hbc')

/-- The AGM directed graph has no oriented `2`-cycles over a finite field of odd cardinality. -/
theorem not_agmDigraph_adj_symm_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u v : AgmVertex F} (huv : (agmDigraph F).Adj u v) :
    ¬(agmDigraph F).Adj v u :=
  not_agmDigraph_adj_symm (ringChar_ne_two_of_odd_card hq) huv

/-- The underlying undirected simple graph of the AGM directed graph $\mathcal{J}_F$. -/
def agmUnderlyingGraph (F : Type*) [Field F] : SimpleGraph (AgmVertex F) :=
  SimpleGraph.fromRel (agmDigraph F).Adj

/-- In characteristic different from `2`, two AGM vertices are adjacent in the underlying simple
graph if and only if there is a directed edge between them in either direction. -/
theorem agmUnderlyingGraph_adj {F : Type*} [Field F] (hchar : ringChar F ≠ 2) (u v : AgmVertex F) :
    (agmUnderlyingGraph F).Adj u v ↔ (agmDigraph F).Adj u v ∨ (agmDigraph F).Adj v u := by
  rw [agmUnderlyingGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with huv | hvu <;> exact agmDigraph_irrefl hchar u ‹_›

theorem agmUnderlyingGraph_adj_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (u v : AgmVertex F) :
    (agmUnderlyingGraph F).Adj u v ↔ (agmDigraph F).Adj u v ∨ (agmDigraph F).Adj v u :=
  agmUnderlyingGraph_adj (ringChar_ne_two_of_odd_card hq) u v

noncomputable instance instFintypeAgmConnectedComponent {F : Type*} [Field F] [Fintype F] :
    Fintype (agmUnderlyingGraph F).ConnectedComponent := Fintype.ofFinite _

/-- The number $d(\mathbb{F}_q)$ of connected components of the AGM graph over a finite field
`F`. -/
noncomputable def numAgmComponents (F : Type*) [Field F] [Fintype F] : ℕ :=
  Fintype.card (agmUnderlyingGraph F).ConnectedComponent

theorem numAgmComponents_def (F : Type*) [Field F] [Fintype F] :
    numAgmComponents F = Fintype.card (agmUnderlyingGraph F).ConnectedComponent := rfl
theorem numAgmComponents_eq_natCard (F : Type*) [Field F] [Fintype F] :
    numAgmComponents F = Nat.card (agmUnderlyingGraph F).ConnectedComponent :=
  Nat.card_eq_fintype_card.symm

/-! ### Parents of an AGM vertex -/

section Parents

variable {F : Type*} [Field F] [Fintype F]

/-- The first explicit parent `(a + S, a - S)` of an AGM vertex `v = (a, b)` associated with a
square root `S` of `a ^ 2 - b ^ 2`. -/
def parentPlus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : AgmVertex F :=
  AgmVertex.mk' (v.fst + S) (v.fst - S)
    (by
      have hmul : (v.fst + S) * (v.fst - S) = v.snd ^ 2 := by linear_combination -hS
      exact left_ne_zero_of_mul (hmul ▸ pow_ne_zero 2 v.snd_ne_zero))
    (by
      have hmul : (v.fst + S) * (v.fst - S) = v.snd ^ 2 := by linear_combination -hS
      exact right_ne_zero_of_mul (hmul ▸ pow_ne_zero 2 v.snd_ne_zero))
    (by exact ⟨v.snd, by linear_combination -hS⟩)
    (by
      intro heq
      have hS0 : S = 0 := (mul_eq_zero.mp (by linear_combination heq : 2 * S = 0)).resolve_left
        (two_ne_zero_of_odd_card hq)
      exact v.sq_fst_ne_sq_snd (by linear_combination -hS + S * hS0))
    (by
      intro heq
      exact v.fst_ne_zero ((mul_eq_zero.mp
        (by linear_combination heq : 2 * v.fst = 0)).resolve_left (two_ne_zero_of_odd_card hq)))

/-- The second explicit parent `(a - S, a + S)` of an AGM vertex `v = (a, b)` associated with a
square root `S` of `a ^ 2 - b ^ 2`. -/
def parentMinus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : AgmVertex F := (parentPlus hq v S hS).swap

@[simp, grind =] theorem fst_parentPlus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : (parentPlus hq v S hS).fst = v.fst + S := rfl
@[simp, grind =] theorem snd_parentPlus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : (parentPlus hq v S hS).snd = v.fst - S := rfl
@[simp, grind =] theorem fst_parentMinus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : (parentMinus hq v S hS).fst = v.fst - S := rfl
@[simp, grind =] theorem snd_parentMinus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : (parentMinus hq v S hS).snd = v.fst + S := rfl
@[simp] theorem swap_parentPlus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) :
    (parentPlus hq v S hS).swap = parentMinus hq v S hS := rfl
@[simp] theorem swap_parentMinus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) :
    (parentMinus hq v S hS).swap = parentPlus hq v S hS := rfl
theorem parentPlus_ne_parentMinus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : parentPlus hq v S hS ≠ parentMinus hq v S hS :=
  (AgmVertex.swap_ne_self (parentPlus hq v S hS)).symm

theorem agmDigraph_adj_parentPlus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : (agmDigraph F).Adj (parentPlus hq v S hS) v := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq
  exact ⟨by dsimp; field_simp [h2]; ring, by dsimp; linear_combination hS⟩

theorem agmDigraph_adj_parentMinus (hq : Odd (Fintype.card F)) (v : AgmVertex F) (S : F)
    (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) : (agmDigraph F).Adj (parentMinus hq v S hS) v := by
  rw [parentMinus, agmDigraph_adj_swap_left]
  exact agmDigraph_adj_parentPlus hq v S hS

/-- Given `S ^ 2 = v.fst ^ 2 - v.snd ^ 2`, a vertex `u` is a parent of `v` in `agmDigraph F` if
and only if `u` is `parentPlus hq v S hS` or `parentMinus hq v S hS`. -/
theorem agmDigraph_adj_iff_eq_parentPlus_or_parentMinus (hq : Odd (Fintype.card F))
    (v : AgmVertex F) (S : F) (hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2) {u : AgmVertex F} :
    (agmDigraph F).Adj u v ↔ u = parentPlus hq v S hS ∨ u = parentMinus hq v S hS := by
  refine ⟨?_, fun h => h.elim (fun hr => hr ▸ agmDigraph_adj_parentPlus hq v S hS)
    (fun hr => hr ▸ agmDigraph_adj_parentMinus hq v S hS)⟩
  rintro ⟨hfst, hsnd⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq
  have hsum : u.fst + u.snd = 2 * v.fst := by field_simp [h2] at hfst; linear_combination -hfst
  have hdiff_sq : ((u.fst - u.snd) / 2) ^ 2 = S ^ 2 := by
    rw [hS, hfst, hsnd]; field_simp [h2]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with hdiff | hdiff
  · left
    have hdiff' : u.fst - u.snd = 2 * S := by field_simp [h2] at hdiff; linear_combination hdiff
    apply AgmVertex.ext <;> dsimp <;> apply mul_left_cancel₀ h2
    · linear_combination hsum + hdiff'
    · linear_combination hsum - hdiff'
  · right
    have hdiff' : u.fst - u.snd = -(2 * S) := by field_simp [h2] at hdiff; linear_combination hdiff
    apply AgmVertex.ext <;> dsimp <;> apply mul_left_cancel₀ h2
    · linear_combination hsum + hdiff'
    · linear_combination hsum - hdiff'

/-- An AGM vertex `v = (a, b)` over a finite field of odd cardinality has a parent if and only if
`a ^ 2 - b ^ 2` is a square in `F`. -/
theorem hasParent_agmDigraph_iff_isSquare (hq : Odd (Fintype.card F)) (v : AgmVertex F) :
    HasParent (agmDigraph F) v ↔ IsSquare (v.fst ^ 2 - v.snd ^ 2) := by
  refine ⟨?_, fun ⟨S, hS⟩ => ⟨parentPlus hq v S (by linear_combination -hS),
    agmDigraph_adj_parentPlus hq v S (by linear_combination -hS)⟩⟩
  rintro ⟨u, hfst, hsnd⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq
  exact ⟨(u.fst - u.snd) / 2, by rw [hfst, hsnd]; field_simp [h2]; ring⟩

/-- An AGM vertex `v = (a, b)` over a finite field of odd cardinality has a parent if and only if
`quadCharHom F` takes the value `1` at `a ^ 2 - b ^ 2`. -/
theorem hasParent_agmDigraph_iff_quadCharHom (hq : Odd (Fintype.card F)) (v : AgmVertex F) :
    HasParent (agmDigraph F) v ↔
      quadCharHom F (Units.mk0 (v.fst ^ 2 - v.snd ^ 2) v.sq_fst_ne_sq_snd) = 1 := by
  rw [quadCharHom_eq_one_iff, Units.val_mk0]
  exact hasParent_agmDigraph_iff_isSquare hq v

/-- Any two parents of the same AGM vertex are either equal or coordinate swaps of each other. -/
theorem eq_or_eq_swap_of_agmDigraph_adj (hq : Odd (Fintype.card F)) {u₁ u₂ v : AgmVertex F}
    (h1 : (agmDigraph F).Adj u₁ v) (h2 : (agmDigraph F).Adj u₂ v) :
    u₁ = u₂ ∨ u₁ = u₂.swap := by
  obtain ⟨S, hS'⟩ := (hasParent_agmDigraph_iff_isSquare hq v).mp ⟨u₁, h1⟩
  have hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2 := by linear_combination -hS'
  rcases (agmDigraph_adj_iff_eq_parentPlus_or_parentMinus hq v S hS).mp h1 with rfl | rfl <;>
    rcases (agmDigraph_adj_iff_eq_parentPlus_or_parentMinus hq v S hS).mp h2 with rfl | rfl <;>
    simp

variable (F) in
/-- The `Finset` of parents of `v` in `agmDigraph F`. -/
noncomputable def parentsFinset (v : AgmVertex F) : Finset (AgmVertex F) :=
  @Finset.filter (AgmVertex F) (fun u => (agmDigraph F).Adj u v)
    (fun _ => Classical.propDecidable _) Finset.univ

@[simp, grind =] theorem mem_parentsFinset {u v : AgmVertex F} :
    u ∈ parentsFinset F v ↔ (agmDigraph F).Adj u v := by simp [parentsFinset]

variable (F) in
/-- The `Finset` of children of `v` in `agmDigraph F`. -/
noncomputable def childrenFinset (v : AgmVertex F) : Finset (AgmVertex F) :=
  @Finset.filter (AgmVertex F) (fun u => (agmDigraph F).Adj v u)
    (fun _ => Classical.propDecidable _) Finset.univ

@[simp, grind =] theorem mem_childrenFinset {u v : AgmVertex F} :
    u ∈ childrenFinset F v ↔ (agmDigraph F).Adj v u := by simp [childrenFinset]

/-- Every AGM vertex that has a parent has exactly two parents (`Set.ncard` formulation). -/
theorem ncard_parents_eq_two (hq : Odd (Fintype.card F)) {v : AgmVertex F}
    (hv : HasParent (agmDigraph F) v) :
    {u : AgmVertex F | (agmDigraph F).Adj u v}.ncard = 2 := by
  obtain ⟨S, hS'⟩ := (hasParent_agmDigraph_iff_isSquare hq v).mp hv
  have hS : S ^ 2 = v.fst ^ 2 - v.snd ^ 2 := by linear_combination -hS'
  have hset : {u : AgmVertex F | (agmDigraph F).Adj u v} =
      {parentPlus hq v S hS, parentMinus hq v S hS} := by
    ext u
    simp only [Set.mem_ofPred_eq, agmDigraph_adj_iff_eq_parentPlus_or_parentMinus hq v S hS,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hset, Set.ncard_pair (parentPlus_ne_parentMinus hq v S hS)]

/-- Every AGM vertex that has a parent has `Finset` parent count `2`. -/
theorem card_parentsFinset_eq_two (hq : Odd (Fintype.card F)) {v : AgmVertex F}
    (hv : HasParent (agmDigraph F) v) : (parentsFinset F v).card = 2 := by
  rw [← Set.ncard_coe_finset (parentsFinset F v)]
  convert ncard_parents_eq_two hq hv using 2
  ext u; simp

/-- Every AGM vertex has either `0` or `2` parents. -/
theorem card_parentsFinset_eq_zero_or_two (hq : Odd (Fintype.card F)) (v : AgmVertex F) :
    (parentsFinset F v).card = 0 ∨ (parentsFinset F v).card = 2 := by
  by_cases hv : HasParent (agmDigraph F) v
  · exact Or.inr (card_parentsFinset_eq_two hq hv)
  · exact Or.inl (Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun u hu => hv ⟨u, mem_parentsFinset.mp hu⟩))

end Parents

/-! ### Diagonal scaling automorphisms and small-field counterexamples -/

/-- Diagonal scaling by `α : Fˣ` defines a relation automorphism of `(agmDigraph F).Adj`. -/
def agmScaleAut {F : Type*} [Field F] (α : Fˣ) : (agmDigraph F).Adj ≃r (agmDigraph F).Adj where
  toFun := AgmVertex.scale α
  invFun := AgmVertex.scale α⁻¹
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_rel_iff' {u v} := by
    dsimp
    simp only [agmDigraph_adj, AgmVertex.fst_scale, AgmVertex.snd_scale]
    have hfst : (α : F) * v.fst = ((α : F) * u.fst + (α : F) * u.snd) / 2 ↔
        v.fst = (u.fst + u.snd) / 2 := by
      rw [← mul_add, mul_div_assoc, mul_right_inj' α.ne_zero]
    have hsnd : ((α : F) * v.snd) ^ 2 = (α : F) * u.fst * ((α : F) * u.snd) ↔
        v.snd ^ 2 = u.fst * u.snd := by
      have h1 : ((α : F) * v.snd) ^ 2 = (α : F) ^ 2 * v.snd ^ 2 := by ring
      have h2 : (α : F) * u.fst * ((α : F) * u.snd) = (α : F) ^ 2 * (u.fst * u.snd) := by ring
      rw [h1, h2, mul_right_inj' (pow_ne_zero 2 α.ne_zero)]
    rw [hfst, hsnd]

@[simp, grind =] theorem fst_agmScaleAut {F : Type*} [Field F] (α : Fˣ) (v : AgmVertex F) :
    (agmScaleAut α v).fst = (α : F) * v.fst := rfl
@[simp, grind =] theorem snd_agmScaleAut {F : Type*} [Field F] (α : Fˣ) (v : AgmVertex F) :
    (agmScaleAut α v).snd = (α : F) * v.snd := rfl

/-- Group homomorphism from `Fˣ` into the automorphism group of `agmDigraph F` sending `α` to
`agmScaleAut α`. -/
def agmAutHom (F : Type*) [Field F] : Fˣ →* ((agmDigraph F).Adj ≃r (agmDigraph F).Adj) where
  toFun := agmScaleAut
  map_one' := by exact RelIso.ext fun v => by ext <;> simp
  map_mul' α β := by exact RelIso.ext fun v => by ext <;> simp [RelIso.mul_apply, mul_assoc]

@[simp] theorem agmAutHom_apply {F : Type*} [Field F] (α : Fˣ) :
    agmAutHom F α = agmScaleAut α := rfl

/-- Over any field of characteristic different from `2`, `agmAutHom F` is injective if and only if
`AgmVertex F` is nonempty. -/
theorem agmAutHom_injective_iff_nonempty_of_char_ne_two {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) :
    Function.Injective (agmAutHom F) ↔ Nonempty (AgmVertex F) := by
  refine ⟨fun hinj => ?_, fun ⟨v⟩ α β hαβ => Units.ext (mul_right_cancel₀ v.fst_ne_zero
    (congrArg AgmVertex.fst congr($hαβ v)))⟩
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have heq : agmAutHom F 1 = agmAutHom F (-1) := RelIso.ext fun v => isEmptyElim v
  exact Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val (hinj heq)).symm

/-- Over a finite field of odd cardinality, `agmAutHom F` is injective if and only if
`AgmVertex F` is nonempty. -/
theorem agmAutHom_injective_iff_nonempty {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    Function.Injective (agmAutHom F) ↔ Nonempty (AgmVertex F) :=
  agmAutHom_injective_iff_nonempty_of_char_ne_two (ringChar_ne_two_of_odd_card hq)

/-- Over a finite field `F` of odd cardinality, `AgmVertex F` is nonempty if and only if
`5 < Fintype.card F`. -/
theorem nonempty_agmVertex_iff {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) :
    Nonempty (AgmVertex F) ↔ 5 < Fintype.card F := by
  classical
  constructor
  · rintro ⟨v⟩
    by_contra! hle
    have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
    have hdvd4 : (Fintype.card F - 1) ∣ 4 := by
      obtain ⟨k, hk⟩ := hq
      have hk1 : k = 1 ∨ k = 2 := by omega
      rcases hk1 with rfl | rfl <;> norm_num [hk]
    rcases v.isSquare_mul with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    let s : Fˣ := Units.mk0 (c / v.snd) (div_ne_zero hc0 v.snd_ne_zero)
    have hs4 : s ^ 4 = 1 := by
      rcases hdvd4 with ⟨m, hm⟩
      rw [hm, pow_mul, ← Fintype.card_units, pow_card_eq_one, one_pow]
    have hratio_sq : (v.fst / v.snd) ^ 2 = 1 := by
      have hs2 : ((s ^ 2 : Fˣ) : F) = v.fst / v.snd := by
        simp only [s, Units.val_pow_eq_pow_val, Units.val_mk0]
        have hb0 : v.snd ≠ 0 := v.snd_ne_zero
        field_simp [hb0]; linear_combination -hc
      calc
        (v.fst / v.snd) ^ 2 = ((s ^ 2 : Fˣ) : F) ^ 2 := by rw [hs2]
        _ = ((s ^ 4 : Fˣ) : F) := by simp only [Units.val_pow_eq_pow_val]; ring
        _ = 1 := by simp [hs4]
    rcases sq_eq_one_iff.mp hratio_sq with h1 | hneg1
    · exact v.fst_ne_snd ((div_eq_one_iff_eq v.snd_ne_zero).mp h1)
    · have hb0 : v.snd ≠ 0 := v.snd_ne_zero
      field_simp [hb0] at hneg1
      exact v.fst_ne_neg_snd (by linear_combination hneg1)
  · intro hq5
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hne1 : ((g ^ 2 : Fˣ) : F) ≠ 1 := fun h => by
      have hle : orderOf g ≤ 2 :=
        Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (Units.ext h))
      omega
    have hne_neg1 : ((g ^ 2 : Fˣ) : F) ≠ -1 := fun h => by
      have hg4 : g ^ 4 = 1 := Units.ext <| by
        calc
          ((g ^ 4 : Fˣ) : F) = ((g ^ 2 : Fˣ) : F) ^ 2 := by
            simp only [Units.val_pow_eq_pow_val]; ring
          _ = (-1) ^ 2 := by rw [h]
          _ = 1 := by norm_num
      have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hg4)
      omega
    exact ⟨AgmVertex.mk' ((g ^ 2 : Fˣ) : F) 1 (Units.ne_zero _) one_ne_zero
      ⟨(g : F), by simp [sq]⟩ hne1 hne_neg1⟩

/-- For any finite field `F` of odd cardinality `q > 5`, `agmAutHom F` is injective. -/
theorem agmAutHom_injective {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (hq5 : 5 < Fintype.card F) :
    Function.Injective (agmAutHom F) :=
  (agmAutHom_injective_iff_nonempty hq).mpr ((nonempty_agmVertex_iff hq).mpr hq5)

/-- For any finite field `F` of odd cardinality `q > 5`, the subgroup of diagonal scaling
automorphisms of `agmDigraph F` is multiplicatively isomorphic to `Fˣ`. -/
noncomputable def agmAutGroupEquiv {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (hq5 : 5 < Fintype.card F) :
    (agmAutHom F).range ≃* Fˣ :=
  (MonoidHom.ofInjective (agmAutHom_injective hq hq5)).symm

scoped instance instFactPrimeFiveAgm : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- For $q = 3$, the AGM vertex type `AgmVertex (ZMod 3)` is empty. -/
theorem isEmpty_agmVertex_zmod_three : IsEmpty (AgmVertex (ZMod 3)) := by
  rw [← not_nonempty_iff, nonempty_agmVertex_iff (by rw [ZMod.card]; decide), ZMod.card]; decide

/-- For $q = 5$, the AGM vertex type `AgmVertex (ZMod 5)` is empty. -/
theorem isEmpty_agmVertex_zmod_five : IsEmpty (AgmVertex (ZMod 5)) := by
  rw [← not_nonempty_iff, nonempty_agmVertex_iff (by rw [ZMod.card]; decide), ZMod.card]; decide

/-- For $q = 3$, `agmAutHom (ZMod 3)` is not injective. -/
theorem not_injective_agmAutHom_zmod_three : ¬Function.Injective (agmAutHom (ZMod 3)) := by
  rw [agmAutHom_injective_iff_nonempty (by rw [ZMod.card]; decide), not_nonempty_iff]
  exact isEmpty_agmVertex_zmod_three

/-- For $q = 5$, `agmAutHom (ZMod 5)` is not injective. -/
theorem not_injective_agmAutHom_zmod_five : ¬Function.Injective (agmAutHom (ZMod 5)) := by
  rw [agmAutHom_injective_iff_nonempty (by rw [ZMod.card]; decide), not_nonempty_iff]
  exact isEmpty_agmVertex_zmod_five

private theorem not_nonempty_range_mulEquiv_units_of_isEmpty {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (hemp : IsEmpty (AgmVertex F)) :
    ¬Nonempty ((agmAutHom F).range ≃* Fˣ) := by
  rintro ⟨e⟩
  have hsub : Subsingleton ((agmDigraph F).Adj ≃r (agmDigraph F).Adj) :=
    ⟨fun _ _ => RelIso.ext fun v => isEmptyElim v⟩
  have hsub_units : Subsingleton Fˣ := e.toEquiv.symm.subsingleton
  exact Ring.neg_one_ne_one_of_char_ne_two (ringChar_ne_two_of_odd_card hq)
    (congrArg Units.val (Subsingleton.elim (1 : Fˣ) (-1))).symm

/-- For $q = 3$, the image `(agmAutHom (ZMod 3)).range` is not isomorphic to `(ZMod 3)ˣ`. -/
theorem not_nonempty_agmAutGroupEquiv_zmod_three :
    ¬Nonempty ((agmAutHom (ZMod 3)).range ≃* (ZMod 3)ˣ) :=
  not_nonempty_range_mulEquiv_units_of_isEmpty (by rw [ZMod.card]; decide)
    isEmpty_agmVertex_zmod_three

/-- For $q = 5$, the image `(agmAutHom (ZMod 5)).range` is not isomorphic to `(ZMod 5)ˣ`. -/
theorem not_nonempty_agmAutGroupEquiv_zmod_five :
    ¬Nonempty ((agmAutHom (ZMod 5)).range ≃* (ZMod 5)ˣ) :=
  not_nonempty_range_mulEquiv_units_of_isEmpty (by rw [ZMod.card]; decide)
    isEmpty_agmVertex_zmod_five

/-! ### Oriented cycles and divisibility of cycle counts -/

/-- A rooted oriented simple cycle of positive length `n` in a digraph `G`, parameterized by an
injective map `ZMod n → V` sending each index `i` to a vertex with a directed edge
`toFun i → toFun (i + 1)`. -/
structure RootedDirectedCycle {V : Type*} (G : Digraph V) (n : ℕ) where
  /-- Positivity of the cycle length `n`. -/
  pos : 0 < n
  /-- Indexing map sending `ZMod n` to the vertices of the cycle. -/
  toFun : ZMod n → V
  /-- Injectivity of the vertex parameterization `toFun`. -/
  injective : Function.Injective toFun
  /-- Directed adjacency `toFun i → toFun (i + 1)` at each step around the cycle. -/
  adj_succ : ∀ i : ZMod n, G.Adj (toFun i) (toFun (i + 1))

namespace RootedDirectedCycle

variable {V : Type*} {G : Digraph V} {n : ℕ}

@[ext] theorem ext {c₁ c₂ : RootedDirectedCycle G n} (h : ∀ i : ZMod n, c₁.toFun i = c₂.toFun i) :
    c₁ = c₂ := by cases c₁; cases c₂; congr; exact funext h

instance instIsEmptyZero (G : Digraph V) : IsEmpty (RootedDirectedCycle G 0) :=
  ⟨fun c => Nat.lt_irrefl 0 c.pos⟩

instance instFinite [Finite V] : Finite (RootedDirectedCycle G n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · infer_instance
  · have : NeZero n := ⟨hn.ne'⟩
    exact Finite.of_injective (fun c : RootedDirectedCycle G n => c.toFun)
      (fun _ _ h => ext (congrFun h))

/-- Cyclic rotation of a rooted oriented cycle by `k : ZMod n`. -/
def rotate (c : RootedDirectedCycle G n) (k : ZMod n) : RootedDirectedCycle G n where
  pos := by exact c.pos
  toFun i := c.toFun (i + k)
  injective := by exact fun _ _ hij => add_right_cancel (c.injective hij)
  adj_succ i := by simpa only [add_right_comm i 1 k] using c.adj_succ (i + k)

@[simp] theorem rotate_toFun (c : RootedDirectedCycle G n) (k i : ZMod n) :
    (c.rotate k).toFun i = c.toFun (i + k) := rfl
@[simp] theorem rotate_zero (c : RootedDirectedCycle G n) : c.rotate 0 = c := by ext i; simp

theorem rotate_rotate (c : RootedDirectedCycle G n) (k₁ k₂ : ZMod n) :
    (c.rotate k₁).rotate k₂ = c.rotate (k₁ + k₂) := by ext i; simp [add_assoc, add_comm k₂ k₁]

theorem rotate_injective (c : RootedDirectedCycle G n) : Function.Injective c.rotate :=
  fun _ _ h => c.injective (by simpa using congrArg (fun x => x.toFun 0) h)

/-- Image of a rooted oriented cycle under a digraph automorphism `φ : G.Adj ≃r G.Adj`. -/
def mapAut (φ : G.Adj ≃r G.Adj) (c : RootedDirectedCycle G n) : RootedDirectedCycle G n where
  pos := by exact c.pos
  toFun i := φ (c.toFun i)
  injective := by exact φ.injective.comp c.injective
  adj_succ i := by exact φ.map_rel_iff.mpr (c.adj_succ i)

@[simp] theorem mapAut_toFun (φ : G.Adj ≃r G.Adj) (c : RootedDirectedCycle G n) (i : ZMod n) :
    (c.mapAut φ).toFun i = φ (c.toFun i) := rfl
theorem mapAut_rotate (φ : G.Adj ≃r G.Adj) (c : RootedDirectedCycle G n) (k : ZMod n) :
    (c.rotate k).mapAut φ = (c.mapAut φ).rotate k := rfl

/-- Setoid identifying two rooted oriented cycles that differ by a cyclic rotation in `ZMod n`. -/
def rotSetoid (G : Digraph V) (n : ℕ) : Setoid (RootedDirectedCycle G n) where
  r c₁ c₂ := ∃ k : ZMod n, c₂ = c₁.rotate k
  iseqv := by
    exact ⟨fun c => ⟨0, c.rotate_zero.symm⟩,
     fun ⟨k, hk⟩ => ⟨-k, by rw [hk, rotate_rotate, add_neg_cancel, rotate_zero]⟩,
     fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₁ + k₂, by rw [h₂, h₁, rotate_rotate]⟩⟩

end RootedDirectedCycle

/-- An unrooted oriented simple cycle of length `n` in a digraph `G`, defined as the quotient of
`RootedDirectedCycle G n` by cyclic rotation. -/
def DirectedCycle {V : Type*} (G : Digraph V) (n : ℕ) : Type _ :=
  Quotient (RootedDirectedCycle.rotSetoid G n)

namespace DirectedCycle

variable {V : Type*} {G : Digraph V} {n : ℕ}

/-- Quotient projection from `RootedDirectedCycle G n` to `DirectedCycle G n`. -/
def mk (c : RootedDirectedCycle G n) : DirectedCycle G n :=
  Quotient.mk (RootedDirectedCycle.rotSetoid G n) c

@[elab_as_elim] theorem ind {motive : DirectedCycle G n → Prop}
    (h : ∀ c : RootedDirectedCycle G n, motive (mk c)) (C : DirectedCycle G n) : motive C :=
  Quotient.ind h C

theorem mk_eq_mk_iff {c₁ c₂ : RootedDirectedCycle G n} :
    mk c₁ = mk c₂ ↔ ∃ k : ZMod n, c₂ = c₁.rotate k := Quotient.eq

@[simp] theorem mk_rotate (c : RootedDirectedCycle G n) (k : ZMod n) : mk (c.rotate k) = mk c :=
  Quotient.sound ⟨-k, by
    rw [RootedDirectedCycle.rotate_rotate, add_neg_cancel, RootedDirectedCycle.rotate_zero]⟩

instance instIsEmptyZero (G : Digraph V) : IsEmpty (DirectedCycle G 0) :=
  ⟨Quotient.ind fun c => Nat.lt_irrefl 0 c.pos⟩

instance instFinite [Finite V] : Finite (DirectedCycle G n) := Quotient.finite _

theorem pos (C : DirectedCycle G n) : 0 < n := Quotient.inductionOn C fun c => c.pos

instance instMembership : Membership V (DirectedCycle G n) where
  mem C v :=
    Quotient.liftOn C (fun c => ∃ i : ZMod n, c.toFun i = v) (by
      rintro c₁ c₂ ⟨k, rfl⟩
      ext
      exact ⟨fun ⟨i, hi⟩ => ⟨i - k, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨i + k, hi⟩⟩)

@[simp, grind =] theorem mem_mk_iff {c : RootedDirectedCycle G n} {v : V} :
    v ∈ mk c ↔ ∃ i : ZMod n, c.toFun i = v := Iff.rfl

/-- Set of vertices belonging to an oriented cycle `C`. -/
def verts (C : DirectedCycle G n) : Set V := {v : V | v ∈ C}

@[simp, grind =] theorem mem_verts_iff (C : DirectedCycle G n) (v : V) :
    v ∈ C.verts ↔ v ∈ C := Iff.rfl

/-- Every vertex `v ∈ C` can be chosen as the basepoint `c.toFun 0` of a rooted representative
`c` of `C`. -/
theorem exists_rep_at {C : DirectedCycle G n} {v : V} (hv : v ∈ C) :
    ∃ c : RootedDirectedCycle G n, mk c = C ∧ c.toFun 0 = v := by
  induction C using DirectedCycle.ind with
  | h c₀ => obtain ⟨i, rfl⟩ := mem_mk_iff.mp hv; exact ⟨c₀.rotate i, mk_rotate c₀ i, by simp⟩

/-- Every vertex in an oriented cycle has a child that also belongs to the cycle. -/
theorem exists_mem_adj_right {C : DirectedCycle G n} {v : V} (hv : v ∈ C) : ∃ w ∈ C, G.Adj v w := by
  obtain ⟨c, rfl, rfl⟩ := exists_rep_at hv
  exact ⟨c.toFun 1, ⟨1, rfl⟩, by simpa using c.adj_succ 0⟩

/-- Every vertex in an oriented cycle has a parent that also belongs to the cycle. -/
theorem exists_mem_adj_left {C : DirectedCycle G n} {v : V} (hv : v ∈ C) : ∃ u ∈ C, G.Adj u v := by
  obtain ⟨c, rfl, rfl⟩ := exists_rep_at hv
  exact ⟨c.toFun (-1), ⟨-1, rfl⟩, by simpa using c.adj_succ (-1)⟩

/-- An oriented cycle of length `n` has exactly `n` vertices. -/
theorem ncard_verts (C : DirectedCycle G n) : C.verts.ncard = n := by
  induction C using DirectedCycle.ind with
  | h c =>
    have : NeZero n := ⟨c.pos.ne'⟩
    have hset : (mk c).verts = Set.range c.toFun := by ext v; simp [verts]
    rw [hset, Set.ncard_range_of_injective c.injective, Nat.card_zmod]

/-- Any two vertices of an oriented cycle are mutually reachable in `SimpleGraph.fromRel G.Adj`. -/
theorem reachable_of_mem {C : DirectedCycle G n} {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    (SimpleGraph.fromRel G.Adj).Reachable u v := by
  induction C using DirectedCycle.ind with
  | h c =>
    have : NeZero n := ⟨c.pos.ne'⟩
    have hreach0 : ∀ k : ℕ,
        (SimpleGraph.fromRel G.Adj).Reachable (c.toFun 0) (c.toFun (k : ZMod n)) := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero]
      | succ k ih =>
        push_cast
        by_cases heq : c.toFun (k : ZMod n) = c.toFun ((k : ZMod n) + 1)
        · rwa [← heq]
        · exact ih.trans (SimpleGraph.Adj.reachable ⟨heq, Or.inl (c.adj_succ _)⟩)
    obtain ⟨i, rfl⟩ := mem_mk_iff.mp hu; obtain ⟨j, rfl⟩ := mem_mk_iff.mp hv
    obtain ⟨ki, rfl⟩ := ZMod.natCast_zmod_surjective i
    obtain ⟨kj, rfl⟩ := ZMod.natCast_zmod_surjective j
    exact (hreach0 ki).symm.trans (hreach0 kj)

/-- Permutation of `DirectedCycle G n` induced by a digraph automorphism `φ : G.Adj ≃r G.Adj`. -/
def mapAut (φ : G.Adj ≃r G.Adj) : DirectedCycle G n ≃ DirectedCycle G n where
  toFun := Quotient.map' (RootedDirectedCycle.mapAut φ) fun _ _ ⟨k, hk⟩ => ⟨k, by rw [hk]; rfl⟩
  invFun := Quotient.map' (RootedDirectedCycle.mapAut φ.symm) fun _ _ ⟨k, hk⟩ =>
    ⟨k, by rw [hk]; rfl⟩
  left_inv := by exact Quotient.ind fun c => Quotient.sound ⟨0, by ext i; simp⟩
  right_inv := by exact Quotient.ind fun c => Quotient.sound ⟨0, by ext i; simp⟩

@[simp] theorem mapAut_mk (φ : G.Adj ≃r G.Adj) (c : RootedDirectedCycle G n) :
    mapAut φ (mk c) = mk (c.mapAut φ) := rfl
@[simp] theorem mem_mapAut_iff (φ : G.Adj ≃r G.Adj) (C : DirectedCycle G n) (v : V) :
    v ∈ mapAut φ C ↔ φ.symm v ∈ C := by
  induction C using DirectedCycle.ind with
  | h c =>
    simp only [mapAut_mk, mem_mk_iff, RootedDirectedCycle.mapAut_toFun]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; simp⟩,
      fun ⟨i, hi⟩ => ⟨i, by rw [hi, φ.apply_symm_apply]⟩⟩

/-- Every oriented cycle in `agmDigraph F` over a field of characteristic different from `2` has
length strictly greater than `2`. -/
theorem two_lt_length_of_char_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {n : ℕ}
    (C : DirectedCycle (agmDigraph F) n) : 2 < n := by
  induction C using DirectedCycle.ind with
  | h c =>
    have hn0 : 0 < n := c.pos
    by_contra! hle
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · exact agmDigraph_irrefl hchar (c.toFun 0)
        (by simpa [Subsingleton.elim ((0 : ZMod 1) + 1) 0] using c.adj_succ 0)
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      exact not_agmDigraph_adj_symm hchar (by simpa using c.adj_succ 0)
        (by simpa [h11] using c.adj_succ 1)

/-- Every oriented cycle in `agmDigraph F` over a finite field of odd cardinality has length
strictly greater than `2`. -/
theorem two_lt_length {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) {n : ℕ}
    (C : DirectedCycle (agmDigraph F) n) : 2 < n :=
  two_lt_length_of_char_ne_two (ringChar_ne_two_of_odd_card hq) C

end DirectedCycle

/-- For any vertex type `V` and positive `n`, each unrooted oriented simple cycle of length `n`
corresponds to `n` rooted oriented simple cycles. -/
theorem mul_card_directedCycle_eq_card_rootedDirectedCycle {V : Type*}
    (G : Digraph V) {n : ℕ} (hn : 0 < n) :
    n * Nat.card (DirectedCycle G n) = Nat.card (RootedDirectedCycle G n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hbij : Function.Bijective
      (fun p : DirectedCycle G n × ZMod n => p.1.out.rotate p.2) := by
    refine ⟨?_, fun c => ?_⟩
    · rintro ⟨C₁, k₁⟩ ⟨C₂, k₂⟩ heq
      have hC : C₁ = C₂ := by
        have h1 : DirectedCycle.mk C₁.out = C₁ := Quotient.out_eq C₁
        have h2 : DirectedCycle.mk C₂.out = C₂ := Quotient.out_eq C₂
        calc
          C₁ = DirectedCycle.mk (C₁.out.rotate k₁) := by rw [DirectedCycle.mk_rotate, h1]
          _ = DirectedCycle.mk (C₂.out.rotate k₂) := congrArg DirectedCycle.mk heq
          _ = C₂ := by rw [DirectedCycle.mk_rotate, h2]
      subst hC
      exact Prod.ext rfl (C₁.out.rotate_injective heq)
    · obtain ⟨k, hk⟩ : ∃ k : ZMod n, c = (Quotient.out (DirectedCycle.mk c)).rotate k :=
        Quotient.exact (Quotient.out_eq (DirectedCycle.mk c))
      exact ⟨(DirectedCycle.mk c, k), hk.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod, Nat.card_zmod, mul_comm]

/-- The number $M_n$ of unrooted oriented simple cycles of length `n` in the AGM directed graph
over a field `F`. -/
noncomputable def numDirectedCycles (F : Type*) [Field F] (n : ℕ) : ℕ :=
  Nat.card (DirectedCycle (agmDigraph F) n)

theorem numDirectedCycles_def (F : Type*) [Field F] (n : ℕ) :
    numDirectedCycles F n = Nat.card (DirectedCycle (agmDigraph F) n) := rfl

/-- For `0 < n`, `n * numDirectedCycles F n` equals the cardinality of
`RootedDirectedCycle (agmDigraph F) n`. -/
theorem mul_numDirectedCycles_eq_card_rootedDirectedCycle {F : Type*} [Field F]
    {n : ℕ} (hn : 0 < n) :
    n * numDirectedCycles F n = Nat.card (RootedDirectedCycle (agmDigraph F) n) :=
  mul_card_directedCycle_eq_card_rootedDirectedCycle (agmDigraph F) hn

/-- If the AGM directed graph over a finite field of odd cardinality contains an oriented cycle of
length `n`, then `2 < n`. -/
theorem length_gt_two_of_directedCycle {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hC : Nonempty (DirectedCycle (agmDigraph F) n)) :
    2 < n := let ⟨C⟩ := hC; C.two_lt_length hq

/-- For every finite field `F` of odd cardinality $q$ and every positive integer `n`,
$(q - 1) \mid n M_n$. -/
theorem card_sub_one_dvd_mul_numDirectedCycles {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 0 < n) :
    (Fintype.card F - 1) ∣ n * numDirectedCycles F n := by
  classical
  by_cases hq5 : 5 < Fintype.card F
  · rw [mul_numDirectedCycles_eq_card_rootedDirectedCycle hn]
    let G := (agmAutHom F).range
    let s : Setoid (RootedDirectedCycle (agmDigraph F) n) :=
      { r := fun c₁ c₂ => ∃ g : G, c₂ = c₁.mapAut g.1
        iseqv :=
          ⟨fun c => ⟨1, by ext i <;> simp⟩,
           fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [hg]; ext i <;> simp⟩,
           fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by rw [h₂, h₁]; ext i <;> simp [RelIso.mul_apply]⟩⟩ }
    have hfree : ∀ (c : RootedDirectedCycle (agmDigraph F) n) (g₁ g₂ : G),
        c.mapAut g₁.1 = c.mapAut g₂.1 → g₁ = g₂ := by
      rintro c ⟨φ₁, α₁, rfl⟩ ⟨φ₂, α₂, rfl⟩ heq
      apply Subtype.ext
      have h0 : (c.mapAut (agmScaleAut α₁)).toFun 0 = (c.mapAut (agmScaleAut α₂)).toFun 0 :=
        congrArg (fun x => x.toFun 0) heq
      have hα : α₁ = α₂ :=
        Units.ext (mul_right_cancel₀ (c.toFun 0).fst_ne_zero (congrArg AgmVertex.fst h0))
      rw [hα]
    have hbij : Function.Bijective (fun p : Quotient s × G => p.1.out.mapAut p.2.1) := by
      refine ⟨?_, fun c => ?_⟩
      · rintro ⟨Q₁, g₁⟩ ⟨Q₂, g₂⟩ heq
        have hr₁ : s.r Q₁.out (Q₁.out.mapAut g₁.1) := ⟨g₁, rfl⟩
        have hr₂ : s.r Q₂.out (Q₂.out.mapAut g₂.1) := ⟨g₂, rfl⟩
        have hQ : Q₁ = Q₂ :=
          (Quotient.out_eq Q₁).symm.trans <| (Quotient.sound hr₁).trans <|
            (congrArg (Quotient.mk s) heq).trans <| (Quotient.sound hr₂).symm.trans
              (Quotient.out_eq Q₂)
        subst hQ
        exact Prod.ext rfl (hfree Q₁.out g₁ g₂ heq)
      · obtain ⟨g, hg⟩ : ∃ g : G, c = (Quotient.out (Quotient.mk s c)).mapAut g.1 :=
          Quotient.exact (Quotient.out_eq (Quotient.mk s c))
        exact ⟨(Quotient.mk s c, g), hg.symm⟩
    have : Finite (Quotient s) := Quotient.finite s
    have hcardG : Nat.card G = Fintype.card F - 1 := by
      rw [Nat.card_congr (agmAutGroupEquiv hq hq5).toEquiv,
        Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod, hcardG]
    exact dvd_mul_left (Fintype.card F - 1) (Nat.card (Quotient s))
  · have hempV : IsEmpty (AgmVertex F) :=
      not_nonempty_iff.mp ((nonempty_agmVertex_iff hq).not.mpr hq5)
    have hempC : IsEmpty (DirectedCycle (agmDigraph F) n) :=
      ⟨Quotient.ind fun c => isEmptyElim (c.toFun 0)⟩
    simp [numDirectedCycles]

/-! ### Square and non-square AGM vertices, two-step invariance, and component structure -/

namespace AgmVertex

/-- An AGM vertex `(a, b)` is a *square vertex* if both `a` and `b` are squares in `F`. -/
def IsSquareVertex {F : Type*} [Field F] (v : AgmVertex F) : Prop :=
  IsSquare v.fst ∧ IsSquare v.snd

/-- An AGM vertex `(a, b)` is a *non-square vertex* if it is not a square vertex. -/
def IsNonSquareVertex {F : Type*} [Field F] (v : AgmVertex F) : Prop := ¬v.IsSquareVertex

theorem isSquareVertex_def {F : Type*} [Field F] (v : AgmVertex F) :
    v.IsSquareVertex = (IsSquare v.fst ∧ IsSquare v.snd) := rfl
theorem isNonSquareVertex_def {F : Type*} [Field F] (v : AgmVertex F) :
    v.IsNonSquareVertex = ¬v.IsSquareVertex := rfl
@[simp, grind =] theorem isNonSquareVertex_iff_not_isSquareVertex {F : Type*} [Field F]
    (v : AgmVertex F) : v.IsNonSquareVertex ↔ ¬v.IsSquareVertex := Iff.rfl

end AgmVertex

export AgmVertex (IsSquareVertex IsNonSquareVertex)

/-- Because `v.fst * v.snd` is a nonzero square, `v` is a square vertex if and only if `v.fst` is
a square. -/
theorem isSquareVertex_iff_isSquare_fst {F : Type*} [Field F] (v : AgmVertex F) :
    v.IsSquareVertex ↔ IsSquare v.fst := by
  refine ⟨fun h => h.1, fun ⟨x, hx⟩ => ⟨⟨x, hx⟩, ?_⟩⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rcases v.isSquare_mul with ⟨r, hr⟩
  exact ⟨r / x, by rw [div_mul_div_comm, ← hr, hx, mul_div_cancel_left₀ _ (mul_ne_zero hx0 hx0)]⟩

/-- Because `v.fst * v.snd` is a nonzero square, `v` is a square vertex if and only if `v.snd` is
a square. -/
theorem isSquareVertex_iff_isSquare_snd {F : Type*} [Field F] (v : AgmVertex F) :
    v.IsSquareVertex ↔ IsSquare v.snd := by
  refine ⟨fun h => h.2, fun ⟨y, hy⟩ => ⟨?_, ⟨y, hy⟩⟩⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  rcases v.isSquare_mul with ⟨r, hr⟩
  exact ⟨r / y, by rw [div_mul_div_comm, ← hr, hy, mul_div_cancel_right₀ _ (mul_ne_zero hy0 hy0)]⟩

/-- An AGM vertex is a non-square vertex if and only if neither coordinate is a square. -/
theorem isNonSquareVertex_iff {F : Type*} [Field F] (v : AgmVertex F) :
    v.IsNonSquareVertex ↔ ¬IsSquare v.fst ∧ ¬IsSquare v.snd :=
  ⟨fun h => ⟨fun hf => h ((isSquareVertex_iff_isSquare_fst v).mpr hf),
    fun hs => h ((isSquareVertex_iff_isSquare_snd v).mpr hs)⟩, fun ⟨hf, _⟩ h => hf h.1⟩

@[simp] theorem swap_isSquareVertex_iff {F : Type*} [Field F] (v : AgmVertex F) :
    v.swap.IsSquareVertex ↔ v.IsSquareVertex := and_comm

/-- Scaling an AGM vertex by a non-square unit `α : Fˣ` toggles `IsSquareVertex`. -/
theorem isSquareVertex_agmScaleAut_of_not_isSquare {F : Type*} [Field F] [Finite F]
    {α : Fˣ} (hα : ¬IsSquare (α : F)) (v : AgmVertex F) :
    (agmScaleAut α v).IsSquareVertex ↔ ¬v.IsSquareVertex := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [isSquareVertex_iff_isSquare_fst, isSquareVertex_iff_isSquare_fst, fst_agmScaleAut]
  let u : Fˣ := Units.mk0 v.fst v.fst_ne_zero
  have hmul : (α : F) * v.fst = ((α * u : Fˣ) : F) := rfl
  have hu : v.fst = (u : F) := rfl
  rw [hmul, ← quadCharHom_eq_one_iff, map_mul,
    (quadCharHom_eq_neg_one_iff α).mpr hα, hu, ← quadCharHom_eq_neg_one_iff]
  rcases quadCharHom_dichotomy u with h | h <;> simp [h]

private theorem isSquareVertex_of_two_step_aux {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {u v w : AgmVertex F} (huv : (agmDigraph F).Adj u v) (hvw : (agmDigraph F).Adj v w)
    (hu : u.IsSquareVertex) : w.IsSquareVertex := by
  rcases hu with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
  rcases huv with ⟨hvf, hvs⟩
  rcases hvw with ⟨hwf, -⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hvs_sq : v.snd ^ 2 = (A * B) ^ 2 := by linear_combination hvs + u.snd * hA + A ^ 2 * hB
  rw [isSquareVertex_iff_isSquare_fst]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvs_sq with hAB | hAB
  · exact ⟨(A + B) / 2, by rw [hwf, hvf, hAB, hA, hB]; field_simp [h2]; ring⟩
  · exact ⟨(A - B) / 2, by rw [hwf, hvf, hAB, hA, hB]; field_simp [h2]; ring⟩

/-- Along any directed two-step path `u → v → w` in `agmDigraph F` over a finite field of odd
cardinality, `u` is a square vertex if and only if `w` is a square vertex. -/
theorem isSquareVertex_iff_of_two_step {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u v w : AgmVertex F}
    (huv : (agmDigraph F).Adj u v) (hvw : (agmDigraph F).Adj v w) :
    u.IsSquareVertex ↔ w.IsSquareVertex := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hq
  refine ⟨isSquareVertex_of_two_step_aux hchar huv hvw, fun hw => ?_⟩
  by_contra hu
  obtain ⟨α₀, hα₀⟩ := FiniteField.exists_nonsquare hchar
  let α : Fˣ := Units.mk0 α₀ (by rintro rfl; exact hα₀ IsSquare.zero)
  have hα : ¬IsSquare (α : F) := hα₀
  have hw' : (agmScaleAut α w).IsSquareVertex :=
    isSquareVertex_of_two_step_aux hchar
      ((agmScaleAut α).map_rel_iff.mpr huv) ((agmScaleAut α).map_rel_iff.mpr hvw)
      ((isSquareVertex_agmScaleAut_of_not_isSquare hα u).mpr hu)
  exact ((isSquareVertex_agmScaleAut_of_not_isSquare hα w).mp hw') hw

/-- Along any undirected two-step walk `u — v — w` in `agmUnderlyingGraph F` over a finite field of
odd cardinality, `u` is a square vertex if and only if `w` is a square vertex. -/
theorem isSquareVertex_iff_of_two_step_undirected {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u v w : AgmVertex F}
    (huv : (agmUnderlyingGraph F).Adj u v) (hvw : (agmUnderlyingGraph F).Adj v w) :
    u.IsSquareVertex ↔ w.IsSquareVertex := by
  rcases (agmUnderlyingGraph_adj_of_odd_card hq u v).mp huv with huv' | hvu' <;>
    rcases (agmUnderlyingGraph_adj_of_odd_card hq v w).mp hvw with hvw' | hwv'
  · exact isSquareVertex_iff_of_two_step hq huv' hvw'
  · rcases eq_or_eq_swap_of_agmDigraph_adj hq huv' hwv' with rfl | rfl
    · exact Iff.rfl
    · exact swap_isSquareVertex_iff w
  · rw [isSquareVertex_iff_isSquare_fst, isSquareVertex_iff_isSquare_fst, hvu'.1.trans hvw'.1.symm]
  · exact (isSquareVertex_iff_of_two_step hq hwv' hvu').symm

private theorem edge_square_rel_iff_of_walk {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {P : Prop → Prop → Prop} (hPsym : ∀ p q, P p q ↔ P q p)
    (hPcongr : ∀ {p₁ p₂ q₁ q₂}, (p₁ ↔ p₂) → (q₁ ↔ q₂) → (P p₁ q₁ ↔ P p₂ q₂))
    {u v x y : AgmVertex F} (huv : (agmUnderlyingGraph F).Adj u v)
    (hxy : (agmUnderlyingGraph F).Adj x y) (p : (agmUnderlyingGraph F).Walk v x) :
    P u.IsSquareVertex v.IsSquareVertex ↔ P x.IsSquareVertex y.IsSquareVertex := by
  induction p generalizing u with
  | nil =>
    exact (hPcongr (isSquareVertex_iff_of_two_step_undirected hq huv hxy) Iff.rfl).trans
      (hPsym y.IsSquareVertex _)
  | @cons v z x hvz p' ih =>
    exact (hPcongr (isSquareVertex_iff_of_two_step_undirected hq huv hvz) Iff.rfl).trans
      ((hPsym z.IsSquareVertex v.IsSquareVertex).trans (ih hvz hxy))

/-- If an undirected edge in a connected component `K` connects two square vertices, then every
vertex in `K` is a square vertex. -/
theorem isSquareVertex_of_mem_component_of_underlyingAdj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {u v : AgmVertex F} (huK : u ∈ K) (huv : (agmUnderlyingGraph F).Adj u v)
    (hu : u.IsSquareVertex) (hv : v.IsSquareVertex) {w : AgmVertex F} (hwK : w ∈ K) :
    w.IsSquareVertex := by
  by_cases hwu : w = u
  · exact hwu ▸ hu
  · have hvK : v ∈ K := K.mem_supp_of_adj_mem_supp huK huv
    obtain ⟨z, hwz⟩ := (K.reachable_of_mem_supp hwK huK).nonempty_neighborSet_left hwu
    obtain ⟨p⟩ := K.reachable_of_mem_supp hvK (K.mem_supp_of_adj_mem_supp hwK hwz)
    exact ((edge_square_rel_iff_of_walk hq (P := fun a b => a ∧ b)
      (fun _ _ => and_comm) (fun h1 h2 => and_congr h1 h2) huv hwz.symm p).mp ⟨hu, hv⟩).2

/-- If a directed edge in a connected component `K` connects two square vertices, then every vertex
in `K` is a square vertex. -/
theorem isSquareVertex_of_mem_component_of_adj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {u v : AgmVertex F} (huK : u ∈ K) (huv : (agmDigraph F).Adj u v)
    (hu : u.IsSquareVertex) (hv : v.IsSquareVertex) {w : AgmVertex F} (hwK : w ∈ K) :
    w.IsSquareVertex :=
  isSquareVertex_of_mem_component_of_underlyingAdj hq huK
    ((agmUnderlyingGraph_adj_of_odd_card hq u v).mpr (Or.inl huv)) hu hv hwK

/-- If an undirected edge in a connected component `K` connects two non-square vertices, then every
vertex in `K` is a non-square vertex. -/
theorem isNonSquareVertex_of_mem_component_of_underlyingAdj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {u v : AgmVertex F} (huK : u ∈ K) (huv : (agmUnderlyingGraph F).Adj u v)
    (hu : u.IsNonSquareVertex) (hv : v.IsNonSquareVertex) {w : AgmVertex F} (hwK : w ∈ K) :
    w.IsNonSquareVertex := by
  by_cases hwu : w = u
  · exact hwu ▸ hu
  · have hvK : v ∈ K := K.mem_supp_of_adj_mem_supp huK huv
    obtain ⟨z, hwz⟩ := (K.reachable_of_mem_supp hwK huK).nonempty_neighborSet_left hwu
    obtain ⟨p⟩ := K.reachable_of_mem_supp hvK (K.mem_supp_of_adj_mem_supp hwK hwz)
    exact ((edge_square_rel_iff_of_walk hq (P := fun a b => ¬a ∧ ¬b)
      (fun _ _ => and_comm) (fun h1 h2 => and_congr (not_congr h1) (not_congr h2))
      huv hwz.symm p).mp ⟨hu, hv⟩).2

/-- If a directed edge in a connected component `K` connects two non-square vertices, then every
vertex in `K` is a non-square vertex. -/
theorem isNonSquareVertex_of_mem_component_of_adj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {u v : AgmVertex F} (huK : u ∈ K) (huv : (agmDigraph F).Adj u v)
    (hu : u.IsNonSquareVertex) (hv : v.IsNonSquareVertex) {w : AgmVertex F} (hwK : w ∈ K) :
    w.IsNonSquareVertex :=
  isNonSquareVertex_of_mem_component_of_underlyingAdj hq huK
    ((agmUnderlyingGraph_adj_of_odd_card hq u v).mpr (Or.inl huv)) hu hv hwK

/-- If an undirected edge in a connected component `K` connects a square vertex and a non-square
vertex, then square and non-square vertices alternate across every undirected edge in `K`, so no
edge in `K` connects two square vertices or two non-square vertices. -/
theorem alternating_of_mem_component_of_underlyingAdj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {u v : AgmVertex F} (huK : u ∈ K) (huv : (agmUnderlyingGraph F).Adj u v)
    (halt : (u.IsSquareVertex ∧ v.IsNonSquareVertex) ∨
      (u.IsNonSquareVertex ∧ v.IsSquareVertex))
    {x y : AgmVertex F} (hxK : x ∈ K) (hxy : (agmUnderlyingGraph F).Adj x y) :
    (x.IsSquareVertex ↔ y.IsNonSquareVertex) ∧
      ¬(x.IsSquareVertex ∧ y.IsSquareVertex) ∧
      ¬(x.IsNonSquareVertex ∧ y.IsNonSquareVertex) := by
  have hvK : v ∈ K := K.mem_supp_of_adj_mem_supp huK huv
  obtain ⟨p⟩ := K.reachable_of_mem_supp hvK hxK
  have huv_iff : u.IsSquareVertex ↔ ¬v.IsSquareVertex := by
    simp only [AgmVertex.IsNonSquareVertex] at halt; tauto
  have hxy_iff : x.IsSquareVertex ↔ ¬y.IsSquareVertex :=
    (edge_square_rel_iff_of_walk hq (P := fun a b => a ↔ ¬b)
      (fun a b => by tauto) (fun h1 h2 => iff_congr h1 (not_congr h2)) huv hxy p).mp huv_iff
  exact ⟨hxy_iff, fun ⟨hx, hy⟩ => (hxy_iff.mp hx) hy, fun ⟨hx, hy⟩ => hx (hxy_iff.mpr hy)⟩

/-- If a directed edge in a connected component `K` connects a square vertex and a non-square
vertex, then square and non-square vertices alternate along every directed edge in `K`. -/
theorem alternating_of_mem_component_of_adj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {u v : AgmVertex F} (huK : u ∈ K) (huv : (agmDigraph F).Adj u v)
    (halt : (u.IsSquareVertex ∧ v.IsNonSquareVertex) ∨
      (u.IsNonSquareVertex ∧ v.IsSquareVertex))
    {x y : AgmVertex F} (hxK : x ∈ K) (hxy : (agmDigraph F).Adj x y) :
    x.IsSquareVertex ↔ y.IsNonSquareVertex :=
  (alternating_of_mem_component_of_underlyingAdj hq huK
    ((agmUnderlyingGraph_adj_of_odd_card hq u v).mpr (Or.inl huv)) halt hxK
    ((agmUnderlyingGraph_adj_of_odd_card hq x y).mpr (Or.inl hxy))).1

/-- For any odd positive integer `n`, the number $M_n$ of oriented cycles of length `n` in
`agmDigraph F` over a finite field `F` of odd cardinality is even. -/
theorem even_numDirectedCycles_of_odd {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 0 < n) (hn_odd : Odd n) :
    Even (numDirectedCycles F n) := by
  have hdvd := card_sub_one_dvd_mul_numDirectedCycles hq hn
  have heven_q1 : 2 ∣ Fintype.card F - 1 := by obtain ⟨k, hk⟩ := hq; exact ⟨k, by omega⟩
  exact (Nat.even_mul.mp (even_iff_two_dvd.mpr (dvd_trans heven_q1 hdvd))).resolve_left
    (Nat.not_even_iff_odd.mpr hn_odd)

/-- Every oriented cycle of odd length in `agmDigraph F` consists either entirely of square
vertices or entirely of non-square vertices. -/
theorem forall_isSquareVertex_or_forall_isNonSquareVertex_of_odd_cycle {F : Type*} [Field F]
    [Fintype F] (hq : Odd (Fintype.card F)) {n : ℕ} (hn_odd : Odd n)
    (C : DirectedCycle (agmDigraph F) n) :
    (∀ v ∈ C, v.IsSquareVertex) ∨ (∀ v ∈ C, v.IsNonSquareVertex) := by
  induction C using DirectedCycle.ind with
  | h c =>
    have hstep2 : ∀ m : ℕ,
        (c.toFun 0).IsSquareVertex ↔ (c.toFun ((2 * m : ℕ) : ZMod n)).IsSquareVertex := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := c.adj_succ ((2 * m : ℕ) : ZMod n)
        have h2 := c.adj_succ (((2 * m : ℕ) : ZMod n) + 1)
        have heq : (((2 * m : ℕ) : ZMod n) + 1) + 1 = ((2 * (m + 1) : ℕ) : ZMod n) := by
          push_cast; ring
        rw [heq] at h2
        exact ih.trans (isSquareVertex_iff_of_two_step hq h1 h2)
    obtain ⟨k, hk⟩ := hn_odd
    have hmod1 : ((2 * (k + 1) : ℕ) : ZMod n) = 1 := by
      have hrew : 2 * (k + 1) = n + 1 := by omega
      rw [hrew, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have h01 : (c.toFun 0).IsSquareVertex ↔ (c.toFun 1).IsSquareVertex := by
      simpa [hmod1] using hstep2 (k + 1)
    have hadj01 : (agmDigraph F).Adj (c.toFun 0) (c.toFun 1) := by simpa using c.adj_succ 0
    let K := (agmUnderlyingGraph F).connectedComponentMk (c.toFun 0)
    have h0K : c.toFun 0 ∈ K := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hmemK : ∀ v ∈ DirectedCycle.mk c, v ∈ K := fun v hv =>
      SimpleGraph.ConnectedComponent.sound
        (DirectedCycle.reachable_of_mem (DirectedCycle.mem_mk_iff.mpr ⟨0, rfl⟩) hv).symm
    by_cases h0 : (c.toFun 0).IsSquareVertex
    · exact Or.inl fun v hv =>
        isSquareVertex_of_mem_component_of_adj hq h0K hadj01 h0 (h01.mp h0) (hmemK v hv)
    · exact Or.inr fun v hv =>
        isNonSquareVertex_of_mem_component_of_adj hq h0K hadj01 h0 (h01.not.mp h0) (hmemK v hv)

end Papers.arxiv_2501_00577
