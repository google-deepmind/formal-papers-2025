module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taizo Sadahiro, "A quotient-lifting
   approach to the Hamiltonicity of the cylindrical 5-puzzle graph", arXiv:2507.03926,
   https://arxiv.org/abs/2507.03926v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_2507_03926.HamiltonCycle

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Prod

/-!
# General Left-Quotient Cayley Graphs and Quotient-Lifting Theorems (Section 5 & Remark 1)

This module formalizes the general quotient-lifting framework on $K \backslash \mathrm{Cay}(H, S)$
from Section 5 and Remark 1 of Taizo Sadahiro's *"A quotient-lifting approach to the Hamiltonicity
of the cylindrical 5-puzzle graph"* (`arXiv:2507.03926v3`,
`hamiltonrevise.tex`, lines 595–630, 654–656, 700–703):

1. **Left-quotient Cayley graphs and covering projection (`hamiltonrevise.tex` lines 602–630)**:
   - Right-coset vertex space `RightCoset K = Quotient (MulAction.orbitRel K H)`, natural covering
     projection `quotientProj K : H → RightCoset K`, free left automorphism action `leftMulIso`
     (`leftMul_free`) of $K$ on `SimpleGraph.mulCayley S`, quotient Cayley digraph
     `quotientDigraphCayley K S`, undirected quotient Cayley graph `quotientMulCayley K S`,
     covering-map projection and arc-lifting lemmas (`quotientProj_digraph_adj`,
     `exists_lift_arc_of_quotientDigraphCayley_adj`, `quotientProj_adj`,
     `map_quotientProj_support_mulCayleyWalkOfWord`), and fiber-product cardinality identity
     `card_eq_card_subgroup_mul_card_rightCoset`.
2. **General $d$-cycle-cover and single-cycle quotient-lifting theorems (`hamiltonrevise.tex`
   lines 614–618, 654–656, Remark 1 lines 700–703)**:
   - `cycleCover_of_monodromy_order` and `disjoint_cycleCover_of_not_orbit`: when a word $u$
     starting at $a_0 \in H$ traces a Hamiltonian cycle of length $m = [H : K] \ge 3$ in
     $K \backslash \mathrm{Cay}(H, S)$ whose fiber monodromy $g = a_0 \phi_H(u) a_0^{-1} \in K$
     has exact order $d > 0$, the $d$-fold repetition $u^d$ lifts across left cosets of
     $\langle g \rangle$ in $K$ to pairwise vertex-disjoint simple cycles of length $d m$ in
     $\mathrm{Cay}(H, S)$.
   - `isHamiltonianCycle_lift_of_monodromy_generates`: when $d = |K|$ (so the fiber monodromy is
     a single $|K|$-cycle), the $|K|$-fold repetition $u^{|K|}$ starting at $a_0$ lifts to a
     single Hamiltonian cycle of length $|H|$ in $\mathrm{Cay}(H, S)$.

## Main declarations

- `Papers.arxiv_2507_03926.RightCoset`, `Papers.arxiv_2507_03926.quotientProj`,
  `Papers.arxiv_2507_03926.leftMulIso`, `Papers.arxiv_2507_03926.leftMul_free`
- `Papers.arxiv_2507_03926.quotientRightMul`,
  `Papers.arxiv_2507_03926.quotientDigraphCayley`,
  `Papers.arxiv_2507_03926.quotientMulCayley`,
  `Papers.arxiv_2507_03926.quotientMulCayleyWalkOfWord`,
  `Papers.arxiv_2507_03926.map_quotientProj_support_mulCayleyWalkOfWord`
- `Papers.arxiv_2507_03926.subgroupProdRightCosetEquiv`,
  `Papers.arxiv_2507_03926.card_eq_card_subgroup_mul_card_rightCoset`
- `Papers.arxiv_2507_03926.cycleCover_of_monodromy_order`,
  `Papers.arxiv_2507_03926.disjoint_cycleCover_of_not_orbit`,
  `Papers.arxiv_2507_03926.isHamiltonianCycle_lift_of_monodromy_generates`

## Source correspondence

- `hamiltonrevise.tex` lines 602–630 (Section 5 general
  quotient-lifting setup, left-free automorphism subgroup $K$, covering map $\pi$, quotient edges
  $Ka\xi = Kb$): `RightCoset`, `quotientProj`, `leftMulIso`, `leftMul_free`, `quotientRightMul`,
  `quotientDigraphCayley`, `quotientMulCayley`, `quotientProj_digraph_adj`,
  `exists_lift_arc_of_quotientDigraphCayley_adj`, `quotientProj_adj`,
  `quotientMulCayleyWalkOfWord`, `map_quotientProj_support_mulCayleyWalkOfWord`.
- `hamiltonrevise.tex` lines 614–618, 654–656, 700–703 ($d$-cycle
  cover lifting and Remark 1 single-cycle monodromy criterion): `cycleCover_of_monodromy_order`,
  `disjoint_cycleCover_of_not_orbit`, `isHamiltonianCycle_lift_of_monodromy_generates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

/-! ### Left-Quotient Cayley Graph and Covering Projection -/

section QuotientCayley

variable {H : Type*} [Group H]

/-- Right coset space $K \backslash H = \{K g \mid g \in H\}$. -/
abbrev RightCoset (K : Subgroup H) : Type _ :=
  Quotient (MulAction.orbitRel K H)

/-- Natural covering projection $\pi : H \to K \backslash H$, $x \mapsto Kx$. -/
def quotientProj (K : Subgroup H) : H → RightCoset K :=
  Quotient.mk (MulAction.orbitRel K H)

lemma quotientProj_def (K : Subgroup H) :
    quotientProj K = Quotient.mk (MulAction.orbitRel K H) := rfl

/-- Two elements of `H` have the same `quotientProj K` image iff they lie in the same right coset
of `K`. -/
theorem quotientProj_eq_iff (K : Subgroup H) (a b : H) :
    quotientProj K a = quotientProj K b ↔ ∃ k : K, (k : H) * a = b := by
  rw [quotientProj, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : H) * b = a := hk
    refine ⟨k⁻¹, ?_⟩
    calc ((k⁻¹ : K) : H) * a = (k : H)⁻¹ * ((k : H) * b) := by rw [hk']; rfl
      _ = b := inv_mul_cancel_left _ _
  · rintro ⟨k, hk⟩
    refine ⟨k⁻¹, ?_⟩
    change ((k⁻¹ : K) : H) * b = a
    calc ((k⁻¹ : K) : H) * b = (k : H)⁻¹ * ((k : H) * a) := by rw [← hk]; rfl
      _ = a := inv_mul_cancel_left _ _

/-- Left multiplication by an element of `K` preserves the right coset `quotientProj K x`. -/
@[simp]
theorem quotientProj_mul_left (K : Subgroup H) (k : K) (x : H) :
    quotientProj K ((k : H) * x) = quotientProj K x :=
  (quotientProj_eq_iff K _ _).mpr ⟨k⁻¹, by simp⟩

/-- The covering projection `quotientProj K` is surjective. -/
theorem quotientProj_surjective (K : Subgroup H) :
    Function.Surjective (quotientProj K) :=
  Quotient.mk_surjective

/-- Left multiplication by any $k \in H$ is a graph automorphism of `SimpleGraph.mulCayley S`. -/
def leftMulIso (k : H) (S : Set H) : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S where
  toEquiv := Equiv.mulLeft k
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.mulCayley_adj']
    change (k * a ≠ k * b ∧ ∃ g ∈ S, (k * a) * g = k * b ∨ k * a = (k * b) * g) ↔
      (a ≠ b ∧ ∃ g ∈ S, a * g = b ∨ a = b * g)
    simp only [ne_eq, mul_right_inj, mul_assoc]

@[simp]
lemma leftMulIso_apply (k : H) (S : Set H) (x : H) :
    leftMulIso k S x = k * x := rfl

/-- Left multiplication by $K$ on $H$ is free. -/
theorem leftMul_free (K : Subgroup H) (k : K) (x : H) (h : (k : H) * x = x) : k = 1 :=
  Subtype.ext (mul_right_cancel (h.trans (one_mul x).symm))

/-- Right multiplication on $K \backslash H$ by $s \in H$: $(Ka)s = K(as)$. -/
def quotientRightMul (K : Subgroup H) (s : H) : RightCoset K → RightCoset K :=
  Quotient.map' (· * s) (by
    intro a b hab
    apply Quotient.exact
    rcases (quotientProj_eq_iff K a b).mp (Quotient.sound hab) with ⟨k, hk⟩
    exact (quotientProj_eq_iff K (a * s) (b * s)).mpr ⟨k, by rw [← mul_assoc, hk]⟩)

/-- Right-multiplying `quotientProj K a` by `s` yields `quotientProj K (a * s)`. -/
@[simp]
theorem quotientRightMul_mk (K : Subgroup H) (s a : H) :
    quotientRightMul K s (quotientProj K a) = quotientProj K (a * s) :=
  rfl

/-- Directed quotient Cayley graph $K \backslash \mathrm{Cay}(H, S)$ with an arc $Ka \to Kb$ iff
there exists $s \in S$ with $Kas = Kb$. -/
def quotientDigraphCayley (K : Subgroup H) (S : Set H) : Digraph (RightCoset K) where
  Adj u v := ∃ s ∈ S, quotientRightMul K s u = v

@[simp]
lemma quotientDigraphCayley_adj (K : Subgroup H) (S : Set H) (u v : RightCoset K) :
    (quotientDigraphCayley K S).Adj u v ↔ ∃ s ∈ S, quotientRightMul K s u = v :=
  Iff.rfl

/-- Characterization of directed arcs between right cosets in `quotientDigraphCayley K S`. -/
theorem quotientDigraphCayley_adj_mk (K : Subgroup H) (S : Set H) (a b : H) :
    (quotientDigraphCayley K S).Adj (quotientProj K a) (quotientProj K b) ↔
      ∃ s ∈ S, quotientProj K (a * s) = quotientProj K b :=
  Iff.rfl

/-- `quotientProj K` maps directed arcs of `Digraph.cayley H S` to directed arcs of
`quotientDigraphCayley K S`. -/
theorem quotientProj_digraph_adj (K : Subgroup H) {S : Set H} {a b : H}
    (h : (Digraph.cayley H S).Adj a b) :
    (quotientDigraphCayley K S).Adj (quotientProj K a) (quotientProj K b) := by
  rw [Digraph.cayley_adj] at h
  refine ⟨a⁻¹ * b, h, ?_⟩
  simp

/-- Path-lifting property for directed quotient arcs: every arc `(Ka) → v` in
`quotientDigraphCayley K S` lifts uniquely for a given generator `s ∈ S` to the arc `a → a * s` in
`Digraph.cayley H S` starting at `a`. -/
theorem exists_lift_arc_of_quotientDigraphCayley_adj (K : Subgroup H) {S : Set H} (a : H)
    {v : RightCoset K} (hv : (quotientDigraphCayley K S).Adj (quotientProj K a) v) :
    ∃ b : H, (Digraph.cayley H S).Adj a b ∧ quotientProj K b = v := by
  rcases hv with ⟨s, hs, rfl⟩
  refine ⟨a * s, ?_, rfl⟩
  rw [Digraph.cayley_adj, inv_mul_cancel_left]
  exact hs

/-- Undirected quotient Cayley graph $Y = K \backslash \mathrm{Cay}(H, S)$ on right cosets
$K \backslash H$. -/
def quotientMulCayley (K : Subgroup H) (S : Set H) : SimpleGraph (RightCoset K) where
  Adj u v := u ≠ v ∧ ∃ s ∈ S, quotientRightMul K s u = v ∨ quotientRightMul K s v = u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨s, hs, hor⟩ := h.2; ⟨s, hs, hor.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma quotientMulCayley_adj (K : Subgroup H) (S : Set H) (u v : RightCoset K) :
    (quotientMulCayley K S).Adj u v ↔
      u ≠ v ∧ ∃ s ∈ S, quotientRightMul K s u = v ∨ quotientRightMul K s v = u :=
  Iff.rfl

/-- `quotientProj K` projects edges of `SimpleGraph.mulCayley S` between distinct right cosets to
edges of `quotientMulCayley K S`. -/
theorem quotientProj_adj (K : Subgroup H) {S : Set H} {a b : H}
    (hadj : (SimpleGraph.mulCayley S).Adj a b)
    (hne : quotientProj K a ≠ quotientProj K b) :
    (quotientMulCayley K S).Adj (quotientProj K a) (quotientProj K b) := by
  rw [SimpleGraph.mulCayley_adj'] at hadj
  rcases hadj.2 with ⟨s, hs, rfl | rfl⟩
  · exact ⟨hne, s, hs, Or.inl rfl⟩
  · exact ⟨hne, s, hs, Or.inr rfl⟩

/-- When `S` is symmetric (`s ∈ S → s⁻¹ ∈ S`), adjacency in `quotientMulCayley K S` reduces to a
single right-multiplication witness `quotientProj K (a * s) = quotientProj K b`. -/
theorem quotientMulCayley_adj_mk_iff_of_symm (K : Subgroup H) {S : Set H}
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (a b : H) :
    (quotientMulCayley K S).Adj (quotientProj K a) (quotientProj K b) ↔
      quotientProj K a ≠ quotientProj K b ∧
        ∃ s ∈ S, quotientProj K (a * s) = quotientProj K b := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, h1 | h2⟩
    · exact ⟨s, hs, h1⟩
    · refine ⟨s⁻¹, hS s hs, ?_⟩
      have h2' : quotientProj K (b * s) = quotientProj K a := h2
      rcases (quotientProj_eq_iff K (b * s) a).mp h2' with ⟨k, hk⟩
      rw [quotientProj_eq_iff]
      refine ⟨k⁻¹, ?_⟩
      have hk' : (k : H) * b = a * s⁻¹ := eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using hk)
      calc ((k⁻¹ : K) : H) * (a * s⁻¹) = (k : H)⁻¹ * ((k : H) * b) := by rw [hk']; rfl
        _ = b := inv_mul_cancel_left _ _
  · rintro ⟨s, hs, h1⟩
    exact ⟨s, hs, Or.inl h1⟩

/-- Lift a word `w` over `S` to a walk in `quotientMulCayley K S` starting at `quotientProj K x`
and ending at `quotientProj K (x * wordProd w)`, provided consecutive cosets are distinct. -/
def quotientMulCayleyWalkOfWord (K : Subgroup H) {S : Set H} :
    ∀ (x : H) (w : List H),
      (∀ a ∈ w, a ∈ S) →
      (∀ (p : List H) (a : H) (q : List H), w = p ++ a :: q →
        quotientProj K (x * wordProd p) ≠ quotientProj K (x * wordProd p * a)) →
      (quotientMulCayley K S).Walk (quotientProj K x) (quotientProj K (x * wordProd w))
  | x, [], _, _ => SimpleGraph.Walk.nil.copy rfl (congrArg (quotientProj K) (mul_one x).symm)
  | x, a :: w', hw, hne =>
    have ha : a ∈ S := hw a List.mem_cons_self
    have hstep : quotientProj K x ≠ quotientProj K (x * a) := by
      have h0 := hne [] a w' rfl
      simpa using h0
    have hadj : (quotientMulCayley K S).Adj (quotientProj K x) (quotientProj K (x * a)) :=
      (quotientMulCayley_adj K S _ _).mpr ⟨hstep, a, ha, Or.inl (quotientRightMul_mk K a x)⟩
    have rest := quotientMulCayleyWalkOfWord K (x * a) w'
      (fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
      (fun p b q hpq ↦ by
        have h1 := hne (a :: p) b q (by rw [hpq]; rfl)
        simpa [wordProd_cons, mul_assoc] using h1)
    (SimpleGraph.Walk.cons hadj rest).copy rfl
      (congrArg (quotientProj K) (by rw [wordProd_cons, mul_assoc]))

/-- Length of `quotientMulCayleyWalkOfWord K x w hw hne`. -/
@[simp]
theorem length_quotientMulCayleyWalkOfWord (K : Subgroup H) {S : Set H} (x : H) (w : List H)
    (hw : ∀ a ∈ w, a ∈ S)
    (hne : ∀ (p : List H) (a : H) (q : List H), w = p ++ a :: q →
      quotientProj K (x * wordProd p) ≠ quotientProj K (x * wordProd p * a)) :
    (quotientMulCayleyWalkOfWord K x w hw hne).length = w.length := by
  induction w generalizing x with
  | nil => rw [quotientMulCayleyWalkOfWord, SimpleGraph.Walk.length_copy]; rfl
  | cons a w ih =>
    rw [quotientMulCayleyWalkOfWord, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons,
      ih]
    rfl

/-- Vertex support of `quotientMulCayleyWalkOfWord K x w hw hne`. -/
theorem support_quotientMulCayleyWalkOfWord (K : Subgroup H) {S : Set H} (x : H) (w : List H)
    (hw : ∀ a ∈ w, a ∈ S)
    (hne : ∀ (p : List H) (a : H) (q : List H), w = p ++ a :: q →
      quotientProj K (x * wordProd p) ≠ quotientProj K (x * wordProd p * a)) :
    (quotientMulCayleyWalkOfWord K x w hw hne).support =
      (wordPrefixes w).map (fun y ↦ quotientProj K (x * y)) := by
  induction w generalizing x with
  | nil =>
    rw [quotientMulCayleyWalkOfWord, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil]
    simp
  | cons a w ih =>
    rw [quotientMulCayleyWalkOfWord, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      ih]
    simp only [wordPrefixes_cons, List.map_cons, mul_one, List.map_map, Function.comp_def,
      ← mul_assoc]

/-- Covering-walk compatibility: projecting the vertex support of the lifted walk
`mulCayleyWalkOfWord x w hw` in `SimpleGraph.mulCayley S` by `quotientProj K` recovers the support
of `quotientMulCayleyWalkOfWord K x w ...` in `quotientMulCayley K S`. -/
theorem map_quotientProj_support_mulCayleyWalkOfWord (K : Subgroup H) {S : Set H}
    (x : H) (w : List H) (hw : ∀ a ∈ w, a ∈ S ∧ a ≠ 1)
    (hne : ∀ (p : List H) (a : H) (q : List H), w = p ++ a :: q →
      quotientProj K (x * wordProd p) ≠ quotientProj K (x * wordProd p * a)) :
    (mulCayleyWalkOfWord x w hw).support.map (quotientProj K) =
      (quotientMulCayleyWalkOfWord K x w (fun a ha ↦ (hw a ha).1) hne).support := by
  rw [support_mulCayleyWalkOfWord, support_quotientMulCayleyWalkOfWord, List.map_map]
  rfl

/-- Explicit product decomposition `(K × RightCoset K) ≃ H` via `Quotient.out`. -/
noncomputable def subgroupProdRightCosetEquiv (K : Subgroup H) : (K × RightCoset K) ≃ H where
  toFun p := (p.1 : H) * p.2.out
  invFun x :=
    (⟨x * (quotientProj K x).out⁻¹, by
      have hout : quotientProj K (quotientProj K x).out = quotientProj K x := by
        rw [quotientProj]; exact Quotient.out_eq _
      rcases (quotientProj_eq_iff K _ _).mp hout with ⟨k, hk⟩
      have heq : x * (quotientProj K x).out⁻¹ = (k : H) :=
        mul_inv_eq_of_eq_mul hk.symm
      rw [heq]
      exact k.2⟩, quotientProj K x)
  left_inv p := by
    rcases p with ⟨k, q⟩
    have hq : quotientProj K ((k : H) * q.out) = q := by
      rw [quotientProj_mul_left, quotientProj]
      exact Quotient.out_eq q
    apply Prod.ext
    · apply Subtype.ext
      simp [hq]
    · exact hq
  right_inv x := inv_mul_cancel_right x (quotientProj K x).out

/-- Lagrange fiber-product identity
`Fintype.card H = Fintype.card K * Fintype.card (RightCoset K)`. -/
theorem card_eq_card_subgroup_mul_card_rightCoset [Fintype H] (K : Subgroup H)
    [Fintype K] [Fintype (RightCoset K)] :
    Fintype.card H = Fintype.card K * Fintype.card (RightCoset K) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (subgroupProdRightCosetEquiv K).symm

end QuotientCayley

/-! ### General Quotient-Lifting Theorems (Single-Cycle and $d$-Cycle Covers) -/

section QuotientLiftingTheorem

variable {H : Type*} [Group H]

lemma mem_eq_of_nodup_map {α β : Type*} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | a :: l, hnd, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy) hnd.1
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx) hnd.1
    · exact mem_eq_of_nodup_map f hnd.2 x hx y hy hxy

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

lemma conj_pow_eq (a u : H) : ∀ d : ℕ, (a * u * a⁻¹) ^ d = a * u ^ d * a⁻¹
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ, conj_pow_eq a u d, pow_succ]
    group

/-- If `u` starting at `a₀ : H` traces a Hamiltonian cycle of length `m ≥ 3` in
`quotientMulCayley K S` whose fiber monodromy `g = a₀ * wordProd u * a₀⁻¹ ∈ K` has exact order
`d > 0`, then for every `c : K`, the `d`-fold repetition `u^d` starting at `(c : H) * a₀` traces a
simple closed walk (`IsCycle`) of length `d * m` in `SimpleGraph.mulCayley S`. -/
theorem cycleCover_of_monodromy_order
    (K : Subgroup H) [Fintype (RightCoset K)] (hm : 3 ≤ Fintype.card (RightCoset K))
    {S : Set H} (a₀ : H) (u : List H)
    (hu_len : u.length = Fintype.card (RightCoset K))
    (hu_nodup : ((wordPrefixes u).dropLast.map (fun y ↦ quotientProj K (a₀ * y))).Nodup)
    (hg_mem : a₀ * wordProd u * a₀⁻¹ ∈ K) (d : ℕ) (hd_pos : 0 < d)
    (hu_pow_d : (wordProd u) ^ d = 1)
    (hu_pow_inj : ∀ k₁ < d, ∀ k₂ < d, (wordProd u) ^ k₁ = (wordProd u) ^ k₂ → k₁ = k₂)
    (c : K)
    (hud_mem : ∀ a ∈ (List.replicate d u).flatten, a ∈ S ∧ a ≠ 1)
    (hud_prod : wordProd ((List.replicate d u).flatten) = 1) :
    let w : (SimpleGraph.mulCayley S).Walk ((c : H) * a₀) ((c : H) * a₀) :=
      (mulCayleyWalkOfWord ((c : H) * a₀) ((List.replicate d u).flatten) hud_mem).copy rfl
        (by rw [hud_prod, mul_one])
    w.IsCycle ∧ w.length = d * Fintype.card (RightCoset K) := by
  classical
  intro w
  let ud := (List.replicate d u).flatten
  have hB_nodup : (wordPrefixes u).dropLast.Nodup :=
    List.Nodup.of_map (fun y ↦ quotientProj K (a₀ * y)) hu_nodup
  have hflat_nodup : (wordPrefixes ud).dropLast.Nodup := by
    rw [wordPrefixes_replicate]
    refine nodup_flatten_orbit_mul hd_pos (wordProd u) hu_pow_d hu_pow_inj
      (wordPrefixes u).dropLast hB_nodup
      (fun x ↦ x) (fun _ ↦ True) ?_ ?_ ?_
    · intro x _
      exact ⟨0, hd_pos, by simp, trivial⟩
    · intro x₁ hx₁ i₁ _ _ x₂ hx₂ i₂ _ _ heq
      have hproj : quotientProj K (a₀ * ((wordProd u) ^ i₁ * x₁)) =
          quotientProj K (a₀ * ((wordProd u) ^ i₂ * x₂)) :=
        congrArg (fun z ↦ quotientProj K (a₀ * z)) heq
      have hconj : ∀ i : ℕ, ∀ x : H,
          a₀ * ((wordProd u) ^ i * x) = (a₀ * wordProd u * a₀⁻¹) ^ i * (a₀ * x) := by
        intro i x
        rw [conj_pow_eq]
        group
      rw [hconj i₁ x₁, hconj i₂ x₂,
        quotientProj_mul_left K ⟨_, K.pow_mem hg_mem i₁⟩ (a₀ * x₁),
        quotientProj_mul_left K ⟨_, K.pow_mem hg_mem i₂⟩ (a₀ * x₂)] at hproj
      exact mem_eq_of_nodup_map (fun y ↦ quotientProj K (a₀ * y)) hu_nodup x₁ hx₁ x₂ hx₂ hproj
    · simpa using hB_nodup
  have hlen : w.length = d * Fintype.card (RightCoset K) := by
    rw [SimpleGraph.Walk.length_copy, length_mulCayleyWalkOfWord]
    simp [hu_len]
  have h3 : 3 ≤ w.length := by
    rw [hlen]
    calc 3 = 1 * 3 := by omega
      _ ≤ d * Fintype.card (RightCoset K) := Nat.mul_le_mul hd_pos hm
  refine ⟨?_, hlen⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, h3⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
    intro hnil
    have h0 := walk_length_eq_zero_of_nil hnil
    omega)]
  rw [SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord, ← List.map_tail]
  exact ((perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one hud_prod).nodup_iff.mpr
    hflat_nodup).map (mul_right_injective ((c : H) * a₀))

/-- Two lifted cycles of `u^d` starting at `(c₁ : H) * a₀` and `(c₂ : H) * a₀` in distinct left
cosets of `⟨a₀ * wordProd u * a₀⁻¹⟩` inside `K` have disjoint vertex supports. -/
theorem disjoint_cycleCover_of_not_orbit
    (K : Subgroup H) {S : Set H} (a₀ : H)
    (u : List H)
    (hu_nodup : ((wordPrefixes u).dropLast.map (fun y ↦ quotientProj K (a₀ * y))).Nodup)
    (hg_mem : a₀ * wordProd u * a₀⁻¹ ∈ K) (d : ℕ) (hd_pos : 0 < d)
    (hu_pow_d : (wordProd u) ^ d = 1)
    (c₁ c₂ : K) (hdiff : ∀ i < d, (c₁ : H) * (a₀ * wordProd u * a₀⁻¹) ^ i ≠ (c₂ : H))
    (hud_mem : ∀ a ∈ (List.replicate d u).flatten, a ∈ S ∧ a ≠ 1)
    (hud_prod : wordProd ((List.replicate d u).flatten) = 1) :
    let w₁ : (SimpleGraph.mulCayley S).Walk ((c₁ : H) * a₀) ((c₁ : H) * a₀) :=
      (mulCayleyWalkOfWord ((c₁ : H) * a₀) ((List.replicate d u).flatten) hud_mem).copy
        rfl (by rw [hud_prod, mul_one])
    let w₂ : (SimpleGraph.mulCayley S).Walk ((c₂ : H) * a₀) ((c₂ : H) * a₀) :=
      (mulCayleyWalkOfWord ((c₂ : H) * a₀) ((List.replicate d u).flatten) hud_mem).copy
        rfl (by rw [hud_prod, mul_one])
    List.Disjoint w₁.support w₂.support := by
  intro w₁ w₂ x hx₁ hx₂
  let ud := (List.replicate d u).flatten
  have hs₁ : w₁.support = (wordPrefixes ud).map (((c₁ : H) * a₀) * ·) := by
    rw [SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord]
  have hs₂ : w₂.support = (wordPrefixes ud).map (((c₂ : H) * a₀) * ·) := by
    rw [SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord]
  rw [hs₁, List.mem_map] at hx₁
  rw [hs₂, List.mem_map] at hx₂
  rcases hx₁ with ⟨y₁, hy₁, rfl⟩
  rcases hx₂ with ⟨y₂, hy₂, heq⟩
  have hp_eq : wordPrefixes ud = (wordPrefixes ud).dropLast ++ [1] := by
    have hlast : (wordPrefixes ud).getLast? = some 1 := by
      rw [wordPrefixes_getLast?, hud_prod]
    have hne : wordPrefixes ud ≠ [] := by intro h; simp [h] at hlast
    have hdl := List.dropLast_append_getLast hne
    have hget : (wordPrefixes ud).getLast hne = 1 :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    rw [hget] at hdl
    exact hdl.symm
  have mem_dropLast_of_mem : ∀ y ∈ wordPrefixes ud, y ∈ (wordPrefixes ud).dropLast := by
    intro y hy
    rw [hp_eq, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hy
    · cases u with
      | nil =>
        exfalso
        have hnil : wordPrefixes ud = [1] := by simp [ud]
        rw [hnil, List.mem_singleton] at hy₁ hy₂
        subst hy₁; subst hy₂
        rw [mul_one, mul_one] at heq
        have hc_eq : (c₁ : H) = (c₂ : H) := mul_right_cancel heq.symm
        exact hdiff 0 hd_pos (by simpa using hc_eq)
      | cons a u' =>
        have hd_succ : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
        dsimp only [ud]
        have hne' : (wordPrefixes (u' ++ (List.replicate (d - 1) (a :: u')).flatten)).map
            (a * ·) ≠ [] := by
          intro h
          have hl := congrArg List.length h
          simp at hl
        rw [hd_succ, List.replicate_succ, List.flatten_cons, List.cons_append,
          wordPrefixes_cons, List.dropLast_cons_of_ne_nil hne']
        exact List.mem_cons_self
  have hy₁' := mem_dropLast_of_mem y₁ hy₁
  have hy₂' := mem_dropLast_of_mem y₂ hy₂
  dsimp only [ud] at hy₁' hy₂'
  rw [wordPrefixes_replicate, List.mem_flatten] at hy₁' hy₂'
  rcases hy₁' with ⟨sub₁, hsub₁, hmem₁⟩
  rcases hy₂' with ⟨sub₂, hsub₂, hmem₂⟩
  rw [List.mem_map] at hsub₁ hsub₂
  rcases hsub₁ with ⟨i₁, hi₁, rfl⟩
  rcases hsub₂ with ⟨i₂, hi₂, rfl⟩
  rw [List.mem_map] at hmem₁ hmem₂
  rcases hmem₁ with ⟨b₁, hb₁, rfl⟩
  rcases hmem₂ with ⟨b₂, hb₂, rfl⟩
  rw [List.mem_range] at hi₁ hi₂
  let g := a₀ * wordProd u * a₀⁻¹
  have hrewrite : ∀ (c : K) (i : ℕ) (b : H),
      (c : H) * a₀ * ((wordProd u) ^ i * b) = ((c : H) * g ^ i) * (a₀ * b) := by
    intro c i b
    dsimp only [g]
    rw [conj_pow_eq]
    group
  rw [hrewrite c₁ i₁ b₁, hrewrite c₂ i₂ b₂] at heq
  have hproj : quotientProj K (((c₁ : H) * g ^ i₁) * (a₀ * b₁)) =
      quotientProj K (((c₂ : H) * g ^ i₂) * (a₀ * b₂)) :=
    congrArg (quotientProj K) heq.symm
  have hk₁ : ((c₁ * ⟨g ^ i₁, K.pow_mem hg_mem i₁⟩ : K) : H) = (c₁ : H) * g ^ i₁ := rfl
  have hk₂ : ((c₂ * ⟨g ^ i₂, K.pow_mem hg_mem i₂⟩ : K) : H) = (c₂ : H) * g ^ i₂ := rfl
  rw [← hk₁, ← hk₂, quotientProj_mul_left, quotientProj_mul_left] at hproj
  have hb_eq : b₁ = b₂ :=
    mem_eq_of_nodup_map (fun y ↦ quotientProj K (a₀ * y)) hu_nodup b₁ hb₁ b₂ hb₂ hproj
  subst hb_eq
  have hcancel : (c₂ : H) * g ^ i₂ = (c₁ : H) * g ^ i₁ := mul_right_cancel heq
  have hg_pow_d : g ^ d = 1 := by
    dsimp only [g]
    rw [conj_pow_eq, hu_pow_d, mul_one, mul_inv_cancel]
  let r := (i₁ + (d - i₂)) % d
  have hr : r < d := Nat.mod_lt _ hd_pos
  have hpow_mod : g ^ (i₁ + (d - i₂)) = g ^ r := by
    conv_lhs =>
      rw [← Nat.div_add_mod (i₁ + (d - i₂)) d, pow_add, pow_mul, hg_pow_d, one_pow, one_mul]
  have hrel : (c₁ : H) * g ^ r = (c₂ : H) := by
    calc (c₁ : H) * g ^ r
        = ((c₁ : H) * g ^ i₁) * g ^ (d - i₂) := by rw [← hpow_mod, pow_add, mul_assoc]
      _ = ((c₂ : H) * g ^ i₂) * g ^ (d - i₂) := by rw [← hcancel]
      _ = (c₂ : H) * g ^ (i₂ + (d - i₂)) := by rw [mul_assoc, ← pow_add]
      _ = (c₂ : H) := by rw [show i₂ + (d - i₂) = d by omega, hg_pow_d, mul_one]
  exact hdiff r hr hrel

private lemma mulCayleyWalkOfWord_copy_eq {S : Set H} {x y : H} (hxy : x = y)
    (v : List H) (hv : ∀ a ∈ v, a ∈ S ∧ a ≠ 1) (hp : wordProd v = 1) :
    (mulCayleyWalkOfWord x v hv).copy rfl (by rw [hp, mul_one]) =
      ((mulCayleyWalkOfWord y v hv).copy rfl (by rw [hp, mul_one])).copy hxy.symm hxy.symm := by
  subst hxy
  rfl

/-- General single-cycle quotient-lifting theorem: when `u` starting at `a₀ : H` traces a
Hamiltonian cycle of length `m = Fintype.card (RightCoset K) ≥ 3` in `quotientMulCayley K S` whose
fiber monodromy `g = a₀ * wordProd u * a₀⁻¹ ∈ K` has exact order `|K|` (a single `|K|`-cycle on the
fiber), its `|K|`-fold repetition `u^|K|` starting at `a₀` traces a single Hamiltonian cycle of
length `|H|` in `SimpleGraph.mulCayley S`. -/
theorem isHamiltonianCycle_lift_of_monodromy_generates
    [DecidableEq H] (K : Subgroup H) [Fintype K] [Fintype (RightCoset K)]
    (hm : 3 ≤ Fintype.card (RightCoset K))
    {S : Set H} (a₀ : H) (u : List H)
    (hu_len : u.length = Fintype.card (RightCoset K))
    (hu_nodup : ((wordPrefixes u).dropLast.map (fun y ↦ quotientProj K (a₀ * y))).Nodup)
    (hg_mem : a₀ * wordProd u * a₀⁻¹ ∈ K)
    (hu_pow_card : (wordProd u) ^ (Fintype.card K) = 1)
    (hu_pow_inj : ∀ k₁ < Fintype.card K, ∀ k₂ < Fintype.card K,
      (wordProd u) ^ k₁ = (wordProd u) ^ k₂ → k₁ = k₂)
    (hur_mem : ∀ a ∈ (List.replicate (Fintype.card K) u).flatten, a ∈ S ∧ a ≠ 1)
    (hur_prod : wordProd ((List.replicate (Fintype.card K) u).flatten) = 1) :
    let w : (SimpleGraph.mulCayley S).Walk a₀ a₀ :=
      (mulCayleyWalkOfWord a₀ ((List.replicate (Fintype.card K) u).flatten) hur_mem).copy rfl
        (by rw [hur_prod, mul_one])
    w.IsHamiltonianCycle := by
  let fH : Fintype H := Fintype.ofEquiv (K × RightCoset K) (subgroupProdRightCosetEquiv K)
  intro w
  have hcov := cycleCover_of_monodromy_order K hm a₀ u hu_len hu_nodup hg_mem
    (Fintype.card K) Fintype.card_pos hu_pow_card hu_pow_inj 1 hur_mem hur_prod
  have hw_eq := mulCayleyWalkOfWord_copy_eq (x := ((1 : K) : H) * a₀) (y := a₀) (by simp)
    ((List.replicate (Fintype.card K) u).flatten) hur_mem hur_prod
  rw [@SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq H _ _ a₀ w fH]
  refine ⟨?_, ?_⟩
  · have hc1 := hcov.1
    rw [hw_eq, SimpleGraph.Walk.isCycle_copy] at hc1
    exact hc1
  · rw [@card_eq_card_subgroup_mul_card_rightCoset H _ fH K _ _]
    have hc2 := hcov.2
    rw [hw_eq, SimpleGraph.Walk.length_copy] at hc2
    exact hc2

end QuotientLiftingTheorem

end Papers.arxiv_2507_03926
