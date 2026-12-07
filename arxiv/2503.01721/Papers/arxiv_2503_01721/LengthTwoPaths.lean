module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2503_01721.StructureAndHyperbolic
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Paths of Length Two in Binary Quadratic Representation Graphs
This module formalizes Section 3.6 (`main.tex:685–831`) of Nico Lorenz and Marc Christian
Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic Forms*
(`arXiv:2503.01721v1`), together with shortest-path distance bridges up to length `3` and the
`4`-cycle diagonal decomposition helper used in Section 4.3:
- **Sum-decomposition carriers and walk bridges**: `sumDecomps q a b w`, `uniqueSumSet q a b`,
  `twoSumSet q a b`, `edist_repGraph_zero_le_two_iff`, and
  `edist_repGraph_zero_le_three_of_add_mem_add_valueSet`.
- **Lemma 3.12(a)–(b) (`main.tex:689–696`)**: over any field `F`, for a polar-nondegenerate
  `2`-dimensional quadratic form `q` and `a, b ∈ Fˣ`:
  - every `w ≠ 0` has at most `2` decompositions in `sumDecomps q a b w`
    (`finite_and_natCard_sumDecomps_le_two`, proved via the linear-plus-quadratic coordinate
    reduction on lines 791–793 of `main.tex`);
  - for anisotropic `w` (`q w ≠ 0`), `w` admits two distinct decompositions in `V_a × V_b` iff it
    admits a linearly independent one (`exists_two_sumDecomps_iff_exists_linearIndependent`, proved
    via orthogonal reflection across `w⊥`).
- **Lemma 3.12(c)–(d) (`main.tex:703–731`, Tables 3 and 4)**: exact finite-field
  cardinalities of `uniqueSumSet q a b`, `twoSumSet q a a`, and `valueSet q a + valueSet q b` both
  under `q.Anisotropic ∨ a = b` (matching Tables 3 and 4) and in the isotropic
  `¬ q.Anisotropic ∧ a ≠ b` case where each of the `2 * (f - 1)` nonzero isotropic vectors has a
  unique decomposition (`existsUnique_mem_sumDecomps_of_isotropic_of_ne`).
- **Proposition 3.13 (`main.tex:798–808`)**: over an arbitrary field `F`, for a `2`-dimensional
  polar-nondegenerate `q` representing `1` and `a ∈ Fˣ`, `∃ w ∈ V_1 + V_1, q w = a` iff
  `det(q) * (4a - a²)` is a square (`char(F) ≠ 2`) or `arfInvariant(q) = [a⁻¹]` (`char(F) = 2`).
## Formalization Notes
In Lemma 3.12(c)–(d) (`main.tex:703–731`, Tables 3 and 4 of `arXiv:2503.01721v1`), part (c)
applies part (b) (`q(w) ≠ 0`) to all `w ≠ 0`. When `q ≅ ℍ` and `a ≠ b`, each of the `2(f - 1) = 2k`
nonzero isotropic vectors also has a unique decomposition in `V_a × V_b`, adding `2k` in Table 3
and `k` in Table 4. All paper applications use `q` anisotropic or `a = b`, where Tables 3 and 4
hold verbatim. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_01721

open QuadraticMap
open scoped Pointwise

/-! ### 1. Sum-Decomposition Sets and Shortest-Path Bridges -/

section DefinitionsAndBridges

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The set of decompositions `(u, v) ∈ V_a × V_b` with `u + v = w`. -/
@[expose, nolint defsWithUnderscore]
def sumDecomps (q : QuadraticForm F V) (a b : F) (w : V) : Set (V × V) :=
  {p | p.1 ∈ valueSet q a ∧ p.2 ∈ valueSet q b ∧ p.1 + p.2 = w}

/-- Definitional unfolding of `sumDecomps`. -/
lemma sumDecomps_def (q : QuadraticForm F V) (a b : F) (w : V) :
    sumDecomps q a b w = {p | p.1 ∈ valueSet q a ∧ p.2 ∈ valueSet q b ∧ p.1 + p.2 = w} := rfl

@[simp, grind =]
theorem mem_sumDecomps {q : QuadraticForm F V} {a b : F} {w : V} {p : V × V} :
    p ∈ sumDecomps q a b w ↔ p.1 ∈ valueSet q a ∧ p.2 ∈ valueSet q b ∧ p.1 + p.2 = w := Iff.rfl

/-- Swapping `(u, v) ↦ (v, u)` maps `sumDecomps q a b w` to `sumDecomps q b a w`. -/
theorem swap_mem_sumDecomps {q : QuadraticForm F V} {a b : F} {w : V} {p : V × V}
    (hp : p ∈ sumDecomps q a b w) :
    p.swap ∈ sumDecomps q b a w :=
  ⟨hp.2.1, hp.1, by simpa [add_comm] using hp.2.2⟩

/-- Nonzero vectors `w ∈ V \ {0}` admitting a unique decomposition in `sumDecomps q a b w`. -/
@[expose, nolint defsWithUnderscore]
def uniqueSumSet (q : QuadraticForm F V) (a b : F) : Set V :=
  {w | w ≠ 0 ∧ ∃! p, p ∈ sumDecomps q a b w}

/-- Definitional unfolding of `uniqueSumSet`. -/
lemma uniqueSumSet_def (q : QuadraticForm F V) (a b : F) :
    uniqueSumSet q a b = {w | w ≠ 0 ∧ ∃! p, p ∈ sumDecomps q a b w} := rfl

@[simp, grind =]
theorem mem_uniqueSumSet {q : QuadraticForm F V} {a b : F} {w : V} :
    w ∈ uniqueSumSet q a b ↔ w ≠ 0 ∧ ∃! p, p ∈ sumDecomps q a b w := Iff.rfl

/-- Nonzero vectors `w ∈ V \ {0}` admitting exactly `2` decompositions in `sumDecomps q a b w`. -/
@[expose, nolint defsWithUnderscore]
def twoSumSet (q : QuadraticForm F V) (a b : F) : Set V :=
  {w | w ≠ 0 ∧ Nat.card (sumDecomps q a b w) = 2}

/-- Definitional unfolding of `twoSumSet`. -/
lemma twoSumSet_def (q : QuadraticForm F V) (a b : F) :
    twoSumSet q a b = {w | w ≠ 0 ∧ Nat.card (sumDecomps q a b w) = 2} := rfl

@[simp, grind =]
theorem mem_twoSumSet {q : QuadraticForm F V} {a b : F} {w : V} :
    w ∈ twoSumSet q a b ↔ w ≠ 0 ∧ Nat.card (sumDecomps q a b w) = 2 := Iff.rfl

/-- Membership in `valueSet q a + valueSet q b` is equivalent to `(sumDecomps q a b w).Nonempty`. -/
theorem mem_add_valueSet_iff_nonempty_sumDecomps {q : QuadraticForm F V} {a b : F} {w : V} :
    w ∈ valueSet q a + valueSet q b ↔ (sumDecomps q a b w).Nonempty := by
  rw [Set.mem_add]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨(u, v), hu, hv, huv⟩,
    fun ⟨⟨u, v⟩, hu, hv, huv⟩ ↦ ⟨u, hu, v, hv, huv⟩⟩

/-- Every `w ∈ valueSet q a + valueSet q a` has distance at most `2` from `0` in `repGraph q a`. -/
theorem edist_repGraph_zero_le_two_of_mem_add_valueSet {q : QuadraticForm F V} {a : F} {w : V}
    (hw : w ∈ valueSet q a + valueSet q a) :
    (repGraph q a).edist 0 w ≤ 2 := by
  rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
  have h0u : (repGraph q a).edist 0 u ≤ 1 := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    · exact le_of_eq <| SimpleGraph.edist_eq_one_iff_adj.mpr
        (repGraph_adj.mpr ⟨Ne.symm hu0, by simpa using hu⟩)
  have huv : (repGraph q a).edist u (u + v) ≤ 1 := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · refine le_of_eq <| SimpleGraph.edist_eq_one_iff_adj.mpr (repGraph_adj.mpr ⟨?_, ?_⟩)
      · exact fun h ↦ hv0 (add_left_cancel (h.symm.trans (add_zero u).symm))
      · have hsub : u - (u + v) = -v := by abel
        rw [hsub, QuadraticMap.map_neg]; exact hv
  exact SimpleGraph.edist_triangle.trans ((add_le_add h0u huv).trans (by norm_num))

/-- Characterization of vertices within distance `2` of `0` in `repGraph q a`. -/
theorem edist_repGraph_zero_le_two_iff {q : QuadraticForm F V} {a : F} {w : V} :
    (repGraph q a).edist 0 w ≤ 2 ↔
      w = 0 ∨ w ∈ valueSet q a ∨ w ∈ valueSet q a + valueSet q a := by
  constructor
  · intro hle
    have hreach : (repGraph q a).Reachable 0 w :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by decide) hle)
    obtain ⟨P, hP⟩ := hreach.exists_walk_length_eq_edist
    have hlen : P.length ≤ 2 := Nat.cast_le.mp (hP ▸ hle)
    have hwalk : ∀ {x y : V} (Q : (repGraph q a).Walk x y),
        Q.length ≤ 2 → x = 0 → y = 0 ∨ y ∈ valueSet q a ∨ y ∈ valueSet q a + valueSet q a := by
      intro x y Q hQ hx
      cases Q with
      | nil => exact Or.inl hx
      | @cons _ u _ hadj1 Q1 =>
        subst hx
        have hu : u ∈ valueSet q a := by
          simpa [mem_valueSet, zero_sub, QuadraticMap.map_neg] using (repGraph_adj.mp hadj1).2
        cases Q1 with
        | nil => exact Or.inr (Or.inl hu)
        | @cons _ _ _ hadj2 Q2 =>
          cases Q2 with
          | nil =>
            have hyu : y - u ∈ valueSet q a := by
              have h := (repGraph_adj.mp hadj2).2
              rwa [← neg_sub, QuadraticMap.map_neg] at h
            exact Or.inr (Or.inr (Set.mem_add.mpr ⟨u, hu, y - u, hyu, add_sub_cancel u y⟩))
          | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hQ; omega
    exact hwalk P hlen rfl
  · rintro (rfl | hw1 | hw2)
    · simp
    · by_cases hw0 : w = 0
      · subst hw0; simp
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr
          (repGraph_adj.mpr ⟨Ne.symm hw0, by simpa using hw1⟩)]
        norm_num
    · exact edist_repGraph_zero_le_two_of_mem_add_valueSet hw2

/-- If `u ∈ valueSet q a` and `v + u ∈ valueSet q a + valueSet q a`, then `edist 0 v ≤ 3`. -/
theorem edist_repGraph_zero_le_three_of_add_mem_add_valueSet {q : QuadraticForm F V} {a : F}
    {v u : V} (hu : u ∈ valueSet q a) (hmem : v + u ∈ valueSet q a + valueSet q a) :
    (repGraph q a).edist 0 v ≤ 3 := by
  have h2 := edist_repGraph_zero_le_two_of_mem_add_valueSet hmem
  by_cases hu0 : u = 0
  · subst hu0; rw [add_zero] at h2; exact h2.trans (by norm_num)
  · have hadj : (repGraph q a).Adj (v + u) v :=
      repGraph_adj.mpr ⟨fun h ↦ hu0 (add_left_cancel (h.trans (add_zero v).symm)),
        by simpa [add_sub_cancel_left] using hu⟩
    calc (repGraph q a).edist 0 v
        ≤ (repGraph q a).edist 0 (v + u) + (repGraph q a).edist (v + u) v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; gcongr
      _ = 3 := by norm_num
end DefinitionsAndBridges

/-! ### 2. Lemma 3.12(a)–(b): At Most Two Decompositions and Orthogonal Reflections -/

section Lemma312ab

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma span_pair_eq_top_of_linearIndependent (hdim : Module.finrank F V = 2) {x y : V}
    (hli : LinearIndependent F ![x, y]) :
    Submodule.span F ({x, y} : Set V) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  have hrng : Submodule.span F (Set.range (![x, y] : Fin 2 → V)) =
      Submodule.span F ({x, y} : Set V) := by
    simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
  rw [hdim, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private lemma eq_zero_of_polar_pair_zero {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : Module.finrank F V = 2) {x y z : V} (hli : LinearIndependent F ![x, y])
    (hzx : QuadraticMap.polar q z x = 0) (hzy : QuadraticMap.polar q z y = 0) :
    z = 0 := by
  have hspan := span_pair_eq_top_of_linearIndependent hdim hli
  rw [isNondegeneratePolar_iff] at hq
  refine hq z fun t ↦ ?_
  rcases Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top : t ∈ _) with ⟨c₁, c₂, rfl⟩
  simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hzx, hzy]

omit [FiniteDimensional F V] in
private lemma exists_smul_of_not_linearIndependent {x y : V} (hx0 : x ≠ 0)
    (hdep : ¬ LinearIndependent F ![x, y]) :
    ∃ lam : F, y = lam • x := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hcomb, i, hgi⟩ := hdep
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb
  have hg1 : g 1 ≠ 0 := fun h1 ↦ by
    rw [h1, zero_smul, add_zero] at hcomb
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hcomb).resolve_right hx0
    fin_cases i <;> [exact hgi hg0; exact hgi h1]
  refine ⟨-((g 1)⁻¹ * g 0), ?_⟩
  calc y = (g 1)⁻¹ • (g 1 • y) := (inv_smul_smul₀ hg1 y).symm
    _ = (g 1)⁻¹ • (-(g 0 • x)) := by rw [eq_neg_of_add_eq_zero_right hcomb]
    _ = (-((g 1)⁻¹ * g 0)) • x := by rw [smul_neg, smul_smul, neg_smul]

omit [FiniteDimensional F V] in
private lemma basis_repr_two (B : Module.Basis (Fin 2) F V) (x : V) :
    x = B.equivFun x 0 • B 0 + B.equivFun x 1 • B 1 := by
  conv_lhs => rw [← B.sum_equivFun x]
  exact Fin.sum_univ_two _

omit [FiniteDimensional F V] in
private lemma mem_sumDecomps_iff_polar_eq {q : QuadraticForm F V} {a b : F} {w u v : V} :
    (u, v) ∈ sumDecomps q a b w ↔
      v = w - u ∧ q u = a ∧ QuadraticMap.polar q u w = q w + a - b := by
  constructor
  · rintro ⟨hu, hv, huv⟩
    simp only [mem_valueSet] at hu hv
    have hv_eq : v = w - u := eq_sub_of_add_eq' huv
    refine ⟨hv_eq, hu, ?_⟩
    have hqsub : q (w - u) = q w + q u - QuadraticMap.polar q u w := by
      rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
        QuadraticMap.polar_neg_right, QuadraticMap.polar_comm q w u]
      ring
    rw [← hv_eq, hv, hu] at hqsub
    linear_combination hqsub
  · rintro ⟨rfl, hu, hpol⟩
    refine ⟨hu, ?_, add_sub_cancel u w⟩
    simp only [mem_valueSet, sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
      QuadraticMap.polar_neg_right, QuadraticMap.polar_comm q w u, hu, hpol]
    ring

private lemma exists_orthogonal_basis_of_finrank_two {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {w : V} (hw0 : w ≠ 0) :
    ∃ e₁ e₂ : V, e₁ ≠ 0 ∧ QuadraticMap.polar q e₁ w = 0 ∧ QuadraticMap.polar q e₂ w = 1 ∧
      LinearIndependent F ![e₁, e₂] := by
  let φ : V →ₗ[F] F := q.polarBilin.flip w
  rw [isNondegeneratePolar_iff] at hq
  obtain ⟨z, hz⟩ : ∃ z : V, QuadraticMap.polar q z w ≠ 0 := by
    by_contra! hall
    exact hw0 (hq w fun x ↦ by rw [QuadraticMap.polar_comm]; exact hall x)
  set e₂ := (QuadraticMap.polar q z w)⁻¹ • z
  have he₂ : QuadraticMap.polar q e₂ w = 1 := by
    simp [e₂, QuadraticMap.polar_smul_left, smul_eq_mul, inv_mul_cancel₀ hz]
  have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrng : Module.finrank F (LinearMap.range φ) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self F)
    omega
  obtain ⟨⟨e₁, he₁_ker⟩, he₁_ne⟩ :=
    @exists_ne (LinearMap.ker φ) (Module.nontrivial_of_finrank_pos hker_pos) 0
  have he₁0 : e₁ ≠ 0 := fun h0 ↦ he₁_ne (Subtype.ext h0)
  have he₁w : QuadraticMap.polar q e₁ w = 0 := LinearMap.mem_ker.mp he₁_ker
  refine ⟨e₁, e₂, he₁0, he₁w, he₂, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hw_pair := congrArg (fun x ↦ QuadraticMap.polar q x w) hg
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_zero_left, he₁w, he₂, smul_eq_mul, mul_zero, mul_one, zero_add] at hw_pair
  have hg0 : g 0 = 0 := by
    rw [hw_pair, zero_smul, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right he₁0
  intro i; fin_cases i <;> [exact hg0; exact hw_pair]

/-- **Lemma 3.12(a) (`main.tex:693`)**: over any field `F`, for a polar-nondegenerate
`2`-dimensional quadratic form `q`, `a ≠ 0`, and any `b : F` and `w ≠ 0`, `sumDecomps q a b w` is
finite of cardinality at most `2` (proved via the elementary linear-plus-quadratic coordinate
reduction remarked on lines 791–793 of `main.tex`). -/
theorem finite_and_natCard_sumDecomps_le_two {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) (b : F)
    {w : V} (hw0 : w ≠ 0) :
    (sumDecomps q a b w).Finite ∧ Nat.card (sumDecomps q a b w) ≤ 2 ∧
      Set.ncard (sumDecomps q a b w) ≤ 2 := by
  classical
  obtain ⟨e₁, e₂, he₁0, he₁w, he₂w, hli⟩ := exists_orthogonal_basis_of_finrank_two hq hdim hw0
  let B : Module.Basis (Fin 2) F V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hB0 : B 0 = e₁ := by simp [B]
  have hB1 : B 1 = e₂ := by simp [B]
  set c := q w + a - b
  set d₀ := c ^ 2 * q e₂ - a
  let P : Polynomial F :=
    Polynomial.C (q e₁) * Polynomial.X ^ 2 +
      Polynomial.C (c * QuadraticMap.polar q e₁ e₂) * Polynomial.X + Polynomial.C d₀
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc2 : P.coeff 2 = 0 := by rw [h0]; simp
    have hc1 : P.coeff 1 = 0 := by rw [h0]; simp
    have hc0 : P.coeff 0 = 0 := by rw [h0]; simp
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
    have hqe₁ : q e₁ = 0 := by simpa using hc2
    have hpol_ne : QuadraticMap.polar q e₁ e₂ ≠ 0 := fun hpol0 ↦
      he₁0 (eq_zero_of_polar_pair_zero hq hdim hli
        (by rw [QuadraticMap.polar_self, hqe₁, smul_zero]) hpol0)
    have hc_zero : c = 0 := (mul_eq_zero.mp (by simpa using hc1)).resolve_right hpol_ne
    have hconst : d₀ = 0 := by simpa using hc0
    dsimp only [d₀] at hconst
    rw [hc_zero, zero_pow (by norm_num), zero_mul, zero_sub, neg_eq_zero] at hconst
    exact ha hconst
  have hP_deg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
  let R : Finset F := P.roots.toFinset
  have hR_card : R.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
  let f : F → V × V := fun x ↦ (x • e₁ + c • e₂, w - (x • e₁ + c • e₂))
  have hsub : sumDecomps q a b w ⊆ f '' (R : Set F) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨rfl, hqu, hpol⟩ := mem_sumDecomps_iff_polar_eq.mp hp
    have hu_repr : u = B.equivFun u 0 • e₁ + B.equivFun u 1 • e₂ := by
      simpa [hB0, hB1] using basis_repr_two B u
    have hy_eq : B.equivFun u 1 = c := by
      have hp' := hpol
      conv_lhs at hp' => rw [hu_repr]
      rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_left, he₁w, he₂w] at hp'
      simpa [c] using hp'
    set x := B.equivFun u 0
    have hu_eq : u = x • e₁ + c • e₂ := by rw [← hy_eq, ← hu_repr]
    have hroot : x ∈ R := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, d₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [hu_eq, QuadraticMap.map_add (⇑q), q.map_smul x e₁, q.map_smul c e₂,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right] at hqu
      simp only [smul_eq_mul] at hqu
      linear_combination hqu
    exact ⟨x, hroot, by simp [f, hu_eq]⟩
  have hfin_img : (f '' (R : Set F)).Finite := R.finite_toSet.image f
  have hfin : (sumDecomps q a b w).Finite := hfin_img.subset hsub
  have hncard : (sumDecomps q a b w).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub hfin_img).trans <|
      (Set.ncard_image_le R.finite_toSet).trans ((Set.ncard_coe_finset R).trans_le hR_card)
  exact ⟨hfin, (Nat.card_coe_set_eq _).trans_le hncard, hncard⟩

/-- Crisp three-element pigeonhole form of Lemma 3.12(a): among any three decompositions of `w ≠ 0`
in `sumDecomps q a b w`, at least two coincide. -/
theorem eq_or_eq_or_eq_of_mem_sumDecomps {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) {b : F}
    {w : V} (hw0 : w ≠ 0) {p₁ p₂ p₃ : V × V}
    (hp₁ : p₁ ∈ sumDecomps q a b w) (hp₂ : p₂ ∈ sumDecomps q a b w)
    (hp₃ : p₃ ∈ sumDecomps q a b w) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  classical
  by_contra! hne
  rcases hne with ⟨h12, h13, h23⟩
  obtain ⟨hfin, _, hle2⟩ := finite_and_natCard_sumDecomps_le_two hq hdim ha b hw0
  have hsub : ({p₁, p₂, p₃} : Set (V × V)) ⊆ sumDecomps q a b w := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have h3 : 3 ≤ (sumDecomps q a b w).ncard := by
    calc 3 = ({p₁, p₂, p₃} : Set (V × V)).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
            Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
      _ ≤ (sumDecomps q a b w).ncard := Set.ncard_le_ncard hsub hfin
  omega

/-- If `q w ≠ 0` and `(u, v) ∈ sumDecomps q a b w` (`a ≠ 0`) is linearly dependent, then `a * b` is
a square and `(u, v)` is the unique element of `sumDecomps q a b w` (`main.tex:752–770`). -/
theorem sumDecomps_subsingleton_of_not_linearIndependent {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F} (ha : a ≠ 0)
    {w u v : V} (hqw : q w ≠ 0) (huv : (u, v) ∈ sumDecomps q a b w)
    (hdep : ¬ LinearIndependent F ![u, v]) :
    IsSquare (a * b) ∧ ∀ p ∈ sumDecomps q a b w, p = (u, v) := by
  rcases huv with ⟨hu, hv, hw_eq⟩
  simp only [mem_valueSet] at hu hv
  have hu0 : u ≠ 0 := fun h0 ↦ ha (by rw [← hu, h0, map_zero])
  obtain ⟨lam, hv_lam⟩ := exists_smul_of_not_linearIndependent hu0 hdep
  have hb_eq : b = lam ^ 2 * a := by
    have hqv := hv
    rw [hv_lam, q.map_smul, hu, smul_eq_mul, ← _root_.sq] at hqv
    exact hqv.symm
  have hw_lam : w = (1 + lam) • u := by rw [← hw_eq, hv_lam, add_smul, one_smul]
  have h1lam : 1 + lam ≠ 0 := fun h0 ↦ hqw (by rw [hw_lam, h0, zero_smul, map_zero])
  refine ⟨⟨lam * a, by rw [hb_eq]; ring⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  simp only [mem_valueSet] at hx hy
  by_cases hli_xy : LinearIndependent F ![x, y]
  · exfalso
    have hpol_xy : QuadraticMap.polar q x y = 2 * lam * a := by
      have h1 : q (x + y) = q (u + v) := (congrArg q hxy).trans (congrArg q hw_eq.symm)
      rw [QuadraticMap.map_add (⇑q), QuadraticMap.map_add (⇑q), hx, hy, hu, hv, hv_lam,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hu, nsmul_eq_mul,
        Nat.cast_ofNat, smul_eq_mul] at h1
      linear_combination h1
    set z := lam • x - y
    have hz0 : z ≠ 0 := fun h0 ↦
      neg_ne_zero.mpr one_ne_zero <|
        Fintype.linearIndependent_iff.mp hli_xy ![lam, -1]
          (by simpa [Fin.sum_univ_two, z, sub_eq_add_neg] using h0) 1
    have hzx : QuadraticMap.polar q z x = 0 := by
      rw [show z = lam • x - y from rfl, sub_eq_add_neg, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_neg_left, QuadraticMap.polar_self,
        QuadraticMap.polar_comm q y x, hpol_xy, hx, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      ring
    have hzy : QuadraticMap.polar q z y = 0 := by
      rw [show z = lam • x - y from rfl, sub_eq_add_neg, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_neg_left, QuadraticMap.polar_self,
        hpol_xy, hy, hb_eq, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      ring
    exact hz0 (eq_zero_of_polar_pair_zero hq hdim hli_xy hzx hzy)
  · have hx0 : x ≠ 0 := fun h0 ↦ ha (by rw [← hx, h0, map_zero])
    obtain ⟨mu, hy_mu⟩ := exists_smul_of_not_linearIndependent hx0 hli_xy
    have hw_mu : w = (1 + mu) • x := by rw [← hxy, hy_mu, add_smul, one_smul]
    have h1mu : 1 + mu ≠ 0 := fun h0 ↦ hqw (by rw [hw_mu, h0, zero_smul, map_zero])
    set c : F := (1 + mu)⁻¹ * (1 + lam)
    have hx_cu : x = c • u := by
      calc x = (1 + mu)⁻¹ • ((1 + mu) • x) := (inv_smul_smul₀ h1mu x).symm
        _ = (1 + mu)⁻¹ • ((1 + lam) • u) := by rw [← hw_mu, hw_lam]
        _ = c • u := smul_smul _ _ u
    have hc_sq : c ^ 2 = 1 := by
      have hqx := hx
      rw [hx_cu, q.map_smul, hu, smul_eq_mul, ← _root_.sq] at hqx
      exact mul_right_cancel₀ ha (hqx.trans (one_mul a).symm)
    have hy_cu : y = (1 + lam - c) • u := by
      have hxy' : x + y = w := hxy
      rw [eq_sub_of_add_eq' hxy', hw_lam, hx_cu, sub_smul]
    have hlam_sq : (1 + lam - c) ^ 2 = lam ^ 2 := by
      have hqy := hy
      rw [hy_cu, q.map_smul, hu, smul_eq_mul, ← _root_.sq, hb_eq] at hqy
      exact mul_right_cancel₀ ha hqy
    rcases sq_eq_one_iff.mp hc_sq with hc1 | hcneg1
    · exact Prod.ext (by rw [hx_cu, hc1, one_smul])
        (by rw [hy_cu, hc1, add_sub_cancel_left, hv_lam])
    · by_cases h2 : (2 : F) = 0
      · have hc1' : c = 1 := by linear_combination hcneg1 - h2
        exact Prod.ext (by rw [hx_cu, hc1', one_smul])
          (by rw [hy_cu, hc1', add_sub_cancel_left, hv_lam])
      · exfalso
        rw [hcneg1] at hlam_sq
        have h4 : (2 : F) * (2 * (1 + lam)) = 0 := by linear_combination hlam_sq
        exact h1lam (((mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h2)).resolve_left h2))

/-- Reflection construction in Lemma 3.12(b) (`main.tex:741–750`): if `q w ≠ 0` and
`(u, v) ∈ sumDecomps q a b w` is linearly independent, orthogonal reflection across `w⊥` produces a
second distinct decomposition in `sumDecomps q a b w`. -/
theorem exists_ne_mem_sumDecomps_of_linearIndependent {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    {w u v : V} (hqw : q w ≠ 0) (huv : (u, v) ∈ sumDecomps q a b w)
    (hli : LinearIndependent F ![u, v]) :
    ∃ p' ∈ sumDecomps q a b w, p' ≠ (u, v) := by
  have hw0 : w ≠ 0 := fun h0 ↦ hqw (by rw [h0, map_zero])
  obtain ⟨z, _, hzw0, hzw, _, _⟩ := exists_orthogonal_basis_of_finrank_two hq hdim hw0
  have hqz : q z ≠ 0 := fun hqz0 ↦ by
    by_cases hli_zw : LinearIndependent F ![z, w]
    · exact hzw0 (eq_zero_of_polar_pair_zero hq hdim hli_zw
        (by rw [QuadraticMap.polar_self, hqz0, smul_zero]) hzw)
    · obtain ⟨lam, hw_z⟩ := exists_smul_of_not_linearIndependent hzw0 hli_zw
      exact hqw (by rw [hw_z, q.map_smul, hqz0, smul_zero])
  let _ : Invertible (q z) := invertibleOfNonzero hqz
  let σ := TauCeti.QuadraticMap.reflectionOrthogonal q z
  have hσ_apply : ∀ x : V, (σ : V ≃ₗ[F] V) x = x - (QuadraticMap.polar q z x / q z) • z :=
    fun x ↦ by
      simp only [σ, TauCeti.QuadraticMap.coe_reflectionOrthogonal]
      rw [TauCeti.QuadraticMap.reflection_apply_eq_sub_div]
  have hσ_map : ∀ x : V, q ((σ : V ≃ₗ[F] V) x) = q x :=
    fun x ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2 x
  rcases huv with ⟨hu, hv, hw_eq⟩
  refine ⟨((σ : V ≃ₗ[F] V) u, (σ : V ≃ₗ[F] V) v),
    ⟨by simpa [mem_valueSet, hσ_map] using hu, by simpa [mem_valueSet, hσ_map] using hv, ?_⟩, ?_⟩
  · change (σ : V ≃ₗ[F] V) u + (σ : V ≃ₗ[F] V) v = w
    rw [← map_add (σ : V ≃ₗ[F] V), hw_eq, hσ_apply, hzw, zero_div, zero_smul, sub_zero]
  · intro heq
    have hu_eq : (σ : V ≃ₗ[F] V) u = u := (Prod.mk.inj heq).1
    have hv_eq : (σ : V ≃ₗ[F] V) v = v := (Prod.mk.inj heq).2
    rw [hσ_apply, sub_eq_self, smul_eq_zero] at hu_eq hv_eq
    have hzu := (div_eq_zero_iff.mp (hu_eq.resolve_right hzw0)).resolve_right hqz
    have hzv := (div_eq_zero_iff.mp (hv_eq.resolve_right hzw0)).resolve_right hqz
    exact hzw0 (eq_zero_of_polar_pair_zero hq hdim hli hzu hzv)

/-- **Lemma 3.12(b) (`main.tex:694–696`)**: for a polar-nondegenerate `2`-dimensional
quadratic form `q`, `a ≠ 0`, `b : F`, and anisotropic `w` (`q w ≠ 0`), `w` has two distinct
decompositions in `sumDecomps q a b w` if and only if it has a linearly independent decomposition in
`sumDecomps q a b w`. -/
theorem exists_two_sumDecomps_iff_exists_linearIndependent {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) {w : V} (hqw : q w ≠ 0) :
    (∃ p₁ ∈ sumDecomps q a b w, ∃ p₂ ∈ sumDecomps q a b w, p₁ ≠ p₂) ↔
      ∃ p ∈ sumDecomps q a b w, LinearIndependent F ![p.1, p.2] := by
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, hne⟩
    refine ⟨p₁, hp₁, ?_⟩
    by_contra hdep
    exact hne ((sumDecomps_subsingleton_of_not_linearIndependent hq hdim ha hqw hp₁ hdep).2
      p₂ hp₂).symm
  · rintro ⟨⟨u, v⟩, huv, hli⟩
    obtain ⟨p', hp', hne⟩ := exists_ne_mem_sumDecomps_of_linearIndependent hq hdim hqw huv hli
    exact ⟨(u, v), huv, p', hp', hne.symm⟩

/-- For anisotropic `w` (`q w ≠ 0`) and `p ∈ sumDecomps q a b w`, `w ∈ uniqueSumSet q a b` iff
`p.1, p.2` are linearly dependent. -/
theorem mem_uniqueSumSet_iff_of_map_ne_zero {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) {w : V} (hqw : q w ≠ 0) {p : V × V}
    (hp : p ∈ sumDecomps q a b w) :
    w ∈ uniqueSumSet q a b ↔ ¬ LinearIndependent F ![p.1, p.2] := by
  have hw0 : w ≠ 0 := fun h0 ↦ hqw (by rw [h0, map_zero])
  rw [mem_uniqueSumSet]
  constructor
  · rintro ⟨_, p₀, ⟨_, huniq⟩⟩ hli
    obtain ⟨p', hp', hne⟩ := exists_ne_mem_sumDecomps_of_linearIndependent hq hdim hqw hp hli
    exact hne ((huniq p' hp').trans (huniq p hp).symm)
  · intro hdep
    exact ⟨hw0, p, hp,
      (sumDecomps_subsingleton_of_not_linearIndependent hq hdim ha hqw hp hdep).2⟩

/-- **Diagonal decomposition of `4`-cycles in dimension `2` (`main.tex:1166–1169`)**: if
`(0, u, w, v, 0)` is a `4`-cycle in `repGraph q a` (`a ≠ 0`, `w ≠ 0`, `u ≠ v`) for a
`2`-dimensional polar-nondegenerate form `q`, then `w = u + v`, `u, v` are linearly independent,
`sumDecomps q a a w = {(u, v), (v, u)}`, and `w ∈ twoSumSet q a a`. -/
theorem four_cycle_zero_eq_add {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) {u w v : V}
    (h0u : (repGraph q a).Adj 0 u) (huw : (repGraph q a).Adj u w)
    (hwv : (repGraph q a).Adj w v) (hv0 : (repGraph q a).Adj v 0)
    (hw0 : w ≠ 0) (huv_ne : u ≠ v) :
    w = u + v ∧ LinearIndependent F ![u, v] ∧
      sumDecomps q a a w = {(u, v), (v, u)} ∧ w ∈ twoSumSet q a a := by
  rw [repGraph_adj] at h0u huw hwv hv0
  have hu_mem : u ∈ valueSet q a := by
    simpa [mem_valueSet, zero_sub, QuadraticMap.map_neg] using h0u.2
  have hv_mem : v ∈ valueSet q a := by simpa [mem_valueSet, sub_zero] using hv0.2
  have hwu_mem : w - u ∈ valueSet q a := by
    have h := huw.2; rwa [← neg_sub, QuadraticMap.map_neg] at h
  have hwv_mem : w - v ∈ valueSet q a := hwv.2
  have hp1 : (u, w - u) ∈ sumDecomps q a a w := ⟨hu_mem, hwu_mem, add_sub_cancel u w⟩
  have hp2 : (v, w - v) ∈ sumDecomps q a a w := ⟨hv_mem, hwv_mem, add_sub_cancel v w⟩
  have hp3 : (w - v, v) ∈ sumDecomps q a a w := ⟨hwv_mem, hv_mem, sub_add_cancel w v⟩
  have hqw : q w ≠ 0 := fun hqw0 ↦
    hw0 <| (add_sub_cancel u w).symm.trans <|
      add_valueSet_inter_zero_eq_singleton_zero hq hdim ha u hu_mem (w - u) hwu_mem
        (by simpa [add_sub_cancel] using hqw0)
  rcases eq_or_eq_or_eq_of_mem_sumDecomps hq hdim ha hw0 hp1 hp2 hp3 with h12 | h13 | h23
  · exact absurd (Prod.mk.inj h12).1 huv_ne
  · have hw_eq : w = u + v := sub_eq_iff_eq_add.mp (Prod.mk.inj h13).1.symm
    have huv_mem : (u, v) ∈ sumDecomps q a a w := ⟨hu_mem, hv_mem, hw_eq.symm⟩
    have hvu_mem : (v, u) ∈ sumDecomps q a a w := swap_mem_sumDecomps huv_mem
    have hp_ne : (u, v) ≠ (v, u) := fun h ↦ huv_ne (Prod.mk.inj h).1
    have hli : LinearIndependent F ![u, v] := by
      by_contra hdep
      exact hp_ne ((sumDecomps_subsingleton_of_not_linearIndependent hq hdim ha hqw
        huv_mem hdep).2 (v, u) hvu_mem).symm
    have hset : sumDecomps q a a w = {(u, v), (v, u)} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ huv_mem) (fun h2 ↦ h2 ▸ hvu_mem)⟩
      rcases eq_or_eq_or_eq_of_mem_sumDecomps hq hdim ha hw0 hp huv_mem hvu_mem with
        rfl | rfl | heq
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd heq hp_ne
    refine ⟨hw_eq, hli, hset, hw0, ?_⟩
    rw [hset]
    exact Nat.card_eq_two_iff.mpr
      ⟨⟨(u, v), by simp⟩, ⟨(v, u), by simp⟩, fun h ↦ hp_ne (Subtype.ext_iff.mp h),
        Set.eq_univ_iff_forall.mpr fun ⟨x, hx⟩ ↦ by
          rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  · exfalso
    have hvv : w - v = v := (Prod.mk.inj h23).1.symm
    have hvv_mem : (v, v) ∈ sumDecomps q a a w := by simpa [hvv] using hp2
    have hdep_vv : ¬ LinearIndependent F ![v, v] := fun hli ↦
      one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, -1] (by simp) 0)
    have huniq :=
      (sumDecomps_subsingleton_of_not_linearIndependent hq hdim ha hqw hvv_mem hdep_vv).2
    exact huv_ne (Prod.mk.inj (huniq (u, w - u) hp1)).1
end Lemma312ab

/-! ### 3. Isotropic Vectors and Lemma 3.12(c)–(d): Exact Counts over Finite Fields -/

section IsotropicAndFiniteCounts

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
/-- Over any field `F`, when `a ≠ b`, every nonzero isotropic vector `w` (`w ≠ 0`, `q w = 0`) in a
`2`-dimensional polar-nondegenerate quadratic space has a unique decomposition in
`sumDecomps q a b w`, hence belongs to `uniqueSumSet q a b` and `valueSet q a + valueSet q b`. -/
theorem existsUnique_mem_sumDecomps_of_isotropic_of_ne {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F} (hab : a ≠ b)
    {w : V} (hw0 : w ≠ 0) (hqw : q w = 0) :
    (∃! p, p ∈ sumDecomps q a b w) ∧ w ∈ uniqueSumSet q a b ∧
      w ∈ valueSet q a + valueSet q b := by
  obtain ⟨z, hqz, hwz⟩ := exists_hyperbolicPair hq hw0 hqw
  have hli : LinearIndependent F ![w, z] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have h1 := congrArg (fun x ↦ QuadraticMap.polar q x z) hg
    have h2 := congrArg (fun x ↦ QuadraticMap.polar q w x) hg
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_right, hqw, hqz, hwz,
      smul_zero, add_zero, zero_add] at h1 h2
    intro i; fin_cases i <;> [simpa using h1; simpa using h2]
  let B : Module.Basis (Fin 2) F V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hB0 : B 0 = w := by simp [B]
  have hB1 : B 1 = z := by simp [B]
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  let u₀ : V := (a * (a - b)⁻¹) • w + (a - b) • z
  have hu₀_mem : (u₀, w - u₀) ∈ sumDecomps q a b w := by
    rw [mem_sumDecomps_iff_polar_eq]
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [u₀]
      rw [QuadraticMap.map_add (⇑q), q.map_smul, q.map_smul, hqw, hqz,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hwz]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
      exact inv_mul_cancel_right₀ hsub_ne a
    · dsimp only [u₀]
      rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hqw,
        QuadraticMap.polar_comm q z w, hwz]
      simp
  have hex : ∃! p, p ∈ sumDecomps q a b w := by
    refine ⟨(u₀, w - u₀), hu₀_mem, ?_⟩
    rintro ⟨u, v⟩ hp
    obtain ⟨rfl, hqu, hpol⟩ := mem_sumDecomps_iff_polar_eq.mp hp
    have hu_repr : u = B.equivFun u 0 • w + B.equivFun u 1 • z := by
      simpa [hB0, hB1] using basis_repr_two B u
    have hy : B.equivFun u 1 = a - b := by
      have hp' := hpol
      conv_lhs at hp' => rw [hu_repr]
      rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hqw,
        QuadraticMap.polar_comm q z w, hwz] at hp'
      simpa using hp'
    have hx : B.equivFun u 0 = a * (a - b)⁻¹ := by
      have hqu' := hqu
      conv_lhs at hqu' => rw [hu_repr]
      rw [hy, QuadraticMap.map_add (⇑q), q.map_smul, q.map_smul, hqw, hqz,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hwz] at hqu'
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at hqu'
      calc B.equivFun u 0 = (B.equivFun u 0 * (a - b)) * (a - b)⁻¹ :=
            (mul_inv_cancel_right₀ hsub_ne _).symm
        _ = a * (a - b)⁻¹ := by rw [hqu']
    have hu_eq : u = u₀ := by rw [hu_repr, hx, hy]
    simp [hu_eq]
  exact ⟨hex, ⟨hw0, hex⟩, mem_add_valueSet_iff_nonempty_sumDecomps.mpr ⟨_, hu₀_mem⟩⟩

/-- When `a = b ≠ 0`, no nonzero isotropic vector belongs to `valueSet q a + valueSet q a`. -/
theorem not_mem_add_valueSet_self_of_isotropic {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0)
    {w : V} (hw0 : w ≠ 0) (hqw : q w = 0) :
    w ∉ valueSet q a + valueSet q a := by
  intro hw
  rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
  exact hw0 (add_valueSet_inter_zero_eq_singleton_zero hq hdim ha u hu v hv hqw)

/-- **Lemma 3.12(c), first part (`main.tex:703`)**: under `q.Anisotropic ∨ a = b`,
if `w ∈ uniqueSumSet q a b` (`a ≠ 0`, `b : F`), then `IsSquare (a * b)`. -/
theorem isSquare_mul_of_mem_uniqueSumSet {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) (hcond : q.Anisotropic ∨ a = b) {w : V}
    (hw : w ∈ uniqueSumSet q a b) :
    IsSquare (a * b) := by
  rcases hw with ⟨hw0, p, hp, huniq⟩
  have hqw : q w ≠ 0 := fun hqw0 ↦ by
    rcases hcond with haniso | rfl
    · exact hw0 (haniso w hqw0)
    · exact not_mem_add_valueSet_self_of_isotropic hq hdim ha hw0 hqw0
        (mem_add_valueSet_iff_nonempty_sumDecomps.mpr ⟨p, hp⟩)
  have hdep := (mem_uniqueSumSet_iff_of_map_ne_zero hq hdim ha hqw hp).mp ⟨hw0, p, hp, huniq⟩
  exact (sumDecomps_subsingleton_of_not_linearIndependent hq hdim ha hqw hp hdep).1

section FiniteFieldCounts

omit [FiniteDimensional F V] in
/-- Common cardinality `k = |V_{q, a}|` (`a ≠ 0`) for a `2`-dimensional polar-nondegenerate
quadratic form `q` over a finite field `F`: `|F| + 1` when `q` is anisotropic and `|F| - 1` when
`q` is isotropic (`Lemma 3.12(c)`, `main.tex:706–707`). -/
@[nolint defsWithUnderscore]
noncomputable def binaryUnitCard (q : QuadraticForm F V) : ℕ := by
  classical exact if q.Anisotropic then Nat.card F + 1 else Nat.card F - 1

omit [FiniteDimensional F V] in
/-- Definitional unfolding of `binaryUnitCard`. -/
lemma binaryUnitCard_def (q : QuadraticForm F V) [Decidable q.Anisotropic] :
    binaryUnitCard q = if q.Anisotropic then Nat.card F + 1 else Nat.card F - 1 := by
  unfold binaryUnitCard; congr!

omit [FiniteDimensional F V] in
/-- For an anisotropic binary form `q`, `binaryUnitCard q = Nat.card F + 1`. -/
@[simp]
lemma binaryUnitCard_of_anisotropic {q : QuadraticForm F V} (haniso : q.Anisotropic) :
    binaryUnitCard q = Nat.card F + 1 := by
  classical simp [binaryUnitCard_def, haniso]

omit [FiniteDimensional F V] in
/-- For an isotropic binary form `q`, `binaryUnitCard q = Nat.card F - 1`. -/
@[simp]
lemma binaryUnitCard_of_not_anisotropic {q : QuadraticForm F V} (hiso : ¬ q.Anisotropic) :
    binaryUnitCard q = Nat.card F - 1 := by
  classical simp [binaryUnitCard_def, hiso]

variable [Finite F]

private lemma natCard_valueSet_binary_eq {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {c : F} (hc : c ≠ 0) :
    Nat.card (valueSet q c) = binaryUnitCard q := by
  by_cases haniso : q.Anisotropic
  · rw [binaryUnitCard_of_anisotropic haniso]
    exact (natCard_valueSet_anisotropic_dim_two hq haniso hdim).2 c hc
  · rw [binaryUnitCard_of_not_anisotropic haniso]
    have heq := (binary_dichotomy_and_isRound_of_finite hq hdim).1.resolve_left haniso
    rw [natCard_valueSet_eq_of_equivalent heq c]
    exact (natCard_valueSet_hyperbolicPlane₂ F).2 c hc

private lemma natCard_anisotropic_uniqueSumSet {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) (hk_def : k = binaryUnitCard q) :
    let S := {w : V | w ∈ uniqueSumSet q a b ∧ q w ≠ 0}
    (¬ IsSquare (a * b) → Nat.card S = 0) ∧
    (a = b → (2 : F) ≠ 0 → Nat.card S = k) ∧
    (a = b → (2 : F) = 0 → Nat.card S = 0) ∧
    (IsSquare (a * b) → a ≠ b → (2 : F) ≠ 0 → Nat.card S = 2 * k) ∧
    (a ≠ b → (2 : F) = 0 → Nat.card S = k) := by
  classical
  intro S
  have hk_eq : Nat.card (valueSet q a) = k :=
    (natCard_valueSet_binary_eq hq hdim ha).trans hk_def.symm
  cases nonempty_fintype F
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  let L := {lam : F // lam ^ 2 * a = b ∧ 1 + lam ≠ 0}
  have hmem_of_lam : ∀ (lam : L) (u : V), u ∈ valueSet q a →
      (u, lam.1 • u) ∈ sumDecomps q a b ((1 + lam.1) • u) ∧
        ¬ LinearIndependent F ![u, lam.1 • u] ∧
        q ((1 + lam.1) • u) ≠ 0 := fun lam u hu ↦ by
    have hqu : q u = a := hu
    refine ⟨⟨hu, ?_, by change u + lam.1 • u = _; rw [add_smul, one_smul]⟩,
      fun hli ↦ neg_ne_zero.mpr one_ne_zero
        (Fintype.linearIndependent_iff.mp hli ![lam.1, -1] (by simp) 1),
      by rw [q.map_smul, hqu, smul_eq_mul]; exact mul_ne_zero (mul_ne_zero lam.2.2 lam.2.2) ha⟩
    simp only [mem_valueSet, q.map_smul, hqu, smul_eq_mul, ← _root_.sq]
    exact lam.2.1
  have hcard_prod : Nat.card S = Nat.card L * k := by
    rw [Nat.card_eq_fintype_card (α := S), ← Set.toFinset_card,
      Nat.card_eq_fintype_card (α := L), ← Finset.card_univ,
      ← hk_eq, Nat.card_eq_fintype_card, ← Set.toFinset_card, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun (p : L × V) _ ↦ (1 + p.1.1) • p.2) ?_ ?_ ?_
    · intro ⟨lam, u⟩ hp
      obtain ⟨huv, hdep, hqw⟩ :=
        hmem_of_lam lam u (Set.mem_toFinset.mp (Finset.mem_product.mp hp).2)
      exact Set.mem_toFinset.mpr
        ⟨(mem_uniqueSumSet_iff_of_map_ne_zero hq hdim ha hqw huv).mpr hdep, hqw⟩
    · intro ⟨lam₁, u₁⟩ hp₁ ⟨lam₂, u₂⟩ hp₂ heq
      dsimp only at heq
      have hu₁ : u₁ ∈ valueSet q a := Set.mem_toFinset.mp (Finset.mem_product.mp hp₁).2
      have hu₂ : u₂ ∈ valueSet q a := Set.mem_toFinset.mp (Finset.mem_product.mp hp₂).2
      obtain ⟨huv₁, hdep₁, hqw₁⟩ := hmem_of_lam lam₁ u₁ hu₁
      obtain ⟨huv₂, _, _⟩ := hmem_of_lam lam₂ u₂ hu₂
      have hp_eq :=
        (sumDecomps_subsingleton_of_not_linearIndependent hq hdim ha hqw₁ huv₁ hdep₁).2
          (u₂, lam₂.1 • u₂) (heq ▸ huv₂)
      have hu_eq : u₁ = u₂ := (Prod.mk.inj hp_eq).1.symm
      subst hu_eq
      have hsmul : (lam₁.1 - lam₂.1) • u₁ = 0 := by
        rw [sub_smul, (Prod.mk.inj hp_eq).2, sub_self]
      have hu₁0 : u₁ ≠ 0 := fun h0 ↦ ha (by
        have hq1 : q u₁ = a := hu₁; rw [h0, map_zero] at hq1; exact hq1.symm)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hu₁0))) rfl
    · intro w hw
      rcases Set.mem_toFinset.mp hw with ⟨⟨hw0, ⟨u, v⟩, hp, huniq⟩, hqw⟩
      have hdep : ¬ LinearIndependent F ![u, v] :=
        (mem_uniqueSumSet_iff_of_map_ne_zero hq hdim ha hqw hp).mp ⟨hw0, (u, v), hp, huniq⟩
      have hqu : q u = a := hp.1
      have hqv : q v = b := hp.2.1
      have hu0 : u ≠ 0 := fun h0 ↦ ha (by rw [← hqu, h0, map_zero])
      obtain ⟨lam, hv_eq⟩ := exists_smul_of_not_linearIndependent hu0 hdep
      have hw_eq : (1 + lam) • u = w := by rw [add_smul, one_smul, ← hv_eq, hp.2.2]
      have hlam_sq : lam ^ 2 * a = b := by
        rw [hv_eq, q.map_smul, hqu, smul_eq_mul, ← _root_.sq] at hqv; exact hqv
      have h1lam : 1 + lam ≠ 0 := fun h0 ↦ hqw (by rw [← hw_eq, h0, zero_smul, map_zero])
      exact ⟨(⟨lam, hlam_sq, h1lam⟩, u),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mpr hp.1⟩, hw_eq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnsq
    rw [hcard_prod, Nat.card_eq_zero.mpr (Or.inl
      ⟨fun ⟨lam, hlam, _⟩ ↦ hnsq ⟨lam * a, by rw [← hlam]; ring⟩⟩), zero_mul]
  · intro hab h2
    subst hab; rw [hcard_prod]
    have hL1 : Nat.card L = 1 := Nat.card_eq_one_iff_exists.mpr ⟨⟨1, by simp,
      by simpa [one_add_one_eq_two] using h2⟩, fun ⟨lam, hlam, h1l⟩ ↦ Subtype.ext <| by
        rcases sq_eq_one_iff.mp (mul_right_cancel₀ ha (hlam.trans (one_mul a).symm)) with rfl | rfl
        · rfl
        · exact absurd (by ring : (1 : F) + -1 = 0) h1l⟩
    rw [hL1, one_mul]
  · intro hab h2
    subst hab; rw [hcard_prod]
    have hL0 : Nat.card L = 0 := Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨lam, hlam, h1l⟩ ↦ h1l <| by
      have h1 : lam ^ 2 = 1 := mul_right_cancel₀ ha (hlam.trans (one_mul a).symm)
      exact sq_eq_zero_iff.mp (by linear_combination h1 + (1 + lam) * h2)⟩
    rw [hL0, zero_mul]
  · rintro ⟨r, hr⟩ hab h2
    rw [hcard_prod]
    set lam₀ : F := r * a⁻¹
    have hlam₀_sq : lam₀ ^ 2 * a = b := by
      simp only [lam₀]
      calc (r * a⁻¹) ^ 2 * a = (r * r) * (a⁻¹ * a) * a⁻¹ := by ring
        _ = (a * b) * 1 * a⁻¹ := by rw [← hr, inv_mul_cancel₀ ha]
        _ = b := by rw [mul_one, mul_comm a b, mul_inv_cancel_right₀ ha]
    have hlam₀_ne0 : lam₀ ≠ 0 := fun h0 ↦
      hb (by rw [← hlam₀_sq, h0, zero_pow (by norm_num), zero_mul])
    have hlam₀_ne1 : 1 + lam₀ ≠ 0 := fun h0 ↦ hab <| by
      rw [eq_neg_of_add_eq_zero_right h0, neg_one_sq, one_mul] at hlam₀_sq; exact hlam₀_sq
    have hlam₀_neneg1 : 1 + (-lam₀) ≠ 0 := fun h0 ↦ hab <| by
      rw [(add_neg_eq_zero.mp h0).symm, one_pow, one_mul] at hlam₀_sq; exact hlam₀_sq
    have hne_neg : (⟨lam₀, hlam₀_sq, hlam₀_ne1⟩ : L) ≠
        ⟨-lam₀, by simpa using hlam₀_sq, hlam₀_neneg1⟩ := fun h ↦ by
      have hmul : (2 : F) * lam₀ = 0 := by linear_combination Subtype.ext_iff.mp h
      exact (mul_eq_zero.mp hmul).elim h2 hlam₀_ne0
    have hL2 : Nat.card L = 2 := Nat.card_eq_two_iff.mpr
      ⟨⟨lam₀, hlam₀_sq, hlam₀_ne1⟩, ⟨-lam₀, by simpa using hlam₀_sq, hlam₀_neneg1⟩, hne_neg,
        Set.eq_univ_iff_forall.mpr fun ⟨lam, hlam, _⟩ ↦ by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
              (mul_right_cancel₀ ha (hlam.trans hlam₀_sq.symm)) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl⟩
    rw [hL2]
  · intro hab h2
    have hchar2 : CharP F 2 :=
      ⟨fun n ↦ by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · simp [Nat.cast_mul, h2]
        · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, Nat.cast_one,
            zero_add]
          exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h ↦ by omega⟩⟩
    obtain ⟨m, _, hm⟩ := FiniteField.card F 2
    have hm1 : 1 ≤ (m : ℕ) := m.pos
    set lam₀ : F := (b * a⁻¹) ^ (2 ^ ((m : ℕ) - 1))
    have hlam₀_sq : lam₀ ^ 2 * a = b := by
      have hsq : lam₀ ^ 2 = b * a⁻¹ := by
        simp only [lam₀, ← pow_mul, mul_comm _ 2, ← pow_succ', Nat.sub_add_cancel hm1, ← hm,
          FiniteField.pow_card]
      rw [hsq, inv_mul_cancel_right₀ ha]
    have hlam₀_1 : 1 + lam₀ ≠ 0 := fun h0 ↦ hab <| by
      have hl : lam₀ = 1 := (CharTwo.add_eq_zero.mp h0).symm
      rw [hl, one_pow, one_mul] at hlam₀_sq; exact hlam₀_sq
    rw [hcard_prod]
    have hL1 : Nat.card L = 1 := Nat.card_eq_one_iff_exists.mpr
      ⟨⟨lam₀, hlam₀_sq, hlam₀_1⟩, fun ⟨lam, hlam, _⟩ ↦ Subtype.ext <| by
        change lam = lam₀
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (mul_right_cancel₀ ha (hlam.trans hlam₀_sq.symm)) with rfl | hneg
        · rfl
        · rw [hneg, CharTwo.neg_eq]⟩
    rw [hL1, one_mul]

/-- **Lemma 3.12(c) (`main.tex:703–715`, Table 3)**: under `q.Anisotropic ∨ a = b`, for
`a ≠ 0` and `b ≠ 0` over a finite field `F` with `k = binaryUnitCard q` (`|F| + 1` if anisotropic,
`|F| - 1` if isotropic), `Nat.card (uniqueSumSet q a b)` matches Table 3. -/
theorem natCard_uniqueSumSet_of_anisotropic_or_eq {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcond : q.Anisotropic ∨ a = b) :
    let k := binaryUnitCard q
    (¬ IsSquare (a * b) → Nat.card (uniqueSumSet q a b) = 0) ∧
    (a = b → (2 : F) ≠ 0 → Nat.card (uniqueSumSet q a b) = k) ∧
    (a = b → (2 : F) = 0 → Nat.card (uniqueSumSet q a b) = 0) ∧
    (IsSquare (a * b) → a ≠ b → (2 : F) ≠ 0 → Nat.card (uniqueSumSet q a b) = 2 * k) ∧
    (a ≠ b → (2 : F) = 0 → Nat.card (uniqueSumSet q a b) = k) := by
  intro k
  have hset_eq : uniqueSumSet q a b = {w : V | w ∈ uniqueSumSet q a b ∧ q w ≠ 0} := by
    ext w
    refine ⟨fun hw ↦ ⟨hw, fun hqw0 ↦ ?_⟩, fun h ↦ h.1⟩
    rcases hcond with haniso | rfl
    · exact hw.1 (haniso w hqw0)
    · rcases hw.2 with ⟨p, hp, _⟩
      exact not_mem_add_valueSet_self_of_isotropic hq hdim ha hw.1 hqw0
        (mem_add_valueSet_iff_nonempty_sumDecomps.mpr ⟨p, hp⟩)
  rw [hset_eq]
  exact natCard_anisotropic_uniqueSumSet hq hdim ha hb k rfl

/-- **Lemma 3.12(c) (`main.tex:703–715`, repaired isotropic `a ≠ b` counts)**: over a
finite field `F`, when `¬ q.Anisotropic` (`q ≅ ℍ`) and `a ≠ b` (`a ≠ 0`, `b ≠ 0`), with
`k = |F| - 1`, the `2 * k` nonzero isotropic vectors combine with the anisotropic unique sums to
give `2 * k` (`¬ IsSquare (a * b)`), `4 * k` (`IsSquare (a * b)`, `char ≠ 2`), and `3 * k`
(`char = 2`). -/
theorem natCard_uniqueSumSet_of_not_anisotropic_of_ne {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (hiso : ¬ q.Anisotropic)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    let k := Nat.card F - 1
    (¬ IsSquare (a * b) → Nat.card (uniqueSumSet q a b) = 2 * k) ∧
    (IsSquare (a * b) → (2 : F) ≠ 0 → Nat.card (uniqueSumSet q a b) = 4 * k) ∧
    ((2 : F) = 0 → Nat.card (uniqueSumSet q a b) = 3 * k) := by
  classical
  intro k
  obtain ⟨h_nsq, _, _, h_sq2, h_c2⟩ :=
    natCard_anisotropic_uniqueSumSet hq hdim ha hb k (by simp [hiso, k])
  cases nonempty_fintype F
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hiso_card : Nat.card {w : V | w ∈ uniqueSumSet q a b ∧ q w = 0} = 2 * k := by
    have hset : {w : V | w ∈ uniqueSumSet q a b ∧ q w = 0} = {w : V | w ≠ 0 ∧ q w = 0} := by
      ext w
      exact ⟨fun ⟨hw, hqw⟩ ↦ ⟨hw.1, hqw⟩,
        fun ⟨hw0, hqw⟩ ↦ ⟨(existsUnique_mem_sumDecomps_of_isotropic_of_ne hq hdim hab hw0 hqw).2.1,
          hqw⟩⟩
    rw [hset]
    have heq := (binary_dichotomy_and_isRound_of_finite hq hdim).1.resolve_left hiso
    have hv0 : Nat.card (valueSet q 0) = 2 * Nat.card F - 1 := by
      rw [natCard_valueSet_eq_of_equivalent heq 0]
      exact (natCard_valueSet_hyperbolicPlane₂ F).1
    have hins : valueSet q 0 = insert (0 : V) {w : V | w ≠ 0 ∧ q w = 0} := by
      ext w; by_cases hw0 : w = 0 <;> simp [hw0]
    have hcard_ins : Nat.card (valueSet q 0) = Nat.card {w : V | w ≠ 0 ∧ q w = 0} + 1 := by
      rw [hins, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp)]
    have hf2 : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    dsimp only [k]; omega
  have hsum : Nat.card (uniqueSumSet q a b) =
      Nat.card {w : V | w ∈ uniqueSumSet q a b ∧ q w = 0} +
        Nat.card {w : V | w ∈ uniqueSumSet q a b ∧ q w ≠ 0} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun w : V ↦ w ∈ uniqueSumSet q a b) (fun w : V ↦ q w = 0)]
    congr 1 <;> (congr 1; ext w; simp [and_assoc])
  rw [hsum, hiso_card]
  exact ⟨fun h ↦ by rw [h_nsq h]; omega, fun h1 h2 ↦ by rw [h_sq2 h1 hab h2]; omega,
    fun h2 ↦ by rw [h_c2 hab h2]; omega⟩

private lemma sumDecomps_fiber_partition {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) (hk_def : k = binaryUnitCard q) :
    (a = b →
      k ^ 2 = k + Nat.card (uniqueSumSet q a b) + 2 * Nat.card (twoSumSet q a b) ∧
        Nat.card (valueSet q a + valueSet q b) =
          1 + Nat.card (uniqueSumSet q a b) + Nat.card (twoSumSet q a b)) ∧
    (a ≠ b →
      k ^ 2 = Nat.card (uniqueSumSet q a b) + 2 * Nat.card (twoSumSet q a b) ∧
        Nat.card (valueSet q a + valueSet q b) =
          Nat.card (uniqueSumSet q a b) + Nat.card (twoSumSet q a b)) := by
  classical
  have hka : Nat.card (valueSet q a) = k :=
    (natCard_valueSet_binary_eq hq hdim ha).trans hk_def.symm
  have hkb : Nat.card (valueSet q b) = k :=
    (natCard_valueSet_binary_eq hq hdim hb).trans hk_def.symm
  cases nonempty_fintype F
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hf2 : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hk_pos : 1 ≤ k := by
    by_cases haniso : q.Anisotropic <;> simp only [hk_def, haniso, not_false_eq_true,
      binaryUnitCard_of_anisotropic, binaryUnitCard_of_not_anisotropic] <;> omega
  let dom : Finset (V × V) := (valueSet q a).toFinset ×ˢ (valueSet q b).toFinset
  have hdom_card : dom.card = k ^ 2 := by
    rw [Finset.card_product, Set.toFinset_card, Set.toFinset_card,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hka, hkb, _root_.sq]
  let fsum : V → ℕ := fun w ↦ Nat.card (sumDecomps q a b w)
  have hfib_sum : ∑ w : V, fsum w = k ^ 2 := by
    rw [← hdom_card, Finset.card_eq_sum_card_fiberwise (s := dom) (t := (Finset.univ : Finset V))
      (f := fun p : V × V ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [fsum, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext ⟨u, v⟩; simp [dom, and_assoc]
  have h1_iff : ∀ w : V, w ≠ 0 → (w ∈ uniqueSumSet q a b ↔ fsum w = 1) := fun w hw0 ↦ by
    rw [mem_uniqueSumSet, and_iff_right hw0]
    simp only [fsum, Nat.card_eq_one_iff_exists]
    exact ⟨fun ⟨p, ⟨hp, huniq⟩⟩ ↦ ⟨⟨p, hp⟩, fun ⟨p', hp'⟩ ↦ Subtype.ext (huniq p' hp')⟩,
      fun ⟨⟨p, hp⟩, hsub⟩ ↦ ⟨p, hp, fun p' hp' ↦ congrArg Subtype.val (hsub ⟨p', hp'⟩)⟩⟩
  have h2_iff : ∀ w : V, w ≠ 0 → (w ∈ twoSumSet q a b ↔ fsum w = 2) :=
    fun w hw0 ↦ by simp [mem_twoSumSet, hw0, fsum]
  have hcases_w : ∀ w : V, w ≠ 0 →
      (w ∉ valueSet q a + valueSet q b ∧ fsum w = 0) ∨
      (w ∈ valueSet q a + valueSet q b ∧ w ∈ uniqueSumSet q a b ∧ fsum w = 1) ∨
      (w ∈ valueSet q a + valueSet q b ∧ w ∈ twoSumSet q a b ∧ fsum w = 2) := fun w hw0 ↦ by
    have hle2 : fsum w ≤ 2 := (finite_and_natCard_sumDecomps_le_two hq hdim ha b hw0).2.1
    rcases (show fsum w = 0 ∨ fsum w = 1 ∨ fsum w = 2 by omega) with h0 | h1 | h2
    · refine Or.inl ⟨fun hmem ↦ ?_, h0⟩
      obtain ⟨p, hp⟩ := mem_add_valueSet_iff_nonempty_sumDecomps.mp hmem
      have : Nonempty (sumDecomps q a b w) := ⟨p, hp⟩
      have hpos : 0 < fsum w := Nat.card_pos
      omega
    · have hu : w ∈ uniqueSumSet q a b := (h1_iff w hw0).mpr h1
      rcases hu.2 with ⟨p, hp, _⟩
      exact Or.inr (Or.inl ⟨mem_add_valueSet_iff_nonempty_sumDecomps.mpr ⟨p, hp⟩, hu, h1⟩)
    · have ht : w ∈ twoSumSet q a b := (h2_iff w hw0).mpr h2
      have hne : (sumDecomps q a b w).Nonempty := by
        by_contra hemp
        have h0 : fsum w = 0 := Nat.card_eq_zero.mpr <| Or.inl
          ⟨fun ⟨p, hp⟩ ↦ hemp ⟨p, hp⟩⟩
        omega
      exact Or.inr (Or.inr ⟨mem_add_valueSet_iff_nonempty_sumDecomps.mpr hne, ht, h2⟩)
  let Uf : Finset V := (uniqueSumSet q a b).toFinset
  let Tf : Finset V := (twoSumSet q a b).toFinset
  let Sf : Finset V := (valueSet q a + valueSet q b).toFinset
  have hUf_card : Uf.card = Nat.card (uniqueSumSet q a b) :=
    (Set.toFinset_card _).trans Nat.card_eq_fintype_card.symm
  have hTf_card : Tf.card = Nat.card (twoSumSet q a b) :=
    (Set.toFinset_card _).trans Nat.card_eq_fintype_card.symm
  have hSf_card : Sf.card = Nat.card (valueSet q a + valueSet q b) :=
    (Set.toFinset_card _).trans Nat.card_eq_fintype_card.symm
  have hdisj_UT : Disjoint Uf Tf := Finset.disjoint_left.mpr fun w hwU hwT ↦ by
    have hU' : w ∈ uniqueSumSet q a b := Set.mem_toFinset.mp hwU
    have hT' : w ∈ twoSumSet q a b := Set.mem_toFinset.mp hwT
    have h1 := (h1_iff w hU'.1).mp hU'
    have h2 := (h2_iff w hT'.1).mp hT'
    omega
  have hSf_erase : Sf.erase 0 = Uf ∪ Tf := by
    ext w
    rw [Finset.mem_erase, Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset, Set.mem_toFinset]
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨fun h ↦ absurd rfl h.1,
        fun h ↦ h.elim (fun hu ↦ absurd rfl hu.1) (fun ht ↦ absurd rfl ht.1)⟩
    · refine ⟨fun ⟨_, hs⟩ ↦ ?_, fun h ↦ ⟨hw0, ?_⟩⟩
      · rcases hcases_w w hw0 with ⟨hn, _⟩ | ⟨_, hu, _⟩ | ⟨_, ht, _⟩
        · exact absurd hs hn
        · exact Or.inl hu
        · exact Or.inr ht
      · rcases hcases_w w hw0 with ⟨_, h0⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩
        · exact h.elim (fun hu ↦ absurd ((h1_iff w hw0).mp hu) (by omega))
            (fun ht ↦ absurd ((h2_iff w hw0).mp ht) (by omega))
        · exact hs
        · exact hs
  have htot_eq : fsum 0 + (Nat.card (uniqueSumSet q a b) + 2 * Nat.card (twoSumSet q a b)) =
      k ^ 2 := by
    have hsub_UT : Uf ∪ Tf ⊆ Finset.univ.erase (0 : V) := fun w hw ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hSf_erase ▸ hw)).1, Finset.mem_univ _⟩
    have hsum_nz : ∑ w ∈ Finset.univ.erase (0 : V), fsum w =
        Nat.card (uniqueSumSet q a b) + 2 * Nat.card (twoSumSet q a b) := by
      rw [← Finset.sum_subset hsub_UT, Finset.sum_union hdisj_UT]
      · have hU1 : ∑ w ∈ Uf, fsum w = Uf.card := by
          rw [Finset.sum_congr rfl fun w hw ↦ by
            have hw' : w ∈ uniqueSumSet q a b := Set.mem_toFinset.mp hw
            exact (h1_iff w hw'.1).mp hw', Finset.sum_const, smul_eq_mul, mul_one]
        have hT2 : ∑ w ∈ Tf, fsum w = 2 * Tf.card := by
          rw [Finset.sum_congr rfl fun w hw ↦ by
            have hw' : w ∈ twoSumSet q a b := Set.mem_toFinset.mp hw
            exact (h2_iff w hw'.1).mp hw', Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hU1, hT2, hUf_card, hTf_card]
      · intro w hw hnot
        rcases hcases_w w (Finset.mem_erase.mp hw).1 with ⟨_, h0⟩ | ⟨_, hwU, _⟩ | ⟨_, hwT, _⟩
        · exact h0
        · exact absurd (Finset.mem_union_left _ (Set.mem_toFinset.mpr hwU)) hnot
        · exact absurd (Finset.mem_union_right _ (Set.mem_toFinset.mpr hwT)) hnot
    rw [← hsum_nz, Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V)), hfib_sum]
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · subst hab
    have hf0 : fsum 0 = k := by
      rw [← hka]
      exact Nat.card_congr
        { toFun := fun p ↦ ⟨p.1.1, p.2.1⟩
          invFun := fun u ↦ ⟨(u.1, -u.1), u.2, neg_mem_valueSet u.2, add_neg_cancel u.1⟩
          left_inv := fun ⟨⟨u, v⟩, _, _, huv⟩ ↦
            Subtype.ext (Prod.ext rfl (eq_neg_of_add_eq_zero_right huv).symm)
          right_inv := fun _ ↦ Subtype.ext rfl }
    have h0_in : (0 : V) ∈ Sf := by
      obtain ⟨u, hu⟩ := (Nat.card_pos_iff.mp (hka ▸ hk_pos)).1
      exact Set.mem_toFinset.mpr
        (Set.mem_add.mpr ⟨u, hu, -u, neg_mem_valueSet hu, add_neg_cancel u⟩)
    have hcard_S : Sf.card = 1 + Uf.card + Tf.card := by
      have h1 := Finset.card_erase_add_one h0_in
      rw [hSf_erase, Finset.card_union_of_disjoint hdisj_UT] at h1
      omega
    rw [hf0] at htot_eq
    rw [hSf_card, hUf_card, hTf_card] at hcard_S
    exact ⟨by omega, hcard_S⟩
  · have h0_not : (0 : V) ∉ valueSet q a + valueSet q b := by
      rintro ⟨u, hu, v, hv, huv⟩
      have hqb : q v = b := hv
      have hqa : q u = a := hu
      rw [eq_neg_of_add_eq_zero_right huv, QuadraticMap.map_neg, hqa] at hqb
      exact hab hqb
    have hf0 : fsum 0 = 0 := Nat.card_eq_zero.mpr <| Or.inl
      ⟨fun ⟨p, hp⟩ ↦ h0_not (mem_add_valueSet_iff_nonempty_sumDecomps.mpr ⟨p, hp⟩)⟩
    have h0_not_Sf : (0 : V) ∉ Sf := fun h ↦ h0_not (Set.mem_toFinset.mp h)
    have hcard_S : Sf.card = Uf.card + Tf.card := by
      rw [← Finset.erase_eq_of_notMem h0_not_Sf, hSf_erase, Finset.card_union_of_disjoint hdisj_UT]
    rw [hf0, zero_add] at htot_eq
    rw [hSf_card, hUf_card, hTf_card] at hcard_S
    exact ⟨htot_eq.symm, hcard_S⟩

/-- Cardinality of `twoSumSet q a a` for a `2`-dimensional polar-nondegenerate quadratic form `q`
over a finite field `F` (`a ≠ 0`), giving `k² / 2 - k` in `char(F) ≠ 2` and `k * (k - 1) / 2` in
`char(F) = 2` (Eq. (6), `main.tex:1197–1199`). -/
theorem natCard_twoSumSet_self {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) :
    let k := binaryUnitCard q
    ((2 : F) ≠ 0 → 2 ∣ k ^ 2 ∧ k ≤ k ^ 2 / 2 ∧
      Nat.card (twoSumSet q a a) = k ^ 2 / 2 - k) ∧
    ((2 : F) = 0 → Nat.card (twoSumSet q a a) = k * (k - 1) / 2) := by
  intro k
  obtain ⟨hk_eq, _⟩ := (sumDecomps_fiber_partition hq hdim ha ha k rfl).1 rfl
  obtain ⟨_, hu_ne2, hu_eq2, _, _⟩ :=
    natCard_uniqueSumSet_of_anisotropic_or_eq hq hdim ha ha (Or.inr rfl)
  change (a = a → (2 : F) ≠ 0 → Nat.card (uniqueSumSet q a a) = k) at hu_ne2
  change (a = a → (2 : F) = 0 → Nat.card (uniqueSumSet q a a) = 0) at hu_eq2
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hu_ne2 rfl h2] at hk_eq
    exact ⟨⟨k + Nat.card (twoSumSet q a a), by omega⟩, by omega, by omega⟩
  · rw [hu_eq2 rfl h2, add_zero] at hk_eq
    have hmul : k * (k - 1) = k ^ 2 - k := by
      rcases k with _ | m
      · simp
      · rw [Nat.add_sub_cancel, _root_.sq, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    rw [hmul]; omega

/-- **Lemma 3.12(d) (`main.tex:716–731`, Table 4)**: under `q.Anisotropic ∨ a = b`, for
`a ≠ 0` and `b ≠ 0` over a finite field `F` with `k = binaryUnitCard q` (`|F| + 1` if anisotropic,
`|F| - 1` if isotropic), `Nat.card (valueSet q a + valueSet q b)` matches Table 4. -/
theorem natCard_add_valueSet_of_anisotropic_or_eq {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcond : q.Anisotropic ∨ a = b) :
    let k := binaryUnitCard q
    (¬ IsSquare (a * b) → 2 ∣ k ^ 2 ∧
      Nat.card (valueSet q a + valueSet q b) = k ^ 2 / 2) ∧
    (a = b → (2 : F) ≠ 0 → 2 ∣ k ^ 2 ∧
      Nat.card (valueSet q a + valueSet q b) = k ^ 2 / 2 + 1) ∧
    (a = b → (2 : F) = 0 →
      Nat.card (valueSet q a + valueSet q b) = k * (k - 1) / 2 + 1) ∧
    (IsSquare (a * b) → a ≠ b → (2 : F) ≠ 0 →
      Nat.card (valueSet q a + valueSet q b) = k * (k + 2) / 2) ∧
    (a ≠ b → (2 : F) = 0 →
      Nat.card (valueSet q a + valueSet q b) = k * (k + 1) / 2) := by
  intro k
  obtain ⟨hpart_eq, hpart_ne⟩ := sumDecomps_fiber_partition hq hdim ha hb k rfl
  obtain ⟨hu_nsq, hu_eq_ne2, hu_eq_2, hu_ne_ne2, hu_ne_2⟩ :=
    natCard_uniqueSumSet_of_anisotropic_or_eq hq hdim ha hb hcond
  change (a = b → (2 : F) ≠ 0 → Nat.card (uniqueSumSet q a b) = k) at hu_eq_ne2
  change (IsSquare (a * b) → a ≠ b → (2 : F) ≠ 0 →
    Nat.card (uniqueSumSet q a b) = 2 * k) at hu_ne_ne2
  change (a ≠ b → (2 : F) = 0 → Nat.card (uniqueSumSet q a b) = k) at hu_ne_2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnsq
    obtain ⟨hk, hcard⟩ := hpart_ne (fun h ↦ hnsq ⟨a, by rw [h]⟩)
    rw [hu_nsq hnsq, zero_add] at hk hcard
    exact ⟨⟨Nat.card (twoSumSet q a b), hk⟩, by omega⟩
  · intro hab h2
    obtain ⟨hk, hcard⟩ := hpart_eq hab
    rw [hu_eq_ne2 hab h2] at hk hcard
    exact ⟨⟨k + Nat.card (twoSumSet q a b), by omega⟩, by omega⟩
  · intro hab h2
    obtain ⟨hk, hcard⟩ := hpart_eq hab
    rw [hu_eq_2 hab h2, add_zero] at hk hcard
    have hmul : k * (k - 1) = k ^ 2 - k := by
      rcases k with _ | m
      · simp
      · rw [Nat.add_sub_cancel, _root_.sq, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    rw [hmul]; omega
  · intro hsq hab h2
    obtain ⟨hk, hcard⟩ := hpart_ne hab
    rw [hu_ne_ne2 hsq hab h2] at hk hcard
    have hmul : k * (k + 2) = k ^ 2 + 2 * k := by ring
    rw [hmul]; omega
  · intro hab h2
    obtain ⟨hk, hcard⟩ := hpart_ne hab
    rw [hu_ne_2 hab h2] at hk hcard
    have hmul : k * (k + 1) = k ^ 2 + k := by ring
    rw [hmul]; omega

/-- **Lemma 3.12(d) (`main.tex:716–731`, repaired isotropic `a ≠ b` counts)**: over a
finite field `F`, when `¬ q.Anisotropic` (`q ≅ ℍ`) and `a ≠ b` (`a ≠ 0`, `b ≠ 0`), with
`k = |F| - 1`, `Nat.card (valueSet q a + valueSet q b)` equals `k * (k + 2) / 2`
(`¬ IsSquare (a * b)`), `k * (k + 4) / 2` (`IsSquare (a * b)`, `char ≠ 2`), and
`k * (k + 3) / 2` (`char = 2`). -/
theorem natCard_add_valueSet_of_not_anisotropic_of_ne {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (hiso : ¬ q.Anisotropic)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    let k := Nat.card F - 1
    (¬ IsSquare (a * b) → Nat.card (valueSet q a + valueSet q b) = k * (k + 2) / 2) ∧
    (IsSquare (a * b) → (2 : F) ≠ 0 →
      Nat.card (valueSet q a + valueSet q b) = k * (k + 4) / 2) ∧
    ((2 : F) = 0 → Nat.card (valueSet q a + valueSet q b) = k * (k + 3) / 2) := by
  intro k
  obtain ⟨_, hpart_ne⟩ := sumDecomps_fiber_partition hq hdim ha hb k (by simp [hiso, k])
  obtain ⟨hk, hcard⟩ := hpart_ne hab
  obtain ⟨hu_nsq, hu_sq, hu_2⟩ :=
    natCard_uniqueSumSet_of_not_anisotropic_of_ne hq hdim hiso ha hb hab
  change (¬ IsSquare (a * b) → Nat.card (uniqueSumSet q a b) = 2 * k) at hu_nsq
  change (IsSquare (a * b) → (2 : F) ≠ 0 → Nat.card (uniqueSumSet q a b) = 4 * k) at hu_sq
  change ((2 : F) = 0 → Nat.card (uniqueSumSet q a b) = 3 * k) at hu_2
  refine ⟨fun hnsq ↦ ?_, fun hsq h2 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hu_nsq hnsq] at hk hcard; rw [show k * (k + 2) = k ^ 2 + 2 * k by ring]; omega
  · rw [hu_sq hsq h2] at hk hcard; rw [show k * (k + 4) = k ^ 2 + 4 * k by ring]; omega
  · rw [hu_2 h2] at hk hcard; rw [show k * (k + 3) = k ^ 2 + 3 * k by ring]; omega
end FiniteFieldCounts
end IsotropicAndFiniteCounts

/-! ### 4. Proposition 3.13: Values Represented on `V_1 + V_1` over Arbitrary Fields -/

section Proposition313

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma discr_formClass_orthogonal_basis_two [Invertible (2 : F)]
    {q : QuadraticForm F V} (hreg : q.Nondegenerate) (hdim : Module.finrank F V = 2)
    {e₁ e₂ : V} {c₁ c₂ : F} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : q e₁ = c₁) (he₂ : q e₂ = c₂) (horth : QuadraticMap.polar q e₁ e₂ = 0) :
    TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
      TauCeti.squareClass (Units.mk0 c₁ hc₁ * Units.mk0 c₂ hc₂) := by
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  have hli : LinearIndependent F ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have h1 := congrArg (fun z ↦ QuadraticMap.polar q z e₁) hg
    have h2 := congrArg (fun z ↦ QuadraticMap.polar q z e₂) hg
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_self, QuadraticMap.polar_zero_left, QuadraticMap.polar_comm q e₂ e₁,
      horth, he₁, he₂, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero,
      zero_add] at h1 h2
    intro i; fin_cases i
    · exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero h2ne hc₁)
    · exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero h2ne hc₂)
  let B : Module.Basis (Fin 2) F V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hB0 : B 0 = e₁ := by simp [B]
  have hB1 : B 1 = e₂ := by simp [B]
  let w : Fin 2 → Fˣ := ![Units.mk0 c₁ hc₁, Units.mk0 c₂ hc₂]
  have heq : q.Equivalent (QuadraticMap.weightedSumSquares F (fun i ↦ (w i : F))) :=
    ⟨{ toLinearEquiv := B.equivFun
       map_app' := fun x ↦ by
         have hx : x = B.equivFun x 0 • e₁ + B.equivFun x 1 • e₂ := by
           simpa [hB0, hB1] using basis_repr_two B x
         change QuadraticMap.weightedSumSquares F (fun i ↦ (w i : F)) (B.equivFun x) = q x
         conv_rhs => rw [hx]
         rw [QuadraticMap.map_add (⇑q), q.map_smul, q.map_smul, he₁, he₂,
           QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, horth]
         simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, w,
           Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0, smul_eq_mul, mul_zero,
           add_zero]
         ring }⟩
  have hnd_w : (QuadraticMap.weightedSumSquares F (fun i ↦ (w i : F))).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp
      (isNondegeneratePolar_weightedSumSquares_two (mul_ne_zero h2ne hc₁) (mul_ne_zero h2ne hc₂))
  rw [(TauCeti.formClass_eq_iff q hreg _ hnd_w).mpr heq,
    TauCeti.discr_formClass_weightedSumSquares w hnd_w, Fin.prod_univ_two]
  rfl

/-- **Proposition 3.13 (`main.tex:798–804`, `char(F) ≠ 2`)**: over any field `F` with `2`
invertible, if `q` is a `2`-dimensional polar-nondegenerate quadratic form representing `1` and
`a ≠ 0`, then `∃ w ∈ V_1 + V_1, q w = a` if and only if `d * (4 * a - a ^ 2)` is a square in `F`
for every unit representative `d : Fˣ` of `det(q)`. -/
theorem exists_mem_add_valueSet_one_eq_iff_isSquare [Invertible (2 : F)]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2)
    (hrep1 : ∃ u : V, q u = 1) {a : F} (ha : a ≠ 0) :
    (∃ w ∈ valueSet q 1 + valueSet q 1, q w = a) ↔
      ∀ d : Fˣ,
        TauCeti.RegularFormClass.discr
            (TauCeti.formClass q (isNondegeneratePolar_iff_nondegenerate.mp hq)) =
          TauCeti.squareClass d →
        IsSquare ((d : F) * (4 * a - a ^ 2)) := by
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  set half : F := (2 : F)⁻¹
  have h2half : 2 * half = 1 := mul_inv_cancel₀ h2ne
  have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
  by_cases ha4 : a = 4
  · subst ha4
    obtain ⟨u₀, hu₀⟩ := hrep1
    refine ⟨fun _ _ _ ↦ ?_, fun _ ↦ ⟨u₀ + u₀, Set.mem_add.mpr ⟨u₀, hu₀, u₀, hu₀, rfl⟩, ?_⟩⟩
    · have hz : (4 : F) * 4 - 4 ^ 2 = 0 := by ring
      rw [hz, mul_zero]; exact IsSquare.zero
    · rw [(two_smul F u₀).symm, q.map_smul, hu₀, smul_eq_mul]; norm_num
  · have h4a_ne : 4 * a - a ^ 2 ≠ 0 := by
      have hfac : 4 * a - a ^ 2 = a * (4 - a) := by ring
      rw [hfac]; exact mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm ha4))
    constructor
    · rintro ⟨w, hw, hqw⟩ d hd
      rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
      simp only [mem_valueSet] at hu hv
      have hpol_uv : QuadraticMap.polar q u v = a - 2 := by
        have h := QuadraticMap.map_add (⇑q) u v
        rw [hqw, hu, hv] at h; linear_combination -h
      set e₂ : V := v - ((a - 2) * half) • u
      have horth : QuadraticMap.polar q u e₂ = 0 := by
        dsimp only [e₂]
        rw [sub_eq_add_neg, QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
          QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hu, hpol_uv, nsmul_eq_mul,
          Nat.cast_ofNat, smul_eq_mul]
        linear_combination -(a - 2) * h2half
      have hqe₂ : q e₂ = (4 * a - a ^ 2) * half ^ 2 := by
        dsimp only [e₂]
        rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
          q.map_smul, hu, hv, QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_comm q v u, hpol_uv, smul_eq_mul]
        linear_combination ((2 * half - 1) + (a ^ 2 - 4 * a) * half) * h2half
      have hqe₂_ne : (4 * a - a ^ 2) * half ^ 2 ≠ 0 :=
        mul_ne_zero h4a_ne (pow_ne_zero 2 (inv_ne_zero h2ne))
      rw [discr_formClass_orthogonal_basis_two hreg hdim one_ne_zero hqe₂_ne hu hqe₂ horth] at hd
      have hsq_u : IsSquare ((Units.mk0 (1 : F) one_ne_zero *
          Units.mk0 ((4 * a - a ^ 2) * half ^ 2) hqe₂_ne : Fˣ) * d) := by
        rwa [← TauCeti.squareClass_eq_iff_isSquare_mul]
      rcases hsq_u with ⟨s, hs⟩
      refine ⟨(s : F) * 2, ?_⟩
      have hs_val : (1 : F) * ((4 * a - a ^ 2) * half ^ 2) * (d : F) = (s : F) * (s : F) := by
        simpa [Units.val_mul] using congrArg Units.val hs
      calc (d : F) * (4 * a - a ^ 2)
          = (1 : F) * ((4 * a - a ^ 2) * half ^ 2) * (d : F) * 4 := by
              linear_combination -((d : F) * (4 * a - a ^ 2) * (2 * half + 1)) * h2half
        _ = (s : F) * (s : F) * 4 := by rw [hs_val]
        _ = (s : F) * 2 * ((s : F) * 2) := by ring
    · intro hsq_all
      obtain ⟨u₀, hu₀⟩ := hrep1
      let W := Submodule.span F ({u₀} : Set V)
      have hW_nd : IsNondegeneratePolar (q.restrict W) := by
        rw [isNondegeneratePolar_iff]
        intro z hz
        rcases Submodule.mem_span_singleton.mp z.2 with ⟨t, ht⟩
        have hzu : QuadraticMap.polar q z.1 u₀ = 0 :=
          hz ⟨u₀, Submodule.mem_span_singleton_self u₀⟩
        rw [← ht, QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hu₀, nsmul_eq_mul,
          Nat.cast_ofNat, mul_one, smul_eq_mul] at hzu
        exact Subtype.ext (by simp [← ht, (mul_eq_zero.mp hzu).resolve_right h2ne])
      let P := LinearMap.BilinForm.orthogonal q.polarBilin W
      have hcompl := isCompl_orthogonal_of_nondegeneratePolar_restrict hW_nd
      have hP_pos : 0 < Module.finrank F P := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq W P
        rw [hcompl.codisjoint.eq_top, finrank_top, hcompl.disjoint.eq_bot, finrank_bot,
          add_zero, hdim] at hsum
        have hW_le : Module.finrank F W ≤ 1 := finrank_span_le_card _
        omega
      obtain ⟨⟨z₀, hz₀P⟩, hz₀_ne⟩ := @exists_ne P (Module.nontrivial_of_finrank_pos hP_pos) 0
      have hz₀0 : z₀ ≠ 0 := fun h0 ↦ hz₀_ne (Subtype.ext h0)
      have horth : QuadraticMap.polar q u₀ z₀ = 0 :=
        hz₀P u₀ (Submodule.mem_span_singleton_self u₀)
      have hqz₀ : q z₀ ≠ 0 := fun hqz₀0 ↦ by
        have hli_uz : LinearIndependent F ![u₀, z₀] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have h1 := congrArg (fun x ↦ QuadraticMap.polar q x u₀) hg
          simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_self, QuadraticMap.polar_zero_left, QuadraticMap.polar_comm q z₀ u₀,
            horth, hu₀, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_one, mul_zero,
            add_zero] at h1
          have hg0 : g 0 = 0 := (mul_eq_zero.mp h1).resolve_right h2ne
          rw [hg0, zero_smul, zero_add] at hg
          have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hz₀0
          intro i; fin_cases i <;> assumption
        exact hz₀0 (eq_zero_of_polar_pair_zero hq hdim hli_uz
          (by rw [QuadraticMap.polar_comm, horth])
          (by rw [QuadraticMap.polar_self, hqz₀0, smul_zero]))
      set c := q z₀
      have hdiscr := discr_formClass_orthogonal_basis_two hreg hdim one_ne_zero hqz₀
        hu₀ rfl horth
      rcases (show IsSquare (c * (4 * a - a ^ 2)) from by
          simpa [c] using hsq_all (Units.mk0 (1 : F) one_ne_zero * Units.mk0 c hqz₀) hdiscr) with
        ⟨r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; exact mul_ne_zero hqz₀ h4a_ne (by simpa using hr)
      have hr_inv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
      set t : F := (4 * a - a ^ 2) * (half * r⁻¹)
      have ht_sq : t * t * q z₀ = (4 * a - a ^ 2) * half ^ 2 := by
        calc t * t * c
            = (4 * a - a ^ 2) * half ^ 2 * ((c * (4 * a - a ^ 2)) * (r⁻¹ * r⁻¹)) := by
              dsimp only [t]; ring
          _ = (4 * a - a ^ 2) * half ^ 2 * ((r * r⁻¹) * (r * r⁻¹)) := by rw [hr]; ring
          _ = (4 * a - a ^ 2) * half ^ 2 := by rw [hr_inv]; ring
      let v : V := ((a - 2) * half) • u₀ + t • z₀
      have hv_mem : v ∈ valueSet q 1 := by
        simp only [v, mem_valueSet, QuadraticMap.map_add (⇑q), q.map_smul, hu₀,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, horth, smul_eq_mul,
          mul_zero, add_zero, mul_one, ht_sq]
        linear_combination (2 * half + 1) * h2half
      refine ⟨u₀ + v, Set.mem_add.mpr ⟨u₀, hu₀, v, hv_mem, rfl⟩, ?_⟩
      have hcoef : 1 + (a - 2) * half = a * half := by linear_combination -h2half
      have hsum_uv : u₀ + v = (a * half) • u₀ + t • z₀ := by
        calc u₀ + (((a - 2) * half) • u₀ + t • z₀)
            = ((1 : F) • u₀ + ((a - 2) * half) • u₀) + t • z₀ := by rw [one_smul, add_assoc]
          _ = (a * half) • u₀ + t • z₀ := by rw [← add_smul, hcoef]
      rw [hsum_uv, QuadraticMap.map_add (⇑q), q.map_smul, q.map_smul, hu₀,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, horth]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, ht_sq]
      linear_combination a * (2 * half + 1) * h2half

/-- **Proposition 3.13 (`main.tex:805–808`, `char(F) = 2`)**: over any field `F` of characteristic
`2`, if `q` is a `2`-dimensional polar-nondegenerate quadratic form representing `1` and `a ≠ 0`,
then `∃ w ∈ V_1 + V_1, q w = a` if and only if
`q.arfInvariant _ = QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range a⁻¹` (equivalently
`Δ(q) + a⁻¹ ∈ ℘(F)`). -/
theorem exists_mem_add_valueSet_one_eq_iff_arfInvariant [CharP F 2]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2)
    (hrep1 : ∃ u : V, q u = 1) {a : F} (ha : a ≠ 0) :
    (∃ w ∈ valueSet q 1 + valueSet q 1, q w = a) ↔
      q.arfInvariant (QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate hq) =
        QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range a⁻¹ := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq_eq_mk : QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range ((a⁻¹) ^ 2) =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range a⁻¹ := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, eq_comm, QuotientAddGroup.eq,
      neg_add_eq_sub]
    exact ⟨a⁻¹, ExpChar.artinSchreierHom_apply F 2 a⁻¹⟩
  have h40 : (4 : F) * 1 * ((a⁻¹) ^ 2) ≠ 1 := by
    have h4 : (4 : F) = 0 := by calc (4 : F) = 2 * 2 := by norm_num
      _ = 0 := by rw [h2, zero_mul]
    rw [h4, zero_mul, zero_mul]; exact zero_ne_one
  have hsymp_q := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate hq
  have hsymp_bin := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
    (isNondegeneratePolar_binaryQuadForm h40)
  constructor
  · rintro ⟨w, hw, hqw⟩
    rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
    simp only [mem_valueSet] at hu hv
    have hpol_uv : QuadraticMap.polar q u v = a := by
      have h := QuadraticMap.map_add (⇑q) u v
      rw [hqw, hu, hv, one_add_one_eq_two, h2, zero_add] at h
      exact h.symm
    set e₂ : V := a⁻¹ • v
    have hpol_ue₂ : QuadraticMap.polar q u e₂ = 1 := by
      rw [QuadraticMap.polar_smul_right, hpol_uv, smul_eq_mul, inv_mul_cancel₀ ha]
    have hqe₂ : q e₂ = (a⁻¹) ^ 2 := by
      rw [q.map_smul, hv, smul_eq_mul, mul_one, ← _root_.sq]
    have hli : LinearIndependent F ![u, e₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h1 := congrArg (fun z ↦ QuadraticMap.polar q z e₂) hg
      have h2' := congrArg (fun z ↦ QuadraticMap.polar q u z) hg
      simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_right, nsmul_eq_mul,
        Nat.cast_ofNat, h2, zero_mul, smul_zero, add_zero, zero_add, hpol_ue₂] at h1 h2'
      intro i; fin_cases i <;> [simpa using h1; simpa using h2']
    let B : Module.Basis (Fin 2) F V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    have hB0 : B 0 = u := by simp [B]
    have hB1 : B 1 = e₂ := by simp [B]
    let iso : q.IsometryEquiv (binaryQuadForm (1 : F) ((a⁻¹) ^ 2)) :=
      { toLinearEquiv := B.equivFun
        map_app' := fun x ↦ by
          have hx : x = B.equivFun x 0 • u + B.equivFun x 1 • e₂ := by
            simpa [hB0, hB1] using basis_repr_two B x
          change binaryQuadForm 1 ((a⁻¹) ^ 2) (B.equivFun x) = q x
          conv_rhs => rw [hx]
          rw [QuadraticMap.map_add (⇑q), q.map_smul, q.map_smul, hu, hqe₂,
            QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol_ue₂]
          simp only [binaryQuadForm_apply, smul_eq_mul]
          ring }
    rw [QuadraticForm.arfInvariant_eq_of_isometryEquiv hsymp_q hsymp_bin iso,
      arfInvariant_binaryQuadForm 1 ((a⁻¹) ^ 2) hsymp_bin, one_mul, hsq_eq_mk]
  · intro harf
    obtain ⟨u₀, hu₀⟩ := hrep1
    obtain ⟨b, ⟨iso_b⟩⟩ := equivalent_binaryQuadForm_one_of_finrank_eq_two_of_charTwo hq hdim hu₀
    have h4b : (4 : F) * 1 * b ≠ 1 := by
      have h4 : (4 : F) = 0 := by calc (4 : F) = 2 * 2 := by norm_num
        _ = 0 := by rw [h2, zero_mul]
      rw [h4, zero_mul, zero_mul]; exact zero_ne_one
    have hsymp_b := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
      (isNondegeneratePolar_binaryQuadForm h4b)
    have hb_mk : QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range b =
        QuotientAddGroup.mk' (ExpChar.artinSchreierHom F 2).range ((a⁻¹) ^ 2) := by
      have h1 := QuadraticForm.arfInvariant_eq_of_isometryEquiv hsymp_q hsymp_b iso_b
      rw [arfInvariant_binaryQuadForm 1 b hsymp_b, one_mul] at h1
      exact h1.symm.trans (harf.trans hsq_eq_mk.symm)
    have hdiff_mem : b - (a⁻¹) ^ 2 ∈ (ExpChar.artinSchreierHom F 2).range := by
      rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, eq_comm,
        QuotientAddGroup.eq, neg_add_eq_sub] at hb_mk
    obtain ⟨iso_a⟩ := binaryQuadForm_one_equivalent_of_sub_mem_artinSchreier hdiff_mem
    let e := iso_b.trans iso_a
    let u : V := e.symm ![1, 0]
    let v : V := e.symm ![0, a]
    have hinv : (a⁻¹) ^ 2 * a ^ 2 = 1 := by
      calc (a⁻¹) ^ 2 * a ^ 2 = (a⁻¹ * a) ^ 2 := by ring
        _ = 1 := by rw [inv_mul_cancel₀ ha, one_pow]
    have hu : u ∈ valueSet q 1 := by
      simp only [u, mem_valueSet]; rw [e.symm.map_app]; simp [binaryQuadForm_apply]
    have hv : v ∈ valueSet q 1 := by
      simp only [v, mem_valueSet]; rw [e.symm.map_app]
      simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hinv
    refine ⟨u + v, Set.mem_add.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    have huv : u + v = e.symm ![1, a] := by
      simp only [u, v, ← map_add]; congr 1; ext i; fin_cases i <;> simp
    rw [huv, e.symm.map_app]
    simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hinv + h2
end Proposition313
end Papers.arxiv_2503_01721

end
