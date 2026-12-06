module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.ChromaticGap
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Exact-One Ray Dichotomy on $\mathbf{K}_3^d$ and 36-Triad Kochen–Specker Unsatisfiability

This module establishes the combinatorial and Kochen–Specker prerequisites for the Section 4.3
quantum vs. classical chromatic gap of Banakh, Ciardo, Kozik, and Tułowiecki,
*Classical Simulation of Quantum CSP Strategies* (`arXiv:2503.23206v1`):

1. **Exact-one ray classification on $\mathbf{K}_3^d$ (`exact_one_true_ray_of_k3_pow_coloring`)**:
   - Every proper 4-coloring $c : (\mathrm{Fin}\,d \to \mathrm{Fin}\,3) \to \mathrm{Fin}\,4$
     normalizing constant tuples to `0, 1, 2` assigns a forward-type (`isTrueRayColoring`)
     coloring to **exactly one** coordinate ray $r \in \mathrm{Fin}\,d$ for every $d \ge 3$.
2. **Explicit 49-ray, 36-triad Kochen–Specker system (`not_exists_ksTriads_valuation`)**:
   - Constructed directly from integer orthogonal triads in $\mathbb{Z}^3$ (`ksRays3D`,
     `ksTriads`) and proved unsatisfiable under standard Lean axioms via signed integer
     combinations over the 36 triad equations.

## Main declarations

- `Papers.arxiv_2503_23206.ksPairs`, `Papers.arxiv_2503_23206.ksRayTupleGen`,
  `Papers.arxiv_2503_23206.ksRayTuple`, `Papers.arxiv_2503_23206.isTrueRayColoring`
- `Papers.arxiv_2503_23206.exact_one_true_ray_of_k3_cube_coloring`
- `Papers.arxiv_2503_23206.exact_one_true_ray_of_k3_pow_coloring`
- `Papers.arxiv_2503_23206.ksRays3D`, `Papers.arxiv_2503_23206.ksTriads`,
  `Papers.arxiv_2503_23206.ksRays3D_sq_pos`, `Papers.arxiv_2503_23206.ksTriads_orth`,
  `Papers.arxiv_2503_23206.not_exists_ksTriads_valuation`
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Exact-One Coordinate Ray Dichotomy on $\mathbf{K}_3^d$ ($d \ge 3$) -/

/-- The 6 ordered pairs of distinct outcomes in `Fin 3`, indexing the 6 binary-outcome ray
assignments associated with each coordinate of $\mathbf{K}_3^d$. -/
def ksPairs : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, 2)
  | 3 => (2, 0)
  | 4 => (1, 2)
  | 5 => (2, 1)

lemma ksPairs_fst_ne_snd (p : Fin 6) : (ksPairs p).1 ≠ (ksPairs p).2 := by
  fin_cases p <;> decide

/-- Ray assignment in `Fin d → Fin 3` putting `(ksPairs p).1` on coordinate `r` and
`(ksPairs p).2` on every other coordinate. -/
def ksRayTupleGen {d : ℕ} (r : Fin d) (p : Fin 6) : Fin d → Fin 3 :=
  fun k => if k = r then (ksPairs p).1 else (ksPairs p).2

@[simp]
lemma ksRayTupleGen_apply {d : ℕ} (r : Fin d) (p : Fin 6) (k : Fin d) :
    ksRayTupleGen r p k = if k = r then (ksPairs p).1 else (ksPairs p).2 := by
  rfl

/-- Specialized 3-coordinate ray assignment in `Fin 3 → Fin 3`. -/
abbrev ksRayTuple (r : Fin 3) (p : Fin 6) : Fin 3 → Fin 3 :=
  ksRayTupleGen r p

/-- Forward-type ("true") predicate on a 6-tuple of `Fin 4` colors of a ray's 6 binary-outcome
tuples (normalized so the three constant tuples have colors `0, 1, 2`). -/
def isTrueRayColoring (g : Fin 6 → Fin 4) : Bool :=
  (g 0 == 0 && g 1 == 1) || (g 2 == 0 && g 3 == 2) || (g 4 == 1 && g 5 == 2)

private lemma ksRay_dichotomy_of_valid (g : Fin 6 → Fin 4)
    (hconst : ∀ p : Fin 6, ∀ a : Fin 3,
      (∀ k : Fin 3, ksRayTuple 0 p k ≠ a) → g p ≠ Fin.castLE (by decide) a)
    (hintra : ∀ p₁ p₂ : Fin 6,
      (∀ k : Fin 3, ksRayTuple 0 p₁ k ≠ ksRayTuple 0 p₂ k) → g p₁ ≠ g p₂) :
    (isTrueRayColoring g = true →
      (g 0 = 0 ∧ g 1 = 1) ∨ (g 2 = 0 ∧ g 3 = 2) ∨ (g 4 = 1 ∧ g 5 = 2)) ∧
    (isTrueRayColoring g = false →
      ((g 1 = 0 ∨ g 3 = 0 ∨ (g 1 = 3 ∧ g 3 = 3)) ∧
       (g 0 = 1 ∨ g 5 = 1 ∨ (g 0 = 3 ∧ g 5 = 3)) ∧
       (g 2 = 2 ∨ g 4 = 2 ∨ (g 2 = 3 ∧ g 4 = 3)))) := by
  have hc0 : g 0 ≠ 2 := hconst 0 2 (by decide)
  have hc1 : g 1 ≠ 2 := hconst 1 2 (by decide)
  have hc2 : g 2 ≠ 1 := hconst 2 1 (by decide)
  have hc3 : g 3 ≠ 1 := hconst 3 1 (by decide)
  have hc4 : g 4 ≠ 0 := hconst 4 0 (by decide)
  have hc5 : g 5 ≠ 0 := hconst 5 0 (by decide)
  have e01 : g 0 ≠ g 1 := hintra 0 1 (by decide)
  have e12 : g 1 ≠ g 2 := hintra 1 2 (by decide)
  have e23 : g 2 ≠ g 3 := hintra 2 3 (by decide)
  have e34 : g 3 ≠ g 4 := hintra 3 4 (by decide)
  have e45 : g 4 ≠ g 5 := hintra 4 5 (by decide)
  have e05_alt : g 5 ≠ g 1 := (hintra 1 5 (by decide)).symm
  have e03 : g 0 ≠ g 3 := hintra 0 3 (by decide)
  have e04 : g 0 ≠ g 4 := hintra 0 4 (by decide)
  have e25 : g 2 ≠ g 5 := hintra 2 5 (by decide)
  refine ⟨fun ht => ?_, fun hf => ?_⟩
  · unfold isTrueRayColoring at ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · unfold isTrueRayColoring at hf
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
    rcases hf with ⟨⟨hn01, hn23⟩, hn45⟩
    have hb0 : g 1 = 0 ∨ g 3 = 0 ∨ (g 1 = 3 ∧ g 3 = 3) := by
      have h1 : g 1 = 0 ∨ g 1 = 1 ∨ g 1 = 3 := by
        have := (g 1).2; have : (g 1).1 ≠ 2 := fun h => hc1 (Fin.ext h)
        rcases (show (g 1).1 = 0 ∨ (g 1).1 = 1 ∨ (g 1).1 = 3 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have h3 : g 3 = 0 ∨ g 3 = 2 ∨ g 3 = 3 := by
        have := (g 3).2; have : (g 3).1 ≠ 1 := fun h => hc3 (Fin.ext h)
        rcases (show (g 3).1 = 0 ∨ (g 3).1 = 2 ∨ (g 3).1 = 3 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h1 with h10 | h11 | h13
      · exact Or.inl h10
      · rcases h3 with h30 | h32 | h33
        · exact Or.inr (Or.inl h30)
        · have hg0_ne0 : g 0 ≠ 0 := hn01.elim id fun h => (h h11).elim
          have hg0 : g 0 = 3 := by
            have := (g 0).2
            have : (g 0).1 ≠ 0 := fun h => hg0_ne0 (Fin.ext h)
            have : (g 0).1 ≠ 1 := fun h => e01 ((Fin.ext h).trans h11.symm)
            have : (g 0).1 ≠ 2 := fun h => hc0 (Fin.ext h)
            exact Fin.ext (by omega)
          have hg2_ne0 : g 2 ≠ 0 := hn23.elim id fun h => (h h32).elim
          have hg2 : g 2 = 3 := by
            have := (g 2).2
            have : (g 2).1 ≠ 0 := fun h => hg2_ne0 (Fin.ext h)
            have : (g 2).1 ≠ 1 := fun h => hc2 (Fin.ext h)
            have : (g 2).1 ≠ 2 := fun h => e23 ((Fin.ext h).trans h32.symm)
            exact Fin.ext (by omega)
          have hg4 : g 4 = 1 := by
            have := (g 4).2
            have : (g 4).1 ≠ 0 := fun h => hc4 (Fin.ext h)
            have : (g 4).1 ≠ 2 := fun h => e34 (h32.trans (Fin.ext h).symm)
            have : (g 4).1 ≠ 3 := fun h => e04 (hg0.trans (Fin.ext h).symm)
            exact Fin.ext (by omega)
          have hg5 : g 5 = 2 := by
            have := (g 5).2
            have : (g 5).1 ≠ 0 := fun h => hc5 (Fin.ext h)
            have : (g 5).1 ≠ 1 := fun h => e05_alt ((Fin.ext h).trans h11.symm)
            have : (g 5).1 ≠ 3 := fun h => e25 (hg2.trans (Fin.ext h).symm)
            exact Fin.ext (by omega)
          exact hn45.elim (fun h => (h hg4).elim) (fun h => (h hg5).elim)
        · have hg0_ne0 : g 0 ≠ 0 := hn01.elim id fun h => (h h11).elim
          have := (g 0).2
          have : (g 0).1 ≠ 0 := fun h => hg0_ne0 (Fin.ext h)
          have : (g 0).1 ≠ 1 := fun h => e01 ((Fin.ext h).trans h11.symm)
          have : (g 0).1 ≠ 2 := fun h => hc0 (Fin.ext h)
          have : (g 0).1 ≠ 3 := fun h => e03 ((Fin.ext h).trans h33.symm)
          omega
      · rcases h3 with h30 | h32 | h33
        · exact Or.inr (Or.inl h30)
        · have hg2_ne0 : g 2 ≠ 0 := hn23.elim id fun h => (h h32).elim
          have := (g 2).2
          have : (g 2).1 ≠ 0 := fun h => hg2_ne0 (Fin.ext h)
          have : (g 2).1 ≠ 1 := fun h => hc2 (Fin.ext h)
          have : (g 2).1 ≠ 2 := fun h => e23 ((Fin.ext h).trans h32.symm)
          have : (g 2).1 ≠ 3 := fun h => e12 (h13.trans (Fin.ext h).symm)
          omega
        · exact Or.inr (Or.inr ⟨h13, h33⟩)
    have hb1 : g 0 = 1 ∨ g 5 = 1 ∨ (g 0 = 3 ∧ g 5 = 3) := by
      have h0 : g 0 = 0 ∨ g 0 = 1 ∨ g 0 = 3 := by
        have := (g 0).2; have : (g 0).1 ≠ 2 := fun h => hc0 (Fin.ext h)
        rcases (show (g 0).1 = 0 ∨ (g 0).1 = 1 ∨ (g 0).1 = 3 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have h5 : g 5 = 1 ∨ g 5 = 2 ∨ g 5 = 3 := by
        have := (g 5).2; have : (g 5).1 ≠ 0 := fun h => hc5 (Fin.ext h)
        rcases (show (g 5).1 = 1 ∨ (g 5).1 = 2 ∨ (g 5).1 = 3 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h0 with h00 | h01 | h03
      · rcases h5 with h51 | h52 | h53
        · exact Or.inr (Or.inl h51)
        · have hg1_ne1 : g 1 ≠ 1 := hn01.elim (fun h => (h h00).elim) id
          have hg1 : g 1 = 3 := by
            have := (g 1).2
            have : (g 1).1 ≠ 0 := fun h => e01 (h00.trans (Fin.ext h).symm)
            have : (g 1).1 ≠ 1 := fun h => hg1_ne1 (Fin.ext h)
            have : (g 1).1 ≠ 2 := fun h => hc1 (Fin.ext h)
            exact Fin.ext (by omega)
          have hg4_ne1 : g 4 ≠ 1 := hn45.elim id fun h => (h h52).elim
          have hg4 : g 4 = 3 := by
            have := (g 4).2
            have : (g 4).1 ≠ 0 := fun h => hc4 (Fin.ext h)
            have : (g 4).1 ≠ 1 := fun h => hg4_ne1 (Fin.ext h)
            have : (g 4).1 ≠ 2 := fun h => e45 ((Fin.ext h).trans h52.symm)
            exact Fin.ext (by omega)
          have hg3 : g 3 = 2 := by
            have := (g 3).2
            have : (g 3).1 ≠ 0 := fun h => e03 (h00.trans (Fin.ext h).symm)
            have : (g 3).1 ≠ 1 := fun h => hc3 (Fin.ext h)
            have : (g 3).1 ≠ 3 := fun h => e34 ((Fin.ext h).trans hg4.symm)
            exact Fin.ext (by omega)
          have hg2 : g 2 = 0 := by
            have := (g 2).2
            have : (g 2).1 ≠ 1 := fun h => hc2 (Fin.ext h)
            have : (g 2).1 ≠ 2 := fun h => e25 ((Fin.ext h).trans h52.symm)
            have : (g 2).1 ≠ 3 := fun h => e12 (hg1.trans (Fin.ext h).symm)
            exact Fin.ext (by omega)
          exact hn23.elim (fun h => (h hg2).elim) (fun h => (h hg3).elim)
        · have hg1_ne1 : g 1 ≠ 1 := hn01.elim (fun h => (h h00).elim) id
          have := (g 1).2
          have : (g 1).1 ≠ 0 := fun h => e01 (h00.trans (Fin.ext h).symm)
          have : (g 1).1 ≠ 1 := fun h => hg1_ne1 (Fin.ext h)
          have : (g 1).1 ≠ 2 := fun h => hc1 (Fin.ext h)
          have : (g 1).1 ≠ 3 := fun h => e05_alt (h53.trans (Fin.ext h).symm)
          omega
      · exact Or.inl h01
      · rcases h5 with h51 | h52 | h53
        · exact Or.inr (Or.inl h51)
        · have hg4_ne1 : g 4 ≠ 1 := hn45.elim id fun h => (h h52).elim
          have := (g 4).2
          have : (g 4).1 ≠ 0 := fun h => hc4 (Fin.ext h)
          have : (g 4).1 ≠ 1 := fun h => hg4_ne1 (Fin.ext h)
          have : (g 4).1 ≠ 2 := fun h => e45 ((Fin.ext h).trans h52.symm)
          have : (g 4).1 ≠ 3 := fun h => e04 (h03.trans (Fin.ext h).symm)
          omega
        · exact Or.inr (Or.inr ⟨h03, h53⟩)
    have hb2 : g 2 = 2 ∨ g 4 = 2 ∨ (g 2 = 3 ∧ g 4 = 3) := by
      have h2 : g 2 = 0 ∨ g 2 = 2 ∨ g 2 = 3 := by
        have := (g 2).2; have : (g 2).1 ≠ 1 := fun h => hc2 (Fin.ext h)
        rcases (show (g 2).1 = 0 ∨ (g 2).1 = 2 ∨ (g 2).1 = 3 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have h4 : g 4 = 1 ∨ g 4 = 2 ∨ g 4 = 3 := by
        have := (g 4).2; have : (g 4).1 ≠ 0 := fun h => hc4 (Fin.ext h)
        rcases (show (g 4).1 = 1 ∨ (g 4).1 = 2 ∨ (g 4).1 = 3 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h2 with h20 | h22 | h23
      · rcases h4 with h41 | h42 | h43
        · have hg3_ne2 : g 3 ≠ 2 := hn23.elim (fun h => (h h20).elim) id
          have hg3 : g 3 = 3 := by
            have := (g 3).2
            have : (g 3).1 ≠ 0 := fun h => e23 (h20.trans (Fin.ext h).symm)
            have : (g 3).1 ≠ 1 := fun h => hc3 (Fin.ext h)
            have : (g 3).1 ≠ 2 := fun h => hg3_ne2 (Fin.ext h)
            exact Fin.ext (by omega)
          have hg5_ne2 : g 5 ≠ 2 := hn45.elim (fun h => (h h41).elim) id
          have hg5 : g 5 = 3 := by
            have := (g 5).2
            have : (g 5).1 ≠ 0 := fun h => hc5 (Fin.ext h)
            have : (g 5).1 ≠ 1 := fun h => e45 (h41.trans (Fin.ext h).symm)
            have : (g 5).1 ≠ 2 := fun h => hg5_ne2 (Fin.ext h)
            exact Fin.ext (by omega)
          have hg0 : g 0 = 0 := by
            have := (g 0).2
            have : (g 0).1 ≠ 1 := fun h => e04 ((Fin.ext h).trans h41.symm)
            have : (g 0).1 ≠ 2 := fun h => hc0 (Fin.ext h)
            have : (g 0).1 ≠ 3 := fun h => e03 ((Fin.ext h).trans hg3.symm)
            exact Fin.ext (by omega)
          have hg1 : g 1 = 1 := by
            have := (g 1).2
            have : (g 1).1 ≠ 0 := fun h => e12 ((Fin.ext h).trans h20.symm)
            have : (g 1).1 ≠ 2 := fun h => hc1 (Fin.ext h)
            have : (g 1).1 ≠ 3 := fun h => e05_alt (hg5.trans (Fin.ext h).symm)
            exact Fin.ext (by omega)
          exact hn01.elim (fun h => (h hg0).elim) (fun h => (h hg1).elim)
        · exact Or.inr (Or.inl h42)
        · have hg3_ne2 : g 3 ≠ 2 := hn23.elim (fun h => (h h20).elim) id
          have := (g 3).2
          have : (g 3).1 ≠ 0 := fun h => e23 (h20.trans (Fin.ext h).symm)
          have : (g 3).1 ≠ 1 := fun h => hc3 (Fin.ext h)
          have : (g 3).1 ≠ 2 := fun h => hg3_ne2 (Fin.ext h)
          have : (g 3).1 ≠ 3 := fun h => e34 ((Fin.ext h).trans h43.symm)
          omega
      · exact Or.inl h22
      · rcases h4 with h41 | h42 | h43
        · have hg5_ne2 : g 5 ≠ 2 := hn45.elim (fun h => (h h41).elim) id
          have := (g 5).2
          have : (g 5).1 ≠ 0 := fun h => hc5 (Fin.ext h)
          have : (g 5).1 ≠ 1 := fun h => e45 (h41.trans (Fin.ext h).symm)
          have : (g 5).1 ≠ 2 := fun h => hg5_ne2 (Fin.ext h)
          have : (g 5).1 ≠ 3 := fun h => e25 (h23.trans (Fin.ext h).symm)
          omega
        · exact Or.inr (Or.inl h42)
        · exact Or.inr (Or.inr ⟨h23, h43⟩)
    exact ⟨hb0, hb1, hb2⟩

private lemma fin4_no_color_of_four_distinct {cu a b x y : Fin 4}
    (ha : cu ≠ a) (hb : cu ≠ b) (hx : cu ≠ x) (hy : cu ≠ y)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hxy : x ≠ y) :
    False := by
  have : Fintype.card (Fin 4) < ({cu, a, b, x, y} : Finset (Fin 4)).card := by
    rw [Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (by simp [ha, hb, hx, hy]),
      Finset.card_insert_of_notMem (by simp [hab, hxa.symm, hya.symm]),
      Finset.card_insert_of_notMem (by simp [hxb.symm, hyb.symm]),
      Finset.card_insert_of_notMem (by simp [hxy]),
      Finset.card_singleton]
    omega
  exact absurd (Finset.card_le_univ _) (not_le_of_gt this)

/-- **Single-Triad Exact-One Lemma**: for every proper 4-coloring $c : (\mathrm{Fin}\,3 \to
\mathrm{Fin}\,3) \to \mathrm{Fin}\,4$ of the categorical cube $\mathbf{K}_3^3$ assigning colors
`0, 1, 2` to the three constant tuples, **exactly one** of the three coordinate rays $r \in
\mathrm{Fin}\,3$ receives a forward-type (`isTrueRayColoring`) coloring on its 6 binary-outcome
tuples. -/
theorem exact_one_true_ray_of_k3_cube_coloring
    (c : (Fin 3 → Fin 3) → Fin 4)
    (hc_adj : ∀ u v : Fin 3 → Fin 3, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin 3, c (fun _ => a) = Fin.castLE (by decide) a) :
    (∑ r : Fin 3, if isTrueRayColoring (fun p => c (ksRayTuple r p)) then (1 : ℕ) else 0) = 1 := by
  let g : Fin 3 → (Fin 6 → Fin 4) := fun r p => c (ksRayTuple r p)
  have hg_valid : ∀ r : Fin 3,
      (∀ p : Fin 6, ∀ a : Fin 3,
        (∀ k : Fin 3, ksRayTuple 0 p k ≠ a) → g r p ≠ Fin.castLE (by decide) a) ∧
      (∀ p₁ p₂ : Fin 6,
        (∀ k : Fin 3, ksRayTuple 0 p₁ k ≠ ksRayTuple 0 p₂ k) → g r p₁ ≠ g r p₂) := by
    intro r
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 r
    have hswap : ∀ p : Fin 6, ∀ k : Fin 3, ksRayTuple r p (σ k) = ksRayTuple 0 p k := by
      intro p k
      dsimp [ksRayTuple, ksRayTupleGen, σ]
      by_cases hk : k = 0
      · subst hk; simp
      · have hne : Equiv.swap 0 r k ≠ r := by
          intro hEq
          exact hk ((Equiv.swap_apply_eq_iff.mp hEq).trans (Equiv.swap_apply_right 0 r))
        simp [hk, hne]
    refine ⟨fun p a ha => ?_, fun p₁ p₂ hp => ?_⟩
    · rw [← hc_const a]
      refine hc_adj _ _ fun k => ?_
      have := ha (σ.symm k)
      rwa [← hswap p (σ.symm k), σ.apply_symm_apply] at this
    · refine hc_adj _ _ fun k => ?_
      have := hp (σ.symm k)
      rwa [← hswap p₁ (σ.symm k), ← hswap p₂ (σ.symm k), σ.apply_symm_apply] at this
  have hat_most_one : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
      ¬ (isTrueRayColoring (g r₁) = true ∧ isTrueRayColoring (g r₂) = true) := by
    intro r₁ r₂ hne ⟨ht₁, ht₂⟩
    have hinter : ∀ p₁ p₂ : Fin 6,
        (∀ k : Fin 3, ksRayTuple 0 p₁ k ≠ ksRayTuple 1 p₂ k) → g r₁ p₁ ≠ g r₂ p₂ := by
      intro p₁ p₂ hp
      refine hc_adj _ _ fun k => ?_
      by_cases hk₁ : k = r₁
      · subst hk₁; simpa [ksRayTuple, ksRayTupleGen, hne] using hp 0
      · by_cases hk₂ : k = r₂
        · subst hk₂; simpa [ksRayTuple, ksRayTupleGen, hne.symm] using hp 1
        · simpa [ksRayTuple, ksRayTupleGen, hk₁, hk₂] using hp 2
    let permVert (v₁ v₂ v₃ : Fin 3) : Fin 3 → Fin 3 :=
      fun k => if k = r₁ then v₁ else if k = r₂ then v₂ else v₃
    have hperm_r₁ (v₁ v₂ v₃ : Fin 3) (p : Fin 6)
        (hp : (ksPairs p).1 ≠ v₁ ∧ (ksPairs p).2 ≠ v₂ ∧ (ksPairs p).2 ≠ v₃) :
        c (permVert v₁ v₂ v₃) ≠ g r₁ p := by
      refine hc_adj _ _ fun k => ?_
      dsimp [permVert, ksRayTuple, ksRayTupleGen]
      split_ifs with hk₁ hk₂
      · exact hp.1.symm
      · exact hp.2.1.symm
      · exact hp.2.2.symm
    have hperm_r₂ (v₁ v₂ v₃ : Fin 3) (p : Fin 6)
        (hp : (ksPairs p).2 ≠ v₁ ∧ (ksPairs p).1 ≠ v₂ ∧ (ksPairs p).2 ≠ v₃) :
        c (permVert v₁ v₂ v₃) ≠ g r₂ p := by
      refine hc_adj _ _ fun k => ?_
      dsimp [permVert, ksRayTuple, ksRayTupleGen]
      split_ifs with hk₁ hk₂ hk₂'
      · exact (hne (hk₁.symm.trans hk₂)).elim
      · exact hp.1.symm
      · exact hp.2.1.symm
      · exact hp.2.2.symm
    have hd₁ := (ksRay_dichotomy_of_valid (g r₁) (hg_valid r₁).1 (hg_valid r₁).2).1 ht₁
    have hd₂ := (ksRay_dichotomy_of_valid (g r₂) (hg_valid r₂).1 (hg_valid r₂).2).1 ht₂
    have hi02 : g r₁ 0 ≠ g r₂ 2 := hinter 0 2 (by decide)
    have hi20 : g r₁ 2 ≠ g r₂ 0 := hinter 2 0 (by decide)
    have hi14 : g r₁ 1 ≠ g r₂ 4 := hinter 1 4 (by decide)
    have hi41 : g r₁ 4 ≠ g r₂ 1 := hinter 4 1 (by decide)
    have hi35 : g r₁ 3 ≠ g r₂ 5 := hinter 3 5 (by decide)
    have hi53 : g r₁ 5 ≠ g r₂ 3 := hinter 5 3 (by decide)
    rcases hd₁ with ⟨h10, h11⟩ | ⟨h12, h13⟩ | ⟨h14, h15⟩
    · have h2_01 : g r₂ 0 = 0 ∧ g r₂ 1 = 1 := by
        rcases hd₂ with h | ⟨h22, _⟩ | ⟨h24, _⟩
        · exact h
        · exact (hi02 (h10.trans h22.symm)).elim
        · exact (hi14 (h11.trans h24.symm)).elim
      have hg13_ne0 : g r₁ 3 ≠ 0 := fun h => (hg_valid r₁).2 0 3 (by decide) (h10.trans h.symm)
      have hg13_ne1 : g r₁ 3 ≠ 1 := (hg_valid r₁).1 3 1 (by decide)
      have hg25_ne0 : g r₂ 5 ≠ 0 := (hg_valid r₂).1 5 0 (by decide)
      have hg25_ne1 : g r₂ 5 ≠ 1 := fun h => (hg_valid r₂).2 1 5 (by decide) (h2_01.2.trans h.symm)
      have cu_ne1 : c (permVert 0 1 2) ≠ 1 := h11 ▸ hperm_r₁ 0 1 2 1 (by decide)
      have cu_ne13 : c (permVert 0 1 2) ≠ g r₁ 3 := hperm_r₁ 0 1 2 3 (by decide)
      have cu_ne0 : c (permVert 0 1 2) ≠ 0 := h2_01.1 ▸ hperm_r₂ 0 1 2 0 (by decide)
      have cu_ne25 : c (permVert 0 1 2) ≠ g r₂ 5 := hperm_r₂ 0 1 2 5 (by decide)
      exact fin4_no_color_of_four_distinct cu_ne0 cu_ne1 cu_ne13 cu_ne25
        (by decide) hg13_ne0 hg13_ne1 hg25_ne0 hg25_ne1 hi35
    · have h2_23 : g r₂ 2 = 0 ∧ g r₂ 3 = 2 := by
        rcases hd₂ with ⟨h20, _⟩ | h | ⟨_, h25⟩
        · exact (hi20 (h12.trans h20.symm)).elim
        · exact h
        · exact (hi35 (h13.trans h25.symm)).elim
      have hg14_ne0 : g r₁ 4 ≠ 0 := (hg_valid r₁).1 4 0 (by decide)
      have hg14_ne2 : g r₁ 4 ≠ 2 := fun h => (hg_valid r₁).2 3 4 (by decide) (h13.trans h.symm)
      have hg21_ne0 : g r₂ 1 ≠ 0 := fun h => (hg_valid r₂).2 1 2 (by decide) (h.trans h2_23.1.symm)
      have hg21_ne2 : g r₂ 1 ≠ 2 := (hg_valid r₂).1 1 2 (by decide)
      have cu_ne0 : c (permVert 2 0 1) ≠ 0 := h12 ▸ hperm_r₁ 2 0 1 2 (by decide)
      have cu_ne14 : c (permVert 2 0 1) ≠ g r₁ 4 := hperm_r₁ 2 0 1 4 (by decide)
      have cu_ne21 : c (permVert 2 0 1) ≠ g r₂ 1 := hperm_r₂ 2 0 1 1 (by decide)
      have cu_ne2 : c (permVert 2 0 1) ≠ 2 := h2_23.2 ▸ hperm_r₂ 2 0 1 3 (by decide)
      exact fin4_no_color_of_four_distinct cu_ne0 cu_ne2 cu_ne14 cu_ne21
        (by decide) hg14_ne0 hg14_ne2 hg21_ne0 hg21_ne2 hi41
    · have h2_45 : g r₂ 4 = 1 ∧ g r₂ 5 = 2 := by
        rcases hd₂ with ⟨_, h21⟩ | ⟨_, h23⟩ | h
        · exact (hi41 (h14.trans h21.symm)).elim
        · exact (hi53 (h15.trans h23.symm)).elim
        · exact h
      have hg10_ne1 : g r₁ 0 ≠ 1 := fun h => (hg_valid r₁).2 0 4 (by decide) (h.trans h14.symm)
      have hg10_ne2 : g r₁ 0 ≠ 2 := (hg_valid r₁).1 0 2 (by decide)
      have hg22_ne1 : g r₂ 2 ≠ 1 := (hg_valid r₂).1 2 1 (by decide)
      have hg22_ne2 : g r₂ 2 ≠ 2 := fun h => (hg_valid r₂).2 2 5 (by decide) (h.trans h2_45.2.symm)
      have cu_ne10 : c (permVert 1 2 0) ≠ g r₁ 0 := hperm_r₁ 1 2 0 0 (by decide)
      have cu_ne2 : c (permVert 1 2 0) ≠ 2 := h15 ▸ hperm_r₁ 1 2 0 5 (by decide)
      have cu_ne22 : c (permVert 1 2 0) ≠ g r₂ 2 := hperm_r₂ 1 2 0 2 (by decide)
      have cu_ne1 : c (permVert 1 2 0) ≠ 1 := h2_45.1 ▸ hperm_r₂ 1 2 0 4 (by decide)
      exact fin4_no_color_of_four_distinct cu_ne1 cu_ne2 cu_ne10 cu_ne22
        (by decide) hg10_ne1 hg10_ne2 hg22_ne1 hg22_ne2 hi02
  have hat_least_one :
      ¬ (isTrueRayColoring (g 0) = false ∧
         isTrueRayColoring (g 1) = false ∧
         isTrueRayColoring (g 2) = false) := by
    rintro ⟨hf0, hf1, hf2⟩
    have hd0 := (ksRay_dichotomy_of_valid (g 0) (hg_valid 0).1 (hg_valid 0).2).2 hf0
    have hd1 := (ksRay_dichotomy_of_valid (g 1) (hg_valid 1).1 (hg_valid 1).2).2 hf1
    have hd2 := (ksRay_dichotomy_of_valid (g 2) (hg_valid 2).1 (hg_valid 2).2).2 hf2
    let all3 : Fin 3 → Fin 3 → Prop := fun r a =>
      match a with
      | 0 => g r 1 = 3 ∧ g r 3 = 3
      | 1 => g r 0 = 3 ∧ g r 5 = 3
      | 2 => g r 2 = 3 ∧ g r 4 = 3
    have hall3_eq : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ a₁ a₂ : Fin 3,
        all3 r₁ a₁ → all3 r₂ a₂ → a₁ = a₂ := by
      intro r₁ r₂ hne a₁ a₂ h₁ h₂
      have hinter : ∀ p₁ p₂ : Fin 6,
          (∀ k : Fin 3, ksRayTuple 0 p₁ k ≠ ksRayTuple 1 p₂ k) → g r₁ p₁ ≠ g r₂ p₂ := by
        intro p₁ p₂ hp
        refine hc_adj _ _ fun k => ?_
        by_cases hk₁ : k = r₁
        · subst hk₁; simpa [ksRayTuple, ksRayTupleGen, hne] using hp 0
        · by_cases hk₂ : k = r₂
          · subst hk₂; simpa [ksRayTuple, ksRayTupleGen, hne.symm] using hp 1
          · simpa [ksRayTuple, ksRayTupleGen, hk₁, hk₂] using hp 2
      fin_cases a₁ <;> fin_cases a₂
      · rfl
      · exact (hinter 3 5 (by decide) (h₁.2.trans h₂.2.symm)).elim
      · exact (hinter 1 4 (by decide) (h₁.1.trans h₂.2.symm)).elim
      · exact (hinter 5 3 (by decide) (h₁.2.trans h₂.2.symm)).elim
      · rfl
      · exact (hinter 0 2 (by decide) (h₁.1.trans h₂.1.symm)).elim
      · exact (hinter 4 1 (by decide) (h₁.2.trans h₂.1.symm)).elim
      · exact (hinter 2 0 (by decide) (h₁.1.trans h₂.1.symm)).elim
      · rfl
    have hall3_same : ∀ r a₁ a₂ : Fin 3, all3 r a₁ → all3 r a₂ → a₁ = a₂ := by
      intro r a₁ a₂ h₁ h₂
      fin_cases a₁ <;> fin_cases a₂
      · rfl
      · exact ((hg_valid r).2 0 3 (by decide) (h₂.1.trans h₁.2.symm)).elim
      · exact ((hg_valid r).2 1 2 (by decide) (h₁.1.trans h₂.1.symm)).elim
      · exact ((hg_valid r).2 0 3 (by decide) (h₁.1.trans h₂.2.symm)).elim
      · rfl
      · exact ((hg_valid r).2 2 5 (by decide) (h₂.1.trans h₁.2.symm)).elim
      · exact ((hg_valid r).2 1 2 (by decide) (h₂.1.trans h₁.1.symm)).elim
      · exact ((hg_valid r).2 2 5 (by decide) (h₁.1.trans h₂.2.symm)).elim
      · rfl
    have hall3_global : ∀ r₁ r₂ a₁ a₂ : Fin 3, all3 r₁ a₁ → all3 r₂ a₂ → a₁ = a₂ := by
      intro r₁ r₂ a₁ a₂ h₁ h₂
      by_cases hrr : r₁ = r₂
      · subst hrr; exact hall3_same r₁ a₁ a₂ h₁ h₂
      · exact hall3_eq r₁ r₂ hrr a₁ a₂ h₁ h₂
    have hperm_forces_all3 : ∀ (u : Fin 3 → Fin 3) (r a : Fin 3),
        (∀ k : Fin 3, k ≠ r → u k ≠ a) → u r = a →
        c u = Fin.castLE (by decide) a → all3 r a := by
      intro u r a hu_ne hur hcu
      have hadj_ray (p : Fin 6) (hp1 : (ksPairs p).1 ≠ a) (hp2 : (ksPairs p).2 = a) :
          c u ≠ g r p := by
        refine hc_adj u (ksRayTuple r p) fun k => ?_
        dsimp [ksRayTuple, ksRayTupleGen]
        by_cases hkr : k = r
        · subst hkr; simp [hur, hp1.symm]
        · simp [hkr, hp2, hu_ne k hkr]
      have hd_r : (g r 1 = 0 ∨ g r 3 = 0 ∨ (g r 1 = 3 ∧ g r 3 = 3)) ∧
          (g r 0 = 1 ∨ g r 5 = 1 ∨ (g r 0 = 3 ∧ g r 5 = 3)) ∧
          (g r 2 = 2 ∨ g r 4 = 2 ∨ (g r 2 = 3 ∧ g r 4 = 3)) := by
        fin_cases r
        · exact hd0
        · exact hd1
        · exact hd2
      fin_cases a
      · have hne1 : g r 1 ≠ 0 := fun h => hadj_ray 1 (by decide) (by decide) (hcu.trans h.symm)
        have hne3 : g r 3 ≠ 0 := fun h => hadj_ray 3 (by decide) (by decide) (hcu.trans h.symm)
        rcases hd_r.1 with h | h | h
        · exact (hne1 h).elim
        · exact (hne3 h).elim
        · exact h
      · have hne0 : g r 0 ≠ 1 := fun h => hadj_ray 0 (by decide) (by decide) (hcu.trans h.symm)
        have hne5 : g r 5 ≠ 1 := fun h => hadj_ray 5 (by decide) (by decide) (hcu.trans h.symm)
        rcases hd_r.2.1 with h | h | h
        · exact (hne0 h).elim
        · exact (hne5 h).elim
        · exact h
      · have hne2 : g r 2 ≠ 2 := fun h => hadj_ray 2 (by decide) (by decide) (hcu.trans h.symm)
        have hne4 : g r 4 ≠ 2 := fun h => hadj_ray 4 (by decide) (by decide) (hcu.trans h.symm)
        rcases hd_r.2.2 with h | h | h
        · exact (hne2 h).elim
        · exact (hne4 h).elim
        · exact h
    let u0 : Fin 3 → Fin 3 := ![0, 1, 2]
    let u1 : Fin 3 → Fin 3 := ![1, 2, 0]
    let u2 : Fin 3 → Fin 3 := ![2, 0, 1]
    have h01_ne : c u0 ≠ c u1 := hc_adj u0 u1 (by decide)
    have h02_ne : c u0 ≠ c u2 := hc_adj u0 u2 (by decide)
    have h12_ne : c u1 ≠ c u2 := hc_adj u1 u2 (by decide)
    have hforce_u0 : ∀ a : Fin 3, c u0 = Fin.castLE (by decide) a → ∃ r, all3 r a := by
      intro a ha
      fin_cases a
      · exact ⟨0, hperm_forces_all3 u0 0 0 (by decide) rfl ha⟩
      · exact ⟨1, hperm_forces_all3 u0 1 1 (by decide) rfl ha⟩
      · exact ⟨2, hperm_forces_all3 u0 2 2 (by decide) rfl ha⟩
    have hforce_u1 : ∀ a : Fin 3, c u1 = Fin.castLE (by decide) a → ∃ r, all3 r a := by
      intro a ha
      fin_cases a
      · exact ⟨2, hperm_forces_all3 u1 2 0 (by decide) rfl ha⟩
      · exact ⟨0, hperm_forces_all3 u1 0 1 (by decide) rfl ha⟩
      · exact ⟨1, hperm_forces_all3 u1 1 2 (by decide) rfl ha⟩
    have hforce_u2 : ∀ a : Fin 3, c u2 = Fin.castLE (by decide) a → ∃ r, all3 r a := by
      intro a ha
      fin_cases a
      · exact ⟨1, hperm_forces_all3 u2 1 0 (by decide) rfl ha⟩
      · exact ⟨2, hperm_forces_all3 u2 2 1 (by decide) rfl ha⟩
      · exact ⟨0, hperm_forces_all3 u2 0 2 (by decide) rfl ha⟩
    have hex_two : ∃ a₁ a₂ : Fin 3, a₁ ≠ a₂ ∧ (∃ r₁, all3 r₁ a₁) ∧ (∃ r₂, all3 r₂ a₂) := by
      by_cases h0_3 : c u0 = 3
      · have h1_lt : (c u1).1 < 3 := by
          have := (c u1).2; have : c u1 ≠ 3 := h0_3 ▸ h01_ne.symm; omega
        have h2_lt : (c u2).1 < 3 := by
          have := (c u2).2; have : c u2 ≠ 3 := h0_3 ▸ h02_ne.symm; omega
        let a₁ : Fin 3 := ⟨(c u1).1, h1_lt⟩
        let a₂ : Fin 3 := ⟨(c u2).1, h2_lt⟩
        have ha₁₂ : a₁ ≠ a₂ := fun h => h12_ne (Fin.ext (congr_arg (fun z : Fin 3 => z.1) h))
        exact ⟨a₁, a₂, ha₁₂, hforce_u1 a₁ (Fin.ext rfl), hforce_u2 a₂ (Fin.ext rfl)⟩
      · by_cases h1_3 : c u1 = 3
        · have h0_lt : (c u0).1 < 3 := by have := (c u0).2; omega
          have h2_lt : (c u2).1 < 3 := by
            have := (c u2).2; have : c u2 ≠ 3 := h1_3 ▸ h12_ne.symm; omega
          let a₁ : Fin 3 := ⟨(c u0).1, h0_lt⟩
          let a₂ : Fin 3 := ⟨(c u2).1, h2_lt⟩
          have ha₁₂ : a₁ ≠ a₂ := fun h => h02_ne (Fin.ext (congr_arg (fun z : Fin 3 => z.1) h))
          exact ⟨a₁, a₂, ha₁₂, hforce_u0 a₁ (Fin.ext rfl), hforce_u2 a₂ (Fin.ext rfl)⟩
        · have h0_lt : (c u0).1 < 3 := by have := (c u0).2; omega
          have h1_lt : (c u1).1 < 3 := by have := (c u1).2; omega
          let a₁ : Fin 3 := ⟨(c u0).1, h0_lt⟩
          let a₂ : Fin 3 := ⟨(c u1).1, h1_lt⟩
          have ha₁₂ : a₁ ≠ a₂ := fun h => h01_ne (Fin.ext (congr_arg (fun z : Fin 3 => z.1) h))
          exact ⟨a₁, a₂, ha₁₂, hforce_u0 a₁ (Fin.ext rfl), hforce_u1 a₂ (Fin.ext rfl)⟩
    rcases hex_two with ⟨a₁, a₂, ha₁₂, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    exact ha₁₂ (hall3_global r₁ r₂ a₁ a₂ hr₁ hr₂)
  rw [Fin.sum_univ_three]
  cases hb0 : isTrueRayColoring (g 0) <;>
    cases hb1 : isTrueRayColoring (g 1) <;>
    cases hb2 : isTrueRayColoring (g 2)
  · exact (hat_least_one ⟨hb0, hb1, hb2⟩).elim
  · rfl
  · rfl
  · exact (hat_most_one 1 2 (by decide) ⟨hb1, hb2⟩).elim
  · rfl
  · exact (hat_most_one 0 2 (by decide) ⟨hb0, hb2⟩).elim
  · exact (hat_most_one 0 1 (by decide) ⟨hb0, hb1⟩).elim
  · exact (hat_most_one 0 1 (by decide) ⟨hb0, hb1⟩).elim

private def pairSwapInv : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private lemma pairSwapInv_fst (p : Fin 6) : (ksPairs (pairSwapInv p)).1 = (ksPairs p).2 := by
  fin_cases p <;> rfl

private lemma pairSwapInv_snd (p : Fin 6) : (ksPairs (pairSwapInv p)).2 = (ksPairs p).1 := by
  fin_cases p <;> rfl

private lemma isTrueRayColoring_complement_eq_false {g : Fin 6 → Fin 4}
    (hvalid :
      (∀ p : Fin 6, ∀ a : Fin 3,
        (∀ k : Fin 3, ksRayTuple 0 p k ≠ a) → g p ≠ Fin.castLE (by decide) a) ∧
      (∀ p₁ p₂ : Fin 6,
        (∀ k : Fin 3, ksRayTuple 0 p₁ k ≠ ksRayTuple 0 p₂ k) → g p₁ ≠ g p₂))
    (ht : isTrueRayColoring g = true) :
    isTrueRayColoring (fun p => g (pairSwapInv p)) = false := by
  have hd := (ksRay_dichotomy_of_valid g hvalid.1 hvalid.2).1 ht
  have e12 : g 1 ≠ g 2 := hvalid.2 1 2 (by decide)
  have e04 : g 0 ≠ g 4 := hvalid.2 0 4 (by decide)
  have e03 : g 0 ≠ g 3 := hvalid.2 0 3 (by decide)
  have e25 : g 2 ≠ g 5 := hvalid.2 2 5 (by decide)
  have e15 : g 1 ≠ g 5 := hvalid.2 1 5 (by decide)
  have e34 : g 3 ≠ g 4 := hvalid.2 3 4 (by decide)
  unfold isTrueRayColoring
  simp only [pairSwapInv, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  rcases hd with ⟨h0, h1⟩ | ⟨h2, h3⟩ | ⟨h4, h5⟩
  · refine ⟨⟨Or.inl (by rw [h1]; decide), Or.inl ?_⟩, Or.inl ?_⟩
    · intro hg3; exact e03 (h0.trans hg3.symm)
    · intro hg5; exact e15 (h1.trans hg5.symm)
  · refine ⟨⟨Or.inl ?_, Or.inl (by rw [h3]; decide)⟩, Or.inr ?_⟩
    · intro hg1; exact e12 (hg1.trans h2.symm)
    · intro hg4; exact e34 (h3.trans hg4.symm)
  · refine ⟨⟨Or.inr ?_, Or.inr ?_⟩, Or.inl (by rw [h5]; decide)⟩
    · intro hg0; exact e04 (hg0.trans h4.symm)
    · intro hg2; exact e25 (hg2.trans h5.symm)

lemma ray_at_most_one_of_pow {d : ℕ}
    (c : (Fin d → Fin 3) → Fin 4)
    (hc_adj : ∀ u v : Fin d → Fin 3, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin 3, c (fun _ => a) = Fin.castLE (by decide) a)
    {r₁ r₂ : Fin d} (hne : r₁ ≠ r₂) :
    ¬ (isTrueRayColoring (fun p => c (ksRayTupleGen r₁ p)) = true ∧
       isTrueRayColoring (fun p => c (ksRayTupleGen r₂ p)) = true) := by
  rintro ⟨ht₁, ht₂⟩
  let f3 : (Fin 3 → Fin 3) → (Fin d → Fin 3) :=
    fun t k => if k = r₁ then t 0 else if k = r₂ then t 1 else t 2
  let c3 : (Fin 3 → Fin 3) → Fin 4 := fun t => c (f3 t)
  have hc3_adj : ∀ u v : Fin 3 → Fin 3, (∀ i : Fin 3, u i ≠ v i) → c3 u ≠ c3 v := by
    intro u v huv
    refine hc_adj (f3 u) (f3 v) fun k => ?_
    dsimp [f3]
    split_ifs <;> exact huv _
  have hc3_const : ∀ a : Fin 3, c3 (fun _ => a) = Fin.castLE (by decide) a := by
    intro a
    have hf3a : f3 (fun _ => a) = fun _ => a := by
      funext k
      dsimp [f3]
      split_ifs <;> rfl
    change c (f3 (fun _ => a)) = Fin.castLE (by decide) a
    rw [hf3a]
    exact hc_const a
  have hsum := exact_one_true_ray_of_k3_cube_coloring c3 hc3_adj hc3_const
  have hg0 : (fun p => c3 (ksRayTuple 0 p)) = fun p => c (ksRayTupleGen r₁ p) := by
    funext p
    dsimp [c3]
    congr 1
    funext k
    dsimp [f3, ksRayTuple, ksRayTupleGen]
    split_ifs with h1 h2 <;> simp_all
  have hg1 : (fun p => c3 (ksRayTuple 1 p)) = fun p => c (ksRayTupleGen r₂ p) := by
    funext p
    dsimp [c3]
    congr 1
    funext k
    dsimp [f3, ksRayTuple, ksRayTupleGen]
    split_ifs with h1 h2 <;> simp_all
  rw [Fin.sum_univ_three] at hsum
  change (if isTrueRayColoring (fun p => c3 (ksRayTuple 0 p)) = true then 1 else 0) +
      (if isTrueRayColoring (fun p => c3 (ksRayTuple 1 p)) = true then 1 else 0) +
      (if isTrueRayColoring (fun p => c3 (ksRayTuple 2 p)) = true then 1 else 0) = 1 at hsum
  rw [hg0, hg1, ht₁, ht₂] at hsum
  simp only [↓reduceIte] at hsum
  omega

private lemma ray_valid_of_partition {d : ℕ} (c : (Fin d → Fin 3) → Fin 4)
    (hc_adj : ∀ u v : Fin d → Fin 3, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin 3, c (fun _ => a) = Fin.castLE (by decide) a)
    (P : Fin d → Bool) :
    let g : Fin 6 → Fin 4 := fun p =>
      c (fun k => if P k then (ksPairs p).1 else (ksPairs p).2)
    (∀ p : Fin 6, ∀ a : Fin 3,
      (∀ k : Fin 3, ksRayTuple 0 p k ≠ a) → g p ≠ Fin.castLE (by decide) a) ∧
    (∀ p₁ p₂ : Fin 6,
      (∀ k : Fin 3, ksRayTuple 0 p₁ k ≠ ksRayTuple 0 p₂ k) → g p₁ ≠ g p₂) := by
  intro g
  refine ⟨fun p a ha => ?_, fun p₁ p₂ hp => ?_⟩
  · rw [← hc_const a]
    refine hc_adj _ _ fun k => ?_
    by_cases hk : P k
    · simp only [hk, ↓reduceIte]
      exact ha 0
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact ha 1
  · refine hc_adj _ _ fun k => ?_
    by_cases hk : P k
    · simp only [hk, ↓reduceIte]
      exact hp 0
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact hp 1

private lemma ray_at_least_one_of_pow :
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (c : (Fin d → Fin 3) → Fin 4),
        (∀ u v : Fin d → Fin 3, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v) →
        (∀ a : Fin 3, c (fun _ => a) = Fin.castLE (by decide) a) →
        ∃ r : Fin d, isTrueRayColoring (fun p => c (ksRayTupleGen r p)) = true := by
  intro d hd
  induction hd with
  | refl =>
    intro c hc_adj hc_const
    have hsum := exact_one_true_ray_of_k3_cube_coloring c hc_adj hc_const
    by_contra hno
    push Not at hno
    have hzero : (∑ r : Fin 3,
        if isTrueRayColoring (fun p => c (ksRayTuple r p)) then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hrf : isTrueRayColoring (fun p => c (ksRayTuple r p)) = false :=
        Bool.eq_false_iff.mpr (hno r)
      simp [hrf]
    exact one_ne_zero (hsum.symm.trans hzero)
  | @step n hn ih =>
    have hn3 : 3 ≤ n := hn
    intro c hc_adj hc_const
    by_contra hno
    push Not at hno
    have hno_cast : ∀ r : Fin (n + 1),
        isTrueRayColoring (fun p => c (ksRayTupleGen r p)) = false :=
      fun r => Bool.eq_false_iff.mpr (hno r)
    let rA : Fin (n + 1) := ⟨n - 1, by omega⟩
    let rB : Fin (n + 1) := ⟨n, by omega⟩
    have hrAB : rA ≠ rB := by
      intro hEq
      have hval := congrArg Fin.val hEq
      change n - 1 = n at hval
      omega
    let collapse : (Fin n → Fin 3) → (Fin (n + 1) → Fin 3) :=
      fun t k => if hk : k.1 < n - 1 then t ⟨k.1, by omega⟩ else t ⟨n - 1, by omega⟩
    let c' : (Fin n → Fin 3) → Fin 4 := fun t => c (collapse t)
    have hc'_adj : ∀ u v : Fin n → Fin 3, (∀ k : Fin n, u k ≠ v k) → c' u ≠ c' v := by
      intro u v huv
      refine hc_adj (collapse u) (collapse v) fun k => ?_
      dsimp [collapse]
      split_ifs <;> exact huv _
    have hc'_const : ∀ a : Fin 3, c' (fun _ => a) = Fin.castLE (by decide) a := by
      intro a
      have hca : collapse (fun _ => a) = fun _ => a := by
        funext k
        dsimp [collapse]
        split_ifs <;> rfl
      change c (collapse (fun _ => a)) = Fin.castLE (by decide) a
      rw [hca]
      exact hc_const a
    obtain ⟨r₀, hr₀⟩ := ih c' hc'_adj hc'_const
    have hr₀_eq : r₀.1 = n - 1 := by
      by_contra hne
      have hr₀_lt : r₀.1 < n - 1 := by have := r₀.2; omega
      let r₀' : Fin (n + 1) := ⟨r₀.1, by omega⟩
      have hmatch : (fun p => c' (ksRayTupleGen r₀ p)) = fun p => c (ksRayTupleGen r₀' p) := by
        funext p
        dsimp [c']
        congr 1
        funext k
        dsimp [collapse, ksRayTupleGen]
        by_cases hk1 : k.1 < n - 1
        · simp only [hk1, ↓reduceDIte]
          have heq : ((⟨k.1, by omega⟩ : Fin n) = r₀) ↔ k = r₀' := by
            simp [Fin.ext_iff, r₀']
          rw [if_congr heq rfl rfl]
        · simp only [hk1, ↓reduceDIte]
          have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ r₀ := fun h => by
            have := congrArg Fin.val h; change n - 1 = r₀.1 at this; omega
          have h2 : k ≠ r₀' := fun h => by
            have := congrArg Fin.val h; change k.1 = r₀.1 at this; omega
          simp [h1, h2]
      rw [hmatch, hno_cast r₀'] at hr₀
      cases hr₀
    let P_block : Fin (n + 1) → Bool := fun k => decide (k = rA ∨ k = rB)
    let g_block : Fin 6 → Fin 4 :=
      fun p => c (fun k => if P_block k then (ksPairs p).1 else (ksPairs p).2)
    have hg_block_eq : g_block = fun p => c' (ksRayTupleGen r₀ p) := by
      funext p
      dsimp [g_block, c']
      congr 1
      funext k
      dsimp [collapse, ksRayTupleGen, P_block]
      by_cases hk_lt : k.1 < n - 1
      · have hk_ne_A : k ≠ rA := fun h => by
          have := congrArg Fin.val h; change k.1 = n - 1 at this; omega
        have hk_ne_B : k ≠ rB := fun h => by
          have := congrArg Fin.val h; change k.1 = n at this; omega
        have hk_ne_r0 : (⟨k.1, by omega⟩ : Fin n) ≠ r₀ := fun h => by
          have := congrArg Fin.val h; change k.1 = r₀.1 at this; omega
        simp [hk_lt, hk_ne_A, hk_ne_B, hk_ne_r0]
      · have hk_AB : k = rA ∨ k = rB := by
          have hk_lt_n1 : k.1 < n + 1 := k.2
          rcases (show k.1 = n - 1 ∨ k.1 = n by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hlast_eq : (⟨n - 1, by omega⟩ : Fin n) = r₀ := Fin.ext hr₀_eq.symm
        simp [hk_lt, hk_AB, hlast_eq]
    have hg_block_true : isTrueRayColoring g_block = true := by rw [hg_block_eq]; exact hr₀
    have hg_block_valid := ray_valid_of_partition c hc_adj hc_const P_block
    have hg_comp_false :
        isTrueRayColoring (fun p => g_block (pairSwapInv p)) = false :=
      isTrueRayColoring_complement_eq_false hg_block_valid hg_block_true
    let f_split : (Fin 3 → Fin 3) → (Fin (n + 1) → Fin 3) :=
      fun t k => if k = rA then t 1 else if k = rB then t 2 else t 0
    let c3 : (Fin 3 → Fin 3) → Fin 4 := fun t => c (f_split t)
    have hc3_adj : ∀ u v : Fin 3 → Fin 3, (∀ i : Fin 3, u i ≠ v i) → c3 u ≠ c3 v := by
      intro u v huv
      refine hc_adj (f_split u) (f_split v) fun k => ?_
      dsimp [f_split]
      split_ifs <;> exact huv _
    have hc3_const : ∀ a : Fin 3, c3 (fun _ => a) = Fin.castLE (by decide) a := by
      intro a
      have ha : f_split (fun _ => a) = fun _ => a := by
        funext k
        dsimp [f_split]
        split_ifs <;> rfl
      change c (f_split (fun _ => a)) = Fin.castLE (by decide) a
      rw [ha]
      exact hc_const a
    have hsum3 := exact_one_true_ray_of_k3_cube_coloring c3 hc3_adj hc3_const
    have hg3_0 : (fun p => c3 (ksRayTuple 0 p)) = fun p => g_block (pairSwapInv p) := by
      funext p
      dsimp [c3, g_block]
      congr 1
      funext k
      dsimp [f_split, ksRayTuple, ksRayTupleGen, P_block]
      rw [pairSwapInv_fst, pairSwapInv_snd]
      by_cases hA : k = rA
      · subst hA; simp
      · by_cases hB : k = rB
        · subst hB; simp [hA]
        · simp [hA, hB]
    have hg3_1 : (fun p => c3 (ksRayTuple 1 p)) = fun p => c (ksRayTupleGen rA p) := by
      funext p
      dsimp [c3]
      congr 1
      funext k
      dsimp [f_split, ksRayTuple, ksRayTupleGen]
      by_cases hA : k = rA
      · subst hA; simp
      · by_cases hB : k = rB
        · subst hB; simp [hA]
        · simp [hA, hB]
    have hg3_2 : (fun p => c3 (ksRayTuple 2 p)) = fun p => c (ksRayTupleGen rB p) := by
      funext p
      dsimp [c3]
      congr 1
      funext k
      dsimp [f_split, ksRayTuple, ksRayTupleGen]
      by_cases hA : k = rA
      · subst hA; simp [hrAB]
      · by_cases hB : k = rB
        · subst hB; simp [hA]
        · simp [hA, hB]
    rw [Fin.sum_univ_three] at hsum3
    change (if isTrueRayColoring (fun p => c3 (ksRayTuple 0 p)) = true then 1 else 0) +
        (if isTrueRayColoring (fun p => c3 (ksRayTuple 1 p)) = true then 1 else 0) +
        (if isTrueRayColoring (fun p => c3 (ksRayTuple 2 p)) = true then 1 else 0) = 1 at hsum3
    rw [hg3_0, hg3_1, hg3_2, hg_comp_false, hno_cast rA, hno_cast rB] at hsum3
    simp only [Bool.false_eq_true, ↓reduceIte] at hsum3
    omega

/-- **Arbitrary-Dimension Exact-One Lemma (`K_3^d`)**: for every $d \ge 3$ and every proper
4-coloring $c : (\mathrm{Fin}\,d \to \mathrm{Fin}\,3) \to \mathrm{Fin}\,4$ assigning colors
`0, 1, 2` to the three constant tuples, **exactly one** coordinate ray $r \in \mathrm{Fin}\,d$
receives `isTrueRayColoring = true` on its 6 binary-outcome tuples. -/
theorem exact_one_true_ray_of_k3_pow_coloring {d : ℕ} (hd : 3 ≤ d)
    (c : (Fin d → Fin 3) → Fin 4)
    (hc_adj : ∀ u v : Fin d → Fin 3, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin 3, c (fun _ => a) = Fin.castLE (by decide) a) :
    (∑ r : Fin d,
      if isTrueRayColoring (fun p => c (ksRayTupleGen r p)) then (1 : ℕ) else 0) = 1 := by
  obtain ⟨r₀, hr₀⟩ := ray_at_least_one_of_pow d hd c hc_adj hc_const
  rw [Finset.sum_eq_single r₀]
  · simp [hr₀]
  · intro r _ hne
    have hfalse : isTrueRayColoring (fun p => c (ksRayTupleGen r p)) = false := by
      by_contra htrue
      have hbt : isTrueRayColoring (fun p => c (ksRayTupleGen r p)) = true :=
        Bool.eq_true_of_not_eq_false htrue
      exact ray_at_most_one_of_pow c hc_adj hc_const hne ⟨hbt, hr₀⟩
    simp [hfalse]
  · intro hr₀_not; exact (hr₀_not (Finset.mem_univ r₀)).elim

/-! ## Section 2: Explicit 49-Ray, 36-Triad Kochen–Specker Unsatisfiability -/

/-- Explicit 49 nonzero integer rays in $\mathbb{Z}^3$ forming a 36-triad Kochen–Specker
configuration (indexed on `ℕ` for $O(1)$ kernel pattern-match reduction). -/
private def ksRays3DNat : ℕ → Fin 3 → ℤ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, -2] | 2 => ![0, 1, -1] | 3 => ![0, 1, 0]
  | 4 => ![0, 1, 1] | 5 => ![0, 1, 2] | 6 => ![0, 2, -1] | 7 => ![0, 2, 1]
  | 8 => ![1, -2, -1] | 9 => ![1, -2, 1] | 10 => ![1, -1, -2] | 11 => ![1, -1, -1]
  | 12 => ![1, -1, 0] | 13 => ![1, -1, 1] | 14 => ![1, -1, 2] | 15 => ![1, 0, -2]
  | 16 => ![1, 0, -1] | 17 => ![1, 0, 0] | 18 => ![1, 0, 1] | 19 => ![1, 0, 2]
  | 20 => ![1, 1, -2] | 21 => ![1, 1, -1] | 22 => ![1, 1, 0] | 23 => ![1, 1, 1]
  | 24 => ![1, 1, 2] | 25 => ![1, 2, -1] | 26 => ![1, 2, 1] | 27 => ![2, -1, -1]
  | 28 => ![2, -1, 1] | 29 => ![2, 0, -1] | 30 => ![2, 0, 1] | 31 => ![2, 1, -1]
  | 32 => ![2, 1, 1] | 33 => ![5, 2, 1] | 34 => ![5, -2, -1] | 35 => ![5, 2, -1]
  | 36 => ![5, -2, 1] | 37 => ![5, 1, 2] | 38 => ![5, -1, -2] | 39 => ![5, 1, -2]
  | 40 => ![5, -1, 2] | 41 => ![1, 5, -2] | 42 => ![1, 5, 2] | 43 => ![2, 5, 1]
  | 44 => ![2, -5, 1] | 45 => ![2, 5, -1] | 46 => ![2, -5, -1] | 47 => ![1, -5, -2]
  | 48 => ![1, -5, 2]
  | _ => ![0, 0, 1]

/-- The 49 nonzero integer rays in $\mathbb{Z}^3$ of the 36-triad Kochen–Specker system. -/
def ksRays3D (i : Fin 49) : Fin 3 → ℤ := ksRays3DNat i.1

/-- The 36 pairwise orthogonal triads over `ksRays3D` (indexed on `ℕ` for $O(1)$ reduction). -/
private def ksTriadsNat : ℕ → Fin 3 → Fin 49
  | 0 => ![0, 3, 17] | 1 => ![0, 12, 22] | 2 => ![1, 7, 17] | 3 => ![1, 8, 33]
  | 4 => ![1, 26, 34] | 5 => ![2, 4, 17] | 6 => ![2, 11, 32] | 7 => ![2, 23, 27]
  | 8 => ![3, 15, 30] | 9 => ![3, 16, 18] | 10 => ![3, 19, 29] | 11 => ![4, 13, 31]
  | 12 => ![4, 21, 28] | 13 => ![5, 6, 17] | 14 => ![5, 9, 35] | 15 => ![5, 25, 36]
  | 16 => ![6, 10, 37] | 17 => ![6, 24, 38] | 18 => ![7, 14, 39] | 19 => ![7, 20, 40]
  | 20 => ![8, 18, 21] | 21 => ![9, 16, 23] | 22 => ![10, 13, 22] | 23 => ![10, 30, 41]
  | 24 => ![11, 14, 22] | 25 => ![11, 18, 25] | 26 => ![12, 20, 23] | 27 => ![12, 21, 24]
  | 28 => ![13, 16, 26] | 29 => ![14, 29, 42] | 30 => ![15, 28, 43] | 31 => ![15, 32, 44]
  | 32 => ![19, 27, 45] | 33 => ![19, 31, 46] | 34 => ![20, 30, 47] | 35 => ![24, 29, 48]
  | _ => ![0, 3, 17]

/-- The 36 orthogonal triads `Fin 36 → Fin 3 → Fin 49`. -/
def ksTriads (t : Fin 36) : Fin 3 → Fin 49 := ksTriadsNat t.1

/-- Every ray in `ksRays3D` has strictly positive squared Euclidean norm. -/
theorem ksRays3D_sq_pos :
    ∀ i : Fin 49, 0 < ∑ m : Fin 3, ksRays3D i m * ksRays3D i m := by
  decide

/-- Distinct rays within each triad `ksTriads t` are orthogonal in $\mathbb{Z}^3$. -/
theorem ksTriads_orth :
    ∀ (t : Fin 36) (a b : Fin 3), a ≠ b →
      (∑ m : Fin 3, ksRays3D (ksTriads t a) m * ksRays3D (ksTriads t b) m) = 0 := by
  decide

/-- **36-Triad Kochen–Specker Theorem**: no Boolean valuation `val : Fin 49 → Bool` assigns `true`
to **exactly one** ray in each of the 36 triads `ksTriads`. -/
theorem not_exists_ksTriads_valuation (val : Fin 49 → Bool) :
    ¬ ∀ t : Fin 36, (∑ r : Fin 3, if val (ksTriads t r) then (1 : ℕ) else 0) = 1 := by
  intro h
  let b : Fin 49 → ℤ := fun i => if val i then 1 else 0
  have hb_01 (i : Fin 49) : b i = 0 ∨ b i = 1 := by dsimp [b]; split_ifs <;> omega
  have hb_nn (i : Fin 49) : 0 ≤ b i := by dsimp [b]; split_ifs <;> norm_num
  have ht (t : Fin 36) :
      b (ksTriads t 0) + b (ksTriads t 1) + b (ksTriads t 2) = 1 := by
    have ht' := congrArg (Nat.cast (R := ℤ)) (h t)
    rw [Fin.sum_univ_three] at ht'
    simpa [b] using ht'
  have e0 : b 0 + b 3 + b 17 = 1 := ht 0
  have e1 : b 0 + b 12 + b 22 = 1 := ht 1
  have e2 : b 1 + b 7 + b 17 = 1 := ht 2
  have e3 : b 1 + b 8 + b 33 = 1 := ht 3
  have e4 : b 1 + b 26 + b 34 = 1 := ht 4
  have e5 : b 2 + b 4 + b 17 = 1 := ht 5
  have e6 : b 2 + b 11 + b 32 = 1 := ht 6
  have e7 : b 2 + b 23 + b 27 = 1 := ht 7
  have e8 : b 3 + b 15 + b 30 = 1 := ht 8
  have e9 : b 3 + b 16 + b 18 = 1 := ht 9
  have e10 : b 3 + b 19 + b 29 = 1 := ht 10
  have e11 : b 4 + b 13 + b 31 = 1 := ht 11
  have e12 : b 4 + b 21 + b 28 = 1 := ht 12
  have e13 : b 5 + b 6 + b 17 = 1 := ht 13
  have e14 : b 5 + b 9 + b 35 = 1 := ht 14
  have e15 : b 5 + b 25 + b 36 = 1 := ht 15
  have e16 : b 6 + b 10 + b 37 = 1 := ht 16
  have e17 : b 6 + b 24 + b 38 = 1 := ht 17
  have e18 : b 7 + b 14 + b 39 = 1 := ht 18
  have e19 : b 7 + b 20 + b 40 = 1 := ht 19
  have e20 : b 8 + b 18 + b 21 = 1 := ht 20
  have e21 : b 9 + b 16 + b 23 = 1 := ht 21
  have e22 : b 10 + b 13 + b 22 = 1 := ht 22
  have e23 : b 10 + b 30 + b 41 = 1 := ht 23
  have e24 : b 11 + b 14 + b 22 = 1 := ht 24
  have e25 : b 11 + b 18 + b 25 = 1 := ht 25
  have e26 : b 12 + b 20 + b 23 = 1 := ht 26
  have e27 : b 12 + b 21 + b 24 = 1 := ht 27
  have e28 : b 13 + b 16 + b 26 = 1 := ht 28
  have e29 : b 14 + b 29 + b 42 = 1 := ht 29
  have e30 : b 15 + b 28 + b 43 = 1 := ht 30
  have e31 : b 15 + b 32 + b 44 = 1 := ht 31
  have e32 : b 19 + b 27 + b 45 = 1 := ht 32
  have e33 : b 19 + b 31 + b 46 = 1 := ht 33
  have e34 : b 20 + b 30 + b 47 = 1 := ht 34
  have e35 : b 24 + b 29 + b 48 = 1 := ht 35
  rcases hb_01 0 with h0 | h0 <;> rcases hb_01 2 with h2 | h2 <;>
    rcases hb_01 3 with h3 | h3 <;> rcases hb_01 12 with h12 | h12
  · have hc :
        -(b 0 + b 3 + b 17 - 1) - 2 * (b 0 + b 12 + b 22 - 1) + (b 2 + b 4 + b 17 - 1) -
        (b 2 + b 11 + b 32 - 1) - (b 3 + b 15 + b 30 - 1) - (b 3 + b 16 + b 18 - 1) -
        (b 3 + b 19 + b 29 - 1) - (b 4 + b 13 + b 31 - 1) + (b 8 + b 18 + b 21 - 1) +
        (b 9 + b 16 + b 23 - 1) + (b 10 + b 13 + b 22 - 1) + (b 11 + b 14 + b 22 - 1) -
        (b 12 + b 20 + b 23 - 1) - (b 12 + b 21 + b 24 - 1) + (b 15 + b 32 + b 44 - 1) +
        (b 19 + b 31 + b 46 - 1) + (b 20 + b 30 + b 47 - 1) + (b 24 + b 29 + b 48 - 1) = 0 := by
      linear_combination -e0 - 2 * e1 + e5 - e6 - e8 - e9 - e10 - e11 + e20 + e21 + e22 + e24 -
        e26 - e27 + e31 + e33 + e34 + e35
    linarith only [hc, h0, h2, h3, h12, hb_nn 8, hb_nn 9, hb_nn 10, hb_nn 14, hb_nn 44, hb_nn 46,
      hb_nn 47, hb_nn 48]
  · have hc :
        -(b 0 + b 3 + b 17 - 1) + 2 * (b 0 + b 12 + b 22 - 1) + (b 2 + b 4 + b 17 - 1) -
        (b 2 + b 23 + b 27 - 1) - (b 3 + b 15 + b 30 - 1) - (b 3 + b 16 + b 18 - 1) -
        (b 3 + b 19 + b 29 - 1) - (b 4 + b 21 + b 28 - 1) - (b 10 + b 13 + b 22 - 1) +
        (b 10 + b 30 + b 41 - 1) - (b 11 + b 14 + b 22 - 1) + (b 11 + b 18 + b 25 - 1) +
        (b 12 + b 20 + b 23 - 1) + (b 12 + b 21 + b 24 - 1) + (b 13 + b 16 + b 26 - 1) +
        (b 14 + b 29 + b 42 - 1) + (b 15 + b 28 + b 43 - 1) + (b 19 + b 27 + b 45 - 1) = 0 := by
      linear_combination -e0 + 2 * e1 + e5 - e7 - e8 - e9 - e10 - e12 - e22 + e23 - e24 + e25 +
        e26 + e27 + e28 + e29 + e30 + e32
    linarith only [hc, h0, h2, h3, h12, hb_nn 20, hb_nn 24, hb_nn 25, hb_nn 26, hb_nn 41, hb_nn 42,
      hb_nn 43, hb_nn 45]
  · have hc :
        2 * (b 0 + b 3 + b 17 - 1) - (b 0 + b 12 + b 22 - 1) - (b 2 + b 4 + b 17 - 1) +
        (b 3 + b 16 + b 18 - 1) + (b 4 + b 21 + b 28 - 1) - (b 5 + b 6 + b 17 - 1) +
        (b 5 + b 25 + b 36 - 1) + (b 6 + b 24 + b 38 - 1) + (b 11 + b 14 + b 22 - 1) -
        (b 11 + b 18 + b 25 - 1) - (b 12 + b 21 + b 24 - 1) = 0 := by
      linear_combination 2 * e0 - e1 - e5 + e9 + e12 - e13 + e15 + e17 + e24 - e25 - e27
    linarith only [hc, h0, h2, h3, h12, hb_nn 14, hb_nn 16, hb_nn 28, hb_nn 36, hb_nn 38]
  · have hc :
        2 * (b 0 + b 3 + b 17 - 1) + (b 0 + b 12 + b 22 - 1) - (b 2 + b 4 + b 17 - 1) +
        (b 3 + b 16 + b 18 - 1) + (b 4 + b 13 + b 31 - 1) - (b 5 + b 6 + b 17 - 1) +
        (b 5 + b 9 + b 35 - 1) + (b 6 + b 10 + b 37 - 1) - (b 9 + b 16 + b 23 - 1) -
        (b 10 + b 13 + b 22 - 1) + (b 12 + b 20 + b 23 - 1) = 0 := by
      linear_combination 2 * e0 + e1 - e5 + e9 + e11 - e13 + e14 + e16 - e21 - e22 + e26
    linarith only [hc, h0, h2, h3, h12, hb_nn 18, hb_nn 20, hb_nn 31, hb_nn 35, hb_nn 37]
  · linarith only [e0, e5, h0, h2, h3, hb_nn 4]
  · linarith only [e0, e5, h0, h2, h3, hb_nn 4]
  · have hc :
        (b 0 + b 3 + b 17 - 1) - (b 0 + b 12 + b 22 - 1) - (b 1 + b 7 + b 17 - 1) +
        (b 1 + b 26 + b 34 - 1) + (b 2 + b 23 + b 27 - 1) + (b 3 + b 16 + b 18 - 1) +
        (b 7 + b 20 + b 40 - 1) + (b 10 + b 13 + b 22 - 1) - (b 12 + b 20 + b 23 - 1) -
        (b 13 + b 16 + b 26 - 1) = 0 := by
      linear_combination e0 - e1 - e2 + e4 + e7 + e9 + e19 + e22 - e26 - e28
    linarith only [hc, h0, h2, h3, h12, hb_nn 10, hb_nn 18, hb_nn 27, hb_nn 34, hb_nn 40]
  · have hc :
        (b 0 + b 3 + b 17 - 1) + (b 0 + b 12 + b 22 - 1) - (b 1 + b 7 + b 17 - 1) +
        (b 1 + b 8 + b 33 - 1) + (b 2 + b 11 + b 32 - 1) + (b 3 + b 16 + b 18 - 1) +
        (b 7 + b 14 + b 39 - 1) - (b 8 + b 18 + b 21 - 1) - (b 11 + b 14 + b 22 - 1) +
        (b 12 + b 21 + b 24 - 1) = 0 := by
      linear_combination e0 + e1 - e2 + e3 + e6 + e9 + e18 - e20 - e24 + e27
    linarith only [hc, h0, h2, h3, h12, hb_nn 16, hb_nn 24, hb_nn 32, hb_nn 33, hb_nn 39]
  · have hc :
        2 * (b 0 + b 3 + b 17 - 1) + (b 0 + b 12 + b 22 - 1) - 2 * (b 2 + b 4 + b 17 - 1) -
        (b 2 + b 11 + b 32 - 1) - (b 2 + b 23 + b 27 - 1) - (b 3 + b 15 + b 30 - 1) -
        (b 3 + b 16 + b 18 - 1) - (b 3 + b 19 + b 29 - 1) + (b 4 + b 13 + b 31 - 1) +
        (b 4 + b 21 + b 28 - 1) + (b 9 + b 16 + b 23 - 1) - (b 10 + b 13 + b 22 - 1) +
        (b 10 + b 30 + b 41 - 1) + (b 11 + b 18 + b 25 - 1) - (b 12 + b 21 + b 24 - 1) +
        (b 15 + b 32 + b 44 - 1) + (b 19 + b 27 + b 45 - 1) + (b 24 + b 29 + b 48 - 1) = 0 := by
      linear_combination 2 * e0 + e1 - 2 * e5 - e6 - e7 - e8 - e9 - e10 + e11 + e12 + e21 - e22 +
        e23 + e25 - e27 + e31 + e32 + e35
    linarith only [hc, h0, h2, h3, h12, hb_nn 9, hb_nn 25, hb_nn 28, hb_nn 31, hb_nn 41, hb_nn 44,
      hb_nn 45, hb_nn 48]
  · linarith only [e1, h0, h12, hb_nn 22]
  · linarith only [e0, h0, h3, hb_nn 17]
  · linarith only [e0, h0, h3, hb_nn 17]
  · have hc :
        (b 0 + b 12 + b 22 - 1) + 2 * (b 2 + b 4 + b 17 - 1) + (b 2 + b 11 + b 32 - 1) +
        (b 2 + b 23 + b 27 - 1) - (b 3 + b 15 + b 30 - 1) - (b 3 + b 16 + b 18 - 1) -
        (b 3 + b 19 + b 29 - 1) - (b 4 + b 13 + b 31 - 1) - (b 4 + b 21 + b 28 - 1) +
        (b 8 + b 18 + b 21 - 1) - (b 11 + b 14 + b 22 - 1) - (b 12 + b 20 + b 23 - 1) +
        (b 13 + b 16 + b 26 - 1) + (b 14 + b 29 + b 42 - 1) + (b 15 + b 28 + b 43 - 1) +
        (b 19 + b 31 + b 46 - 1) + (b 20 + b 30 + b 47 - 1) = 0 := by
      linear_combination e1 + 2 * e5 + e6 + e7 - e8 - e9 - e10 - e11 - e12 + e20 - e24 - e26 +
        e28 + e29 + e30 + e33 + e34
    linarith only [hc, h0, h2, h3, h12, hb_nn 8, hb_nn 17, hb_nn 26, hb_nn 27, hb_nn 32, hb_nn 42,
      hb_nn 43, hb_nn 46, hb_nn 47]
  · linarith only [e1, h0, h12, hb_nn 22]
  · linarith only [e0, h0, h3, hb_nn 17]
  · linarith only [e0, h0, h3, hb_nn 17]

end Papers.arxiv_2503_23206
