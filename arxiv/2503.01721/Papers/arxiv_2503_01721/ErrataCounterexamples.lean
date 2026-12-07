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

public import Papers.arxiv_2503_01721.StructureAndHyperbolic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Standing-Assumption-Compliant Counterexamples for Compiled-Source Boundary Cases

This module formalizes six verified counterexamples on canonical quadratic-form and Cayley-graph
carriers for boundary cases in Nico Lorenz and Marc Christian Zimmermann,
*Diameter and Girth of Representation Graphs of Quadratic Forms* (`arXiv:2503.01721v1`):

1. **Conjecture 3.2 (`main.tex:485–492`)**:
   Conjecture 3.2 proposes `diam(G_{ℍ, a}) = 4` whenever `|F| = f ≤ 9` (`a ∈ Fˣ`). Over `𝔽_8`
   (`GaloisField 2 3`, `f = 8 ≤ 9`) and any `a ≠ 0`, `G_{ℍ, a}` is connected with exact diameter
   `ediam(G_{ℍ, a}) = 3 ≠ 4`; over `𝔽_2`, `𝔽_3`, and `𝔽_4` (`f ≤ 4 ≤ 9`), `G_{ℍ, 1}` is
   disconnected with `ediam(G_{ℍ, 1}) = ⊤ ≠ 4`.
2. **Sum-Set Decompositions (Lemma 3.12, Tables 3–4, `main.tex:703–731`)**:
   For the hyperbolic plane `q = ℍ` (`dim = 2`, isotropic, polar-nondegenerate) and `a ≠ b` in
   `Fˣ`, nonzero isotropic vectors on the coordinate axes admit unique decompositions in
   `V_a + V_b`:
   - Over `ZMod 3` with `a = 1, b = 2` (`char ≠ 2`, `¬ IsSquare (1 * 2)`, `k = 2`), `w = ![2, 0]`
     is nonzero with a unique pair in `V_1 × V_2` summing to `w`; there are `4 = 2 * k ≠ 0` such
     nonzero vectors and `|V_1 + V_2| = 4 ≠ k ^ 2 / 2 = 2`.
   - Over `ZMod 5` with `a = 1, b = 4` (`char ≠ 2`, `IsSquare (1 * 4)`, `a ≠ b`, `k = 4`), there
     are `16 = 4 * k ≠ 2 * k = 8` nonzero vectors with a unique decomposition and
     `|V_1 + V_4| = 16 ≠ k * (k + 2) / 2 = 12`.
   - Over `GaloisField 2 2` (`|F| = 4`, `char = 2`, `k = 3`), for `a = 1` and `b ∉ {0, 1}`
     (`IsSquare (1 * b)`), there are `9 = 3 * k ≠ k = 3` nonzero vectors with a unique
     decomposition and `|V_1 + V_b| = 9 ≠ k * (k + 1) / 2 = 6`.
3. **Triangle Subform Characterization (Lemma 4.1, `main.tex:941–951`)**:
   Over `ZMod 3`, for `q = ⟨1, 1⟩`, `a = 1`, `v = ![1, 0]`, `w = ![0, 1]`, and
   `W = span(v, w) = ⊤`, the walk `(0, v, -v, 0)` is a triangle in `G_{q, 1}` contained in `W`,
   while `q|_W` is neither equivalent to `[1, 1⁻¹]` (which is polar-degenerate in characteristic
   `3`) nor to `⟨1⟩` (`finrank W = 2 ≠ 1`).
4. **Girth Table in Characteristic `3` (Theorem 4.2, Table 5, `main.tex:983–988`)**:
   Over `GaloisField 3 2` (`|F| = 9 ≠ 3`), `q = ℍ` (`dim = 2`) is polar-nondegenerate and not
   equivalent to `[1, 1⁻¹]`, yet `G_{ℍ, 1}` has girth `egirth = 3 ≠ 4`, witnessed by the triangle
   `(0, ![1, 1], ![-1, -1], 0)`.
5. **Orthogonal-Splitting `3`-Cycle Count (Lemma 4.5(b), `main.tex:1088–1090`)**:
   Over `ZMod 3` (`char ≠ 2`), for `q = ⟨1, 1⟩ ≅ ⟨1⟩ ⊥ q'` with `q' = ⟨1⟩` and `a = 1`, the
   expression `|V_{q, 1}| * |V_{q', 3}| / 2` evaluates to `4 * 1 / 2 = 2` because `0 ∈ V_{q', 0}`,
   whereas all `2` unoriented `3`-cycles through `0` in `G_{q, 1}` have `1`-dimensional vertex
   span (`c_1 = 2` and `c_2 = 0 ≠ 2`).
6. **Concluding `4`-Cycle Example (`main.tex:1263–1269`)**:
   Over `ZMod 2`, for the `4`-dimensional polar-nondegenerate form `q = ℍ ⊥ [1, 1]`:
   - When `a = 1`, `G_{q, 1}` has girth `egirth = 3 ≠ 4`, while each of the `15` nonzero vertices
     `w` has `6` length-`2` paths from `0`, yielding `cycleCountAt 4 0 = 225` and
     `cycleCount 4 = 900`.
   - When `a = 0` (the Table 5 girth-`4` case), `G_{q, 0}` has `egirth = 4`,
     `cycleCountAt 4 0 = 10`, and `cycleCount 4 = 40`.
-/

public section

open scoped Pointwise
open QuadraticMap QuadraticForm SimpleGraph

namespace Papers.arxiv_2503_01721

local instance instFactPrimeTwo_ErrataCounterexamples : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrimeThree_ErrataCounterexamples : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFive_ErrataCounterexamples : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Conjecture 3.2 (`main.tex:485–492`): Hyperbolic Plane over `𝔽_8` and `|F| ≤ 4` -/

section Conjecture32

/-- Over any finite field `F` with `|F| ≤ 4` and any `a ≠ 0`, `G_{ℍ, a}` is disconnected and
therefore has extended diameter `ediam = ⊤`. -/
theorem ediam_hyperbolicPlane₂_eq_top_of_card_le_four {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F ≤ 4) {a : F} (ha : a ≠ 0) :
    (repGraph (hyperbolicPlane₂ F) a).ediam = ⊤ := by
  have hnot_conn : ¬ (repGraph (hyperbolicPlane₂ F) a).Connected := by
    rw [(hyperbolicPlane₂_connected_iff_and_ediam_le_four ha).1]
    rintro (hinf | h5)
    · exact not_finite F
    · omega
  by_contra hne
  exact hnot_conn ((repGraph (hyperbolicPlane₂ F) a).connected_iff_ediam_ne_top.mpr hne)

/-- Small-field boundary cases (`f ∈ {2, 3, 4} ≤ 9`) of Conjecture 3.2: over `ZMod 2`, `ZMod 3`,
and `GaloisField 2 2`, `G_{ℍ, 1}` is disconnected and has `ediam = ⊤ ≠ 4`. -/
theorem counterexample_conjecture_3_2_small_fields :
    (repGraph (hyperbolicPlane₂ (ZMod 2)) 1).ediam = ⊤ ∧
      (repGraph (hyperbolicPlane₂ (ZMod 3)) 1).ediam = ⊤ ∧
      (repGraph (hyperbolicPlane₂ (GaloisField 2 2)) 1).ediam = ⊤ := by
  have hc2 : Nat.card (ZMod 2) ≤ 4 := by rw [Nat.card_zmod]; decide
  have hc3 : Nat.card (ZMod 3) ≤ 4 := by rw [Nat.card_zmod]; decide
  have hc4 : Nat.card (GaloisField 2 2) ≤ 4 := by
    have h4 : Nat.card (GaloisField 2 2) = 4 := by simpa using GaloisField.card 2 2 (by decide)
    omega
  exact ⟨ediam_hyperbolicPlane₂_eq_top_of_card_le_four hc2 one_ne_zero,
    ediam_hyperbolicPlane₂_eq_top_of_card_le_four hc3 one_ne_zero,
    ediam_hyperbolicPlane₂_eq_top_of_card_le_four hc4 one_ne_zero⟩

private lemma adj_add_of_mem_valueSet_hyperbolicPlane₂ {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    (z d : Fin 2 → F) (hd : d ∈ valueSet (hyperbolicPlane₂ F) a) :
    (repGraph (hyperbolicPlane₂ F) a).Adj z (z + d) := by
  rw [repGraph_adj]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hd0 : d = 0 := left_eq_add.mp h
    rw [mem_valueSet, hd0, map_zero] at hd
    exact ha hd.symm
  · have hsub : z - (z + d) = -d := by abel
    rw [hsub, QuadraticMap.map_neg]
    exact hd

private lemma edist_zero_add_two_le_two {F : Type*} [Field F] {d₁ d₂ : Fin 2 → F}
    (h₁ : d₁ ∈ valueSet (hyperbolicPlane₂ F) 1) (h₂ : d₂ ∈ valueSet (hyperbolicPlane₂ F) 1) :
    (repGraph (hyperbolicPlane₂ F) 1).edist 0 (d₁ + d₂) ≤ 2 := by
  have hadj1 : (repGraph (hyperbolicPlane₂ F) 1).Adj 0 d₁ := by
    simpa using adj_add_of_mem_valueSet_hyperbolicPlane₂ (F := F) one_ne_zero 0 d₁ h₁
  have hadj2 : (repGraph (hyperbolicPlane₂ F) 1).Adj d₁ (d₁ + d₂) :=
    adj_add_of_mem_valueSet_hyperbolicPlane₂ (F := F) one_ne_zero d₁ d₂ h₂
  calc (repGraph (hyperbolicPlane₂ F) 1).edist 0 (d₁ + d₂)
      ≤ (repGraph (hyperbolicPlane₂ F) 1).edist 0 d₁ +
          (repGraph (hyperbolicPlane₂ F) 1).edist d₁ (d₁ + d₂) := SimpleGraph.edist_triangle
    _ = 1 + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj1,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj2]
    _ = 2 := by norm_num

private lemma edist_zero_add_three_le_three {F : Type*} [Field F] {d₁ d₂ d₃ : Fin 2 → F}
    (h₁ : d₁ ∈ valueSet (hyperbolicPlane₂ F) 1) (h₂ : d₂ ∈ valueSet (hyperbolicPlane₂ F) 1)
    (h₃ : d₃ ∈ valueSet (hyperbolicPlane₂ F) 1) :
    (repGraph (hyperbolicPlane₂ F) 1).edist 0 (d₁ + d₂ + d₃) ≤ 3 := by
  have h12 := edist_zero_add_two_le_two h₁ h₂
  have hadj3 : (repGraph (hyperbolicPlane₂ F) 1).Adj (d₁ + d₂) (d₁ + d₂ + d₃) :=
    adj_add_of_mem_valueSet_hyperbolicPlane₂ (F := F) one_ne_zero (d₁ + d₂) d₃ h₃
  calc (repGraph (hyperbolicPlane₂ F) 1).edist 0 (d₁ + d₂ + d₃)
      ≤ (repGraph (hyperbolicPlane₂ F) 1).edist 0 (d₁ + d₂) +
          (repGraph (hyperbolicPlane₂ F) 1).edist (d₁ + d₂) (d₁ + d₂ + d₃) :=
        SimpleGraph.edist_triangle
    _ ≤ 2 + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj3]
        gcongr
    _ = 3 := by norm_num

/-- Over `GaloisField 2 3` (`𝔽_8`) and any `a ≠ 0`, the representation graph `G_{ℍ, a}` of the
hyperbolic plane has exact extended diameter `3`. -/
theorem ediam_hyperbolicPlane₂_gf8 {a : GaloisField 2 3} (ha : a ≠ 0) :
    (repGraph (hyperbolicPlane₂ (GaloisField 2 3)) a).ediam = 3 := by
  classical
  let F := GaloisField 2 3
  let _ : Fintype F := Fintype.ofFinite F
  have hnat8 : Nat.card F = 8 := by simpa [F] using GaloisField.card 2 3 (by decide)
  have hcard8 : Fintype.card F = 8 := Nat.card_eq_fintype_card.symm.trans hnat8
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hediam1_le : (repGraph (hyperbolicPlane₂ F) 1).ediam ≤ 3 := by
    have hiso_le :=
      ((hyperbolicPlane₂_connected_iff_and_ediam_le_four (F := F) one_ne_zero).2
        (Or.inr (by omega))).1
    have hb_le : ∀ b : F, (repGraph (hyperbolicPlane₂ F) 1).edist 0 ![b, 1] ≤ 3 := by
      intro b
      by_cases hb0 : b = 0
      · subst hb0
        exact hiso_le ![0, 1] (by simp)
      · by_cases hb1 : b = 1
        · subst hb1
          have hadj : (repGraph (hyperbolicPlane₂ F) 1).Adj 0 ![1, 1] := by
            simpa using adj_add_of_mem_valueSet_hyperbolicPlane₂ (F := F)
              one_ne_zero 0 ![1, 1] (by simp)
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          norm_num
        · have hb7 : b ^ 7 - 1 = 0 := by
            have hu : (Units.mk0 b hb0) ^ 7 = 1 := by
              have hpow := pow_card_eq_one (x := Units.mk0 b hb0)
              rw [Fintype.card_units, hcard8] at hpow
              exact hpow
            exact sub_eq_zero.mpr (congrArg Units.val hu)
          have hfac : ((b - 1) * (b ^ 3 + b + 1)) * (b ^ 3 + b ^ 2 + 1) = 0 := by
            linear_combination hb7 + (b ^ 4 - b ^ 3) * h2
          rcases mul_eq_zero.mp hfac with hleft | hB
          · have hA : b ^ 3 + b + 1 = 0 :=
              (mul_eq_zero.mp hleft).resolve_left (sub_ne_zero.mpr hb1)
            let d₁ : Fin 2 → F := ![b ^ 2 + b, b + 1]
            let d₂ : Fin 2 → F := ![b ^ 2 + b + 1, b ^ 2]
            let d₃ : Fin 2 → F := ![b + 1, b ^ 2 + b]
            have hd₁ : d₁ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
              simp only [d₁, mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              linear_combination hA + (b ^ 2 - 1) * h2
            have hd₂ : d₂ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
              simp only [d₂, mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              linear_combination (b + 1) * hA - (b + 1) * h2
            have hd₃ : d₃ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
              simp only [d₃, mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              linear_combination hA + (b ^ 2 - 1) * h2
            have hsum : d₁ + d₂ + d₃ = ![b, 1] := by
              ext i; fin_cases i
              · change (b ^ 2 + b) + (b ^ 2 + b + 1) + (b + 1) = b
                linear_combination (b ^ 2 + b + 1) * h2
              · change (b + 1) + b ^ 2 + (b ^ 2 + b) = 1
                linear_combination (b ^ 2 + b) * h2
            rw [← hsum]
            exact edist_zero_add_three_le_three hd₁ hd₂ hd₃
          · let d₁ : Fin 2 → F := ![b ^ 2, b + 1]
            let d₂ : Fin 2 → F := ![b ^ 2 + b, b]
            have hd₁ : d₁ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
              simp only [d₁, mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              linear_combination hB - h2
            have hd₂ : d₂ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
              simp only [d₂, mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              linear_combination hB - h2
            have hsum : d₁ + d₂ = ![b, 1] := by
              ext i; fin_cases i
              · change b ^ 2 + (b ^ 2 + b) = b
                linear_combination b ^ 2 * h2
              · change (b + 1) + b = 1
                linear_combination b * h2
            rw [← hsum]
            exact (edist_zero_add_two_le_two hd₁ hd₂).trans (by norm_num)
    rw [ediam_repGraph_eq_iSup_nonzero]
    refine iSup_le fun v ↦ ?_
    by_cases hv0 : v = 0
    · subst hv0; simp
    · by_cases hqv : hyperbolicPlane₂ F v = 0
      · exact hiso_le v hqv
      · have hvb_ne : (![hyperbolicPlane₂ F v, 1] : Fin 2 → F) ≠ 0 :=
          fun h0 ↦ one_ne_zero (congrFun h0 1)
        have hdist := edist_repGraph_eq_of_map_sub_eq (isNondegeneratePolar_hyperbolicPlane₂ F) 1
          (sub_ne_zero.mpr hv0) (sub_ne_zero.mpr hvb_ne) (by simp)
        rw [hdist]
        exact hb_le (hyperbolicPlane₂ F v)
  have hediam1 : (repGraph (hyperbolicPlane₂ F) 1).ediam = 3 :=
    le_antisymm hediam1_le (three_le_ediam_hyperbolicPlane₂ one_ne_zero)
  obtain ⟨iso⟩ := nonempty_repGraphIso_of_similarity
    (mem_similarityFactorGroup_hyperbolicPlane₂ F (Units.mk0 a ha)) 1
  have hiso_ediam : (repGraph (hyperbolicPlane₂ F) ((Units.mk0 a ha : F) * 1)).ediam =
      (repGraph (hyperbolicPlane₂ F) 1).ediam := SimpleGraph.Iso.ediam_eq iso
  simpa [F, hediam1] using hiso_ediam

/-- Connected counterexample to Conjecture 3.2 (`arXiv:2503.01721v1`, `main.tex:485–492`): over
`GaloisField 2 3` (`|F| = 8 ≤ 9`) and `a = 1 ≠ 0`, `hyperbolicPlane₂ (GaloisField 2 3)` is
polar-nondegenerate and `G_{ℍ, 1}` is connected, yet `ediam(G_{ℍ, 1}) = 3 ≠ 4`. -/
theorem counterexample_conjecture_3_2_gf8 :
    IsNondegeneratePolar (hyperbolicPlane₂ (GaloisField 2 3)) ∧
      Nat.card (GaloisField 2 3) = 8 ∧
      (repGraph (hyperbolicPlane₂ (GaloisField 2 3)) 1).Connected ∧
      (repGraph (hyperbolicPlane₂ (GaloisField 2 3)) 1).ediam = 3 ∧
      (repGraph (hyperbolicPlane₂ (GaloisField 2 3)) 1).ediam ≠ 4 := by
  have hcard : Nat.card (GaloisField 2 3) = 8 := by simpa using GaloisField.card 2 3 (by decide)
  have hconn : (repGraph (hyperbolicPlane₂ (GaloisField 2 3)) 1).Connected :=
    (hyperbolicPlane₂_connected_iff_and_ediam_le_four one_ne_zero).1.mpr (Or.inr (by omega))
  have hediam : (repGraph (hyperbolicPlane₂ (GaloisField 2 3)) 1).ediam = 3 :=
    ediam_hyperbolicPlane₂_gf8 one_ne_zero
  exact ⟨isNondegeneratePolar_hyperbolicPlane₂ (GaloisField 2 3), hcard, hconn, hediam,
    by rw [hediam]; decide⟩

end Conjecture32

/-! ### 2. Sum-Set Decompositions (Lemma 3.12, Tables 3–4, `main.tex:703–731`) -/

section SumSetDecompositions

private theorem natCard_uniqueDecomp_and_add_of_injective {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {q : QuadraticForm F V} {a b : F}
    (hne0 : ∀ u ∈ valueSet q a, ∀ v ∈ valueSet q b, u + v ≠ 0)
    (hinj : ∀ u₁ ∈ valueSet q a, ∀ v₁ ∈ valueSet q b, ∀ u₂ ∈ valueSet q a, ∀ v₂ ∈ valueSet q b,
      u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    Nat.card {w : V | w ≠ 0 ∧
        ∃! uv : V × V, uv.1 ∈ valueSet q a ∧ uv.2 ∈ valueSet q b ∧ uv.1 + uv.2 = w} =
      Nat.card (valueSet q a) * Nat.card (valueSet q b) ∧
    Nat.card ↥(valueSet q a + valueSet q b) =
      Nat.card (valueSet q a) * Nat.card (valueSet q b) := by
  have huniq : ∀ {u v : V}, u ∈ valueSet q a → v ∈ valueSet q b →
      ∃! uv : V × V, uv.1 ∈ valueSet q a ∧ uv.2 ∈ valueSet q b ∧ uv.1 + uv.2 = u + v := by
    intro u v hu hv
    refine ⟨(u, v), ⟨hu, hv, rfl⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', heq⟩
    obtain ⟨rfl, rfl⟩ := hinj u' hu' v' hv' u hu v hv heq
    rfl
  let Φ : valueSet q a × valueSet q b →
      {w : V | w ≠ 0 ∧
        ∃! uv : V × V, uv.1 ∈ valueSet q a ∧ uv.2 ∈ valueSet q b ∧ uv.1 + uv.2 = w} :=
    fun p ↦ ⟨p.1.1 + p.2.1, hne0 p.1.1 p.1.2 p.2.1 p.2.2, huniq p.1.2 p.2.2⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨w, _, ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, _⟩⟩ ↦ ?_⟩
    · have hsum : p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := hinj p₁.1.1 p₁.1.2 p₁.2.1 p₁.2.2 p₂.1.1 p₂.1.2 p₂.2.1 p₂.2.2 hsum
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩
  let Ψ : valueSet q a × valueSet q b → ↥(valueSet q a + valueSet q b) :=
    fun p ↦ ⟨p.1.1 + p.2.1, Set.add_mem_add p.1.2 p.2.2⟩
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hsum : p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := hinj p₁.1.1 p₁.1.2 p₁.2.1 p₁.2.2 p₂.1.1 p₂.1.2 p₂.2.1 p₂.2.2 hsum
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  rw [← Nat.card_prod]
  exact ⟨(Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)).symm,
    (Nat.card_congr (Equiv.ofBijective Ψ hΨ_bij)).symm⟩

/-- Counterexample on `q = hyperbolicPlane₂ (ZMod 3)` (`a = 1, b = 2`, `k = 2`) for
Lemma 3.12 (`main.tex:703–731`): `w = ![2, 0] ≠ 0` has a unique
decomposition in `V_1 + V_2` despite `¬ IsSquare ((1 : ZMod 3) * 2)`, the number of nonzero `w` with
a unique decomposition is `4 = 2 * 2 ≠ 0`, and `|V_1 + V_2| = 4 ≠ 2 ^ 2 / 2 = 2`. -/
theorem counterexample_lemma_3_12_zmod_three :
    let q := hyperbolicPlane₂ (ZMod 3)
    IsNondegeneratePolar q ∧
      ¬ q.Anisotropic ∧
      Module.finrank (ZMod 3) (Fin 2 → ZMod 3) = 2 ∧
      (2 : ZMod 3) ≠ 0 ∧
      ¬ IsSquare ((1 : ZMod 3) * 2) ∧
      (![2, 0] : Fin 2 → ZMod 3) ≠ 0 ∧
      (∃! uv : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
        uv.1 ∈ valueSet q 1 ∧ uv.2 ∈ valueSet q 2 ∧ uv.1 + uv.2 = ![2, 0]) ∧
      Nat.card {w : Fin 2 → ZMod 3 | w ≠ 0 ∧
        ∃! uv : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
          uv.1 ∈ valueSet q 1 ∧ uv.2 ∈ valueSet q 2 ∧ uv.1 + uv.2 = w} = 4 ∧
      Nat.card ↥(valueSet q 1 + valueSet q 2) = 4 := by
  intro q
  have hiso : ¬ q.Anisotropic := by
    rw [QuadraticMap.not_anisotropic_iff_exists]
    exact ⟨![1, 0], by decide, by simp [q]⟩
  have hsq_one : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
  have hne0_dec : ∀ x y : ZMod 3,
      x ≠ 0 → y ≠ 0 → ¬ (x + y = 0 ∧ x + 2 * y = 0) := by decide
  have hinj_dec : ∀ x₁ y₁ x₂ y₂ : ZMod 3,
      x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 →
      x₁ + y₁ = x₂ + y₂ → x₁ + 2 * y₁ = x₂ + 2 * y₂ →
      x₁ = x₂ ∧ y₁ = y₂ := by decide
  have hparam : ∀ {c : ZMod 3} (hc : c ≠ 0) {u : Fin 2 → ZMod 3},
      u ∈ valueSet q c → u 0 ≠ 0 ∧ u 1 = c * u 0 := by
    intro c hc u hu
    simp only [q, mem_valueSet, hyperbolicPlane₂_apply] at hu
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hc (by rw [← hu, h0, zero_mul])
    refine ⟨hu0, ?_⟩
    calc u 1 = (u 0 * u 0) * u 1 := by rw [hsq_one (u 0) hu0, one_mul]
      _ = u 0 * (u 0 * u 1) := by ring
      _ = c * u 0 := by rw [hu, mul_comm]
  have hne0 : ∀ u ∈ valueSet q 1, ∀ v ∈ valueSet q 2, u + v ≠ 0 := by
    intro u hu v hv h0
    obtain ⟨hu0, hu1⟩ := hparam (by decide) hu
    obtain ⟨hv0, hv1⟩ := hparam (by decide) hv
    have hc0 : u 0 + v 0 = 0 := congrFun h0 0
    have hc1 : u 0 + 2 * v 0 = 0 := by
      have h := congrFun h0 1
      simpa [hu1, hv1] using h
    exact hne0_dec (u 0) (v 0) hu0 hv0 ⟨hc0, hc1⟩
  have hinj : ∀ u₁ ∈ valueSet q 1, ∀ v₁ ∈ valueSet q 2,
      ∀ u₂ ∈ valueSet q 1, ∀ v₂ ∈ valueSet q 2,
      u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
    obtain ⟨hu₁0, hu₁1⟩ := hparam (by decide) hu₁
    obtain ⟨hv₁0, hv₁1⟩ := hparam (by decide) hv₁
    obtain ⟨hu₂0, hu₂1⟩ := hparam (by decide) hu₂
    obtain ⟨hv₂0, hv₂1⟩ := hparam (by decide) hv₂
    have hc0 : u₁ 0 + v₁ 0 = u₂ 0 + v₂ 0 := congrFun hsum 0
    have hc1 : u₁ 0 + 2 * v₁ 0 = u₂ 0 + 2 * v₂ 0 := by
      have h := congrFun hsum 1
      simpa [hu₁1, hv₁1, hu₂1, hv₂1] using h
    obtain ⟨hx, hy⟩ := hinj_dec (u₁ 0) (v₁ 0) (u₂ 0) (v₂ 0) hu₁0 hv₁0 hu₂0 hv₂0 hc0 hc1
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · exact hx
      · change u₁ 1 = u₂ 1; rw [hu₁1, hu₂1, hx]
    · ext i; fin_cases i
      · exact hy
      · change v₁ 1 = v₂ 1; rw [hv₁1, hv₂1, hy]
  obtain ⟨huniq_card, hsum_card⟩ := natCard_uniqueDecomp_and_add_of_injective hne0 hinj
  have hc1 : Nat.card (valueSet q 1) = 2 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ (ZMod 3)).2 1 (by decide), Nat.card_zmod]
  have hc2 : Nat.card (valueSet q 2) = 2 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ (ZMod 3)).2 2 (by decide), Nat.card_zmod]
  have hv12 : (![1, 2] : Fin 2 → ZMod 3) ∈ valueSet q 2 := by simp [q]
  have hw_uniq : ∃! uv : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
      uv.1 ∈ valueSet q 1 ∧ uv.2 ∈ valueSet q 2 ∧ uv.1 + uv.2 = ![2, 0] := by
    refine ⟨(![1, 1], ![1, 2]), ⟨by simp [q], hv12, by decide⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv, heq⟩
    obtain ⟨rfl, rfl⟩ := hinj u hu v hv ![1, 1] (by simp [q]) ![1, 2] hv12
      (heq.trans (by decide))
    rfl
  exact ⟨isNondegeneratePolar_hyperbolicPlane₂ (ZMod 3), hiso, Module.finrank_fin_fun _,
    by decide, by decide, by decide, hw_uniq, by rw [huniq_card, hc1, hc2],
    by rw [hsum_card, hc1, hc2]⟩

/-- Counterexample on `q = hyperbolicPlane₂ (ZMod 5)` (`a = 1, b = 4`, `k = 4`) for
Lemma 3.12 (`main.tex:703–731`): `IsSquare ((1 : ZMod 5) * 4)` and
`1 ≠ 4`, yet there are `16 = 4 * 4 ≠ 2 * 4 = 8` nonzero vectors with a unique decomposition in
`V_1 + V_4`, and `|V_1 + V_4| = 16 ≠ 4 * (4 + 2) / 2 = 12`. -/
theorem counterexample_lemma_3_12_zmod_five :
    let q := hyperbolicPlane₂ (ZMod 5)
    IsNondegeneratePolar q ∧
      ¬ q.Anisotropic ∧
      Module.finrank (ZMod 5) (Fin 2 → ZMod 5) = 2 ∧
      (2 : ZMod 5) ≠ 0 ∧
      (1 : ZMod 5) ≠ 4 ∧
      IsSquare ((1 : ZMod 5) * 4) ∧
      Nat.card {w : Fin 2 → ZMod 5 | w ≠ 0 ∧
        ∃! uv : (Fin 2 → ZMod 5) × (Fin 2 → ZMod 5),
          uv.1 ∈ valueSet q 1 ∧ uv.2 ∈ valueSet q 4 ∧ uv.1 + uv.2 = w} = 16 ∧
      Nat.card ↥(valueSet q 1 + valueSet q 4) = 16 := by
  intro q
  have hiso : ¬ q.Anisotropic := by
    rw [QuadraticMap.not_anisotropic_iff_exists]
    exact ⟨![1, 0], by decide, by simp [q]⟩
  have hpow4 : ∀ x : ZMod 5, x ≠ 0 → x ^ 3 * x = 1 := by decide
  have hne0_dec : ∀ x y : ZMod 5,
      x ≠ 0 → y ≠ 0 → ¬ (x + y = 0 ∧ x ^ 3 + 4 * y ^ 3 = 0) := by decide
  have hinj_dec : ∀ x₁ y₁ x₂ y₂ : ZMod 5,
      x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 →
      x₁ + y₁ = x₂ + y₂ → x₁ ^ 3 + 4 * y₁ ^ 3 = x₂ ^ 3 + 4 * y₂ ^ 3 →
      x₁ = x₂ ∧ y₁ = y₂ := by decide
  have hparam : ∀ {c : ZMod 5} (hc : c ≠ 0) {u : Fin 2 → ZMod 5},
      u ∈ valueSet q c → u 0 ≠ 0 ∧ u 1 = c * u 0 ^ 3 := by
    intro c hc u hu
    simp only [q, mem_valueSet, hyperbolicPlane₂_apply] at hu
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hc (by rw [← hu, h0, zero_mul])
    refine ⟨hu0, ?_⟩
    calc u 1 = (u 0 ^ 3 * u 0) * u 1 := by rw [hpow4 (u 0) hu0, one_mul]
      _ = u 0 ^ 3 * (u 0 * u 1) := by ring
      _ = c * u 0 ^ 3 := by rw [hu, mul_comm]
  have hne0 : ∀ u ∈ valueSet q 1, ∀ v ∈ valueSet q 4, u + v ≠ 0 := by
    intro u hu v hv h0
    obtain ⟨hu0, hu1⟩ := hparam (by decide) hu
    obtain ⟨hv0, hv1⟩ := hparam (by decide) hv
    have hc0 : u 0 + v 0 = 0 := congrFun h0 0
    have hc1 : u 0 ^ 3 + 4 * v 0 ^ 3 = 0 := by
      have h := congrFun h0 1
      simpa [hu1, hv1] using h
    exact hne0_dec (u 0) (v 0) hu0 hv0 ⟨hc0, hc1⟩
  have hinj : ∀ u₁ ∈ valueSet q 1, ∀ v₁ ∈ valueSet q 4,
      ∀ u₂ ∈ valueSet q 1, ∀ v₂ ∈ valueSet q 4,
      u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
    obtain ⟨hu₁0, hu₁1⟩ := hparam (by decide) hu₁
    obtain ⟨hv₁0, hv₁1⟩ := hparam (by decide) hv₁
    obtain ⟨hu₂0, hu₂1⟩ := hparam (by decide) hu₂
    obtain ⟨hv₂0, hv₂1⟩ := hparam (by decide) hv₂
    have hc0 : u₁ 0 + v₁ 0 = u₂ 0 + v₂ 0 := congrFun hsum 0
    have hc1 : u₁ 0 ^ 3 + 4 * v₁ 0 ^ 3 = u₂ 0 ^ 3 + 4 * v₂ 0 ^ 3 := by
      have h := congrFun hsum 1
      simpa [hu₁1, hv₁1, hu₂1, hv₂1] using h
    obtain ⟨hx, hy⟩ := hinj_dec (u₁ 0) (v₁ 0) (u₂ 0) (v₂ 0) hu₁0 hv₁0 hu₂0 hv₂0 hc0 hc1
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · exact hx
      · change u₁ 1 = u₂ 1; rw [hu₁1, hu₂1, hx]
    · ext i; fin_cases i
      · exact hy
      · change v₁ 1 = v₂ 1; rw [hv₁1, hv₂1, hy]
  obtain ⟨huniq_card, hsum_card⟩ := natCard_uniqueDecomp_and_add_of_injective hne0 hinj
  have hc1 : Nat.card (valueSet q 1) = 4 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ (ZMod 5)).2 1 (by decide), Nat.card_zmod]
  have hc4 : Nat.card (valueSet q 4) = 4 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ (ZMod 5)).2 4 (by decide), Nat.card_zmod]
  exact ⟨isNondegeneratePolar_hyperbolicPlane₂ (ZMod 5), hiso, Module.finrank_fin_fun _,
    by decide, by decide, ⟨2, by decide⟩, by rw [huniq_card, hc1, hc4],
    by rw [hsum_card, hc1, hc4]⟩

/-- Counterexample on `q = hyperbolicPlane₂ (GaloisField 2 2)` (`|F| = 4`, `char = 2`, `k = 3`)
for Lemma 3.12 (`main.tex:703–731`): there exists `b ∈ GaloisField 2 2`
with `b ≠ 0`, `b ≠ 1`, and `IsSquare (1 * b)` such that `9 = 3 * 3 ≠ 3` nonzero vectors have a
unique decomposition in `V_1 + V_b` and `|V_1 + V_b| = 9 ≠ 3 * (3 + 1) / 2 = 6`. -/
theorem counterexample_lemma_3_12_gf4 :
    let q := hyperbolicPlane₂ (GaloisField 2 2)
    IsNondegeneratePolar q ∧
      ¬ q.Anisotropic ∧
      Module.finrank (GaloisField 2 2) (Fin 2 → GaloisField 2 2) = 2 ∧
      Nat.card (GaloisField 2 2) = 4 ∧
      (2 : GaloisField 2 2) = 0 ∧
      ∃ b : GaloisField 2 2, b ≠ 0 ∧ b ≠ 1 ∧ IsSquare ((1 : GaloisField 2 2) * b) ∧
        Nat.card {w : Fin 2 → GaloisField 2 2 | w ≠ 0 ∧
          ∃! uv : (Fin 2 → GaloisField 2 2) × (Fin 2 → GaloisField 2 2),
            uv.1 ∈ valueSet q 1 ∧ uv.2 ∈ valueSet q b ∧ uv.1 + uv.2 = w} = 9 ∧
        Nat.card ↥(valueSet q 1 + valueSet q b) = 9 := by
  classical
  intro q
  set F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hnat4 : Nat.card F = 4 := by simpa [F] using GaloisField.card 2 2 (by decide)
  have hcard4 : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hnat4
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hiso : ¬ q.Anisotropic := by
    rw [QuadraticMap.not_anisotropic_iff_exists]
    exact ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), by simp [q]⟩
  have hcube : ∀ z : F, z ≠ 0 → z ^ 3 = 1 := fun z hz ↦ by
    have hu : (Units.mk0 z hz) ^ 3 = 1 := by
      have hp := pow_card_eq_one (x := Units.mk0 z hz)
      rw [Fintype.card_units, hcard4] at hp
      exact hp
    exact congrArg Units.val hu
  have hex_b : ∃ b : F, b ≠ 0 ∧ b ≠ 1 := by
    by_contra! hall
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := by
      intro z _
      by_cases hz0 : z = 0
      · simp [hz0]
      · simp [hall z hz0]
    have hle := Finset.card_le_card hsub
    have hle2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hcard4] at hle
    omega
  obtain ⟨b, hb0, hb1⟩ := hex_b
  have hsq_b : IsSquare ((1 : F) * b) := by
    refine ⟨b ^ 2, ?_⟩
    have hb3 := hcube b hb0
    calc (1 : F) * b = b * 1 := by ring
      _ = b * b ^ 3 := by rw [hb3]
      _ = b ^ 2 * b ^ 2 := by ring
  have hprod_sum_one : ∀ r s : F, r ≠ 0 → s ≠ 0 → r ≠ s → r * s * (r + s) = 1 := by
    intro r s hr hs hrs
    let t := r * s⁻¹
    have ht0 : t ≠ 0 := mul_ne_zero hr (inv_ne_zero hs)
    have ht1 : t ≠ 1 := fun h1 ↦ hrs <| by
      have h1' : r * s⁻¹ = 1 := h1
      calc r = (r * s⁻¹) * s := by rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]
        _ = 1 * s := by rw [h1']
        _ = s := one_mul s
    have ht3 : t ^ 3 - 1 = 0 := sub_eq_zero.mpr (hcube t ht0)
    have hfac : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination ht3
    have hquad : t ^ 2 + t + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht1)
    have hrs_eq : r = t * s := by simp [t, mul_assoc, inv_mul_cancel₀ hs]
    have hs3 := hcube s hs
    rw [hrs_eq]
    calc (t * s) * s * (t * s + s) = s ^ 3 * (t ^ 2 + t) := by ring
      _ = 1 * (t ^ 2 + t) := by rw [hs3]
      _ = 1 := by linear_combination hquad - h2
  have hparam : ∀ {c : F} (hc : c ≠ 0) {u : Fin 2 → F},
      u ∈ valueSet q c → u 0 ≠ 0 ∧ u 1 = c * (u 0)⁻¹ := by
    intro c hc u hu
    simp only [q, mem_valueSet, hyperbolicPlane₂_apply] at hu
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hc (by rw [← hu, h0, zero_mul])
    refine ⟨hu0, ?_⟩
    calc u 1 = (u 0)⁻¹ * (u 0 * u 1) := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      _ = c * (u 0)⁻¹ := by rw [hu, mul_comm]
  have hne0 : ∀ u ∈ valueSet q 1, ∀ v ∈ valueSet q b, u + v ≠ 0 := by
    intro u hu v hv h0
    have huv : u = v := by
      ext i
      have hi : u i + v i = 0 := congrFun h0 i
      exact CharTwo.add_eq_zero.mp hi
    rw [huv] at hu
    exact hb1 (hv.symm.trans hu)
  have hinj : ∀ u₁ ∈ valueSet q 1, ∀ v₁ ∈ valueSet q b,
      ∀ u₂ ∈ valueSet q 1, ∀ v₂ ∈ valueSet q b,
      u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
    obtain ⟨hx₁, hu₁_1⟩ := hparam one_ne_zero hu₁
    obtain ⟨hy₁, hv₁_1⟩ := hparam hb0 hv₁
    obtain ⟨hx₂, hu₂_1⟩ := hparam one_ne_zero hu₂
    obtain ⟨hy₂, hv₂_1⟩ := hparam hb0 hv₂
    have h0 : u₁ 0 + v₁ 0 = u₂ 0 + v₂ 0 := congrFun hsum 0
    have h1 : (u₁ 0)⁻¹ + b * (v₁ 0)⁻¹ = (u₂ 0)⁻¹ + b * (v₂ 0)⁻¹ := by
      have hc1 := congrFun hsum 1
      simpa [hu₁_1, hv₁_1, hu₂_1, hv₂_1] using hc1
    set d := u₁ 0 + u₂ 0 with hd_def
    have hd_y : v₁ 0 + v₂ 0 = d := by
      rw [hd_def]
      linear_combination -h0 + (v₁ 0 - u₂ 0) * h2
    by_cases hd0 : d = 0
    · have hx_eq : u₁ 0 = u₂ 0 := CharTwo.add_eq_zero.mp hd0
      have hy_eq : v₁ 0 = v₂ 0 := CharTwo.add_eq_zero.mp (hd_y.trans hd0)
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i
        · exact hx_eq
        · change u₁ 1 = u₂ 1; rw [hu₁_1, hu₂_1, hx_eq]
      · ext i; fin_cases i
        · exact hy_eq
        · change v₁ 1 = v₂ 1; rw [hv₁_1, hv₂_1, hy_eq]
    · have hx_ne : u₁ 0 ≠ u₂ 0 := fun h ↦ hd0 (by simp [d, h, CharTwo.add_self_eq_zero])
      have hy_ne : v₁ 0 ≠ v₂ 0 := fun h ↦ hd0 (by
        rw [← hd_y, h, CharTwo.add_self_eq_zero])
      have hpx : u₁ 0 * u₂ 0 * d = 1 := hprod_sum_one (u₁ 0) (u₂ 0) hx₁ hx₂ hx_ne
      have hpy : v₁ 0 * v₂ 0 * d = 1 := by
        rw [← hd_y]
        exact hprod_sum_one (v₁ 0) (v₂ 0) hy₁ hy₂ hy_ne
      have hinv_x : (u₁ 0)⁻¹ + (u₂ 0)⁻¹ = d ^ 2 := by
        calc (u₁ 0)⁻¹ + (u₂ 0)⁻¹
            = ((u₁ 0)⁻¹ + (u₂ 0)⁻¹) * (u₁ 0 * u₂ 0 * d) := by rw [hpx, mul_one]
          _ = ((u₁ 0 * (u₁ 0)⁻¹) * u₂ 0 + u₁ 0 * (u₂ 0 * (u₂ 0)⁻¹)) * d := by ring
          _ = (u₂ 0 + u₁ 0) * d := by rw [mul_inv_cancel₀ hx₁, mul_inv_cancel₀ hx₂]; ring
          _ = d ^ 2 := by rw [hd_def]; ring
      have hinv_y : (v₁ 0)⁻¹ + (v₂ 0)⁻¹ = d ^ 2 := by
        calc (v₁ 0)⁻¹ + (v₂ 0)⁻¹
            = ((v₁ 0)⁻¹ + (v₂ 0)⁻¹) * (v₁ 0 * v₂ 0 * d) := by rw [hpy, mul_one]
          _ = ((v₁ 0 * (v₁ 0)⁻¹) * v₂ 0 + v₁ 0 * (v₂ 0 * (v₂ 0)⁻¹)) * d := by ring
          _ = (v₂ 0 + v₁ 0) * d := by rw [mul_inv_cancel₀ hy₁, mul_inv_cancel₀ hy₂]; ring
          _ = d ^ 2 := by rw [add_comm (v₂ 0), hd_y]; ring
      have hrel : (u₁ 0)⁻¹ + (u₂ 0)⁻¹ = b * ((v₁ 0)⁻¹ + (v₂ 0)⁻¹) := by
        linear_combination h1 + ((u₂ 0)⁻¹ - b * (v₁ 0)⁻¹) * h2
      rw [hinv_x, hinv_y] at hrel
      have hb_eq : b = 1 := mul_right_cancel₀ (pow_ne_zero 2 hd0)
        (by simpa [one_mul] using hrel.symm)
      exact (hb1 hb_eq).elim
  obtain ⟨huniq_card, hsum_card⟩ := natCard_uniqueDecomp_and_add_of_injective hne0 hinj
  have hc1 : Nat.card (valueSet q 1) = 3 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ F).2 1 one_ne_zero, hnat4]
  have hcb : Nat.card (valueSet q b) = 3 := by
    rw [(natCard_valueSet_hyperbolicPlane₂ F).2 b hb0, hnat4]
  exact ⟨isNondegeneratePolar_hyperbolicPlane₂ F, hiso, Module.finrank_fin_fun _, hnat4, h2,
    b, hb0, hb1, hsq_b, by rw [huniq_card, hc1, hcb], by rw [hsum_card, hc1, hcb]⟩

end SumSetDecompositions

/-! ### 3. Lemma 4.1 (`main.tex:941–951`): Characteristic-`3` Span -/

section TriangleSubformCharThree

private lemma isCycle_three_walk {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    (Walk.cons hxy (Walk.cons hyz (Walk.cons hzx .nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hyz.ne, hxy.ne.symm⟩, hzx.ne⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy.ne h1
      · exact hzx.ne.symm h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hzx.ne.symm h1
      · exact hyz.ne h2

private lemma exists_of_walk_length_eq_three {V : Type*} {G : SimpleGraph V} {x w : V}
    (c : G.Walk x w) (hlen : c.length = 3) :
    ∃ (u v : V) (h1 : G.Adj x u) (h2 : G.Adj u v) (h3 : G.Adj v w),
      c = .cons h1 (.cons h2 (.cons h3 .nil)) := by
  cases c with
  | nil => cases hlen
  | @cons _ u _ h1 c1 =>
    cases c1 with
    | nil => cases hlen
    | @cons _ v _ h2 c2 =>
      cases c2 with
      | nil => cases hlen
      | @cons _ _ _ h3 c3 =>
        cases c3 with
        | nil => exact ⟨u, v, h1, h2, h3, rfl⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega

private lemma exists_of_walk_length_eq_four {V : Type*} {G : SimpleGraph V} {x z : V}
    (c : G.Walk x z) (hlen : c.length = 4) :
    ∃ (u w v : V) (h1 : G.Adj x u) (h2 : G.Adj u w) (h3 : G.Adj w v) (h4 : G.Adj v z),
      c = .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))) := by
  cases c with
  | nil => cases hlen
  | @cons _ u _ h1 c1 =>
    cases c1 with
    | nil => cases hlen
    | @cons _ w _ h2 c2 =>
      cases c2 with
      | nil => cases hlen
      | @cons _ v _ h3 c3 =>
        cases c3 with
        | nil => cases hlen
        | @cons _ _ _ h4 c4 =>
          cases c4 with
          | nil => exact ⟨u, w, v, h1, h2, h3, h4, rfl⟩
          | cons _ _ =>
            simp only [Walk.length_cons] at hlen
            omega

private lemma not_isNondegeneratePolar_binaryQuadForm_one_one_char_three {F : Type*} [Field F]
    (h3 : (3 : F) = 0) :
    ¬ IsNondegeneratePolar (binaryQuadForm (1 : F) (1 : F)⁻¹) := by
  rw [isNondegeneratePolar_iff]
  intro hnd
  have hz : (![(1 : F), 1] : Fin 2 → F) = 0 := hnd ![1, 1] fun y ↦ by
    simp only [polar_binaryQuadForm, inv_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (y 0 + y 1) * h3
  exact one_ne_zero (congrFun hz 0)

/-- Counterexample to the `2`-dimensional characteristic-`3` gap in Lemma 4.1
(`arXiv:2503.01721v1`, `main.tex:941–951`): over `ZMod 3`, for
`q = ⟨1, 1⟩`, `a = 1`, `v = ![1, 0]`, `w = ![0, 1]`, and `W = span(v, w) = ⊤`, the walk
`(0, v, -v, 0)` is a triangle in `G_{q, 1}` with vertices in `W`, yet `q|_W` is neither equivalent
to `[1, 1⁻¹]` nor to `⟨1⟩`. -/
theorem counterexample_lemma_4_1_zmod_three :
    let q := QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3), 1]
    let v : Fin 2 → ZMod 3 := ![1, 0]
    let w : Fin 2 → ZMod 3 := ![0, 1]
    let W := Submodule.span (ZMod 3) ({v, w} : Set (Fin 2 → ZMod 3))
    IsNondegeneratePolar q ∧
      (1 : ZMod 3) ∈ nonzeroRepSet q ∧
      v ∈ valueSet q 1 ∧ v ≠ 0 ∧
      w ∈ valueSet q 1 ∧ w ≠ 0 ∧
      v ≠ w ∧
      W = ⊤ ∧
      (∃ c : (repGraph q 1).Walk 0 0,
        c.IsCycle ∧ c.length = 3 ∧ c.support = [0, v, -v, 0] ∧ ∀ x ∈ c.support, x ∈ W) ∧
      ¬ (q.restrict W).Equivalent (binaryQuadForm (1 : ZMod 3) (1 : ZMod 3)⁻¹) ∧
      ¬ (q.restrict W).Equivalent (QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3)]) := by
  intro q v w W
  have hq_nd : IsNondegeneratePolar q :=
    isNondegeneratePolar_weightedSumSquares_two (by decide) (by decide)
  have hv_mem : v ∈ valueSet q 1 := by simp [q, v, Fin.sum_univ_two]
  have hw_mem : w ∈ valueSet q 1 := by simp [q, w, Fin.sum_univ_two]
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • v + x 1 • w := by ext i; fin_cases i <;> simp [v, w]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h0v : (repGraph q 1).Adj 0 v := by
    rw [repGraph_adj]
    exact ⟨by decide, by decide⟩
  have hvnv : (repGraph q 1).Adj v (-v) := by
    rw [repGraph_adj]
    exact ⟨by decide, by decide⟩
  have hnv0 : (repGraph q 1).Adj (-v) 0 := by
    rw [repGraph_adj]
    exact ⟨by decide, by decide⟩
  let c : (repGraph q 1).Walk 0 0 := .cons h0v (.cons hvnv (.cons hnv0 .nil))
  have hc : c.IsCycle := isCycle_three_walk h0v hvnv hnv0
  have heq_qW : (q.restrict W).Equivalent q :=
    ⟨{ toLinearEquiv := LinearEquiv.ofTop W hW_top
       map_app' := fun _ ↦ rfl }⟩
  have hqW_nd : IsNondegeneratePolar (q.restrict W) :=
    (Equivalent.isNondegeneratePolar_iff heq_qW).mpr hq_nd
  have hnot_bin : ¬ (q.restrict W).Equivalent (binaryQuadForm (1 : ZMod 3) (1 : ZMod 3)⁻¹) := by
    intro heq
    exact not_isNondegeneratePolar_binaryQuadForm_one_one_char_three (by decide)
      ((Equivalent.isNondegeneratePolar_iff heq).mp hqW_nd)
  have hnot_one :
      ¬ (q.restrict W).Equivalent (QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3)]) := by
    rintro ⟨e⟩
    have hdim := e.toLinearEquiv.finrank_eq
    have hW2 : Module.finrank (ZMod 3) W = 2 := by
      rw [hW_top, finrank_top, Module.finrank_fin_fun]
    rw [hW2, Module.finrank_fin_fun] at hdim
    omega
  refine ⟨hq_nd, ⟨v, by decide, hv_mem⟩, hv_mem, by decide, hw_mem, by decide, by decide, hW_top,
    ⟨c, hc, rfl, rfl, fun _ _ ↦ hW_top ▸ Submodule.mem_top⟩, hnot_bin, hnot_one⟩

end TriangleSubformCharThree

/-! ### 4. Theorem 4.2, Table 5 (`main.tex:983–988`): `𝔽_9` Hyperbolic Girth -/

section GirthTableCharThree

/-- Counterexample to the `F = 𝔽_3` (rather than `char(F) = 3`) condition in Table 5 of
Theorem 4.2 (`arXiv:2503.01721v1`, `main.tex:983–988`): over
`F = GaloisField 3 2` (`|F| = 9 ≠ 3`), `q = hyperbolicPlane₂ F` is polar-nondegenerate of
dimension `2` and is not equivalent to `[1, 1⁻¹]`, yet `G_{ℍ, 1}` contains the triangle
`(0, ![1, 1], ![-1, -1], 0)` and therefore has `egirth = 3 ≠ 4`. -/
theorem counterexample_theorem_4_2_table_5_gf9 :
    let F := GaloisField 3 2
    let q := hyperbolicPlane₂ F
    IsNondegeneratePolar q ∧
      Module.finrank F (Fin 2 → F) = 2 ∧
      Nat.card F = 9 ∧
      Nat.card F ≠ 3 ∧
      (1 : F) ∈ nonzeroRepSet q ∧
      ¬ q.Equivalent (binaryQuadForm (1 : F) (1 : F)⁻¹) ∧
      (∃ c : (repGraph q 1).Walk 0 0,
        c.IsCycle ∧ c.support = [0, ![(1 : F), 1], ![-(1 : F), -1], 0]) ∧
      (repGraph q 1).egirth = 3 ∧
      (repGraph q 1).egirth ≠ 4 := by
  intro F q
  have hcard : Nat.card F = 9 := by simpa [F] using GaloisField.card 3 2 (by decide)
  have h3 : (3 : F) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) F) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have h10 : (1 : F) = 0 := by linear_combination h3 - h2
    exact one_ne_zero h10
  have hnot_bin : ¬ q.Equivalent (binaryQuadForm (1 : F) (1 : F)⁻¹) := by
    intro heq
    exact not_isNondegeneratePolar_binaryQuadForm_one_one_char_three h3
      ((Equivalent.isNondegeneratePolar_iff heq).mp (isNondegeneratePolar_hyperbolicPlane₂ F))
  let u : Fin 2 → F := ![1, 1]
  let v : Fin 2 → F := ![-1, -1]
  have h0u : (repGraph q 1).Adj 0 u := by
    rw [repGraph_adj]
    refine ⟨fun h ↦ one_ne_zero (congrFun h 0).symm, ?_⟩
    simp [q, u]
  have huv : (repGraph q 1).Adj u v := by
    rw [repGraph_adj]
    refine ⟨fun h ↦ h2ne ?_, ?_⟩
    · have h0 : (1 : F) = -1 := congrFun h 0
      linear_combination h0
    · simp only [q, u, v, hyperbolicPlane₂_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination h3
  have hv0 : (repGraph q 1).Adj v 0 := by
    rw [repGraph_adj]
    refine ⟨fun h ↦ one_ne_zero (neg_eq_zero.mp (congrFun h 0)), ?_⟩
    simp [q, v]
  let c : (repGraph q 1).Walk 0 0 := .cons h0u (.cons huv (.cons hv0 .nil))
  have hc : c.IsCycle := isCycle_three_walk h0u huv hv0
  have hegirth : (repGraph q 1).egirth = 3 :=
    le_antisymm (hc.egirth_le_length) SimpleGraph.three_le_egirth
  exact ⟨isNondegeneratePolar_hyperbolicPlane₂ F, Module.finrank_fin_fun F, hcard,
    by rw [hcard]; decide, ⟨u, fun h ↦ one_ne_zero (congrFun h 0), by simp [q, u]⟩, hnot_bin,
    ⟨c, hc, rfl⟩, hegirth, by rw [hegirth]; decide⟩

end GirthTableCharThree

/-! ### 5. Lemma 4.5(b) (`main.tex:1088–1090`): `3a = 0` Term -/

section CyclesLength3CharThree

/-- Counterexample to the unguarded `|V_{q', 3a}|` factor in Lemma 4.5(b)
(`arXiv:2503.01721v1`, `main.tex:1088–1090`) when `char(F) = 3`:
over `ZMod 3`, for `q = ⟨1, 1⟩ ≅ ⟨1⟩ ⊥ q'` with `q' = ⟨1⟩` and `a = 1`, the formula
`|V_{q, 1}| * |V_{q', 3 * 1}| / 2` equals `2`, whereas the number of unoriented `3`-cycles through
`0` in `G_{q, 1}` with `2`-dimensional vertex span is `0` (all `2` incident `3`-cycles have
`1`-dimensional vertex span, i.e., `c_1 = 2` and `c_2 = 0`). -/
theorem counterexample_lemma_4_5_b_zmod_three :
    let q := QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3), 1]
    let q' := QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3)]
    IsNondegeneratePolar q ∧
      IsNondegeneratePolar q' ∧
      (2 : ZMod 3) ≠ 0 ∧
      (1 : ZMod 3) ∈ unitRepSet q ∧
      q.Equivalent ((QuadraticMap.weightedSumSquares (ZMod 3) ![(1 : ZMod 3)]).prod q') ∧
      Nat.card (valueSet q 1) * Nat.card (valueSet q' (3 * 1)) / 2 = 2 ∧
      (repGraph q 1).cycleCountAt 3 0 = 2 ∧
      (∀ γ ∈ (repGraph q 1).cyclesOfLengthAt 3 0,
        Module.finrank (ZMod 3)
          (Submodule.span (ZMod 3) {x : Fin 2 → ZMod 3 | γ.HasVert x}) = 1) ∧
      Nat.card {γ : SimpleCycle (repGraph q 1) |
        γ ∈ (repGraph q 1).cyclesOfLengthAt 3 0 ∧
          Module.finrank (ZMod 3)
            (Submodule.span (ZMod 3) {x : Fin 2 → ZMod 3 | γ.HasVert x}) = 2} = 0 := by
  intro q q'
  have hq_nd : IsNondegeneratePolar q :=
    isNondegeneratePolar_weightedSumSquares_two (by decide) (by decide)
  have hq'_nd : IsNondegeneratePolar q' :=
    isNondegeneratePolar_weightedSumSquares_one (by decide)
  have heq_split : q.Equivalent (q'.prod q') :=
    ⟨{ toLinearEquiv :=
        { toFun := fun x ↦ (![x 0], ![x 1])
          invFun := fun p ↦ ![p.1 0, p.2 0]
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp
          left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i; rfl)
            (by ext i; fin_cases i; rfl) }
       map_app' := fun x ↦ by simp [q, q', QuadraticMap.prod_apply, Fin.sum_univ_two] }⟩
  have hcard_vq_dec :
      (Finset.univ.filter fun x : Fin 2 → ZMod 3 ↦ x 0 * x 0 + x 1 * x 1 = 1).card = 4 := by
    decide
  have hcard_vq : Nat.card (valueSet q 1) = 4 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert hcard_vq_dec using 2
    ext x
    simp [q, mem_valueSet, Fin.sum_univ_two]
  have hcard_vq' : Nat.card (valueSet q' (3 * 1)) = 1 := by
    have h30 : (3 : ZMod 3) * 1 = 0 := by decide
    rw [h30]
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by simp [q']⟩, fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
    simp only [q', mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, one_smul, mul_self_eq_zero] at hx
    ext i; fin_cases i; exact hx
  let G := repGraph q 1
  let e₁ : Fin 2 → ZMod 3 := ![1, 0]
  let e₂ : Fin 2 → ZMod 3 := ![0, 1]
  have htri_dec : ∀ p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
      ((0 ≠ p.1 ∧ (0 - p.1) 0 * (0 - p.1) 0 + (0 - p.1) 1 * (0 - p.1) 1 = 1) ∧
        (p.1 ≠ p.2 ∧ (p.1 - p.2) 0 * (p.1 - p.2) 0 + (p.1 - p.2) 1 * (p.1 - p.2) 1 = 1) ∧
        (p.2 ≠ 0 ∧ (p.2 - 0) 0 * (p.2 - 0) 0 + (p.2 - 0) 1 * (p.2 - 0) 1 = 1)) →
      (p.1 = e₁ ∧ p.2 = -e₁) ∨ (p.1 = -e₁ ∧ p.2 = e₁) ∨
        (p.1 = e₂ ∧ p.2 = -e₂) ∨ (p.1 = -e₂ ∧ p.2 = e₂) := by decide
  have hnot_mem_dec :
      s((0 : Fin 2 → ZMod 3), e₁) ∉
        ([s(0, e₂), s(e₂, -e₂), s(-e₂, 0)] : List (Sym2 (Fin 2 → ZMod 3))) := by decide
  have h0_e1 : G.Adj 0 e₁ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have he1_ne1 : G.Adj e₁ (-e₁) := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have hne1_0 : G.Adj (-e₁) 0 := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have h0_e2 : G.Adj 0 e₂ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have he2_ne2 : G.Adj e₂ (-e₂) := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have hne2_0 : G.Adj (-e₂) 0 := (repGraph_adj).mpr ⟨by decide, by decide⟩
  let w₁ : G.Walk 0 0 := .cons h0_e1 (.cons he1_ne1 (.cons hne1_0 .nil))
  let w₂ : G.Walk 0 0 := .cons h0_e2 (.cons he2_ne2 (.cons hne2_0 .nil))
  have hw₁ : w₁.IsCycle := isCycle_three_walk h0_e1 he1_ne1 hne1_0
  have hw₂ : w₂.IsCycle := isCycle_three_walk h0_e2 he2_ne2 hne2_0
  let γ₁ : SimpleCycle G := SimpleCycle.ofWalk w₁ hw₁
  let γ₂ : SimpleCycle G := SimpleCycle.ofWalk w₂ hw₂
  have hcycles_eq : G.cyclesOfLengthAt 3 0 = {γ₁, γ₂} := by
    ext γ
    simp only [SimpleGraph.mem_cyclesOfLengthAt, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, h0⟩
      obtain ⟨x₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
      have hx0 : (0 : Fin 2 → ZMod 3) ∈ c₀.support :=
        (SimpleCycle.hasVert_ofWalk_iff c₀ hc₀ 0).mp h0
      let c := c₀.rotate 0 hx0
      have hc : c.IsCycle := hc₀.rotate hx0
      have hrot : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ :=
        SimpleCycle.ofWalk_rotate c₀ hc₀ hx0
      rw [← hrot] at hlen ⊢
      rw [SimpleCycle.length_ofWalk] at hlen
      obtain ⟨u, v, h1, h2, h3, hc_eq⟩ := exists_of_walk_length_eq_three c hlen
      have hadj_iff : ∀ a b : Fin 2 → ZMod 3,
          G.Adj a b → a ≠ b ∧ (a - b) 0 * (a - b) 0 + (a - b) 1 * (a - b) 1 = 1 := by
        intro a b hab
        rw [repGraph_adj] at hab
        simpa [q, Fin.sum_univ_two] using hab
      have huv_cases := htri_dec (u, v) ⟨hadj_iff 0 u h1, hadj_iff u v h2, hadj_iff v 0 h3⟩
      rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; apply SimpleCycle.ext; ext e; simp [hc_eq, γ₁, w₁]
      · left; apply SimpleCycle.ext; ext e
        simp only [hc_eq, γ₁, w₁, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
        rw [Sym2.eq_swap (a := 0) (b := -e₁), Sym2.eq_swap (a := -e₁) (b := e₁),
          Sym2.eq_swap (a := e₁) (b := 0)]
        tauto
      · right; apply SimpleCycle.ext; ext e; simp [hc_eq, γ₂, w₂]
      · right; apply SimpleCycle.ext; ext e
        simp only [hc_eq, γ₂, w₂, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
        rw [Sym2.eq_swap (a := 0) (b := -e₂), Sym2.eq_swap (a := -e₂) (b := e₂),
          Sym2.eq_swap (a := e₂) (b := 0)]
        tauto
    · rintro (rfl | rfl)
      · exact ⟨by simp [γ₁, w₁], (SimpleCycle.hasVert_ofWalk_iff w₁ hw₁ 0).mpr (by simp [w₁])⟩
      · exact ⟨by simp [γ₂, w₂], (SimpleCycle.hasVert_ofWalk_iff w₂ hw₂ 0).mpr (by simp [w₂])⟩
  have hγ_ne : γ₁ ≠ γ₂ := by
    intro h
    have he : s((0 : Fin 2 → ZMod 3), e₁) ∈ γ₂.edges := by
      rw [← h]
      simp [γ₁, w₁]
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    exact hnot_mem_dec he
  have hc3_at : G.cycleCountAt 3 0 = 2 := by
    rw [SimpleGraph.cycleCountAt_def, hcycles_eq, Finset.card_pair hγ_ne]
  have hspan_aux : ∀ {e : Fin 2 → ZMod 3} (he : e ≠ 0) (w : G.Walk 0 0) (hw : w.IsCycle),
      w.support = [0, e, -e, 0] →
      Module.finrank (ZMod 3)
        (Submodule.span (ZMod 3)
          {x : Fin 2 → ZMod 3 | (SimpleCycle.ofWalk w hw).HasVert x}) = 1 := by
    intro e he w hw hsupp
    have hsp : Submodule.span (ZMod 3)
        {x : Fin 2 → ZMod 3 | (SimpleCycle.ofWalk w hw).HasVert x} =
        Submodule.span (ZMod 3) {e} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro x hx
        change (SimpleCycle.ofWalk w hw).HasVert x at hx
        rw [SimpleCycle.hasVert_ofWalk_iff, hsupp] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact zero_mem _
        · exact Submodule.subset_span rfl
        · exact neg_mem (Submodule.subset_span rfl)
        · exact zero_mem _
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span
          ((SimpleCycle.hasVert_ofWalk_iff w hw e).mpr (by simp [hsupp]))
    rw [hsp, finrank_span_singleton he]
  have hspan_one : ∀ γ ∈ G.cyclesOfLengthAt 3 0,
      Module.finrank (ZMod 3)
        (Submodule.span (ZMod 3) {x : Fin 2 → ZMod 3 | γ.HasVert x}) = 1 := by
    intro γ hγ
    rw [hcycles_eq, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl
    · exact hspan_aux (by decide) w₁ hw₁ rfl
    · exact hspan_aux (by decide) w₂ hw₂ rfl
  have hc2_zero : Nat.card {γ : SimpleCycle G |
      γ ∈ G.cyclesOfLengthAt 3 0 ∧
        Module.finrank (ZMod 3)
          (Submodule.span (ZMod 3) {x : Fin 2 → ZMod 3 | γ.HasVert x}) = 2} = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨γ, hγ, hdim2⟩ ↦ ?_⟩
    have hdim1 := hspan_one γ hγ
    omega
  have h1_rep : (1 : ZMod 3) ∈ unitRepSet q :=
    mem_unitRepSet.mpr ⟨by decide, e₁, by simp [q, e₁, Fin.sum_univ_two]⟩
  exact ⟨hq_nd, hq'_nd, by decide, h1_rep, heq_split,
    by rw [hcard_vq, hcard_vq'], hc3_at, hspan_one, hc2_zero⟩

end CyclesLength3CharThree

/-! ### 6. Concluding Remark (`main.tex:1263–1269`): `4`-Cycles on `ℍ ⊥ [1, 1]` over `𝔽_2` -/

section ConcludingRemarkF2

private def fourCycleEdges {V : Type*} [DecidableEq V] (v₀ w : V) (p : Finset V) :
    Finset (Sym2 V) :=
  p.image (fun u ↦ s(v₀, u)) ∪ p.image (fun u ↦ s(u, w))

private lemma isSimpleCycleEdgeSet_fourCycleEdges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v₀ w : V} {p : Finset V} (hw : w ≠ v₀)
    (hp_card : p.card = 2) (hp_adj : ∀ u ∈ p, G.Adj v₀ u ∧ G.Adj u w) :
    G.IsSimpleCycleEdgeSet (fourCycleEdges v₀ w p) ∧ (fourCycleEdges v₀ w p).card = 4 ∧
      ∃ e ∈ fourCycleEdges v₀ w p, v₀ ∈ e := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp_card
  obtain ⟨h0u, huw⟩ := hp_adj u (by simp)
  obtain ⟨h0v, hvw⟩ := hp_adj v (by simp)
  let c : G.Walk v₀ v₀ := .cons h0u (.cons huw (.cons hvw.symm (.cons h0v.symm .nil)))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨huw.ne, huv, h0u.ne.symm⟩, ⟨hvw.ne.symm, hw⟩, h0v.ne.symm⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h0u.ne h1
        · exact hw h1.symm
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hw h1.symm
        · exact h0v.ne h1
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h0v.ne h1
        · exact huv h2
  have hedges_iff : ∀ e : Sym2 V, e ∈ fourCycleEdges v₀ w {u, v} ↔ e ∈ c.edges := by
    intro e
    simp only [fourCycleEdges, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, c, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [Sym2.eq_swap (a := w) (b := v), Sym2.eq_swap (a := v) (b := v₀)]
    tauto
  have heq_cyc : fourCycleEdges v₀ w {u, v} = (SimpleCycle.ofWalk c hc).edges := by
    ext e; exact hedges_iff e
  refine ⟨⟨v₀, c, hc, hedges_iff⟩, ?_, ?_⟩
  · rw [heq_cyc, ← SimpleCycle.length_def, SimpleCycle.length_ofWalk]
    rfl
  · exact ⟨s(v₀, u), (hedges_iff _).mpr (by simp [c]), Sym2.mem_mk_left v₀ u⟩

/-- In any finite simple graph `G`, the number of unoriented `4`-cycles incident to `v₀` equals the
sum over all `w ≠ v₀` of `(N₂(w)).card.choose 2`, where `N₂(w)` is the set of common neighbors of
`v₀` and `w` (midpoints of length-`2` paths from `v₀` to `w`). -/
private theorem cycleCountAt_four_eq_sum_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V) (r : V → V → Prop) [DecidableRel r]
    (hr : ∀ x y, G.Adj x y ↔ r x y) :
    G.cycleCountAt 4 v₀ =
      ∑ w ∈ Finset.univ.erase v₀,
        (Finset.univ.filter fun u : V ↦ r v₀ u ∧ r u w).card.choose 2 := by
  classical
  let N₂ : V → Finset V := fun w ↦ Finset.univ.filter fun u : V ↦ r v₀ u ∧ r u w
  let S : Finset (Σ _ : V, Finset V) :=
    (Finset.univ.erase v₀).sigma fun w ↦ (N₂ w).powersetCard 2
  have hS_card : S.card = ∑ w ∈ Finset.univ.erase v₀, (N₂ w).card.choose 2 := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.card_powersetCard 2 (N₂ w)
  rw [← hS_card, SimpleGraph.cycleCountAt_def]
  symm
  have hmem_S : ∀ {x : Σ _ : V, Finset V}, x ∈ S →
      x.1 ≠ v₀ ∧ x.2.card = 2 ∧ ∀ u ∈ x.2, G.Adj v₀ u ∧ G.Adj u x.1 := by
    intro ⟨w, p⟩ hx
    rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard] at hx
    refine ⟨hx.1.1, hx.2.2, fun u hu ↦ ?_⟩
    have huN := Finset.mem_filter.mp (hx.2.1 hu)
    exact ⟨(hr v₀ u).mpr huN.2.1, (hr u w).mpr huN.2.2⟩
  let toCycle : ∀ x ∈ S, SimpleCycle G := fun x hx ↦
    ⟨fourCycleEdges v₀ x.1 x.2,
      (isSimpleCycleEdgeSet_fourCycleEdges (hmem_S hx).1 (hmem_S hx).2.1 (hmem_S hx).2.2).1⟩
  refine Finset.card_bij toCycle ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hc4, hvert⟩ :=
      isSimpleCycleEdgeSet_fourCycleEdges (hmem_S hx).1 (hmem_S hx).2.1 (hmem_S hx).2.2
    rw [SimpleGraph.mem_cyclesOfLengthAt]
    exact ⟨hc4, hvert⟩
  · intro ⟨w₁, p₁⟩ hx₁ ⟨w₂, p₂⟩ hx₂ heq
    have hedges_eq : fourCycleEdges v₀ w₁ p₁ = fourCycleEdges v₀ w₂ p₂ :=
      congrArg SimpleCycle.edges heq
    obtain ⟨hw₁, hp₁_card, hp₁_adj⟩ := hmem_S hx₁
    obtain ⟨hw₂, _, hp₂_adj⟩ := hmem_S hx₂
    have hrec_p : ∀ {w : V} {p : Finset V}, w ≠ v₀ → (∀ u ∈ p, G.Adj v₀ u ∧ G.Adj u w) →
        ∀ z : V, z ∈ p ↔ s(v₀, z) ∈ fourCycleEdges v₀ w p := by
      intro w p hw hp_adj z
      refine ⟨fun hz ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), fun hz ↦ ?_⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨u, hu, he⟩
        rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, h0⟩
        · exact hu
        · exact ((hp_adj u hu).1.ne h0.symm).elim
      · rcases Finset.mem_image.mp hz2 with ⟨u, hu, he⟩
        rcases Sym2.eq_iff.mp he with ⟨hu0, _⟩ | ⟨_, hw0⟩
        · exact ((hp_adj u hu).1.ne hu0.symm).elim
        · exact (hw hw0).elim
    have hp_eq : p₁ = p₂ := by
      ext z
      rw [hrec_p hw₁ hp₁_adj z, hedges_eq, ← hrec_p hw₂ hp₂_adj z]
    subst hp_eq
    have hp_pos : 0 < p₁.card := by
      change 0 < (⟨w₁, p₁⟩ : Σ _ : V, Finset V).2.card
      rw [hp₁_card]
      decide
    obtain ⟨u, hu⟩ : p₁.Nonempty := Finset.card_pos.mp hp_pos
    have huw₁_mem : s(u, w₁) ∈ fourCycleEdges v₀ w₂ p₁ := by
      rw [← hedges_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    have hw_eq : w₁ = w₂ := by
      rcases Finset.mem_union.mp huw₁_mem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨z, _, he⟩
        rcases Sym2.eq_iff.mp he with ⟨h0u, _⟩ | ⟨h0w, _⟩
        · exact ((hp₁_adj u hu).1.ne h0u).elim
        · exact (hw₁ h0w.symm).elim
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, he⟩
        rcases Sym2.eq_iff.mp he with ⟨_, hww⟩ | ⟨hzw, _⟩
        · exact hww.symm
        · subst hzw
          exact ((hp₁_adj z hz).2.ne rfl).elim
    subst hw_eq
    rfl
  · intro γ hγ
    rw [SimpleGraph.mem_cyclesOfLengthAt] at hγ
    obtain ⟨x₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    have hv₀ : v₀ ∈ c₀.support := (SimpleCycle.hasVert_ofWalk_iff c₀ hc₀ v₀).mp hγ.2
    let c := c₀.rotate v₀ hv₀
    have hc : c.IsCycle := hc₀.rotate hv₀
    have hrot : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ :=
      SimpleCycle.ofWalk_rotate c₀ hc₀ hv₀
    have hlen : c.length = 4 := by
      have hl := hγ.1
      rwa [← hrot, SimpleCycle.length_ofWalk] at hl
    obtain ⟨u, w, v, h1, h2, h3, h4, hc_eq⟩ := exists_of_walk_length_eq_four c hlen
    have hnodup := hc.support_nodup
    rw [hc_eq] at hnodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at hnodup
    have huv : u ≠ v := by tauto
    have hwv0 : w ≠ v₀ := by tauto
    have hS_mem : (⟨w, {u, v}⟩ : Σ _ : V, Finset V) ∈ S := by
      rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard]
      refine ⟨⟨hwv0, Finset.mem_univ _⟩, ?_, Finset.card_pair huv⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr v₀ z).mp h1, (hr z w).mp h2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hr v₀ v).mp h4.symm, (hr v w).mp h3.symm⟩
    refine ⟨⟨w, {u, v}⟩, hS_mem, ?_⟩
    rw [← hrot]
    apply SimpleCycle.ext
    ext e
    change e ∈ fourCycleEdges v₀ w {u, v} ↔ e ∈ c.edges
    rw [hc_eq]
    simp only [fourCycleEdges, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [Sym2.eq_swap (a := w) (b := v), Sym2.eq_swap (a := v) (b := v₀)]
    tauto

/-- Concluding-remark analysis (`arXiv:2503.01721v1`, `main.tex:1263–1269`) for the `4`-dimensional
form `q = ℍ ⊥ [1, 1]` over `ZMod 2`:
1. `q` is polar-nondegenerate of dimension `4`.
2. For `a = 1`, `G_{q, 1}` contains triangles (`egirth = 3 ≠ 4`), while each of the `15` nonzero
   vertices `w` has `6` length-`2` paths from `0`, giving `cycleCountAt 4 0 = 225` and
   `cycleCount 4 = 900`.
3. For `a = 0` (the Table 5 girth-`4` exception), `G_{q, 0}` has `egirth = 4`,
   `cycleCountAt 4 0 = 10`, and `cycleCount 4 = 40`. -/
theorem counterexample_concluding_remark_zmod_two :
    let q := (hyperbolicPlane₂ (ZMod 2)).prod (binaryQuadForm (1 : ZMod 2) 1)
    IsNondegeneratePolar q ∧
      Module.finrank (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) = 4 ∧
      (repGraph q 1).egirth = 3 ∧
      (repGraph q 1).egirth ≠ 4 ∧
      (∀ w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2), w ≠ 0 →
        Nat.card {u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) |
          (repGraph q 1).Adj 0 u ∧ (repGraph q 1).Adj u w} = 6) ∧
      (repGraph q 1).cycleCountAt 4 0 = 225 ∧
      (repGraph q 1).cycleCount 4 = 900 ∧
      (repGraph q 0).egirth = 4 ∧
      (repGraph q 0).cycleCountAt 4 0 = 10 ∧
      (repGraph q 0).cycleCount 4 = 40 := by
  intro q
  let V := (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)
  have hq_nd : IsNondegeneratePolar q :=
    isNondegeneratePolar_prod (isNondegeneratePolar_hyperbolicPlane₂ (ZMod 2))
      (isNondegeneratePolar_binaryQuadForm (by decide))
  have hdim : Module.finrank (ZMod 2) V = 4 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hcardV : Fintype.card V = 16 := by decide
  let r₁ : V → V → Prop := fun x y ↦ x ≠ y ∧ q (x - y) = 1
  let r₀ : V → V → Prop := fun x y ↦ x ≠ y ∧ q (x - y) = 0
  have hr₁ : ∀ x y : V, (repGraph q 1).Adj x y ↔ r₁ x y := fun _ _ ↦ repGraph_adj
  have hr₀ : ∀ x y : V, (repGraph q 0).Adj x y ↔ r₀ x y := fun _ _ ↦ repGraph_adj
  -- `a = 1`: girth `3` via triangle `(0, (0, ![1, 0]), (0, ![0, 1]), 0)`
  let t₁ : V := (0, ![1, 0])
  let t₂ : V := (0, ![0, 1])
  have ht01 : (repGraph q 1).Adj 0 t₁ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have ht12 : (repGraph q 1).Adj t₁ t₂ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have ht20 : (repGraph q 1).Adj t₂ 0 := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have htri1 : (Walk.cons ht01 (Walk.cons ht12 (Walk.cons ht20 .nil))).IsCycle :=
    isCycle_three_walk ht01 ht12 ht20
  have hegirth1 : (repGraph q 1).egirth = 3 :=
    le_antisymm htri1.egirth_le_length SimpleGraph.three_le_egirth
  -- `a = 1`: `6` length-2 paths from `0` to every `w ≠ 0`
  have hsix_dec : ∀ w : V, w ≠ 0 →
      (Finset.univ.filter fun u : V ↦ r₁ 0 u ∧ r₁ u w).card = 6 := by decide
  have hsix : ∀ w : V, w ≠ 0 →
      Nat.card {u : V | (repGraph q 1).Adj 0 u ∧ (repGraph q 1).Adj u w} = 6 := by
    intro w hw
    let s := Finset.univ.filter fun u : V ↦ r₁ 0 u ∧ r₁ u w
    have heq : {u : V | (repGraph q 1).Adj 0 u ∧ (repGraph q 1).Adj u w} ≃ {u : V // u ∈ s} :=
      Equiv.subtypeEquivRight fun u ↦ by
        simp only [Set.mem_ofPred_eq, s, Finset.mem_filter, Finset.mem_univ, true_and, hr₁]
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hsix_dec w hw
  -- `a = 1`: `cycleCountAt 4 0 = 225` and `cycleCount 4 = 900`
  have hc4_at_1 : (repGraph q 1).cycleCountAt 4 0 = 225 := by
    rw [cycleCountAt_four_eq_sum_choose_two (repGraph q 1) 0 r₁ hr₁]
    decide
  have hc4_1 : (repGraph q 1).cycleCount 4 = 900 := by
    rw [repGraph_def, SimpleGraph.cycleCount_addCayley_eq_div _ (by decide : 0 < 4),
      ← repGraph_def, hc4_at_1, hcardV]
  -- `a = 0`: `cycleCountAt 4 0 = 10` and `cycleCount 4 = 40`
  have hc4_at_0 : (repGraph q 0).cycleCountAt 4 0 = 10 := by
    rw [cycleCountAt_four_eq_sum_choose_two (repGraph q 0) 0 r₀ hr₀]
    decide
  have hc4_0 : (repGraph q 0).cycleCount 4 = 40 := by
    rw [repGraph_def, SimpleGraph.cycleCount_addCayley_eq_div _ (by decide : 0 < 4),
      ← repGraph_def, hc4_at_0, hcardV]
  -- `a = 0`: `egirth = 4`
  have hno_tri0 : ∀ u : V,
      (Finset.univ.filter fun v : V ↦ r₀ 0 u ∧ r₀ u v ∧ r₀ v 0).card = 0 := by decide
  have hle_egirth0 : (4 : ℕ∞) ≤ (repGraph q 0).egirth := by
    rw [SimpleGraph.le_egirth]
    intro x c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    by_contra! hlt
    have hlen3 : c.length = 3 := by
      have hlt4 : c.length < 4 := Nat.cast_lt.mp hlt
      omega
    obtain ⟨y, z, hxy, hyz, hzx, _⟩ := exists_of_walk_length_eq_three c hlen3
    rw [repGraph_adj] at hxy hyz hzx
    have hr_0y : r₀ 0 (y - x) := ⟨sub_ne_zero.mpr hxy.1.symm |>.symm, by
      have hsub : 0 - (y - x) = x - y := by abel
      rw [hsub]; exact hxy.2⟩
    have hr_yz : r₀ (y - x) (z - x) := ⟨fun h ↦ hyz.1 (sub_left_inj.mp h), by
      have hsub : (y - x) - (z - x) = y - z := by abel
      rw [hsub]; exact hyz.2⟩
    have hr_z0 : r₀ (z - x) 0 := ⟨sub_ne_zero.mpr hzx.1, by simpa using hzx.2⟩
    have hmem : z - x ∈ Finset.univ.filter (fun v : V ↦ r₀ 0 (y - x) ∧ r₀ (y - x) v ∧ r₀ v 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_0y, hr_yz, hr_z0⟩
    rw [Finset.card_eq_zero.mp (hno_tri0 (y - x))] at hmem
    exact Finset.notMem_empty _ hmem
  let s₁ : V := (![1, 0], 0)
  let s₂ : V := (![1, 1], 0)
  let s₃ : V := (![0, 1], 0)
  have hs01 : (repGraph q 0).Adj 0 s₁ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have hs12 : (repGraph q 0).Adj s₁ s₂ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have hs23 : (repGraph q 0).Adj s₂ s₃ := (repGraph_adj).mpr ⟨by decide, by decide⟩
  have hs30 : (repGraph q 0).Adj s₃ 0 := (repGraph_adj).mpr ⟨by decide, by decide⟩
  let c₀ : (repGraph q 0).Walk 0 0 := .cons hs01 (.cons hs12 (.cons hs23 (.cons hs30 .nil)))
  have hc₀ : c₀.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or, Sym2.eq, Sym2.rel_iff']
      exact ⟨by decide, by decide, by decide⟩
  have hegirth0 : (repGraph q 0).egirth = 4 :=
    le_antisymm hc₀.egirth_le_length hle_egirth0
  exact ⟨hq_nd, hdim, hegirth1, by rw [hegirth1]; decide, hsix, hc4_at_1, hc4_1, hegirth0,
    hc4_at_0, hc4_0⟩

end ConcludingRemarkF2

end Papers.arxiv_2503_01721

end
