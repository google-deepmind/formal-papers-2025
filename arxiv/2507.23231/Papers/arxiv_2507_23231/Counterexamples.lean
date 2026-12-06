module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23231.ExamplesAndIteration

/-!
# Shared-Carrier Counterexamples for Edge-Case Guards and Prose Displays

This module compiles machine-checked shared-carrier counterexamples paired with the sharp repaired
theorems in `SpectrumAndRegular.lean` and `ExamplesAndIteration.lean`:

1. **Theorem 9 (`thm:regular-spectrum`) at `d < 2` (`d = 1` on `K₂` and `d = 0` on `K₁`)**:
   In `SpectrumAndRegular.lean`, `spectrumMultiset_symmetricLift_add_replicate_regular` holds for
   every `d ≥ 0`, while `spectrumMultiset_symmetricLift_regular` requires `2 ≤ d` when `|V| > 0`
   because `|V| * (d - 2) < 0` for `d ∈ {0, 1}`:
   - On `G = completeGraph (Fin 2)` (`n = 2`, `d = 1`), `symmetricLift G` is `0`-regular on `2`
     vertices so `(symmetricLift G).spectrumMultiset = {0, 0}` (size `2`, `-2` absent), whereas the
     union `{d - 2 + λ_i} + {d - 2 - λ_i}` has size `4` and contains `-2` twice.
   - On `G = (⊥ : SimpleGraph (Fin 1))` (`n = 1`, `d = 0`), `(symmetricLift G).spectrumMultiset = 0`
     (size `0`), whereas `{d - 2 + λ_i} + {d - 2 - λ_i}` has size `2` (`{-2, -2}`).
2. **Section 6 Paley Prose Second-Eigenvalue Display** (`perfect_anew__18_.tex:L1156-L1171`,
   `p = 5`):
   Theorem 14 (`thm:paley-lift-spectrum`) holds verbatim, and Theorem 10 gives
   `λ₂(HL'₂(G_p)) = max(d - 2 + λ_+, d - 2 - λ_-)`. Because
   `-λ_- = (1 + √p) / 2 > (-1 + √p) / 2 = λ_+`, the maximum equals `d - 2 - λ_- = (p - 4 + √p) / 2`
   with spectral gap `(p - 2 - √p) / 2` (`secondAdjEigenvalue_and_gap_symmetricLift_paleyGraph`),
   refuting the prose display `(p - 5 + √p) / 2` and `(p - 1 - √p) / 2` at `p = 5`.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph
open scoped Matrix Polynomial

private lemma spectrumMultiset_of_isRegularOfDegree_zero {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg0 : H.IsRegularOfDegree 0) :
    H.spectrumMultiset = Multiset.replicate (Fintype.card W) (0 : ℝ) := by
  have hadj0 : H.adjMatrix ℝ = Matrix.diagonal (fun _ : W ↦ (0 : ℝ)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [SimpleGraph.adjMatrix_apply]
    · simp only [Matrix.diagonal_apply_ne _ hxy, SimpleGraph.adjMatrix_apply, ite_eq_right_iff,
        one_ne_zero, imp_false]
      intro hadj
      have hcard0 : (H.neighborFinset x).card = 0 := by
        rw [H.card_neighborFinset_eq_degree, hreg0 x]
      rw [Finset.card_eq_zero] at hcard0
      exact Finset.notMem_empty y (hcard0 ▸ (H.mem_neighborFinset x y).mpr hadj)
  rw [SimpleGraph.spectrumMultiset_def, hadj0, Matrix.charpoly_diagonal]
  simp only [Finset.prod_const, Finset.card_univ, Polynomial.C_0, sub_zero]
  have hX : (Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C (0 : ℝ) := by simp
  rw [hX, roots_X_sub_C_pow_eq]

/-- **Counterexample 1a (`thm:regular-spectrum` at `d = 1`, `G = completeGraph (Fin 2)`)**:
`completeGraph (Fin 2)` is a connected `1`-regular graph on `2` vertices, its symmetric lift has
`spectrumMultiset = {0, 0}` (`card = 2`, `-2 ∉ spectrumMultiset`), whereas the two shifted copies
`{d - 2 + λ_i} + {d - 2 - λ_i}` have cardinality `4` and contain `-2`, demonstrating that `2 ≤ d` is
sharp in `spectrumMultiset_symmetricLift_regular`. -/
theorem counterexample_regular_spectrum_d_eq_one :
    let G := completeGraph (Fin 2)
    G.IsRegularOfDegree 1 ∧
      (symmetricLift G).spectrumMultiset = Multiset.replicate 2 (0 : ℝ) ∧
      (-2 : ℝ) ∉ (symmetricLift G).spectrumMultiset ∧
      (-2 : ℝ) ∈
        ((Finset.univ.val.map fun i ↦ (1 : ℝ) - 2 + G.adjEigenvalues i) +
          (Finset.univ.val.map fun i ↦ (1 : ℝ) - 2 - G.adjEigenvalues i)) ∧
      (symmetricLift G).spectrumMultiset ≠
        (Finset.univ.val.map fun i ↦ (1 : ℝ) - 2 + G.adjEigenvalues i) +
          (Finset.univ.val.map fun i ↦ (1 : ℝ) - 2 - G.adjEigenvalues i) := by
  intro G
  have hreg1 : G.IsRegularOfDegree 1 := isRegularOfDegree_completeGraph_fin 2
  have hlift_reg0 : (symmetricLift G).IsRegularOfDegree 0 :=
    isRegularOfDegree_symmetricLift G hreg1
  have hcard2 : Fintype.card G.bipartiteDoubleCover.edgeSet = 2 :=
    card_symmetricLift_completeGraph 2
  have hspec_lift : (symmetricLift G).spectrumMultiset = Multiset.replicate 2 (0 : ℝ) := by
    rw [spectrumMultiset_of_isRegularOfDegree_zero (symmetricLift G) hlift_reg0, hcard2]
  have hnot_mem : (-2 : ℝ) ∉ (symmetricLift G).spectrumMultiset := by
    rw [hspec_lift, Multiset.mem_replicate]
    norm_num
  have h1_mem_G : (1 : ℝ) ∈ G.spectrumMultiset := by
    rw [spectrumMultiset_completeGraph (by decide : 1 ≤ 2)]
    simp
    norm_num
  rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at h1_mem_G
  obtain ⟨i₀, hi₀, hi₀_val⟩ := h1_mem_G
  have hmem_rhs : (-2 : ℝ) ∈
      ((Finset.univ.val.map fun i ↦ (1 : ℝ) - 2 + G.adjEigenvalues i) +
        (Finset.univ.val.map fun i ↦ (1 : ℝ) - 2 - G.adjEigenvalues i)) := by
    refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨i₀, hi₀, ?_⟩))
    rw [hi₀_val]
    norm_num
  exact ⟨hreg1, hspec_lift, hnot_mem, hmem_rhs, fun hEq ↦ hnot_mem (hEq ▸ hmem_rhs)⟩

/-- **Counterexample 1b (`thm:regular-spectrum` at `d = 0`, `G = (⊥ : SimpleGraph (Fin 1))`)**:
On the `0`-regular `1`-vertex graph `⊥ : SimpleGraph (Fin 1)`, `(symmetricLift G).spectrumMultiset`
is empty (`card = 0`), whereas `{d - 2 + λ_i} + {d - 2 - λ_i}` has cardinality `2`. -/
theorem counterexample_regular_spectrum_d_eq_zero :
    let G : SimpleGraph (Fin 1) := ⊥
    G.IsRegularOfDegree 0 ∧
      (symmetricLift G).spectrumMultiset = 0 ∧
      ((Finset.univ.val.map fun i ↦ (0 : ℝ) - 2 + G.adjEigenvalues i) +
        (Finset.univ.val.map fun i ↦ (0 : ℝ) - 2 - G.adjEigenvalues i)).card = 2 ∧
      (symmetricLift G).spectrumMultiset ≠
        (Finset.univ.val.map fun i ↦ (0 : ℝ) - 2 + G.adjEigenvalues i) +
          (Finset.univ.val.map fun i ↦ (0 : ℝ) - 2 - G.adjEigenvalues i) := by
  intro G
  have hreg0 : G.IsRegularOfDegree 0 := fun v ↦ by simp [G]
  have hcard0 : Fintype.card G.bipartiteDoubleCover.edgeSet = 0 := by
    rw [card_symmetricLift_vert G]
    simp [G]
  have hlift_reg0 : (symmetricLift G).IsRegularOfDegree 0 :=
    isRegularOfDegree_symmetricLift G hreg0
  have hspec0 : (symmetricLift G).spectrumMultiset = 0 := by
    rw [spectrumMultiset_of_isRegularOfDegree_zero (symmetricLift G) hlift_reg0, hcard0,
      Multiset.replicate_zero]
  have hcard_rhs :
      ((Finset.univ.val.map fun i ↦ (0 : ℝ) - 2 + G.adjEigenvalues i) +
        (Finset.univ.val.map fun i ↦ (0 : ℝ) - 2 - G.adjEigenvalues i)).card = 2 := by
    simp
  refine ⟨hreg0, hspec0, hcard_rhs, fun hEq ↦ ?_⟩
  have hc := congrArg Multiset.card hEq
  rw [hspec0, Multiset.card_zero, hcard_rhs] at hc
  omega

/-- **Counterexample 2 (Section 6 Paley Prose Second-Eigenvalue & Gap Display at `p = 5`)**:
At the smallest Paley prime `p = 5` (`5 ≡ 1 (mod 4)`), the true second-largest adjacency eigenvalue
of `symmetricLift (paleyGraph 5)` is `(1 + √5) / 2` and its spectral gap is `(3 - √5) / 2`,
strictly refuting the prose display values `(5 - 5 + √5) / 2 = √5 / 2` and
`(5 - 1 - √5) / 2 = (4 - √5) / 2`. -/
theorem counterexample_paley_lift_prose_second_eigenvalue :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ [DecidableRel (paleyGraph 5).Adj],
      let hcn := connected_and_not_isBipartite_paleyGraph (p := 5) rfl
      let hreg := isRegularOfDegree_paleyGraph (p := 5) rfl
      let hbounds := three_le_card_and_two_le_deg_of_connected_not_isBipartite hcn.1 hcn.2 hreg
      secondAdjEigenvalue (symmetricLift (paleyGraph 5)) hbounds.2.2 =
          (1 + Real.sqrt 5) / 2 ∧
        secondAdjEigenvalue (symmetricLift (paleyGraph 5)) hbounds.2.2 ≠
          ((5 : ℝ) - 5 + Real.sqrt 5) / 2 ∧
        adjSpectralGap (symmetricLift (paleyGraph 5)) (5 - 3) hbounds.2.2 =
          (3 - Real.sqrt 5) / 2 ∧
        adjSpectralGap (symmetricLift (paleyGraph 5)) (5 - 3) hbounds.2.2 ≠
          ((5 : ℝ) - 1 - Real.sqrt 5) / 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro _ _ hcn hreg hbounds
  obtain ⟨-, hsec, hgap⟩ := secondAdjEigenvalue_and_gap_symmetricLift_paleyGraph (p := 5) rfl
  have hsec5 : secondAdjEigenvalue (symmetricLift (paleyGraph 5)) hbounds.2.2 =
      (1 + Real.sqrt 5) / 2 := by
    rw [hsec]
    norm_num
  have hgap5 : adjSpectralGap (symmetricLift (paleyGraph 5)) (5 - 3) hbounds.2.2 =
      (3 - Real.sqrt 5) / 2 := by
    rw [hgap]
    norm_num
  refine ⟨hsec5, ?_, hgap5, ?_⟩
  · rw [hsec5]
    intro hbad
    linarith
  · rw [hgap5]
    intro hbad
    linarith

end Papers.arxiv_2507_23231
