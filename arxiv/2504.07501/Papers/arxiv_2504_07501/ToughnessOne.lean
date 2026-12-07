module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Xiangge Liu, Yong Lu, Caili Jia, Qiannan
  Zhou, Yue Cui, "Distance signless Laplacian spectral radius and tough graphs involving
  minimun degree", arXiv:2504.07501, https://arxiv.org/abs/2504.07501v2. Public domain dedication
  under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
  warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
  formalized in Lean 4; no endorsement by the original authors is implied. See
  README.md.
-/

public import Papers.arxiv_2504_07501.CliqueJoinShift
public import Papers.arxiv_2504_07501.SpectralLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance Signless Laplacian Spectral Radius and `1`-Tough Graphs with Minimum Degree

Analyzes the minimum-degree distance signless Laplacian spectral criterion for `1`-toughness in
`arXiv:2504.07501v2` on canonical `SimpleGraph` carriers under standard Lean axioms:
1. Establishes the spectral lower bound `2 * n + 4 * δ - 2 < η₁(K_δ ∨ (K_{n - 2δ} + δ K₁))` for
   `δ ≥ 2` and `n ≥ 11 * δ`, and proves that `K₁ ∨ (K_{n - δ - 1} + K_δ)` satisfies
   `η₁(K₁ ∨ (K_{n - δ - 1} + K_δ)) < η₁(K_δ ∨ (K_{n - 2δ} + δ K₁))`, refuting Theorem 1.1 as
   stated across the entire parameter range `δ ≥ 2`, `n ≥ max(11 * δ, δ ^ 2 / 2 + 2 * δ)`.
2. Proves the spectral comparisons for vertex cuts of size `s ≥ δ + 1` and `2 ≤ s ≤ δ - 1` via
   `3 × 3` equitable quotient characteristic polynomials.
3. Establishes two sharp repairs of Theorem 1.1:
   - **Repair A** (`isTough_one_or_iso_of_isVertexConnected_two`): restricting to
     `2`-vertex-connected graphs (`G.IsVertexConnected 2`) preserves both the spectral threshold
     and unique extremal exception `K_δ ∨ (K_{n - 2δ} + δ K₁)`.
   - **Repair B** (`isTough_one_or_iso_of_connected`): over all connected graphs (`G.Connected`),
     tightening the spectral threshold and unique exception to `K₁ ∨ (K_{n - δ - 1} + K_δ)` yields
     the sharp criterion.
4. Provides non-degenerate, non-complete intended-domain witnesses (`K₂ ∨ (K₁₉ + K₁)` of order
   `22` for the `1`-tough branch of both repairs simultaneously, and `K₂ ∨ (K₁₈ + 2 K₁)` and
   `K₁ ∨ (K₁₉ + K₂)` for the respective exceptional branches).

## Main declarations
- `two_mul_add_four_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique`,
  `two_mul_add_three_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique`: spectral
  lower bounds on `extremalJoinClique δ (n - 2 * δ) δ 1`.
- `distSignlessLapSpectralRadius_extremalJoinClique_one_lt_minDegree`,
  `counterexample_theorem_1_1`, `not_theorem_1_1_fin_22`: all-parameter counterexample family
  `extremalJoinClique 1 (n - δ - 1) 1 δ` and explicit refutation on `Fin 22`.
- `distSignlessLapSpectralRadius_extremalJoinClique_lt_of_add_one_le`,
  `distSignlessLapSpectralRadius_extremalJoinClique_lt_of_two_le_lt_minDegree`: strict spectral
  comparisons for vertex cuts of size `s ≥ δ + 1` and `2 ≤ s ≤ δ - 1`.
- `isTough_one_or_iso_of_isVertexConnected_two`: sharp `2`-vertex-connected repair preserving
  `K_δ ∨ (K_{n - 2δ} + δ K₁)`.
- `isTough_one_or_iso_of_connected`: sharp connected-graph repair with extremal threshold and
  unique exception `K₁ ∨ (K_{n - δ - 1} + K_δ)`.
- `isTough_one_extremalJoinClique_of_two_le`,
  `isTough_one_witness_extremalJoinClique_two_nineteen_one_one`,
  `exceptional_witness_isVertexConnected_two`, `exceptional_witness_connected`: structural
  `1`-toughness of `K_s ∨ (K_a + K_p)` (`s ≥ 2`) and non-degenerate intended-domain witnesses.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`, Theorem 1.1 at lines 102–105 and
  Section 2 proof at lines 470–837).

## Formalization Notes
- In Subcase 3.1 (`s = 1`, `lu.tex` lines 656–684), `k < -1/2 + (4δ + 2)/(2n + 5δ) < 0` lies in
  `(-1/2, 0)` for large `n / δ`, where `k^2 + 3k + 1/4` is negative (approaching `-5/4`) rather
  than positive (`lu.tex` lines 677–678), and the Rayleigh lower bound for `η₁(G₂) - η₁(G*)` is
  moreover applied to an unnormalized vector `\tilde{x}` constructed from the Perron vector of
  `Q_D(G*)`. In fact `η₁(K₁ ∨ (K_{n - δ - 1} + K_δ)) < η₁(K_δ ∨ (K_{n - 2δ} + δ K₁))` holds for
  every `δ ≥ 2` and `n ≥ 11 * δ`, so `K₁ ∨ (K_{n - δ - 1} + K_δ)` satisfies every hypothesis of
  Theorem 1.1 while having cut-vertex toughness `1 / 2 < 1` and not being isomorphic to
  `K_δ ∨ (K_{n - 2δ} + δ K₁)`. Both sharp repairs (`G.IsVertexConnected 2` and tightening the
  threshold to `K₁ ∨ (K_{n - δ - 1} + K_δ)`) are proved below; see
  `README.md#formalization-notes`.
- Minor intermediate display typos in `lu.tex` (`(\delta - 1/2)` missing factor `n` at line 529,
  `\eta_1(G^*) = 4 W(G^*) / n` written as equality rather than `\ge` at line 532, `2\delta^2` for
  `8\delta^2` at line 544, stray `p` at line 649, `4s^2` for `4s^4` at line 738, and
  `-(12\delta^2 + 38\delta - 6)s^2 ... - 2\delta` for
  `-(12\delta^2 + 38\delta + 6)s^2 ... + 2\delta` at line 750) do not affect the `s ≥ 2` case
  analyses, which are proved directly from `eval_charpoly_extremalQuotientMatrix`.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph

/-! ### 1. Spectral Lower Bound on `G*` and All-Parameter Counterexamples -/

section CounterexampleAndLowerBound

private lemma nat_order_bounds_of_max {δ n : ℕ}
    (hn : max (11 * (δ : ℝ)) ((1 / 2 : ℝ) * (δ : ℝ) ^ 2 + 2 * (δ : ℝ)) ≤ (n : ℝ)) :
    11 * δ ≤ n ∧ δ ^ 2 + 4 * δ ≤ 2 * n := by
  have hn1_real : 11 * (δ : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn2_real : (δ : ℝ) ^ 2 + 4 * (δ : ℝ) ≤ 2 * (n : ℝ) := by
    linarith [(le_max_right _ _).trans hn]
  exact ⟨by exact_mod_cast hn1_real, by exact_mod_cast hn2_real⟩

private lemma eval_charpoly_extremalQuotientMatrix_minDegree {δ n : ℕ} (h2δ : 2 * δ ≤ n)
    (x : ℝ) :
    ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval x =
      (x - ((n : ℝ) + (δ : ℝ) - 2)) *
          ((x - (2 * (n : ℝ) - (δ : ℝ) - 2)) * (x - (2 * (n : ℝ) + (δ : ℝ) - 4)) -
            4 * ((n : ℝ) - 2 * (δ : ℝ)) * (δ : ℝ)) -
        ((n : ℝ) - 2 * (δ : ℝ)) *
          ((δ : ℝ) * (x - (2 * (n : ℝ) + (δ : ℝ) - 4)) + 2 * (δ : ℝ) ^ 2) -
        (δ : ℝ) *
          (2 * ((n : ℝ) - 2 * (δ : ℝ)) * (δ : ℝ) +
            (δ : ℝ) * (x - (2 * (n : ℝ) - (δ : ℝ) - 2))) := by
  rw [eval_charpoly_extremalQuotientMatrix, Nat.cast_sub h2δ, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  dsimp only; ring

private lemma eval_charpoly_extremalQuotientMatrix_one_minDegree {δ n : ℕ} (hδ1 : δ + 1 ≤ n)
    (x : ℝ) :
    ((extremalQuotientMatrix 1 (n - δ - 1) 1 δ).charpoly).eval x =
      (x - ((n : ℝ) - 1)) *
          ((x - (2 * (n : ℝ) - 3)) ^ 2 - 4 * ((n : ℝ) - (δ : ℝ) - 1) * (δ : ℝ)) -
        ((n : ℝ) - (δ : ℝ) - 1) * ((x - (2 * (n : ℝ) - 3)) + 2 * (δ : ℝ)) -
        (δ : ℝ) * (2 * ((n : ℝ) - (δ : ℝ) - 1) + (x - (2 * (n : ℝ) - 3))) := by
  have hsub : ((n - δ - 1 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [eval_charpoly_extremalQuotientMatrix, hsub, Nat.cast_one]
  dsimp only; ring

/-- For `δ ≥ 2` and `n ≥ 11 * δ`, the distance signless Laplacian spectral radius of
`extremalJoinClique δ (n - 2 * δ) δ 1` (`K_δ ∨ (K_{n - 2δ} + δ K₁)`) strictly exceeds
`2 * n + 4 * δ - 2`. -/
theorem two_mul_add_four_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique
    {δ n : ℕ} (hδ : 2 ≤ δ) (hn : 11 * δ ≤ n) :
    2 * (n : ℝ) + 4 * (δ : ℝ) - 2 <
      (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius := by
  have : Nonempty (Fin δ ⊕ (Fin (n - 2 * δ) ⊕ Σ _ : Fin δ, Fin 1)) := ⟨.inl ⟨0, by omega⟩⟩
  refine lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
    (surjective_extremalBlockMap (by omega) (by omega) (by omega) (le_refl 1))
    (isEquitablePartition_extremalJoinClique (by omega)) ?_
  set k : ℝ := (n : ℝ) - 11 * (δ : ℝ)
  have hk : 0 ≤ k := by
    dsimp only [k]; linarith [show 11 * (δ : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hδ2 : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_eq : (n : ℝ) = 11 * (δ : ℝ) + k := by dsimp only [k]; ring
  have heval :
      ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval
          (2 * (n : ℝ) + 4 * (δ : ℝ) - 2) =
        -2 * (δ : ℝ) *
          ((δ : ℝ) * (181 * (δ : ℝ) - 61) + (42 * (δ : ℝ) - 4) * k + 2 * k ^ 2) := by
    rw [eval_charpoly_extremalQuotientMatrix_minDegree (by omega), hn_eq]; ring
  rw [heval]
  have hinner : 0 < (δ : ℝ) * (181 * (δ : ℝ) - 61) + (42 * (δ : ℝ) - 4) * k + 2 * k ^ 2 := by
    nlinarith
  nlinarith

/-- Corollary spectral lower bound `2 * n + 3 * δ - 2 < η₁(K_δ ∨ (K_{n - 2δ} + δ K₁))` for
`δ ≥ 2` and `n ≥ 11 * δ`. -/
theorem two_mul_add_three_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique
    {δ n : ℕ} (hδ : 2 ≤ δ) (hn : 11 * δ ≤ n) :
    2 * (n : ℝ) + 3 * (δ : ℝ) - 2 <
      (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius := by
  have h4 := two_mul_add_four_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique
    hδ hn
  linarith [show (0 : ℝ) < (δ : ℝ) by exact_mod_cast (by omega : 0 < δ)]

/-- For all `δ ≥ 2` and `n ≥ 11 * δ`, `K₁ ∨ (K_{n - δ - 1} + K_δ)` has strictly smaller distance
signless Laplacian spectral radius than `K_δ ∨ (K_{n - 2δ} + δ K₁)`:
`η₁(extremalJoinClique 1 (n - δ - 1) 1 δ) < η₁(extremalJoinClique δ (n - 2 * δ) δ 1)`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_one_lt_minDegree
    {δ n : ℕ} (hδ : 2 ≤ δ) (hn : 11 * δ ≤ n) :
    (extremalJoinClique 1 (n - δ - 1) 1 δ).distSignlessLapSpectralRadius <
      (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius := by
  let r₂ := (extremalJoinClique 1 (n - δ - 1) 1 δ).distSignlessLapSpectralRadius
  let rStar := (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius
  by_contra! hle
  have hr₂_gt : 2 * (n : ℝ) + 4 * (δ : ℝ) - 2 < r₂ :=
    (two_mul_add_four_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique
      hδ hn).trans_le hle
  have hδ_real : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_real : 11 * (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hroot₂ := eval_charpoly_extremalQuotientMatrix_spectralRadius (s := 1)
    (a := n - δ - 1) (b := 1) (p := δ) (le_refl 1) (by omega) (le_refl 1) (by omega)
  have hdiff :
      ((extremalQuotientMatrix 1 (n - δ - 1) 1 δ).charpoly).eval r₂ -
          ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval r₂ =
        ((δ : ℝ) - 1) *
          ((r₂ - (2 * (n : ℝ) + 4 * (δ : ℝ) - 2)) * (r₂ - ((n : ℝ) - 2)) +
            2 * (δ : ℝ) ^ 2) := by
    rw [eval_charpoly_extremalQuotientMatrix_one_minDegree (by omega),
      eval_charpoly_extremalQuotientMatrix_minDegree (by omega)]; ring
  have hdiff_pos :
      0 < ((extremalQuotientMatrix 1 (n - δ - 1) 1 δ).charpoly).eval r₂ -
        ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval r₂ := by
    rw [hdiff]
    exact mul_pos (by linarith)
      (add_pos (mul_pos (by linarith) (by linarith)) (by positivity))
  have : Nonempty (Fin δ ⊕ (Fin (n - 2 * δ) ⊕ Σ _ : Fin δ, Fin 1)) := ⟨.inl ⟨0, by omega⟩⟩
  have hlt : r₂ < rStar :=
    lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
      (surjective_extremalBlockMap (by omega) (by omega) (by omega) (le_refl 1))
      (isEquitablePartition_extremalJoinClique (by omega)) (by linarith [hroot₂, hdiff_pos])
  linarith

/-- All-parameter counterexample family: for every `δ ≥ 2` and
`n ≥ max(11 * δ, δ ^ 2 / 2 + 2 * δ)`, the graph `extremalJoinClique 1 (n - δ - 1) 1 δ`
(`K₁ ∨ (K_{n - δ - 1} + K_δ)`) is connected of order `n` and minimum degree `δ`, satisfies the
strict spectral inequality `η₁(G₂) < η₁(K_δ ∨ (K_{n - 2δ} + δ K₁))`, is not `1`-tough, and is not
isomorphic to `K_δ ∨ (K_{n - 2δ} + δ K₁)`. -/
theorem counterexample_theorem_1_1 {δ n : ℕ} (hδ : 2 ≤ δ)
    (hn : max (11 * (δ : ℝ)) ((1 / 2 : ℝ) * (δ : ℝ) ^ 2 + 2 * (δ : ℝ)) ≤ (n : ℝ)) :
    (extremalJoinClique 1 (n - δ - 1) 1 δ).Connected ∧
      Fintype.card (Fin 1 ⊕ (Fin (n - δ - 1) ⊕ Σ _ : Fin 1, Fin δ)) = n ∧
      (extremalJoinClique 1 (n - δ - 1) 1 δ).minDegree = δ ∧
      (extremalJoinClique 1 (n - δ - 1) 1 δ).distSignlessLapSpectralRadius <
        (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius ∧
      ¬ IsTough (extremalJoinClique 1 (n - δ - 1) 1 δ) 1 ∧
      ¬ Nonempty
        (extremalJoinClique 1 (n - δ - 1) 1 δ ≃g extremalJoinClique δ (n - 2 * δ) δ 1) := by
  obtain ⟨hn11, _⟩ := nat_order_bounds_of_max hn
  have hlt := distSignlessLapSpectralRadius_extremalJoinClique_one_lt_minDegree hδ hn11
  exact ⟨connected_extremalJoinClique (le_refl 1) (n - δ - 1) 1 δ,
    by rw [card_extremalJoinClique_verts]; omega,
    by rw [minDegree_extremalJoinClique (le_refl 1) (le_refl 1) (by omega) (by omega)]; omega,
    hlt,
    not_isTough_extremalJoinClique (by omega) (le_refl 1) (by omega) (by norm_num),
    fun ⟨e⟩ ↦ hlt.ne e.distSignlessLapSpectralRadius_eq⟩

/-- Explicit refutation of the unamended connected-graph `1`-toughness claim on `Fin 22`
(`δ = 2`, `n = 22`), transported onto `SimpleGraph (Fin 22)`. -/
theorem not_theorem_1_1_fin_22 :
    ¬ ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj],
        G.Connected →
        2 ≤ G.minDegree →
        max (11 * (G.minDegree : ℝ))
            ((1 / 2 : ℝ) * (G.minDegree : ℝ) ^ 2 + 2 * (G.minDegree : ℝ)) ≤
          (Fintype.card (Fin 22) : ℝ) →
        G.distSignlessLapSpectralRadius ≤
          (extremalJoinClique G.minDegree (Fintype.card (Fin 22) - 2 * G.minDegree)
            G.minDegree 1).distSignlessLapSpectralRadius →
        IsTough G 1 ∨
          Nonempty (G ≃g extremalJoinClique G.minDegree
            (Fintype.card (Fin 22) - 2 * G.minDegree) G.minDegree 1) := by
  classical
  intro hall
  obtain ⟨hconn, hcard, hmin, hlt, hnot_tough, hnot_iso⟩ :=
    counterexample_theorem_1_1 (δ := 2) (n := 22) (by decide) (by norm_num)
  let H := extremalJoinClique 1 19 1 2
  have heV_card : Fintype.card (Fin 22) =
      Fintype.card (Fin 1 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 2)) := by
    rw [Fintype.card_fin, hcard]
  let eV : Fin 22 ≃ (Fin 1 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 2)) := Fintype.equivOfCardEq heV_card
  let G : SimpleGraph (Fin 22) := H.comap eV
  let eG : G ≃g H := SimpleGraph.Iso.comap eV H
  have hG_conn : G.Connected := eG.connected_iff.mpr hconn
  have hG_min : G.minDegree = 2 := eG.minDegree_eq.trans hmin
  have hspec := hall G hG_conn (by omega)
    (by rw [hG_min, Fintype.card_fin]; norm_num)
    (by rw [eG.distSignlessLapSpectralRadius_eq, hG_min, Fintype.card_fin]; exact hlt.le)
  rcases hspec with htough | hIso
  · exact hnot_tough ((iso_isTough_iff eG).mp htough)
  · rw [hG_min, Fintype.card_fin] at hIso
    obtain ⟨eIso⟩ := hIso
    exact hnot_iso ⟨eG.symm.trans eIso⟩

end CounterexampleAndLowerBound

/-! ### 2. Spectral Comparisons for Vertex Cuts of Size `s ≥ 2` -/

section SpectralComparisonsGeTwo

private lemma case_one_poly_pos {δ s n : ℕ} (hδ : 2 ≤ δ) (hs : δ + 1 ≤ s)
    (hns : 2 * s + 1 ≤ n) (hn : 11 * δ ≤ n) {u : ℝ} (hu : 0 < u) :
    0 < u ^ 2 + (5 * (n : ℝ) - 8 * (s : ℝ) - 2 * (δ : ℝ)) * u +
      (2 * (s : ℝ) ^ 2 - (8 * (n : ℝ) + 22 * (δ : ℝ) + 2) * (s : ℝ) +
        4 * (n : ℝ) ^ 2 + 7 * (δ : ℝ) * (n : ℝ) - 13 * (δ : ℝ) ^ 2 - 2 * (δ : ℝ)) := by
  have hδ_real : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hs_real : (δ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hns_real : 2 * (s : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hns
  have hn_real : 11 * (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlin : 0 < 5 * (n : ℝ) - 8 * (s : ℝ) - 2 * (δ : ℝ) := by linarith
  set k : ℝ := (n : ℝ) - 11 * (δ : ℝ)
  have hk : 0 ≤ k := by dsimp only [k]; linarith
  have hn_eq : (n : ℝ) = 11 * (δ : ℝ) + k := by dsimp only [k]; ring
  set c0 : ℝ := 2 * (s : ℝ) ^ 2 - (8 * (n : ℝ) + 22 * (δ : ℝ) + 2) * (s : ℝ) +
    4 * (n : ℝ) ^ 2 + 7 * (δ : ℝ) * (n : ℝ) - 13 * (δ : ℝ) ^ 2 - 2 * (δ : ℝ)
  have hc0_two :
      2 * c0 =
        ((n : ℝ) ^ 2 - (8 * (δ : ℝ) - 4) * (n : ℝ) - 26 * (δ : ℝ) ^ 2 + 18 * (δ : ℝ) + 3) +
          ((n : ℝ) - 2 * (s : ℝ) - 1) * (7 * (n : ℝ) + 22 * (δ : ℝ) - 2 * (s : ℝ) + 3) := by
    dsimp only [c0]; ring
  have hquad_pos :
      0 < (n : ℝ) ^ 2 - (8 * (δ : ℝ) - 4) * (n : ℝ) - 26 * (δ : ℝ) ^ 2 + 18 * (δ : ℝ) + 3 := by
    have hq_ident :
        (n : ℝ) ^ 2 - (8 * (δ : ℝ) - 4) * (n : ℝ) - 26 * (δ : ℝ) ^ 2 + 18 * (δ : ℝ) + 3 =
          7 * (δ : ℝ) ^ 2 + 62 * (δ : ℝ) + 3 + (14 * (δ : ℝ) + 4) * k + k ^ 2 := by
      rw [hn_eq]; ring
    rw [hq_ident]; positivity
  have hprod_nonneg :
      0 ≤ ((n : ℝ) - 2 * (s : ℝ) - 1) * (7 * (n : ℝ) + 22 * (δ : ℝ) - 2 * (s : ℝ) + 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hu_pos : 0 < u ^ 2 + (5 * (n : ℝ) - 8 * (s : ℝ) - 2 * (δ : ℝ)) * u :=
    add_pos (sq_pos_of_pos hu) (mul_pos hlin hu)
  linarith

/-- Strict spectral comparison for vertex cuts of size `s ≥ δ + 1`: when `2 ≤ δ`, `δ + 1 ≤ s`,
`2 * s + 1 ≤ n`, and `11 * δ ≤ n`,
`η₁(extremalJoinClique δ (n - 2 * δ) δ 1) < η₁(extremalJoinClique s (n - 2 * s) s 1)`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_lt_of_add_one_le
    {δ s n : ℕ} (hδ : 2 ≤ δ) (hs : δ + 1 ≤ s) (hns : 2 * s + 1 ≤ n) (hn : 11 * δ ≤ n) :
    (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius <
      (extremalJoinClique s (n - 2 * s) s 1).distSignlessLapSpectralRadius := by
  let rStar := (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius
  have hrStar_gt :=
    two_mul_add_three_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique hδ hn
  set u : ℝ := rStar - (2 * (n : ℝ) + 3 * (δ : ℝ) - 2)
  have hu : 0 < u := by dsimp only [u]; linarith
  have hrStar_eq : rStar = 2 * (n : ℝ) + 3 * (δ : ℝ) - 2 + u := by dsimp only [u]; ring
  have hroot : ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval rStar = 0 :=
    eval_charpoly_extremalQuotientMatrix_spectralRadius (by omega) (by omega) (by omega)
      (le_refl 1)
  have hdiff :
      ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval rStar -
          ((extremalQuotientMatrix s (n - 2 * s) s 1).charpoly).eval rStar =
        ((s : ℝ) - (δ : ℝ)) *
          (u ^ 2 + (5 * (n : ℝ) - 8 * (s : ℝ) - 2 * (δ : ℝ)) * u +
            (2 * (s : ℝ) ^ 2 - (8 * (n : ℝ) + 22 * (δ : ℝ) + 2) * (s : ℝ) +
              4 * (n : ℝ) ^ 2 + 7 * (δ : ℝ) * (n : ℝ) - 13 * (δ : ℝ) ^ 2 - 2 * (δ : ℝ))) := by
    rw [eval_charpoly_extremalQuotientMatrix_minDegree (by omega),
      eval_charpoly_extremalQuotientMatrix_minDegree (by omega), hrStar_eq]; ring
  have hsd_pos : 0 < (s : ℝ) - (δ : ℝ) := by
    linarith [show (δ : ℝ) + 1 ≤ (s : ℝ) by exact_mod_cast hs]
  have hdiff_pos := hdiff ▸ mul_pos hsd_pos (case_one_poly_pos hδ hs hns hn hu)
  have : Nonempty (Fin s ⊕ (Fin (n - 2 * s) ⊕ Σ _ : Fin s, Fin 1)) := ⟨.inl ⟨0, by omega⟩⟩
  exact lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
    (surjective_extremalBlockMap (by omega) (by omega) (by omega) (le_refl 1))
    (isEquitablePartition_extremalJoinClique (by omega)) (by linarith [hroot, hdiff_pos])

private lemma subcase_three_two_size_le {s δ n : ℕ} (hs : 2 ≤ s) (hsδ : s + 1 ≤ δ)
    (hn2 : δ ^ 2 + 4 * δ ≤ 2 * n) :
    s + (s + 1) * (δ - s + 1) ≤ n := by
  set v : ℕ := s - 2
  set w : ℕ := δ - s - 1
  have hs_eq : s = 2 + v := by omega
  have hδ_eq : δ = 3 + v + w := by omega
  have hsub_eq : δ - s + 1 = 2 + w := by omega
  have hident :
      (3 + v + w) ^ 2 + 4 * (3 + v + w) =
        2 * ((2 + v) + ((2 + v) + 1) * (2 + w)) + (v ^ 2 + w ^ 2 + 4 * v + 4 * w + 5) := by
    ring
  rw [← hδ_eq, ← hs_eq, ← hsub_eq] at hident
  omega

private lemma subcase_three_two_p_pos {s δ n : ℕ} (hs : 2 ≤ s) (hsδ : s + 1 ≤ δ)
    (hn2 : δ ^ 2 + 4 * δ ≤ 2 * n) :
    0 < 4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
      (6 * (n : ℝ) + 12 * (δ : ℝ) + 8) * (s : ℝ) - 7 * (n : ℝ) - 10 * (δ : ℝ) := by
  set pVal : ℝ := 4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
    (6 * (n : ℝ) + 12 * (δ : ℝ) + 8) * (s : ℝ) - 7 * (n : ℝ) - 10 * (δ : ℝ)
  suffices 0 < 2 * pVal by linarith
  set v : ℝ := (s : ℝ) - 2
  set w : ℝ := (δ : ℝ) - (s : ℝ) - 1
  set m : ℝ := 2 * (n : ℝ) - (δ : ℝ) ^ 2 - 4 * (δ : ℝ)
  have hv : 0 ≤ v := by dsimp only [v]; linarith [show (2 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs]
  have hw : 0 ≤ w := by
    dsimp only [w]; linarith [show (s : ℝ) + 1 ≤ (δ : ℝ) by exact_mod_cast hsδ]
  have hm : 0 ≤ m := by
    dsimp only [m]
    linarith [show (δ : ℝ) ^ 2 + 4 * (δ : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hn2]
  have hs_eq : (s : ℝ) = 2 + v := by dsimp only [v]; ring
  have hδ_eq : (δ : ℝ) = 3 + v + w := by dsimp only [v, w]; ring
  have hn_eq : 2 * (n : ℝ) = (3 + v + w) ^ 2 + 4 * (3 + v + w) + m := by
    rw [← hδ_eq]; dsimp only [m]; ring
  have htwo :
      2 * pVal =
        6 * m * v + 5 * m + 6 * v ^ 3 + 4 * v ^ 2 * w + 57 * v ^ 2 + 6 * v * w ^ 2 +
          62 * v * w + 164 * v + 5 * w ^ 2 + 46 * w + 93 := by
    have hlin :
        2 * pVal =
          8 * (s : ℝ) ^ 3 - (8 * (δ : ℝ) + 24) * (s : ℝ) ^ 2 +
            (6 * (2 * (n : ℝ)) + 24 * (δ : ℝ) + 16) * (s : ℝ) -
            7 * (2 * (n : ℝ)) - 20 * (δ : ℝ) := by dsimp only [pVal]; ring
    rw [hlin, hn_eq, hδ_eq, hs_eq]; ring
  rw [htwo]; positivity

private lemma subcase_three_two_g_pos {s δ n : ℕ} (hs : 2 ≤ s) (hsδ : s + 1 ≤ δ)
    (hn2 : δ ^ 2 + 4 * δ ≤ 2 * n) :
    0 < 4 * ((s : ℝ) - 1) * (n : ℝ) ^ 2 +
      (4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
        (18 * (δ : ℝ) + 8) * (s : ℝ) - 13 * (δ : ℝ)) * (n : ℝ) -
      2 * (s : ℝ) ^ 4 + (14 * (δ : ℝ) + 6) * (s : ℝ) ^ 3 -
      (12 * (δ : ℝ) ^ 2 + 38 * (δ : ℝ) + 6) * (s : ℝ) ^ 2 +
      (18 * (δ : ℝ) ^ 2 + 22 * (δ : ℝ) + 2) * (s : ℝ) - 5 * (δ : ℝ) ^ 2 + 2 * (δ : ℝ) := by
  set gVal : ℝ := 4 * ((s : ℝ) - 1) * (n : ℝ) ^ 2 +
    (4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
      (18 * (δ : ℝ) + 8) * (s : ℝ) - 13 * (δ : ℝ)) * (n : ℝ) -
    2 * (s : ℝ) ^ 4 + (14 * (δ : ℝ) + 6) * (s : ℝ) ^ 3 -
    (12 * (δ : ℝ) ^ 2 + 38 * (δ : ℝ) + 6) * (s : ℝ) ^ 2 +
    (18 * (δ : ℝ) ^ 2 + 22 * (δ : ℝ) + 2) * (s : ℝ) - 5 * (δ : ℝ) ^ 2 + 2 * (δ : ℝ)
  suffices 0 < 4 * gVal by linarith
  set v : ℝ := (s : ℝ) - 2
  set w : ℝ := (δ : ℝ) - (s : ℝ) - 1
  set m : ℝ := 2 * (n : ℝ) - (δ : ℝ) ^ 2 - 4 * (δ : ℝ)
  have hv : 0 ≤ v := by dsimp only [v]; linarith [show (2 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs]
  have hw : 0 ≤ w := by
    dsimp only [w]; linarith [show (s : ℝ) + 1 ≤ (δ : ℝ) by exact_mod_cast hsδ]
  have hm : 0 ≤ m := by
    dsimp only [m]
    linarith [show (δ : ℝ) ^ 2 + 4 * (δ : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hn2]
  have hs_eq : (s : ℝ) = 2 + v := by dsimp only [v]; ring
  have hδ_eq : (δ : ℝ) = 3 + v + w := by dsimp only [v, w]; ring
  have hn_eq : 2 * (n : ℝ) = (3 + v + w) ^ 2 + 4 * (3 + v + w) + m := by
    rw [← hδ_eq]; dsimp only [m]; ring
  have hfour :
      4 * gVal =
        4 * m ^ 2 * v + 4 * m ^ 2 + 8 * m * v ^ 3 + 8 * m * v ^ 2 * w + 92 * m * v ^ 2 +
          8 * m * v * w ^ 2 + 100 * m * v * w + 290 * m * v + 8 * m * w ^ 2 + 94 * m * w +
          210 * m + 4 * v ^ 5 + 8 * v ^ 4 * w + 88 * v ^ 4 + 8 * v ^ 3 * w ^ 2 +
          148 * v ^ 3 * w + 634 * v ^ 3 + 8 * v ^ 2 * w ^ 3 + 148 * v ^ 2 * w ^ 2 +
          1042 * v ^ 2 * w + 2206 * v ^ 2 + 4 * v * w ^ 4 + 100 * v * w ^ 3 +
          798 * v * w ^ 2 + 2840 * v * w + 3682 * v + 4 * w ^ 4 + 94 * w ^ 3 +
          682 * w ^ 2 + 2010 * w + 2090 := by
    have hscale :
        4 * gVal =
          4 * ((s : ℝ) - 1) * (2 * (n : ℝ)) ^ 2 +
            2 * (4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
              (18 * (δ : ℝ) + 8) * (s : ℝ) - 13 * (δ : ℝ)) * (2 * (n : ℝ)) -
            8 * (s : ℝ) ^ 4 + 4 * (14 * (δ : ℝ) + 6) * (s : ℝ) ^ 3 -
            4 * (12 * (δ : ℝ) ^ 2 + 38 * (δ : ℝ) + 6) * (s : ℝ) ^ 2 +
            4 * (18 * (δ : ℝ) ^ 2 + 22 * (δ : ℝ) + 2) * (s : ℝ) -
            20 * (δ : ℝ) ^ 2 + 8 * (δ : ℝ) := by dsimp only [gVal]; ring
    rw [hscale, hn_eq, hδ_eq, hs_eq]; ring
  rw [hfour]; positivity

/-- Strict spectral comparison for vertex cuts of size `2 ≤ s ≤ δ - 1`: when
`n ≥ max(11 * δ, δ ^ 2 / 2 + 2 * δ)`,
`η₁(extremalJoinClique δ (n - 2 * δ) δ 1) <
  η₁(extremalJoinClique s (n - s - s * (δ - s + 1)) s (δ - s + 1))`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_lt_of_two_le_lt_minDegree
    {s δ n : ℕ} (hs : 2 ≤ s) (hsδ : s ≤ δ - 1)
    (hn : max (11 * (δ : ℝ)) ((1 / 2 : ℝ) * (δ : ℝ) ^ 2 + 2 * (δ : ℝ)) ≤ (n : ℝ)) :
    (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius <
      (extremalJoinClique s (n - s - s * (δ - s + 1)) s
        (δ - s + 1)).distSignlessLapSpectralRadius := by
  obtain ⟨hn11, hn2⟩ := nat_order_bounds_of_max hn
  have hsδ1 : s + 1 ≤ δ := by omega
  have hsize := subcase_three_two_size_le hs hsδ1 hn2
  have ha_ge : δ - s + 1 ≤ n - s - s * (δ - s + 1) := by
    have : (s + 1) * (δ - s + 1) = s * (δ - s + 1) + (δ - s + 1) := by ring
    omega
  let rStar := (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius
  have hrStar_gt : 2 * (n : ℝ) + 3 * (δ : ℝ) - 2 < rStar :=
    two_mul_add_three_mul_sub_two_lt_distSignlessLapSpectralRadius_extremalJoinClique
      (by omega) hn11
  set u : ℝ := rStar - (2 * (n : ℝ) + 3 * (δ : ℝ) - 2)
  have hu : 0 < u := by dsimp only [u]; linarith
  have hrStar_eq : rStar = 2 * (n : ℝ) + 3 * (δ : ℝ) - 2 + u := by dsimp only [u]; ring
  have hroot : ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval rStar = 0 :=
    eval_charpoly_extremalQuotientMatrix_spectralRadius (by omega) (by omega) (by omega)
      (le_refl 1)
  have hp_cast : ((δ - s + 1 : ℕ) : ℝ) = (δ : ℝ) - (s : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have ha_cast :
      ((n - s - s * (δ - s + 1) : ℕ) : ℝ) =
        (n : ℝ) - (s : ℝ) - (s : ℝ) * ((δ : ℝ) - (s : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, hp_cast]
  let pVal : ℝ := 4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
    (6 * (n : ℝ) + 12 * (δ : ℝ) + 8) * (s : ℝ) - 7 * (n : ℝ) - 10 * (δ : ℝ)
  let gVal : ℝ := 4 * ((s : ℝ) - 1) * (n : ℝ) ^ 2 +
    (4 * (s : ℝ) ^ 3 - (4 * (δ : ℝ) + 12) * (s : ℝ) ^ 2 +
      (18 * (δ : ℝ) + 8) * (s : ℝ) - 13 * (δ : ℝ)) * (n : ℝ) -
    2 * (s : ℝ) ^ 4 + (14 * (δ : ℝ) + 6) * (s : ℝ) ^ 3 -
    (12 * (δ : ℝ) ^ 2 + 38 * (δ : ℝ) + 6) * (s : ℝ) ^ 2 +
    (18 * (δ : ℝ) ^ 2 + 22 * (δ : ℝ) + 2) * (s : ℝ) - 5 * (δ : ℝ) ^ 2 + 2 * (δ : ℝ)
  have hdiff :
      ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval rStar -
          ((extremalQuotientMatrix s (n - s - s * (δ - s + 1)) s (δ - s + 1)).charpoly).eval
            rStar =
        ((δ : ℝ) - (s : ℝ)) * ((2 * (s : ℝ) - 3) * u ^ 2 + pVal * u + gVal) := by
    rw [eval_charpoly_extremalQuotientMatrix_minDegree (by omega),
      eval_charpoly_extremalQuotientMatrix, ha_cast, hp_cast, hrStar_eq]
    dsimp only [pVal, gVal]; ring
  have hds_pos : 0 < (δ : ℝ) - (s : ℝ) := by
    linarith [show (s : ℝ) + 1 ≤ (δ : ℝ) by exact_mod_cast hsδ1]
  have hquad_pos : 0 < (2 * (s : ℝ) - 3) * u ^ 2 := by
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    exact mul_pos (by linarith) (sq_pos_of_pos hu)
  have hdiff_pos :
      0 < ((extremalQuotientMatrix δ (n - 2 * δ) δ 1).charpoly).eval rStar -
        ((extremalQuotientMatrix s (n - s - s * (δ - s + 1)) s (δ - s + 1)).charpoly).eval
          rStar := by
    rw [hdiff]
    exact mul_pos hds_pos
      (add_pos (add_pos hquad_pos (mul_pos (subcase_three_two_p_pos hs hsδ1 hn2) hu))
        (subcase_three_two_g_pos hs hsδ1 hn2))
  have : Nonempty
      (Fin s ⊕ (Fin (n - s - s * (δ - s + 1)) ⊕ Σ _ : Fin s, Fin (δ - s + 1))) :=
    ⟨.inl ⟨0, by omega⟩⟩
  exact lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
    (surjective_extremalBlockMap (by omega) (by omega) (by omega) (by omega))
    (isEquitablePartition_extremalJoinClique (by omega)) (by linarith [hroot, hdiff_pos])

end SpectralComparisonsGeTwo

/-! ### 3. Sharp Repairs of the Minimum-Degree `1`-Toughness Spectral Criterion -/

section SharpRepairs

private def joinCliqueUnionCast {ι : Type*} {s₁ s₂ : ℕ} (hs : s₁ = s₂) (ns : ι → ℕ) :
    joinCliqueUnion s₁ ns ≃g joinCliqueUnion s₂ ns := by
  subst hs; exact Iso.refl

private def extremalJoinCliqueCast {s₁ s₂ a₁ a₂ b₁ b₂ p₁ p₂ : ℕ} (hs : s₁ = s₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hp : p₁ = p₂) :
    extremalJoinClique s₁ a₁ b₁ p₁ ≃g extremalJoinClique s₂ a₂ b₂ p₂ := by
  subst hs; subst ha; subst hb; subst hp; exact Iso.refl

/-- Any vertex cut `S` of size `S.card ≥ 2` with `S.card + 1 ≤ c(G - S)` in a connected graph `G`
of minimum degree `δ ≥ 2` and order `n ≥ max(11 * δ, δ ^ 2 / 2 + 2 * δ)` forces
`η₁(K_δ ∨ (K_{n - 2δ} + δ K₁)) ≤ η₁(G)`, with equality only when
`G ≃g K_δ ∨ (K_{n - 2δ} + δ K₁)`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_le_of_cut_two_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hn : max (11 * (G.minDegree : ℝ))
        ((1 / 2 : ℝ) * (G.minDegree : ℝ) ^ 2 + 2 * (G.minDegree : ℝ)) ≤
      (Fintype.card V : ℝ))
    {S : Finset V} (hs2 : 2 ≤ S.card) (hc : S.card + 1 ≤ G.componentsCard (S : Set V)) :
    (extremalJoinClique G.minDegree (Fintype.card V - 2 * G.minDegree)
        G.minDegree 1).distSignlessLapSpectralRadius ≤ G.distSignlessLapSpectralRadius ∧
      (G.distSignlessLapSpectralRadius =
          (extremalJoinClique G.minDegree (Fintype.card V - 2 * G.minDegree)
            G.minDegree 1).distSignlessLapSpectralRadius →
        Nonempty (G ≃g extremalJoinClique G.minDegree
          (Fintype.card V - 2 * G.minDegree) G.minDegree 1)) := by
  classical
  let δ : ℕ := G.minDegree
  let n : ℕ := Fintype.card V
  let s : ℕ := S.card
  obtain ⟨hn11, _⟩ := nat_order_bounds_of_max hn
  have : NeZero (s + 1) := ⟨Nat.succ_ne_zero s⟩
  obtain ⟨P, hP, hanti, hpos, hdeg_part⟩ :=
    exists_antitone_isSeparatedComplementPartition_of_forall_le_degree hc
      (fun v _ ↦ G.minDegree_le_degree v)
  have hsum : s + ∑ i : Fin (s + 1), (P i).card = n := hP.card_add_sum_eq
  have hns_bound : 2 * s + 1 ≤ n := by
    have hsum_ge : s + 1 ≤ ∑ i : Fin (s + 1), (P i).card := by
      calc
        s + 1 = ∑ _ : Fin (s + 1), 1 := by simp
        _ ≤ ∑ i : Fin (s + 1), (P i).card := Finset.sum_le_sum fun i _ ↦ hpos i
    omega
  have hG'_le_G :
      (joinCliqueUnion s (fun i ↦ (P i).card)).distSignlessLapSpectralRadius ≤
        G.distSignlessLapSpectralRadius :=
    distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition hP hG
  rcases lt_trichotomy s δ with hlt | hsd_eq | hgt
  · have hlt_32 :=
      distSignlessLapSpectralRadius_extremalJoinClique_lt_of_two_le_lt_minDegree hs2
        (by omega : s ≤ δ - 1) hn
    have hp_ge : ∀ i : Fin (s + 1), δ - s + 1 ≤ (P i).card := fun i ↦ by
      have hi := hdeg_part i; change δ + 1 - s ≤ (P i).card at hi; omega
    have hG2_le_G' := distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion
      (c := s + 1) (s := s) (n := n) (p := δ - s + 1)
      (by omega) (by omega) (by omega) hanti hp_ge hsum
    rw [Nat.add_sub_cancel] at hG2_le_G'
    have hstrict := hlt_32.trans_le (hG2_le_G'.trans hG'_le_G)
    exact ⟨hstrict.le, fun heq ↦ False.elim (hstrict.ne heq.symm)⟩
  · let eCast := extremalJoinCliqueCast hsd_eq
      (show n - s - (s + 1 - 1) = n - 2 * δ by omega)
      (show s + 1 - 1 = δ by omega) (rfl : 1 = 1)
    have hGStar_le_G' :
        (extremalJoinClique δ (n - 2 * δ) δ 1).distSignlessLapSpectralRadius ≤
          (joinCliqueUnion s (fun i ↦ (P i).card)).distSignlessLapSpectralRadius :=
      eCast.distSignlessLapSpectralRadius_eq ▸
        distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion
          (c := s + 1) (s := s) (n := n) (by omega) (by omega) hanti hpos hsum
    refine ⟨hGStar_le_G'.trans hG'_le_G, fun heq ↦ ?_⟩
    obtain ⟨e₁⟩ :=
      (distSignlessLapSpectralRadius_eq_joinCliqueUnion_iff_of_isSeparatedComplementPartition
        hP hG).mp (by linarith)
    obtain ⟨e₂⟩ :=
      (distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_one_iff
        (c := s + 1) (s := s) (n := n) (by omega) (by omega) hanti hpos hsum).mp
        (by rw [eCast.distSignlessLapSpectralRadius_eq]; linarith)
    exact ⟨e₁.trans (e₂.trans eCast)⟩
  · have hlt_1 := distSignlessLapSpectralRadius_extremalJoinClique_lt_of_add_one_le
      hδ (by omega) hns_bound hn11
    have hG1_le_G' := distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion
      (c := s + 1) (s := s) (n := n) (by omega) (by omega) hanti hpos hsum
    rw [Nat.add_sub_cancel, show n - s - s = n - 2 * s by omega] at hG1_le_G'
    have hstrict := hlt_1.trans_le (hG1_le_G'.trans hG'_le_G)
    exact ⟨hstrict.le, fun heq ↦ False.elim (hstrict.ne heq.symm)⟩

/-- **Sharp Repair A** (`2`-vertex-connected graphs): let `G` be a `2`-vertex-connected graph of
minimum degree `δ ≥ 2` and order `n ≥ max(11 * δ, δ ^ 2 / 2 + 2 * δ)`. If
`η₁(G) ≤ η₁(K_δ ∨ (K_{n - 2δ} + δ K₁))`, then `G` is `1`-tough or
`G ≃g K_δ ∨ (K_{n - 2δ} + δ K₁)`. -/
theorem isTough_one_or_iso_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hδ : 2 ≤ G.minDegree)
    (hn : max (11 * (G.minDegree : ℝ))
        ((1 / 2 : ℝ) * (G.minDegree : ℝ) ^ 2 + 2 * (G.minDegree : ℝ)) ≤
      (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius ≤
      (extremalJoinClique G.minDegree (Fintype.card V - 2 * G.minDegree)
        G.minDegree 1).distSignlessLapSpectralRadius) :
    IsTough G 1 ∨
      Nonempty (G ≃g extremalJoinClique G.minDegree
        (Fintype.card V - 2 * G.minDegree) G.minDegree 1) := by
  have hG : G.Connected := (isVertexConnected_two_iff.mp h2).2.1
  by_cases htough : IsTough G 1
  · exact Or.inl htough
  · right
    obtain ⟨S, hcomp2, hlt⟩ := (not_isTough_iff_of_connected hG).mp htough
    rw [one_mul] at hlt
    have hsc : S.card < G.componentsCard (S : Set V) := by exact_mod_cast hlt
    have hs2 : 2 ≤ S.card := two_le_card_of_two_le_componentsCard h2 hcomp2
    obtain ⟨hle, heq_imp⟩ :=
      distSignlessLapSpectralRadius_extremalJoinClique_le_of_cut_two_le hG hδ hn hs2 hsc
    exact heq_imp (le_antisymm hη hle)

/-- **Sharp Repair B** (general connected graphs): let `G` be a connected graph of minimum degree
`δ ≥ 2` and order `n ≥ max(11 * δ, δ ^ 2 / 2 + 2 * δ)`. If
`η₁(G) ≤ η₁(K₁ ∨ (K_{n - δ - 1} + K_δ))`, then `G` is `1`-tough or
`G ≃g K₁ ∨ (K_{n - δ - 1} + K_δ)`. -/
theorem isTough_one_or_iso_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hδ : 2 ≤ G.minDegree)
    (hn : max (11 * (G.minDegree : ℝ))
        ((1 / 2 : ℝ) * (G.minDegree : ℝ) ^ 2 + 2 * (G.minDegree : ℝ)) ≤
      (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius ≤
      (extremalJoinClique 1 (Fintype.card V - G.minDegree - 1)
        1 G.minDegree).distSignlessLapSpectralRadius) :
    IsTough G 1 ∨
      Nonempty (G ≃g extremalJoinClique 1
        (Fintype.card V - G.minDegree - 1) 1 G.minDegree) := by
  classical
  by_cases htough : IsTough G 1
  · exact Or.inl htough
  · right
    obtain ⟨hn11, _⟩ := nat_order_bounds_of_max hn
    obtain ⟨S, hcomp2, hlt⟩ := (not_isTough_iff_of_connected hG).mp htough
    rw [one_mul] at hlt
    have hsc : S.card < G.componentsCard (S : Set V) := by exact_mod_cast hlt
    have hs1 : 1 ≤ S.card := Finset.one_le_card.mpr (nonempty_of_two_le_componentsCard hG hcomp2)
    by_cases hs2 : 2 ≤ S.card
    · obtain ⟨hle_star, _⟩ :=
        distSignlessLapSpectralRadius_extremalJoinClique_le_of_cut_two_le hG hδ hn hs2 hsc
      linarith [distSignlessLapSpectralRadius_extremalJoinClique_one_lt_minDegree hδ hn11]
    · have hs_eq : S.card = 1 := by omega
      obtain ⟨P, hP, hanti, _, hdeg_part⟩ :=
        exists_antitone_isSeparatedComplementPartition_of_forall_le_degree (r := 2) hcomp2
          (fun v _ ↦ G.minDegree_le_degree v)
      have hp_ge : ∀ i : Fin 2, G.minDegree ≤ (P i).card := fun i ↦ by
        have hi := hdeg_part i; rwa [hs_eq, Nat.add_sub_cancel] at hi
      have hsum : 1 + ∑ i : Fin 2, (P i).card = Fintype.card V := by
        have h := hP.card_add_sum_eq; rwa [hs_eq] at h
      let eJoin := joinCliqueUnionCast hs_eq (fun i ↦ (P i).card)
      let eExt := extremalJoinCliqueCast (rfl : 1 = 1)
        (show Fintype.card V - 1 - (2 - 1) * G.minDegree =
          Fintype.card V - G.minDegree - 1 by omega)
        (show 2 - 1 = 1 from rfl) (rfl : G.minDegree = G.minDegree)
      have hG'_le_G :
          (joinCliqueUnion 1 (fun i ↦ (P i).card)).distSignlessLapSpectralRadius ≤
            G.distSignlessLapSpectralRadius :=
        eJoin.distSignlessLapSpectralRadius_eq ▸
          distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition hP hG
      have hG2_le_G' :
          (extremalJoinClique 1 (Fintype.card V - G.minDegree - 1) 1
              G.minDegree).distSignlessLapSpectralRadius ≤
            (joinCliqueUnion 1 (fun i ↦ (P i).card)).distSignlessLapSpectralRadius :=
        eExt.distSignlessLapSpectralRadius_eq ▸
          distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion
            (c := 2) (s := 1) (n := Fintype.card V) (p := G.minDegree)
            (by decide) (le_refl 1) (by omega) hanti hp_ge hsum
      obtain ⟨e₁⟩ :=
        (distSignlessLapSpectralRadius_eq_joinCliqueUnion_iff_of_isSeparatedComplementPartition
          hP hG).mp (by rw [eJoin.distSignlessLapSpectralRadius_eq]; linarith)
      obtain ⟨e₂⟩ :=
        (distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff
          (c := 2) (s := 1) (n := Fintype.card V) (p := G.minDegree)
          (by decide) (le_refl 1) (by omega) hanti hp_ge hsum).mp
          (by rw [eExt.distSignlessLapSpectralRadius_eq]; linarith)
      exact ⟨e₁.trans (eJoin.trans (e₂.trans eExt))⟩

end SharpRepairs

/-! ### 4. Structural `1`-Toughness of `K_s ∨ (K_a + K_p)` and Non-Degenerate Witnesses -/

section IntendedDomainWitnesses

/-- Whenever `s ≥ 2`, `extremalJoinClique s a 1 p` (`K_s ∨ (K_a + K_p)`) is `1`-tough: any vertex
cut must contain the entire join clique `Fin s` (size `≥ 2`), while `K_a + K_p` is a disjoint
union of at most two cliques and therefore leaves at most `2` connected components. -/
theorem isTough_one_extremalJoinClique_of_two_le {s : ℕ} (hs : 2 ≤ s) (a p : ℕ) :
    IsTough (extremalJoinClique s a 1 p) 1 := by
  classical
  let V₀ := Fin s ⊕ (Fin a ⊕ Σ _ : Fin 1, Fin p)
  let G : SimpleGraph V₀ := extremalJoinClique s a 1 p
  rw [isTough_iff]
  refine ⟨connected_extremalJoinClique (by omega) a 1 p, fun S hS ↦ ?_⟩
  rw [one_mul]
  let Sc : Set V₀ := (S : Set V₀)ᶜ
  have hinl_mem : ∀ u : Fin s, Sum.inl u ∈ S := fun u₀ ↦ by
    by_contra hu₀
    have hreach : ∀ y : ↥Sc, (G.induce Sc).Reachable ⟨.inl u₀, hu₀⟩ y := by
      rintro ⟨v | w, _⟩
      · exact if huv : u₀ = v then huv ▸ Reachable.refl _ else
          Adj.reachable (show G.Adj (.inl u₀) (.inl v) from extremalJoinClique_adj_inl.mpr huv)
      · exact Adj.reachable
          (show G.Adj (.inl u₀) (.inr w) from extremalJoinClique_adj_inl_inr u₀ w)
    have : Unique (G.induce Sc).ConnectedComponent :=
      ⟨⟨(G.induce Sc).connectedComponentMk ⟨.inl u₀, hu₀⟩⟩, fun c ↦ by
        induction c using Quot.ind with | _ y => exact (ConnectedComponent.sound (hreach y)).symm⟩
    have hone : G.componentsCard (S : Set V₀) = 1 := by
      rw [G.componentsCard_eq_fintypeCard (S : Set V₀)]; exact Fintype.card_unique
    dsimp only [G] at hone; omega
  have hs_le : s ≤ S.card := by
    have him_sub : Finset.univ.image (Sum.inl : Fin s → V₀) ⊆ S := fun x hx ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx; exact hinl_mem u
    have him_card : (Finset.univ.image (Sum.inl : Fin s → V₀)).card = s := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    exact him_card.symm.trans_le (Finset.card_le_card him_sub)
  let H := G.induce Sc
  let tag : V₀ → Bool | .inl _ => false | .inr (.inl _) => false | .inr (.inr _) => true
  have hsurj : Function.Surjective H.connectedComponentMk := Quot.mk_surjective
  let rep : H.ConnectedComponent → ↥Sc := Function.surjInv hsurj
  have hinj : Function.Injective (fun c ↦ tag (rep c).1) := fun c₁ c₂ htag ↦ by
    obtain ⟨z₁, hz₁⟩ : ∃ x, rep c₁ = x := ⟨rep c₁, rfl⟩
    obtain ⟨z₂, hz₂⟩ : ∃ x, rep c₂ = x := ⟨rep c₂, rfl⟩
    have hrep1 : H.connectedComponentMk z₁ = c₁ := hz₁ ▸ Function.surjInv_eq hsurj c₁
    have hrep2 : H.connectedComponentMk z₂ = c₂ := hz₂ ▸ Function.surjInv_eq hsurj c₂
    dsimp only at htag; rw [hz₁, hz₂] at htag; rw [← hrep1, ← hrep2]
    apply ConnectedComponent.sound
    rcases z₁ with ⟨u₁ | (x₁ | ⟨i₁, y₁⟩), h₁⟩
    · exact False.elim (h₁ (hinl_mem u₁))
    · rcases z₂ with ⟨u₂ | (x₂ | ⟨_, _⟩), h₂⟩
      · exact False.elim (h₂ (hinl_mem u₂))
      · exact if hx : x₁ = x₂ then hx ▸ Reachable.refl _ else Adj.reachable
          (show G.Adj (.inr (.inl x₁)) (.inr (.inl x₂)) from
            extremalJoinClique_adj_inr_inl_inr_inl.mpr hx)
      · simp [tag] at htag
    · rcases z₂ with ⟨u₂ | (_ | ⟨i₂, y₂⟩), h₂⟩
      · exact False.elim (h₂ (hinl_mem u₂))
      · simp [tag] at htag
      · cases Subsingleton.elim i₁ i₂
        exact if hy : y₁ = y₂ then hy ▸ Reachable.refl _ else Adj.reachable
          (show G.Adj (.inr (.inr ⟨i₁, y₁⟩)) (.inr (.inr ⟨i₁, y₂⟩)) from
            extremalJoinClique_adj_inr_inr_inr_inr.mpr
              ⟨fun h ↦ hy (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩)
  have hcomp_le : G.componentsCard (S : Set V₀) ≤ 2 := by
    rw [G.componentsCard_eq_fintypeCard (S : Set V₀)]
    exact (Fintype.card_le_of_injective _ hinj).trans (by simp)
  exact_mod_cast hcomp_le.trans (hs.trans hs_le)

private lemma extremalJoinClique_ne_top {s a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p) :
    extremalJoinClique s a b p ≠ ⊤ := fun htop ↦ by
  have hadj : (⊤ : SimpleGraph (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p))).Adj
      (.inr (.inl ⟨0, ha⟩)) (.inr (.inr ⟨⟨0, hb⟩, ⟨0, hp⟩⟩)) := by simp
  rw [← htop] at hadj
  exact not_extremalJoinClique_adj_inr_inl_inr_inr ⟨0, ha⟩ ⟨⟨0, hb⟩, ⟨0, hp⟩⟩ hadj

/-- Strict spectral separation `η₁(K₂ ∨ (K₁₉ + K₁)) < η₁(K₁ ∨ (K₁₉ + K₂))` on `22` vertices with
minimum degree `2`, proved via the rational separator `50`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_two_nineteen_one_one_lt :
    (extremalJoinClique 2 19 1 1).distSignlessLapSpectralRadius <
      (extremalJoinClique 1 19 1 2).distSignlessLapSpectralRadius := by
  let r₁ := (extremalJoinClique 2 19 1 1).distSignlessLapSpectralRadius
  have hr₁_lt : r₁ < 50 := by
    by_contra! h50
    have hroot := eval_charpoly_extremalQuotientMatrix_spectralRadius
      (s := 2) (a := 19) (b := 1) (p := 1) (by decide) (by decide) (by decide) (by decide)
    have hfact : ((extremalQuotientMatrix 2 19 1 1).charpoly).eval r₁ =
        (r₁ - 20) * ((r₁ - 41) ^ 2 - 77) := by
      rw [eval_charpoly_extremalQuotientMatrix]; dsimp only; norm_num; ring
    rw [hfact] at hroot
    linarith [mul_pos (by linarith : 0 < r₁ - 20) (by nlinarith : 0 < (r₁ - 41) ^ 2 - 77)]
  have h50_lt : 50 < (extremalJoinClique 1 19 1 2).distSignlessLapSpectralRadius := by
    have : Nonempty (Fin 1 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 2)) := ⟨.inl ⟨0, by decide⟩⟩
    refine lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
      (surjective_extremalBlockMap (by decide) (by decide) (by decide) (by decide))
      (isEquitablePartition_extremalJoinClique (by decide)) ?_
    rw [eval_charpoly_extremalQuotientMatrix]; dsimp only; norm_num
  exact hr₁_lt.trans h50_lt

/-- Non-degenerate, non-complete intended-domain witness `extremalJoinClique 2 19 1 1`
(`K₂ ∨ (K₁₉ + K₁)`, order `22`, minimum degree `2`) simultaneously satisfying all hypotheses of
both `isTough_one_or_iso_of_isVertexConnected_two` and `isTough_one_or_iso_of_connected`,
realizing the `IsTough _ 1` branch while not being isomorphic to either extremal exception. -/
theorem isTough_one_witness_extremalJoinClique_two_nineteen_one_one :
    (extremalJoinClique 2 19 1 1).IsVertexConnected 2 ∧
      Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) = 22 ∧
      (extremalJoinClique 2 19 1 1).minDegree = 2 ∧
      extremalJoinClique 2 19 1 1 ≠ ⊤ ∧
      (extremalJoinClique 2 19 1 1).distSignlessLapSpectralRadius <
        (extremalJoinClique 1 19 1 2).distSignlessLapSpectralRadius ∧
      IsTough (extremalJoinClique 2 19 1 1) 1 ∧
      ¬ Nonempty (extremalJoinClique 2 19 1 1 ≃g extremalJoinClique 1 19 1 2) ∧
      ¬ Nonempty (extremalJoinClique 2 19 1 1 ≃g extremalJoinClique 2 18 2 1) := by
  have hlt_one := distSignlessLapSpectralRadius_extremalJoinClique_two_nineteen_one_one_lt
  have hlt_two := distSignlessLapSpectralRadius_extremalJoinClique_one_lt_minDegree
    (δ := 2) (n := 22) (by decide) (by decide)
  exact ⟨isVertexConnected_two_extremalJoinClique (by decide) (by decide),
    by rw [card_extremalJoinClique_verts],
    by rw [minDegree_extremalJoinClique (by decide) (by decide) (by decide) (by decide)],
    extremalJoinClique_ne_top (by decide) (by decide) (by decide), hlt_one,
    isTough_one_extremalJoinClique_of_two_le (by decide) 19 1,
    fun ⟨e⟩ ↦ hlt_one.ne e.distSignlessLapSpectralRadius_eq,
    fun ⟨e⟩ ↦ (hlt_one.trans hlt_two).ne e.distSignlessLapSpectralRadius_eq⟩

/-- Non-degenerate exceptional-branch witness `extremalJoinClique 2 18 2 1`
(`K₂ ∨ (K₁₈ + 2 K₁)`, order `22`, minimum degree `2`) satisfying all hypotheses of
`isTough_one_or_iso_of_isVertexConnected_two` and realizing its unique non-tough exceptional
branch. -/
theorem exceptional_witness_isVertexConnected_two :
    (extremalJoinClique 2 18 2 1).IsVertexConnected 2 ∧
      Fintype.card (Fin 2 ⊕ (Fin 18 ⊕ Σ _ : Fin 2, Fin 1)) = 22 ∧
      (extremalJoinClique 2 18 2 1).minDegree = 2 ∧
      extremalJoinClique 2 18 2 1 ≠ ⊤ ∧
      ¬ IsTough (extremalJoinClique 2 18 2 1) 1 :=
  ⟨isVertexConnected_two_extremalJoinClique (by decide) (by decide),
    by rw [card_extremalJoinClique_verts],
    by rw [minDegree_extremalJoinClique (by decide) (by decide) (by decide) (by decide)],
    extremalJoinClique_ne_top (by decide) (by decide) (by decide),
    not_isTough_extremalJoinClique (by decide) (by decide) (by decide) (by norm_num)⟩

/-- Non-degenerate exceptional-branch witness `extremalJoinClique 1 19 1 2`
(`K₁ ∨ (K₁₉ + K₂)`, order `22`, minimum degree `2`) satisfying all hypotheses of
`isTough_one_or_iso_of_connected` and realizing its unique non-tough exceptional branch. -/
theorem exceptional_witness_connected :
    (extremalJoinClique 1 19 1 2).Connected ∧
      Fintype.card (Fin 1 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 2)) = 22 ∧
      (extremalJoinClique 1 19 1 2).minDegree = 2 ∧
      extremalJoinClique 1 19 1 2 ≠ ⊤ ∧
      ¬ IsTough (extremalJoinClique 1 19 1 2) 1 :=
  ⟨connected_extremalJoinClique (by decide) 19 1 2,
    by rw [card_extremalJoinClique_verts],
    by rw [minDegree_extremalJoinClique (by decide) (by decide) (by decide) (by decide)],
    extremalJoinClique_ne_top (by decide) (by decide) (by decide),
    not_isTough_extremalJoinClique (by decide) (by decide) (by decide) (by norm_num)⟩

end IntendedDomainWitnesses

end Papers.arxiv_2504_07501
