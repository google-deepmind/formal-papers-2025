module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.NonseparableExamples

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Lemma 3.6 Counterexample in Dimension Three (Section 3.1)

Formalization of the $d = 3$ counterexample to the literal single-$b$ statement of Lemma 3.6
(`main.tex:1396-1417`) from Feliu, Ferrer, and Telek
(`arXiv:2512.07373v3`), proved completely under standard Lean axioms.

## Main declarations

- **Lemma 3.6 $d = 3$ counterexample (`main.tex:1396-1417`)**:
  `lemma36Vert`, `lemma36PosSupport`, `lemma36NegSupport`, `supportDim_lemma36PosSupport`,
  `lemma36ChamberSimplices`, `lemma36Chamber`, `lemma36CoverSimplices`,
  `exists_counterexample_lemma_dimensionality_fin_three`, and `not_lemma_dimensionality`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Lemma 3.6 (`main.tex:1396-1417`): $d = 3$ counterexample
  (`exists_counterexample_lemma_dimensionality_fin_three`, `not_lemma_dimensionality`).

## Formalization notes

- In Lemma 3.6 (`main.tex:1396-1417`), the single-$b$ dimensionality equality
  fails when $d = 3$ and every `minimalFace Δ b` has dimension at most `1`
  (`exists_counterexample_lemma_dimensionality_fin_three`, `not_lemma_dimensionality`).
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

section Lemma36Counterexample

private def l36Fin6Quads : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5},
   {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5},
   {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}}

private lemma l36_fin6_card_four_mem {T : Finset (Fin 6)} (h : T.card = 4) :
    T ∈ l36Fin6Quads := by
  revert T h; decide

/-- Six vertices in $\mathbb{R}^3$ giving a $d = 3$ counterexample to the literal single-$b$
statement of Lemma 3.6 (`main.tex:1396-1417`). -/
noncomputable def lemma36Vert : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![1 / 2, 1 / 2, 1]
  | 5 => ![1 / 2, 1 / 2, -1]

theorem lemma36Vert_def : lemma36Vert = fun i : Fin 6 ↦ match i with
    | 0 => ![1, 0, 0]
    | 1 => ![-1, 0, 0]
    | 2 => ![0, 1, 0]
    | 3 => ![0, -1, 0]
    | 4 => ![1 / 2, 1 / 2, 1]
    | 5 => ![1 / 2, 1 / 2, -1] := by rfl

private lemma lemma36Vert_injective : Function.Injective lemma36Vert := by
  intro i j hij
  have h0 := congrFun hij 0; have h1 := congrFun hij 1; have h2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;>
    simp [lemma36Vert] at h0 h1 h2 <;>
    first | rfl | linarith

/-- Positive support $\mathcal{A}_+$ for the $d = 3$ Lemma 3.6 counterexample. -/
noncomputable def lemma36PosSupport : Finset (Fin 3 → ℝ) := Finset.univ.image lemma36Vert

theorem lemma36PosSupport_def :
    lemma36PosSupport = Finset.univ.image lemma36Vert := by rfl

private lemma mem_lemma36PosSupport_iff {x : Fin 3 → ℝ} :
    x ∈ lemma36PosSupport ↔ ∃ i : Fin 6, lemma36Vert i = x := by
  simp [lemma36PosSupport_def]

/-- Singleton negative support $\mathcal{A}_- = \{0\}$ for the $d = 3$ Lemma 3.6 counterexample. -/
noncomputable def lemma36NegSupport : Finset (Fin 3 → ℝ) := {0}

theorem lemma36NegSupport_def : lemma36NegSupport = {0} := by rfl

/-- Four-vertex simplex spanned by `lemma36Vert a`, `lemma36Vert b`, `lemma36Vert c`,
and `lemma36Vert d`. -/
noncomputable def lemma36Tri (a b c d : Fin 6) : Set (Fin 3 → ℝ) :=
  supportHull {lemma36Vert a, lemma36Vert b, lemma36Vert c, lemma36Vert d}

theorem lemma36Tri_def (a b c d : Fin 6) : lemma36Tri a b c d =
    supportHull {lemma36Vert a, lemma36Vert b, lemma36Vert c, lemma36Vert d} := by rfl

/-- Dimension of `supportHull lemma36PosSupport` equals `3`, under standard Lean axioms. -/
theorem supportDim_lemma36PosSupport : supportDim lemma36PosSupport = 3 := by
  refine le_antisymm (supportDim_le 3 lemma36PosSupport) ?_
  have haff := affineIndependent_quad_of_det3_ne_zero (v₀ := lemma36Vert 0)
    (v₁ := lemma36Vert 1) (v₂ := lemma36Vert 2) (v₃ := lemma36Vert 4)
    (by simp [det3_def, lemma36Vert]; norm_num)
  have hcard : ({lemma36Vert 0, lemma36Vert 1, lemma36Vert 2, lemma36Vert 4} :
      Finset (Fin 3 → ℝ)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [lemma36Vert_injective.ne]),
      Finset.card_insert_of_notMem (by simp [lemma36Vert_injective.ne]),
      Finset.card_insert_of_notMem (by simp [lemma36Vert_injective.ne]),
      Finset.card_singleton]
  have hdim := affineDim_supportHull_of_affineIndependent haff hcard
  have hsub : supportHull {lemma36Vert 0, lemma36Vert 1, lemma36Vert 2, lemma36Vert 4} ⊆
      supportHull lemma36PosSupport := by
    rw [supportHull_def, supportHull_def]
    exact convexHull_mono fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_coe.mpr (mem_lemma36PosSupport_iff.mpr ⟨_, rfl⟩)
  have hle := Convex.affineDim_mono hsub
  rw [supportDim_def]; omega

private lemma lemma36Tri_mem_dSimplices (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdet : det3 (lemma36Vert b - lemma36Vert a) (lemma36Vert c - lemma36Vert a)
      (lemma36Vert d - lemma36Vert a) ≠ 0) :
    lemma36Tri a b c d ∈ dSimplices lemma36PosSupport := by
  rw [lemma36Tri, mem_dSimplices_iff]
  refine ⟨{lemma36Vert a, lemma36Vert b, lemma36Vert c, lemma36Vert d}, ?_,
    affineIndependent_quad_of_det3_ne_zero hdet, ?_, rfl⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_lemma36PosSupport_iff.mpr ⟨_, rfl⟩
  · rw [supportDim_lemma36PosSupport,
      Finset.card_insert_of_notMem (by
        simp [lemma36Vert_injective.ne hab, lemma36Vert_injective.ne hac,
          lemma36Vert_injective.ne had]),
      Finset.card_insert_of_notMem (by
        simp [lemma36Vert_injective.ne hbc, lemma36Vert_injective.ne hbd]),
      Finset.card_insert_of_notMem (by simp [lemma36Vert_injective.ne hcd]),
      Finset.card_singleton]

/-- Five simplices `{0,1,2,4}, {0,2,3,4}, {0,1,4,5}, {1,3,4,5}, {2,3,4,5}` forming the regular
chamber `lemma36Chamber`. -/
noncomputable def lemma36ChamberSimplices : Finset (Set (Fin 3 → ℝ)) :=
  {lemma36Tri 0 1 2 4, lemma36Tri 0 2 3 4, lemma36Tri 0 1 4 5, lemma36Tri 1 3 4 5,
    lemma36Tri 2 3 4 5}

theorem lemma36ChamberSimplices_def : lemma36ChamberSimplices =
    {lemma36Tri 0 1 2 4, lemma36Tri 0 2 3 4, lemma36Tri 0 1 4 5, lemma36Tri 1 3 4 5,
      lemma36Tri 2 3 4 5} := by rfl

/-- Regular chamber $D \in \mathcal{F}_3(\mathcal{A}_+)$ containing `0` on its boundary for the
$d = 3$ Lemma 3.6 counterexample. -/
noncomputable def lemma36Chamber : Set (Fin 3 → ℝ) :=
  ⋂ Δ ∈ lemma36ChamberSimplices, Δ

theorem lemma36Chamber_def : lemma36Chamber = ⋂ Δ ∈ lemma36ChamberSimplices, Δ := by rfl

/-- Three-simplex covering family $\mathcal{D}' \subseteq \Lambda(\mathcal{A}_+, D)$ covering all
$6$ vertices of $\mathcal{A}_+$ while keeping $\bigcup_{\Delta \in \mathcal{D}'} \Gamma_{0,\Delta}
\subseteq \{x_2 = 0\}$. -/
noncomputable def lemma36CoverSimplices : Finset (Set (Fin 3 → ℝ)) :=
  {lemma36Tri 0 1 2 4, lemma36Tri 0 2 3 4, lemma36Tri 0 1 4 5}

theorem lemma36CoverSimplices_def : lemma36CoverSimplices =
    {lemma36Tri 0 1 2 4, lemma36Tri 0 2 3 4, lemma36Tri 0 1 4 5} := by rfl

private lemma lemma36_interior_witness :
    (![1 / 100, 1 / 100, 1 / 200] : Fin 3 → ℝ) ∈ ⋂ Δ ∈ lemma36ChamberSimplices, interior Δ := by
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [lemma36ChamberSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl
  · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := lemma36Vert 0)
      (v₁ := lemma36Vert 1) (v₂ := lemma36Vert 2) (v₃ := lemma36Vert 4)
      (by simp [det3_def, lemma36Vert]; norm_num)
      (w₀ := 199 / 400) (w₁ := 196 / 400) (w₂ := 3 / 400) (w₃ := 2 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num
  · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := lemma36Vert 0)
      (v₁ := lemma36Vert 2) (v₂ := lemma36Vert 3) (v₃ := lemma36Vert 4)
      (by simp [det3_def, lemma36Vert])
      (w₀ := 3 / 400) (w₁ := 199 / 400) (w₂ := 196 / 400) (w₃ := 2 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num
  · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := lemma36Vert 0)
      (v₁ := lemma36Vert 1) (v₂ := lemma36Vert 4) (v₃ := lemma36Vert 5)
      (by simp [det3_def, lemma36Vert]; norm_num)
      (w₀ := 196 / 400) (w₁ := 196 / 400) (w₂ := 5 / 400) (w₃ := 3 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num
  · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := lemma36Vert 1)
      (v₁ := lemma36Vert 3) (v₂ := lemma36Vert 4) (v₃ := lemma36Vert 5)
      (by simp [det3_def, lemma36Vert]; norm_num)
      (w₀ := 98 / 400) (w₁ := 98 / 400) (w₂ := 103 / 400) (w₃ := 101 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num
  · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := lemma36Vert 2)
      (v₁ := lemma36Vert 3) (v₂ := lemma36Vert 4) (v₃ := lemma36Vert 5)
      (by simp [det3_def, lemma36Vert]; norm_num)
      (w₀ := 196 / 400) (w₁ := 196 / 400) (w₂ := 5 / 400) (w₃ := 3 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num

private lemma lemma36Chamber_mem_topRegularCells :
    lemma36Chamber ∈ topRegularCells lemma36PosSupport ∧
      containingSimplices lemma36PosSupport lemma36Chamber = lemma36ChamberSimplices := by
  have hSsub : lemma36ChamberSimplices ⊆ dSimplices lemma36PosSupport := by
    intro Δ hΔ
    simp only [lemma36ChamberSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl | rfl | rfl
    · exact lemma36Tri_mem_dSimplices 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, lemma36Vert]; norm_num)
    · exact lemma36Tri_mem_dSimplices 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, lemma36Vert])
    · exact lemma36Tri_mem_dSimplices 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, lemma36Vert]; norm_num)
    · exact lemma36Tri_mem_dSimplices 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, lemma36Vert]; norm_num)
    · exact lemma36Tri_mem_dSimplices 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, lemma36Vert]; norm_num)
  refine topRegularCell_of_simplex_set (by simp [lemma36ChamberSimplices_def]) hSsub
    supportDim_lemma36PosSupport lemma36_interior_witness fun Δ hΔ hnot ↦ ?_
  obtain ⟨V, hVA, hVaff, hVc, rfl⟩ := mem_dSimplices_iff.mp hΔ
  let T : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ lemma36Vert i ∈ V
  have hVT : V = T.image lemma36Vert := by
    ext x; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
    obtain ⟨i, hi⟩ := mem_lemma36PosSupport_iff.mp (hVA hx)
    exact ⟨i, hi ▸ hx, hi⟩
  have hTc : T.card = 4 := by
    rw [hVT, Finset.card_image_of_injective T lemma36Vert_injective] at hVc
    rw [supportDim_lemma36PosSupport] at hVc; exact hVc
  have hTmem := l36_fin6_card_four_mem hTc
  rw [hVT] at hVaff hnot ⊢
  have hsep_plane (u : Fin 3 → ℝ) (α : ℝ) (hu : u ≠ 0) (Γ : Set (Fin 3 → ℝ))
      (hΓ : Γ ∈ lemma36ChamberSimplices) (hΓu : ∀ x ∈ Γ, ∑ i : Fin 3, x i * u i ≤ α)
      {a b c d : Fin 6} (hT_eq : T = {a, b, c, d})
      (ha : α ≤ ∑ i : Fin 3, lemma36Vert a i * u i)
      (hb : α ≤ ∑ i : Fin 3, lemma36Vert b i * u i)
      (hc : α ≤ ∑ i : Fin 3, lemma36Vert c i * u i)
      (hd : α ≤ ∑ i : Fin 3, lemma36Vert d i * u i) :
      ∃ (v : Fin 3 → ℝ) (α' : ℝ), v ≠ 0 ∧
        (∀ x ∈ lemma36Chamber, ∑ i, x i * v i ≤ α') ∧
        (∀ y ∈ supportHull (T.image lemma36Vert), α' ≤ ∑ i, y i * v i) := by
    rw [hT_eq, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton]
    exact ⟨u, α, hu, fun x hx ↦ hΓu x (mem_iInter₂.mp hx Γ hΓ),
      supportHull_quad_subset_dot_ge ha hb hc hd⟩
  have hplanar (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
      (hbd : b ≠ d) (hcd : c ≠ d) (hT_eq : T = {a, b, c, d})
      (heq : lemma36Vert a + lemma36Vert b = lemma36Vert c + lemma36Vert d) : False := by
    rw [hT_eq, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton] at hVaff
    exact not_affineIndependent_quad_of_eq_sum
      (lemma36Vert_injective.ne hab) (lemma36Vert_injective.ne hac)
      (lemma36Vert_injective.ne had) (lemma36Vert_injective.ne hbc)
      (lemma36Vert_injective.ne hbd) (lemma36Vert_injective.ne hcd) heq hVaff
  have hz_neg : ∀ x ∈ lemma36Tri 0 1 2 4, ∑ i : Fin 3, x i * (![0, 0, -1] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
  have h2yz_pos : ∀ x ∈ lemma36Tri 0 1 4 5,
      ∑ i : Fin 3, x i * (![0, -2, 1] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
  have h2yz_neg : ∀ x ∈ lemma36Tri 0 1 2 4,
      ∑ i : Fin 3, x i * (![0, -2, -1] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
  have h2xz_pos : ∀ x ∈ lemma36Tri 2 3 4 5,
      ∑ i : Fin 3, x i * (![-2, 0, 1] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
  have h2xz_neg : ∀ x ∈ lemma36Tri 0 2 3 4,
      ∑ i : Fin 3, x i * (![-2, 0, -1] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert])
  have h3xy : ∀ x ∈ lemma36Tri 1 3 4 5, ∑ i : Fin 3, x i * (![3, -1, 0] : Fin 3 → ℝ) i ≤ 1 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert]; norm_num)
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert]; norm_num)
      (by simp [Fin.sum_univ_three, lemma36Vert]; norm_num)
  have hx3y : ∀ x ∈ lemma36Tri 1 3 4 5, ∑ i : Fin 3, x i * (![-1, 3, 0] : Fin 3 → ℝ) i ≤ 1 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, lemma36Vert])
      (by simp [Fin.sum_univ_three, lemma36Vert]; norm_num)
      (by simp [Fin.sum_univ_three, lemma36Vert]; norm_num)
      (by simp [Fin.sum_univ_three, lemma36Vert]; norm_num)
  simp only [l36Fin6Quads, Finset.mem_insert, Finset.mem_singleton] at hTmem
  rcases hTmem with hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT
  · exact absurd (hplanar 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hT (by ext i; fin_cases i <;> simp [lemma36Vert])) False.elim
  · exact absurd (by rw [hT]; simp [lemma36ChamberSimplices_def, lemma36Tri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · refine hsep_plane ![0, 0, -1] 0 (fun h ↦ by simpa using congrFun h 2)
      (lemma36Tri 0 1 2 4) (by simp [lemma36ChamberSimplices_def]) hz_neg hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, lemma36Vert]
  · refine hsep_plane ![0, -2, 1] 0 (fun h ↦ by simpa using congrFun h 2)
      (lemma36Tri 0 1 4 5) (by simp [lemma36ChamberSimplices_def]) h2yz_pos hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, lemma36Vert]
  · refine hsep_plane ![0, -2, -1] 0 (fun h ↦ by simpa using congrFun h 2)
      (lemma36Tri 0 1 2 4) (by simp [lemma36ChamberSimplices_def]) h2yz_neg hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, lemma36Vert]
  · exact absurd (by rw [hT]; simp [lemma36ChamberSimplices_def, lemma36Tri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · exact absurd (by rw [hT]; simp [lemma36ChamberSimplices_def, lemma36Tri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · refine hsep_plane ![0, 0, -1] 0 (fun h ↦ by simpa using congrFun h 2)
      (lemma36Tri 0 1 2 4) (by simp [lemma36ChamberSimplices_def]) hz_neg hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, lemma36Vert]
  · exact absurd (hplanar 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hT (by ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num)) False.elim
  · refine hsep_plane ![3, -1, 0] 1 (fun h ↦ by simpa using congrFun h 0)
      (lemma36Tri 1 3 4 5) (by simp [lemma36ChamberSimplices_def]) h3xy hT ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_three, lemma36Vert] <;> norm_num
  · refine hsep_plane ![-2, 0, 1] 0 (fun h ↦ by simpa using congrFun h 2)
      (lemma36Tri 2 3 4 5) (by simp [lemma36ChamberSimplices_def]) h2xz_pos hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, lemma36Vert]
  · refine hsep_plane ![-2, 0, -1] 0 (fun h ↦ by simpa using congrFun h 2)
      (lemma36Tri 0 2 3 4) (by simp [lemma36ChamberSimplices_def]) h2xz_neg hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, lemma36Vert]
  · refine hsep_plane ![-1, 3, 0] 1 (fun h ↦ by simpa using congrFun h 1)
      (lemma36Tri 1 3 4 5) (by simp [lemma36ChamberSimplices_def]) hx3y hT ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_three, lemma36Vert] <;> norm_num
  · exact absurd (by rw [hT]; simp [lemma36ChamberSimplices_def, lemma36Tri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · exact absurd (by rw [hT]; simp [lemma36ChamberSimplices_def, lemma36Tri,
      Finset.image_insert, Finset.image_singleton]) hnot

private lemma zero_mem_lemma36Chamber : (0 : Fin 3 → ℝ) ∈ lemma36Chamber := by
  have hmem (a b : Fin 6) (ha0 : (1 / 2 : ℝ) • lemma36Vert a + (1 / 2 : ℝ) • lemma36Vert b = 0) :
      (0 : Fin 3 → ℝ) ∈ convexHull ℝ ({lemma36Vert a, lemma36Vert b} : Set (Fin 3 → ℝ)) := by
    rw [← ha0]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  rw [lemma36Chamber_def, mem_iInter₂]
  intro Δ hΔ
  simp only [lemma36ChamberSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl
  · rw [lemma36Tri_def, supportHull_def]
    exact (convexHull_mono (s := ({lemma36Vert 0, lemma36Vert 1} : Set _)) fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto) (hmem 0 1 (by ext i; fin_cases i <;> simp [lemma36Vert]))
  · rw [lemma36Tri_def, supportHull_def]
    exact (convexHull_mono (s := ({lemma36Vert 2, lemma36Vert 3} : Set _)) fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto) (hmem 2 3 (by ext i; fin_cases i <;> simp [lemma36Vert]))
  · rw [lemma36Tri_def, supportHull_def]
    exact (convexHull_mono (s := ({lemma36Vert 0, lemma36Vert 1} : Set _)) fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto) (hmem 0 1 (by ext i; fin_cases i <;> simp [lemma36Vert]))
  · have hsum : (1 / 4 : ℝ) • lemma36Vert 1 + (1 / 4 : ℝ) • lemma36Vert 3 +
        (1 / 4 : ℝ) • lemma36Vert 4 + (1 / 4 : ℝ) • lemma36Vert 5 = 0 := by
      ext i; fin_cases i <;> simp [lemma36Vert] <;> norm_num
    rw [lemma36Tri, supportHull_def, Finset.mem_convexHull']
    refine ⟨fun _ ↦ 1 / 4, fun _ _ ↦ by norm_num, ?_, ?_⟩
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_insert_of_notMem (by
          simp [lemma36Vert_injective.ne]),
        Finset.card_insert_of_notMem (by simp [lemma36Vert_injective.ne]),
        Finset.card_insert_of_notMem (by simp [lemma36Vert_injective.ne]),
        Finset.card_singleton]
      norm_num
    · rw [Finset.sum_insert (by simp [lemma36Vert_injective.ne]),
        Finset.sum_insert (by simp [lemma36Vert_injective.ne]),
        Finset.sum_insert (by simp [lemma36Vert_injective.ne]), Finset.sum_singleton]
      simpa [add_assoc] using hsum
  · rw [lemma36Tri_def, supportHull_def]
    exact (convexHull_mono (s := ({lemma36Vert 2, lemma36Vert 3} : Set _)) fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto) (hmem 2 3 (by ext i; fin_cases i <;> simp [lemma36Vert]))

/-- **Counterexample to the literal single-$b$ Lemma 3.6 in dimension $d = 3$**
(`main.tex:1396-1417`): `(lemma36PosSupport, {0})` is a full
$3$-dimensional nonseparable pair with $0 \in \mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$ and
$0 \in D \in \mathcal{F}_3(\mathcal{A}_+)$, and
$\mathcal{D}' = \{\mathrm{conv}\{v_0, v_1, v_2, v_4\}, \mathrm{conv}\{v_0, v_2, v_3, v_4\},
\mathrm{conv}\{v_0, v_1, v_4, v_5\}\} \subseteq \Lambda(\mathcal{A}_+, D)$ covering every vertex of
$\mathcal{A}_+$, yet
$\dim(\mathrm{conv}(\bigcup_{\Delta \in \mathcal{D}'} \Gamma_{0,\Delta})) = 2 < 3$,
under standard Lean axioms. -/
theorem exists_counterexample_lemma_dimensionality_fin_three :
    ∃ (Apos Aneg : Finset (Fin 3 → ℝ)) (D : Set (Fin 3 → ℝ))
      (𝒟' : Finset (Set (Fin 3 → ℝ))) (b : Fin 3 → ℝ),
      IsNonseparable Apos Aneg ∧ D ∈ topRegularCells Apos ∧ (Aneg : Set (Fin 3 → ℝ)) ⊆ D ∧
        𝒟' ⊆ containingSimplices Apos D ∧ (∀ a ∈ Apos, ∃ Δ ∈ 𝒟', a ∈ polytopeVertices Δ) ∧
        b ∈ Aneg ∧ b ∈ intrinsicInterior ℝ (supportHull Apos) ∧
        Convex.affineDim (convexHull ℝ (⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b)) <
          supportDim (Apos ∪ Aneg) := by
  have h0_int : (0 : Fin 3 → ℝ) ∈ interior (supportHull lemma36PosSupport) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1 / 8, by norm_num, fun p hp ↦ ?_⟩)
    have hp_abs (k : Fin 3) : |p k| ≤ 1 / 8 := by
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact Real.norm_eq_abs (p k) ▸ (norm_le_pi_norm p k).trans hp.le
    let r₀ := p 0 - 1 / 8; let r₁ := p 1 - 1 / 8
    have hr₀ : |r₀| ≤ 1 / 4 := (abs_sub _ _).trans (by have := hp_abs 0; norm_num at *; linarith)
    have hr₁ : |r₁| ≤ 1 / 4 := (abs_sub _ _).trans (by have := hp_abs 1; norm_num at *; linarith)
    let s := |r₀| + |r₁|
    have hs_le : s ≤ 3 / 4 := by dsimp [s]; linarith
    let rem := (3 / 4 - s) / 4
    have hrem_nn : 0 ≤ rem := by dsimp [rem]; linarith
    let wt : Fin 6 → ℝ
      | 0 => max r₀ 0 + rem
      | 1 => max (-r₀) 0 + rem
      | 2 => max r₁ 0 + rem
      | 3 => max (-r₁) 0 + rem
      | 4 => 1 / 8 + p 2 / 2
      | 5 => 1 / 8 - p 2 / 2
    have hwt_nn (i : Fin 6) : 0 ≤ wt i := by
      have hp2 := abs_le.mp (hp_abs 2)
      fin_cases i <;> simp only [wt] <;> first | positivity | linarith
    have habs_eq (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    have hdiff_eq (t : ℝ) : max t 0 - max (-t) 0 = t := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hsum_wt : ∑ i : Fin 6, wt i = 1 := by
      rw [Fin.sum_univ_six]; dsimp [wt, rem, s]; linarith [habs_eq r₀, habs_eq r₁]
    have hcomb_wt : ∑ i : Fin 6, wt i • lemma36Vert i = p := by
      rw [Fin.sum_univ_six]; ext k; fin_cases k
      · simp only [Fin.isValue, Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lemma36Vert, Matrix.cons_val_zero]
        dsimp [wt]
        linarith [hdiff_eq r₀, show r₀ = p 0 - 1 / 8 from rfl]
      · simp only [Fin.isValue, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lemma36Vert, Matrix.cons_val_one, Matrix.cons_val_zero]
        dsimp [wt]
        linarith [hdiff_eq r₁, show r₁ = p 1 - 1 / 8 from rfl]
      · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lemma36Vert]
        dsimp [wt]; ring
    rw [supportHull_def, Finset.mem_convexHull']
    let g : (Fin 3 → ℝ) → ℝ := fun v ↦ ∑ i : Fin 6, if lemma36Vert i = v then wt i else 0
    refine ⟨g, fun v _ ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_, ?_⟩
    · split_ifs
      · exact hwt_nn i
      · exact le_rfl
    · rw [lemma36PosSupport_def,
        Finset.sum_image (fun i _ j _ h ↦ lemma36Vert_injective h), ← hsum_wt]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [lemma36Vert_injective.ne hj])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    · rw [lemma36PosSupport_def,
        Finset.sum_image (fun i _ j _ h ↦ lemma36Vert_injective h), ← hcomb_wt]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [lemma36Vert_injective.ne hj])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have h0_relint : (0 : Fin 3 → ℝ) ∈ intrinsicInterior ℝ (supportHull lemma36PosSupport) := by
    rw [← interior_eq_intrinsicInterior_local ⟨0, interior_subset h0_int⟩
      (by rw [← supportDim_def]; exact supportDim_lemma36PosSupport)]
    exact h0_int
  have hns : IsNonseparable lemma36PosSupport lemma36NegSupport := by
    refine isNonseparable_iff.mpr ⟨Finset.disjoint_singleton_right.mpr fun h ↦ ?_,
      fun b hb ↦ ?_, lemma36Chamber, lemma36Chamber_mem_topRegularCells.1, fun b hb ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_lemma36PosSupport_iff.mp h
      have h0 := congrFun hi 0; have h1 := congrFun hi 1; have h2 := congrFun hi 2
      fin_cases i <;> simp [lemma36Vert] at h0 h1 h2
    · rw [lemma36NegSupport_def, Finset.mem_coe, Finset.mem_singleton] at hb; subst hb
      exact intrinsicInterior_subset h0_relint
    · rw [lemma36NegSupport_def, Finset.mem_coe, Finset.mem_singleton] at hb; subst hb
      exact zero_mem_lemma36Chamber
  have h𝒟'sub : lemma36CoverSimplices ⊆
      containingSimplices lemma36PosSupport lemma36Chamber := by
    rw [lemma36Chamber_mem_topRegularCells.2]
    intro Δ hΔ
    simp only [lemma36CoverSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl <;> simp [lemma36ChamberSimplices_def]
  have hcov : ∀ a ∈ lemma36PosSupport,
      ∃ Δ ∈ lemma36CoverSimplices, a ∈ polytopeVertices Δ := by
    intro a ha
    obtain ⟨i, rfl⟩ := mem_lemma36PosSupport_iff.mp ha
    have haff0124 := affineIndependent_quad_of_det3_ne_zero (v₀ := lemma36Vert 0)
      (v₁ := lemma36Vert 1) (v₂ := lemma36Vert 2) (v₃ := lemma36Vert 4)
      (by simp [det3_def, lemma36Vert]; norm_num)
    have haff0234 := affineIndependent_quad_of_det3_ne_zero (v₀ := lemma36Vert 0)
      (v₁ := lemma36Vert 2) (v₂ := lemma36Vert 3) (v₃ := lemma36Vert 4)
      (by simp [det3_def, lemma36Vert])
    have haff0145 := affineIndependent_quad_of_det3_ne_zero (v₀ := lemma36Vert 0)
      (v₁ := lemma36Vert 1) (v₂ := lemma36Vert 4) (v₃ := lemma36Vert 5)
      (by simp [det3_def, lemma36Vert]; norm_num)
    fin_cases i
    · exact ⟨lemma36Tri 0 1 2 4, by simp [lemma36CoverSimplices_def], by
        rw [lemma36Tri, polytopeVertices_supportHull_of_affineIndependent haff0124]; simp⟩
    · exact ⟨lemma36Tri 0 1 2 4, by simp [lemma36CoverSimplices_def], by
        rw [lemma36Tri, polytopeVertices_supportHull_of_affineIndependent haff0124]; simp⟩
    · exact ⟨lemma36Tri 0 1 2 4, by simp [lemma36CoverSimplices_def], by
        rw [lemma36Tri, polytopeVertices_supportHull_of_affineIndependent haff0124]; simp⟩
    · exact ⟨lemma36Tri 0 2 3 4, by simp [lemma36CoverSimplices_def], by
        rw [lemma36Tri, polytopeVertices_supportHull_of_affineIndependent haff0234]; simp⟩
    · exact ⟨lemma36Tri 0 1 2 4, by simp [lemma36CoverSimplices_def], by
        rw [lemma36Tri, polytopeVertices_supportHull_of_affineIndependent haff0124]; simp⟩
    · exact ⟨lemma36Tri 0 1 4 5, by simp [lemma36CoverSimplices_def], by
        rw [lemma36Tri, polytopeVertices_supportHull_of_affineIndependent haff0145]; simp⟩
  have hmin_sub : ∀ Δ ∈ lemma36CoverSimplices,
      Convex.minimalFace Δ (0 : Fin 3 → ℝ) ⊆ {x : Fin 3 → ℝ | x 2 = 0} := by
    intro Δ hΔ
    simp only [lemma36CoverSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl
    · have h0 : ∀ x ∈ lemma36Tri 0 1 2 4, 0 ≤ x 2 := by
        intro x hx
        have := supportHull_quad_subset_dot_ge (u := ![0, 0, 1]) (α := 0)
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert]) x hx
        simpa [Fin.sum_univ_three] using this
      have hface : Convex.IsFace (lemma36Tri 0 1 2 4) {x ∈ lemma36Tri 0 1 2 4 | x 2 = 0} := by
        rintro ⟨x₀, hx₀Δ, hx₀⟩
        refine ⟨-ContinuousLinearMap.proj 2, ?_⟩
        ext y; simp only [Set.mem_ofPred_eq, neg_apply, ContinuousLinearMap.proj_apply]
        exact ⟨fun ⟨hyΔ, hy0⟩ ↦ ⟨hyΔ, fun z hzΔ ↦ by linarith [h0 z hzΔ]⟩,
          fun ⟨hyΔ, hmax⟩ ↦ ⟨hyΔ, le_antisymm
            (by linarith [hmax x₀ hx₀Δ, hx₀]) (h0 y hyΔ)⟩⟩
      exact (Convex.minimalFace_subset hface ⟨mem_iInter₂.mp zero_mem_lemma36Chamber
        (lemma36Tri 0 1 2 4) (by simp [lemma36ChamberSimplices_def]), rfl⟩).trans fun _ h ↦ h.2
    · have h0 : ∀ x ∈ lemma36Tri 0 2 3 4, 0 ≤ x 2 := by
        intro x hx
        have := supportHull_quad_subset_dot_ge (u := ![0, 0, 1]) (α := 0)
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert]) x hx
        simpa [Fin.sum_univ_three] using this
      have hface : Convex.IsFace (lemma36Tri 0 2 3 4) {x ∈ lemma36Tri 0 2 3 4 | x 2 = 0} := by
        rintro ⟨x₀, hx₀Δ, hx₀⟩
        refine ⟨-ContinuousLinearMap.proj 2, ?_⟩
        ext y; simp only [Set.mem_ofPred_eq, neg_apply, ContinuousLinearMap.proj_apply]
        exact ⟨fun ⟨hyΔ, hy0⟩ ↦ ⟨hyΔ, fun z hzΔ ↦ by linarith [h0 z hzΔ]⟩,
          fun ⟨hyΔ, hmax⟩ ↦ ⟨hyΔ, le_antisymm
            (by linarith [hmax x₀ hx₀Δ, hx₀]) (h0 y hyΔ)⟩⟩
      exact (Convex.minimalFace_subset hface ⟨mem_iInter₂.mp zero_mem_lemma36Chamber
        (lemma36Tri 0 2 3 4) (by simp [lemma36ChamberSimplices_def]), rfl⟩).trans fun _ h ↦ h.2
    · have hy_nn : ∀ x ∈ lemma36Tri 0 1 4 5, 0 ≤ x 1 := by
        intro x hx
        have := supportHull_quad_subset_dot_ge (u := ![0, 1, 0]) (α := 0)
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert])
          (by simp [Fin.sum_univ_three, lemma36Vert]) x hx
        simpa [Fin.sum_univ_three] using this
      have hface : Convex.IsFace (lemma36Tri 0 1 4 5) {x ∈ lemma36Tri 0 1 4 5 | x 1 = 0} := by
        rintro ⟨x₀, hx₀Δ, hx₀⟩
        refine ⟨-ContinuousLinearMap.proj 1, ?_⟩
        ext y; simp only [Set.mem_ofPred_eq, neg_apply, ContinuousLinearMap.proj_apply]
        exact ⟨fun ⟨hyΔ, hy0⟩ ↦ ⟨hyΔ, fun z hzΔ ↦ by linarith [hy_nn z hzΔ]⟩,
          fun ⟨hyΔ, hmax⟩ ↦ ⟨hyΔ, le_antisymm
            (by linarith [hmax x₀ hx₀Δ, hx₀]) (hy_nn y hyΔ)⟩⟩
      refine (Convex.minimalFace_subset hface ⟨mem_iInter₂.mp zero_mem_lemma36Chamber
        (lemma36Tri 0 1 4 5) (by simp [lemma36ChamberSimplices_def]), rfl⟩).trans ?_
      rintro y ⟨hyΔ, hy1⟩
      have hup := supportHull_quad_subset_dot_le (u := ![0, -2, 1]) (α := 0)
        (by simp [Fin.sum_univ_three, lemma36Vert])
        (by simp [Fin.sum_univ_three, lemma36Vert])
        (by simp [Fin.sum_univ_three, lemma36Vert])
        (by simp [Fin.sum_univ_three, lemma36Vert]) y hyΔ
      have hlo := supportHull_quad_subset_dot_le (u := ![0, -2, -1]) (α := 0)
        (by simp [Fin.sum_univ_three, lemma36Vert])
        (by simp [Fin.sum_univ_three, lemma36Vert])
        (by simp [Fin.sum_univ_three, lemma36Vert])
        (by simp [Fin.sum_univ_three, lemma36Vert]) y hyΔ
      rw [Fin.sum_univ_three] at hup hlo
      have hup0 : (![0, -2, 1] : Fin 3 → ℝ) 0 = 0 := rfl
      have hup1 : (![0, -2, 1] : Fin 3 → ℝ) 1 = -2 := rfl
      have hup2 : (![0, -2, 1] : Fin 3 → ℝ) 2 = 1 := rfl
      have hlo0 : (![0, -2, -1] : Fin 3 → ℝ) 0 = 0 := rfl
      have hlo1 : (![0, -2, -1] : Fin 3 → ℝ) 1 = -2 := rfl
      have hlo2 : (![0, -2, -1] : Fin 3 → ℝ) 2 = -1 := rfl
      rw [hup0, hup1, hup2] at hup; rw [hlo0, hlo1, hlo2] at hlo
      change y 2 = 0
      linarith [hy1]
  have hconv_plane : Convex ℝ {x : Fin 3 → ℝ | x 2 = 0} :=
    (convex_singleton (0 : ℝ)).linear_preimage (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  have hUsub : convexHull ℝ (⋃ Δ ∈ lemma36CoverSimplices, Convex.minimalFace Δ 0) ⊆
      {x : Fin 3 → ℝ | x 2 = 0} :=
    convexHull_min (iUnion₂_subset hmin_sub) hconv_plane
  have hker_dim : Convex.affineDim {x : Fin 3 → ℝ | x 2 = 0} ≤ 2 := by
    have hle :
        vectorSpan ℝ {x : Fin 3 → ℝ | x 2 = 0} ≤ LinearMap.ker (LinearMap.proj (2 : Fin 3)) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [vsub_eq_sub, LinearMap.proj_apply, Pi.sub_apply]
      have hx' : x 2 = 0 := hx; have hy' : y 2 = 0 := hy; linarith
    have hne : (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ≠ 0 := fun h ↦ by
      have := LinearMap.congr_fun h ![0, 0, 1]; simp at this
    have hfr := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    rw [Module.finrank_fin_fun] at hfr
    rw [Convex.affineDim_def]
    exact (Submodule.finrank_mono hle).trans (by omega)
  have hdim_hull : Convex.affineDim
      (convexHull ℝ (⋃ Δ ∈ lemma36CoverSimplices, Convex.minimalFace Δ 0)) ≤ 2 :=
    (Convex.affineDim_mono hUsub).trans hker_dim
  have hsdim : supportDim (lemma36PosSupport ∪ lemma36NegSupport) = 3 := by
    rw [supportDim_union_eq_left (isNonseparable_iff.mp hns).2.1]
    exact supportDim_lemma36PosSupport
  refine ⟨lemma36PosSupport, lemma36NegSupport, lemma36Chamber, lemma36CoverSimplices, 0,
    hns, lemma36Chamber_mem_topRegularCells.1, ?_, h𝒟'sub, hcov, by simp [lemma36NegSupport_def],
    h0_relint, by omega⟩
  intro x hx
  rw [lemma36NegSupport_def, Finset.mem_coe, Finset.mem_singleton] at hx
  exact hx ▸ zero_mem_lemma36Chamber

/-- **Lemma 3.6 literal statement disproof** (`main.tex:1396-1404`): the single-$b$
affine-dimension equality fails in general for $n = 3$,
witnessed by `exists_counterexample_lemma_dimensionality_fin_three` under standard Lean axioms. -/
theorem not_lemma_dimensionality :
    ¬ (∀ (Apos Aneg : Finset (Fin 3 → ℝ)) (D : Set (Fin 3 → ℝ))
      (𝒟' : Finset (Set (Fin 3 → ℝ))) (b : Fin 3 → ℝ),
      IsNonseparable Apos Aneg → D ∈ topRegularCells Apos → (Aneg : Set (Fin 3 → ℝ)) ⊆ D →
        𝒟' ⊆ containingSimplices Apos D → (∀ a ∈ Apos, ∃ Δ ∈ 𝒟', a ∈ polytopeVertices Δ) →
        b ∈ Aneg → b ∈ intrinsicInterior ℝ (supportHull Apos) →
        Convex.affineDim (convexHull ℝ (⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b)) =
          supportDim (Apos ∪ Aneg)) := by
  intro hall
  obtain ⟨Apos, Aneg, D, 𝒟', b, hns, hD, hsub, h𝒟', hcov, hb, hb_int, hlt⟩ :=
    exists_counterexample_lemma_dimensionality_fin_three
  exact hlt.ne (hall Apos Aneg D 𝒟' b hns hD hsub h𝒟' hcov hb hb_int)

end Lemma36Counterexample

end Papers.arxiv_2512_07373
