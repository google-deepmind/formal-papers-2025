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

public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Papers.arxiv_2512_07373.NonseparableExamples

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Figure 3.3: Nonseparable Octahedron With No Simple Vertex (Section 3.2)

Formalization of Figure 3.3 (`main.tex:1495, 1498-1623`) from
Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`), proved completely under standard Lean axioms.

## Main declarations

- **Figure 3.3 (`main.tex:1498-1623`)**:
  `octahedronVert`, `octahedronPosSupport`, `supportHull_octahedronPosSupport_iff`,
  `octahedronTikzPoints_not_mem_supportHull`, `supportDim_octahedronPosSupport`,
  `octahedronCellSimplices`, `octahedronCell`, `octahedronCell_mem_topRegularCells`,
  `octahedronNegSupport`, `isNonseparable_octahedron`, `octahedron_vertex_facets_ge_four`, and
  `octahedron_no_simple_vertex`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Figure 3.3 (`main.tex:1498-1623`): nonseparable octahedron configuration with
  no simple vertex (`octahedron_no_simple_vertex`).

## Formalization notes

- In Figure 3.3 (`main.tex:1518-1519`, `arXiv:2512.07373v3`, dated `2026-07-07`), the
  plotted TikZ coordinates `Tb = (-0.28, 0.6, -1.65)` and `Tbl = (-0.2, 0.3, -1.8)` lie outside the
  octahedron `conv(A_+)` because `11 |x₀| + 11 |x₁| + 10 |x₂| > 22`
  (`octahedronTikzPoints_not_mem_supportHull`). Scaling `(x₀, x₁)` inward into the same octant
  interior (`octahedronNegSupport`) gives a nonseparable pair with no simple vertex
  (`isNonseparable_octahedron`, `octahedron_no_simple_vertex`).
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

section OctahedronFig33

private def octFin6Quads : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5},
   {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5},
   {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}}

private lemma oct_fin6_card_four_mem {T : Finset (Fin 6)} (h : T.card = 4) :
    T ∈ octFin6Quads := by
  revert T h; decide

/-- Vertices of the octahedron in Figure 3.3 (`main.tex:1506-1524`):
$(\pm 2, 0, 0)$, $(0, \pm 2, 0)$, $(0, 0, \pm 11/5)$. -/
noncomputable def octahedronVert : Fin 6 → Fin 3 → ℝ
  | 0 => ![2, 0, 0]
  | 1 => ![-2, 0, 0]
  | 2 => ![0, 2, 0]
  | 3 => ![0, -2, 0]
  | 4 => ![0, 0, 11 / 5]
  | 5 => ![0, 0, -(11 / 5)]

theorem octahedronVert_def : octahedronVert = fun i : Fin 6 ↦ match i with
    | 0 => ![2, 0, 0]
    | 1 => ![-2, 0, 0]
    | 2 => ![0, 2, 0]
    | 3 => ![0, -2, 0]
    | 4 => ![0, 0, 11 / 5]
    | 5 => ![0, 0, -(11 / 5)] := by rfl

private lemma octahedronVert_injective : Function.Injective octahedronVert := by
  intro i j hij
  have h0 := congrFun hij 0; have h1 := congrFun hij 1; have h2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;>
    simp [octahedronVert] at h0 h1 h2 <;>
    first | rfl | linarith

/-- Positive vertex set $\mathcal{A}_+$ of the octahedron in Figure 3.3 (`main.tex:1610-1612`). -/
noncomputable def octahedronPosSupport : Finset (Fin 3 → ℝ) := Finset.univ.image octahedronVert

theorem octahedronPosSupport_def :
    octahedronPosSupport = Finset.univ.image octahedronVert := by rfl

private lemma mem_octahedronPosSupport_iff {x : Fin 3 → ℝ} :
    x ∈ octahedronPosSupport ↔ ∃ i : Fin 6, octahedronVert i = x := by
  simp [octahedronPosSupport_def]

/-- Half-space / $L^1$ characterization of the octahedron $\mathrm{conv}(\mathcal{A}_+)$:
`x ∈ supportHull octahedronPosSupport ↔ 11 * |x 0| + 11 * |x 1| + 10 * |x 2| ≤ 22`, under standard
Lean axioms. -/
theorem supportHull_octahedronPosSupport_iff {x : Fin 3 → ℝ} :
    x ∈ supportHull octahedronPosSupport ↔ 11 * |x 0| + 11 * |x 1| + 10 * |x 2| ≤ 22 := by
  refine ⟨fun hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [supportHull_def] at hx
    have hconv : Convex ℝ {y : Fin 3 → ℝ | 11 * |y 0| + 11 * |y 1| + 10 * |y 2| ≤ 22} := by
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
      have h0 : |a * p 0 + b * q 0| ≤ a * |p 0| + b * |q 0| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have h1 : |a * p 1 + b * q 1| ≤ a * |p 1| + b * |q 1| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have h2 : |a * p 2 + b * q 2| ≤ a * |p 2| + b * |q 2| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have hs := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 11))
          (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 11)))
        (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10))
      have ha2 : a * (11 * |p 0| + 11 * |p 1| + 10 * |p 2|) ≤ a * 22 :=
        mul_le_mul_of_nonneg_left hp ha
      have hb2 : b * (11 * |q 0| + 11 * |q 1| + 10 * |q 2|) ≤ b * 22 :=
        mul_le_mul_of_nonneg_left hq hb
      linarith [show a * 22 + b * 22 = 22 by linear_combination 22 * hab]
    refine convexHull_min (fun v hv ↦ ?_) hconv hx
    obtain ⟨i, rfl⟩ := mem_octahedronPosSupport_iff.mp (Finset.mem_coe.mp hv)
    fin_cases i <;> simp [octahedronVert] <;> norm_num
  · let s : ℝ := (11 * |x 0| + 11 * |x 1| + 10 * |x 2|) / 22
    have hs_le : s ≤ 1 := by dsimp [s]; linarith
    let r : ℝ := (1 - s) / 2
    have hr_nn : 0 ≤ r := by dsimp [r]; linarith
    let wt : Fin 6 → ℝ
      | 0 => max (x 0) 0 / 2 + r
      | 1 => max (-x 0) 0 / 2 + r
      | 2 => max (x 1) 0 / 2
      | 3 => max (-x 1) 0 / 2
      | 4 => max (x 2) 0 * 5 / 11
      | 5 => max (-x 2) 0 * 5 / 11
    let g : (Fin 3 → ℝ) → ℝ := fun v ↦
      ∑ i : Fin 6, if octahedronVert i = v then wt i else 0
    have hwt_nn (i : Fin 6) : 0 ≤ wt i := by
      fin_cases i <;> simp only [wt] <;> positivity
    have hg_nn : ∀ v ∈ octahedronPosSupport, 0 ≤ g v := fun v _ ↦
      Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact hwt_nn i
        · exact le_rfl
    have habs_eq (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    have hdiff_eq (t : ℝ) : max t 0 - max (-t) 0 = t := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hsum_wt : ∑ i : Fin 6, wt i = 1 := by
      rw [Fin.sum_univ_six]
      dsimp [wt]
      have ha0 := habs_eq (x 0); have ha1 := habs_eq (x 1); have ha2 := habs_eq (x 2)
      dsimp [r, s] at *; linarith
    have hcomb_wt : ∑ i : Fin 6, wt i • octahedronVert i = x := by
      rw [Fin.sum_univ_six]
      ext k
      fin_cases k
      · simp only [Fin.isValue, Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          octahedronVert, Matrix.cons_val_zero]
        have hd := hdiff_eq (x 0); dsimp [wt]; linarith
      · simp only [Fin.isValue, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          octahedronVert, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hd := hdiff_eq (x 1); dsimp [wt]; linarith
      · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, octahedronVert]
        have hd := hdiff_eq (x 2); dsimp [wt]; linarith
    have hg_sum : ∑ v ∈ octahedronPosSupport, g v = 1 := by
      rw [octahedronPosSupport_def,
        Finset.sum_image (fun i _ j _ h ↦ octahedronVert_injective h), ← hsum_wt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [octahedronVert_injective.ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    have hg_comb : ∑ v ∈ octahedronPosSupport, g v • v = x := by
      rw [octahedronPosSupport_def,
        Finset.sum_image (fun i _ j _ h ↦ octahedronVert_injective h), ← hcomb_wt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [octahedronVert_injective.ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    rw [supportHull_def, Finset.mem_convexHull']
    exact ⟨g, hg_nn, hg_sum, hg_comb⟩

/-- **Figure 3.3 TikZ discrepancy (`main.tex:1518-1519`)**: the printed TikZ points
`Tb = (-0.28, 0.6, -1.65)` and `Tbl = (-0.2, 0.3, -1.8)` lie strictly outside
`supportHull octahedronPosSupport`, under standard Lean axioms. -/
theorem octahedronTikzPoints_not_mem_supportHull :
    (![-(7 / 25), 3 / 5, -(33 / 20)] : Fin 3 → ℝ) ∉ supportHull octahedronPosSupport ∧
      (![-(1 / 5), 3 / 10, -(9 / 5)] : Fin 3 → ℝ) ∉ supportHull octahedronPosSupport := by
  constructor <;> rw [supportHull_octahedronPosSupport_iff] <;> norm_num

/-- Four-vertex simplex spanned by `octahedronVert a`, `octahedronVert b`, `octahedronVert c`,
and `octahedronVert d`. -/
noncomputable def octahedronTri (a b c d : Fin 6) : Set (Fin 3 → ℝ) :=
  supportHull {octahedronVert a, octahedronVert b, octahedronVert c, octahedronVert d}

theorem octahedronTri_def (a b c d : Fin 6) : octahedronTri a b c d =
    supportHull {octahedronVert a, octahedronVert b, octahedronVert c, octahedronVert d} := by rfl

private lemma octahedronTri_det_ne_zero (a b c d : Fin 6)
    (h : det3 (octahedronVert b - octahedronVert a)
      (octahedronVert c - octahedronVert a) (octahedronVert d - octahedronVert a) ≠ 0) :
    AffineIndependent ℝ (Subtype.val :
      ↥({octahedronVert a, octahedronVert b, octahedronVert c, octahedronVert d} :
        Finset (Fin 3 → ℝ)) → (Fin 3 → ℝ)) :=
  affineIndependent_quad_of_det3_ne_zero h

/-- Affine dimension of the octahedron `supportHull octahedronPosSupport` equals `3`, under
standard Lean axioms. -/
theorem supportDim_octahedronPosSupport : supportDim octahedronPosSupport = 3 := by
  refine le_antisymm (supportDim_le 3 octahedronPosSupport) ?_
  have haff := octahedronTri_det_ne_zero 0 1 2 5 (by simp [det3_def, octahedronVert]; norm_num)
  have hcard : ({octahedronVert 0, octahedronVert 1, octahedronVert 2, octahedronVert 5} :
      Finset (Fin 3 → ℝ)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [octahedronVert_injective.ne]),
      Finset.card_insert_of_notMem (by simp [octahedronVert_injective.ne]),
      Finset.card_insert_of_notMem (by simp [octahedronVert_injective.ne]),
      Finset.card_singleton]
  have hdim := affineDim_supportHull_of_affineIndependent haff hcard
  have hsub : supportHull
      {octahedronVert 0, octahedronVert 1, octahedronVert 2, octahedronVert 5} ⊆
      supportHull octahedronPosSupport := by
    rw [supportHull_def, supportHull_def]
    exact convexHull_mono (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_coe.mpr (mem_octahedronPosSupport_iff.mpr ⟨_, rfl⟩))
  have hle := Convex.affineDim_mono hsub
  rw [supportDim_def]; omega

private lemma octahedronTri_mem_dSimplices (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdet : det3 (octahedronVert b - octahedronVert a) (octahedronVert c - octahedronVert a)
      (octahedronVert d - octahedronVert a) ≠ 0) :
    octahedronTri a b c d ∈ dSimplices octahedronPosSupport := by
  rw [octahedronTri, mem_dSimplices_iff]
  refine ⟨{octahedronVert a, octahedronVert b, octahedronVert c, octahedronVert d}, ?_,
    octahedronTri_det_ne_zero a b c d hdet, ?_, rfl⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_octahedronPosSupport_iff.mpr ⟨_, rfl⟩
  · rw [supportDim_octahedronPosSupport,
      Finset.card_insert_of_notMem (by
        simp [octahedronVert_injective.ne hab, octahedronVert_injective.ne hac,
          octahedronVert_injective.ne had]),
      Finset.card_insert_of_notMem (by
        simp [octahedronVert_injective.ne hbc, octahedronVert_injective.ne hbd]),
      Finset.card_insert_of_notMem (by simp [octahedronVert_injective.ne hcd]),
      Finset.card_singleton]

/-- The 3 simplices `{0, 1, 2, 5}`, `{1, 2, 3, 5}`, `{1, 2, 4, 5}` containing the `(-x, +y, -z)`
octant chamber of the octahedron (Figure 3.3). -/
noncomputable def octahedronCellSimplices : Finset (Set (Fin 3 → ℝ)) :=
  {octahedronTri 0 1 2 5, octahedronTri 1 2 3 5, octahedronTri 1 2 4 5}

theorem octahedronCellSimplices_def : octahedronCellSimplices =
    {octahedronTri 0 1 2 5, octahedronTri 1 2 3 5, octahedronTri 1 2 4 5} := by rfl

/-- The `(-x, +y, -z)` octant regular chamber $D \in \mathcal{F}_3(\mathcal{A}_+)$ of the
octahedron in Figure 3.3. -/
noncomputable def octahedronCell : Set (Fin 3 → ℝ) :=
  ⋂ Δ ∈ octahedronCellSimplices, Δ

theorem octahedronCell_def : octahedronCell = ⋂ Δ ∈ octahedronCellSimplices, Δ := by rfl

/-- Rescaled negative support in the `(-x, +y, -z)` octant interior of the octahedron:
`(-7/100, 3/20, -33/20)` and `(-1/20, 3/40, -9/5)`. -/
noncomputable def octahedronNegSupport : Finset (Fin 3 → ℝ) :=
  {![-(7 / 100), 3 / 20, -(33 / 20)], ![-(1 / 20), 3 / 40, -(9 / 5)]}

theorem octahedronNegSupport_def : octahedronNegSupport =
    {![-(7 / 100), 3 / 20, -(33 / 20)], ![-(1 / 20), 3 / 40, -(9 / 5)]} := by rfl

private lemma octahedronNegPt_in_interior (k : Fin 2) :
    (if k = 0 then (![-(7 / 100), 3 / 20, -(33 / 20)] : Fin 3 → ℝ)
      else ![-(1 / 20), 3 / 40, -(9 / 5)]) ∈
      ⋂ Δ ∈ octahedronCellSimplices, interior Δ := by
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [octahedronCellSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl
  · fin_cases k
    · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := octahedronVert 0)
        (v₁ := octahedronVert 1) (v₂ := octahedronVert 2) (v₃ := octahedronVert 5)
        (by simp [det3_def, octahedronVert]; norm_num)
        (w₀ := 7 / 100) (w₁ := 21 / 200) (w₂ := 3 / 40) (w₃ := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp [octahedronVert] <;> norm_num
    · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := octahedronVert 0)
        (v₁ := octahedronVert 1) (v₂ := octahedronVert 2) (v₃ := octahedronVert 5)
        (by simp [det3_def, octahedronVert]; norm_num)
        (w₀ := 21 / 352) (w₁ := 149 / 1760) (w₂ := 3 / 80) (w₃ := 9 / 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp [octahedronVert] <;> norm_num
  · fin_cases k
    · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := octahedronVert 1)
        (v₁ := octahedronVert 2) (v₂ := octahedronVert 3) (v₃ := octahedronVert 5)
        (by simp [det3_def, octahedronVert])
        (w₀ := 7 / 200) (w₁ := 29 / 200) (w₂ := 7 / 100) (w₃ := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp [octahedronVert] <;> norm_num
    · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := octahedronVert 1)
        (v₁ := octahedronVert 2) (v₂ := octahedronVert 3) (v₃ := octahedronVert 5)
        (by simp [det3_def, octahedronVert])
        (w₀ := 1 / 40) (w₁ := 171 / 1760) (w₂ := 21 / 352) (w₃ := 9 / 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp [octahedronVert] <;> norm_num
  · fin_cases k
    · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := octahedronVert 1)
        (v₁ := octahedronVert 2) (v₂ := octahedronVert 4) (v₃ := octahedronVert 5)
        (by simp [det3_def, octahedronVert]; norm_num)
        (w₀ := 7 / 200) (w₁ := 3 / 40) (w₂ := 7 / 100) (w₃ := 82 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp [octahedronVert] <;> norm_num
    · refine mem_interior_supportHull_quad_of_pos_weights (v₀ := octahedronVert 1)
        (v₁ := octahedronVert 2) (v₂ := octahedronVert 4) (v₃ := octahedronVert 5)
        (by simp [det3_def, octahedronVert]; norm_num)
        (w₀ := 1 / 40) (w₁ := 3 / 80) (w₂ := 21 / 352) (w₃ := 309 / 352)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp [octahedronVert] <;> norm_num

/-- **Figure 3.3 chamber membership**: `octahedronCell ∈ topRegularCells octahedronPosSupport`
and `containingSimplices octahedronPosSupport octahedronCell = octahedronCellSimplices`, under
standard Lean axioms. -/
theorem octahedronCell_mem_topRegularCells :
    octahedronCell ∈ topRegularCells octahedronPosSupport ∧
      containingSimplices octahedronPosSupport octahedronCell = octahedronCellSimplices := by
  have hSsub : octahedronCellSimplices ⊆ dSimplices octahedronPosSupport := by
    intro Δ hΔ
    simp only [octahedronCellSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl
    · exact octahedronTri_mem_dSimplices 0 1 2 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, octahedronVert]; norm_num)
    · exact octahedronTri_mem_dSimplices 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, octahedronVert])
    · exact octahedronTri_mem_dSimplices 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simp [det3_def, octahedronVert]; norm_num)
  refine topRegularCell_of_simplex_set (by simp [octahedronCellSimplices_def]) hSsub
    supportDim_octahedronPosSupport (octahedronNegPt_in_interior 0) fun Δ hΔ hnot ↦ ?_
  obtain ⟨V, hVA, hVaff, hVc, rfl⟩ := mem_dSimplices_iff.mp hΔ
  let T : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ octahedronVert i ∈ V
  have hVT : V = T.image octahedronVert := by
    ext x; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
    obtain ⟨i, hi⟩ := mem_octahedronPosSupport_iff.mp (hVA hx)
    exact ⟨i, hi ▸ hx, hi⟩
  have hTc : T.card = 4 := by
    rw [hVT, Finset.card_image_of_injective T octahedronVert_injective] at hVc
    rw [supportDim_octahedronPosSupport] at hVc; exact hVc
  have hTmem := oct_fin6_card_four_mem hTc
  rw [hVT] at hVaff hnot ⊢
  have hsep_axis (u : Fin 3 → ℝ) (hu : u ≠ 0) (Γ : Set (Fin 3 → ℝ))
      (hΓ : Γ ∈ octahedronCellSimplices) (hΓu : ∀ x ∈ Γ, ∑ i : Fin 3, x i * u i ≤ 0)
      {a b c d : Fin 6} (hT_eq : T = {a, b, c, d})
      (ha : 0 ≤ ∑ i : Fin 3, octahedronVert a i * u i)
      (hb : 0 ≤ ∑ i : Fin 3, octahedronVert b i * u i)
      (hc : 0 ≤ ∑ i : Fin 3, octahedronVert c i * u i)
      (hd : 0 ≤ ∑ i : Fin 3, octahedronVert d i * u i) :
      ∃ (v : Fin 3 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ octahedronCell, ∑ i, x i * v i ≤ α) ∧
        (∀ y ∈ supportHull (T.image octahedronVert), α ≤ ∑ i, y i * v i) := by
    rw [hT_eq, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton]
    exact ⟨u, 0, hu, fun x hx ↦ hΓu x (mem_iInter₂.mp hx Γ hΓ),
      supportHull_quad_subset_dot_ge ha hb hc hd⟩
  have hD_x0 :
      ∀ x ∈ octahedronTri 1 2 3 5, ∑ i : Fin 3, x i * (![1, 0, 0] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
  have hD_y0 :
      ∀ x ∈ octahedronTri 0 1 2 5, ∑ i : Fin 3, x i * (![0, -1, 0] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
  have hD_z0 :
      ∀ x ∈ octahedronTri 0 1 2 5, ∑ i : Fin 3, x i * (![0, 0, 1] : Fin 3 → ℝ) i ≤ 0 :=
    supportHull_quad_subset_dot_le
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert])
      (by simp [Fin.sum_univ_three, octahedronVert]; norm_num)
  have hv_x : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv_y : (![0, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hv_z : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 2
  have hplanar (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
      (hbd : b ≠ d) (hcd : c ≠ d) (hT_eq : T = {a, b, c, d})
      (heq : octahedronVert a + octahedronVert b = octahedronVert c + octahedronVert d) :
      False := by
    rw [hT_eq, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton] at hVaff
    exact not_affineIndependent_quad_of_eq_sum
      (octahedronVert_injective.ne hab) (octahedronVert_injective.ne hac)
      (octahedronVert_injective.ne had) (octahedronVert_injective.ne hbc)
      (octahedronVert_injective.ne hbd) (octahedronVert_injective.ne hcd) heq hVaff
  simp only [octFin6Quads, Finset.mem_insert, Finset.mem_singleton] at hTmem
  rcases hTmem with hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT
  · exact absurd (hplanar 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hT (by ext i; fin_cases i <;> simp [octahedronVert])) False.elim
  · refine hsep_axis ![0, 0, 1] hv_z (octahedronTri 0 1 2 5)
      (by simp [octahedronCellSimplices_def]) hD_z0 hT ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_three, octahedronVert]
    norm_num
  · exact absurd (by rw [hT]; simp [octahedronCellSimplices_def, octahedronTri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · refine hsep_axis ![0, 0, 1] hv_z (octahedronTri 0 1 2 5)
      (by simp [octahedronCellSimplices_def]) hD_z0 hT ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_three, octahedronVert]
    norm_num
  · refine hsep_axis ![0, -1, 0] hv_y (octahedronTri 0 1 2 5)
      (by simp [octahedronCellSimplices_def]) hD_y0 hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, octahedronVert]
  · exact absurd (hplanar 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hT (by ext i; fin_cases i <;> simp [octahedronVert])) False.elim
  · refine hsep_axis ![1, 0, 0] hv_x (octahedronTri 1 2 3 5)
      (by simp [octahedronCellSimplices_def]) hD_x0 hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, octahedronVert]
  · refine hsep_axis ![1, 0, 0] hv_x (octahedronTri 1 2 3 5)
      (by simp [octahedronCellSimplices_def]) hD_x0 hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, octahedronVert]
  · refine hsep_axis ![1, 0, 0] hv_x (octahedronTri 1 2 3 5)
      (by simp [octahedronCellSimplices_def]) hD_x0 hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, octahedronVert]
  · refine hsep_axis ![1, 0, 0] hv_x (octahedronTri 1 2 3 5)
      (by simp [octahedronCellSimplices_def]) hD_x0 hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, octahedronVert]
  · refine hsep_axis ![0, 0, 1] hv_z (octahedronTri 0 1 2 5)
      (by simp [octahedronCellSimplices_def]) hD_z0 hT ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_three, octahedronVert]
    norm_num
  · exact absurd (by rw [hT]; simp [octahedronCellSimplices_def, octahedronTri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · exact absurd (by rw [hT]; simp [octahedronCellSimplices_def, octahedronTri,
      Finset.image_insert, Finset.image_singleton]) hnot
  · refine hsep_axis ![0, -1, 0] hv_y (octahedronTri 0 1 2 5)
      (by simp [octahedronCellSimplices_def]) hD_y0 hT ?_ ?_ ?_ ?_ <;>
      · simp [Fin.sum_univ_three, octahedronVert]
  · exact absurd (hplanar 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hT (by ext i; fin_cases i <;> simp [octahedronVert])) False.elim

/-- **Figure 3.3 (nonseparability)**: `(octahedronPosSupport,
octahedronNegSupport)` is nonseparable, under standard Lean axioms. -/
theorem isNonseparable_octahedron :
    IsNonseparable octahedronPosSupport octahedronNegSupport := by
  have hnot {p : Fin 3 → ℝ} (hlt : 11 * |p 0| + 11 * |p 1| + 10 * |p 2| < 22) :
      p ∉ octahedronPosSupport := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_octahedronPosSupport_iff.mp h
    rw [← hi] at hlt
    fin_cases i <;> simp [octahedronVert] at hlt <;> norm_num at hlt
  refine isNonseparable_iff.mpr ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_,
    octahedronCell, octahedronCell_mem_topRegularCells.1, fun b hb ↦ ?_⟩
  · simp only [octahedronNegSupport_def, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> exact hnot (by norm_num)
  · simp only [octahedronNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl <;> exact supportHull_octahedronPosSupport_iff.mpr (by norm_num)
  · simp only [octahedronNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (octahedronNegPt_in_interior 0) Δ hΔ)
    · exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (octahedronNegPt_in_interior 1) Δ hΔ)

private noncomputable def octantNormal (b₀ b₁ b₂ : Bool) : Fin 3 → ℝ :=
  ![if b₀ then 11 else -11, if b₁ then 11 else -11, if b₂ then 10 else -10]

private noncomputable def octahedronFacet (b₀ b₁ b₂ : Bool) : Set (Fin 3 → ℝ) :=
  {x ∈ supportHull octahedronPosSupport | ∑ i : Fin 3, x i * octantNormal b₀ b₁ b₂ i = 22}

private lemma octahedronVert_mem_octahedronFacet (b₀ b₁ b₂ : Bool) (i : Fin 6) :
    octahedronVert i ∈ octahedronFacet b₀ b₁ b₂ ↔
      (i = (if b₀ then 0 else 1) ∨ i = (if b₁ then 2 else 3) ∨ i = (if b₂ then 4 else 5)) := by
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hor ↦ ⟨subset_supportHull _ (mem_octahedronPosSupport_iff.mpr
    ⟨i, rfl⟩), ?_⟩⟩
  · by_contra hnot
    fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp only [octantNormal, octahedronVert, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] at heq <;>
      norm_num at heq <;>
      exact hnot (by decide)
  · rcases hor with rfl | rfl | rfl <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp [Fin.sum_univ_three, octantNormal, octahedronVert] <;> norm_num

private lemma isFacet_octahedronFacet (b₀ b₁ b₂ : Bool) :
    Convex.IsFacet (supportHull octahedronPosSupport) (octahedronFacet b₀ b₁ b₂) := by
  set P := supportHull octahedronPosSupport
  set F := octahedronFacet b₀ b₁ b₂
  have hPpoly := isPolytope_supportHull octahedronPosSupport
  have hPdim : Convex.affineDim P = 3 := by
    rw [← supportDim_def]; exact supportDim_octahedronPosSupport
  have hle22 : ∀ x ∈ P, ∑ i : Fin 3, x i * octantNormal b₀ b₁ b₂ i ≤ 22 := by
    intro x hx
    have h1 := supportHull_octahedronPosSupport_iff.mp hx
    have ha (r s : ℝ) (hs : |s| = 11) : r * s ≤ 11 * |r| := by
      have := le_abs_self (r * s); rw [abs_mul, hs] at this; linarith
    have hb (r s : ℝ) (hs : |s| = 10) : r * s ≤ 10 * |r| := by
      have := le_abs_self (r * s); rw [abs_mul, hs] at this; linarith
    have hs0 : |octantNormal b₀ b₁ b₂ 0| = 11 := by
      cases b₀ <;> simp [octantNormal]
    have hs1 : |octantNormal b₀ b₁ b₂ 1| = 11 := by
      cases b₁ <;> simp [octantNormal]
    have hs2 : |octantNormal b₀ b₁ b₂ 2| = 10 := by
      cases b₂ <;> simp [octantNormal]
    rw [Fin.sum_univ_three]
    linarith [ha (x 0) (octantNormal b₀ b₁ b₂ 0) hs0,
      ha (x 1) (octantNormal b₀ b₁ b₂ 1) hs1,
      hb (x 2) (octantNormal b₀ b₁ b₂ 2) hs2]
  have hF_inter : F = P ∩ affineHyperplane (-octantNormal b₀ b₁ b₂) 22 := by
    ext x
    simp only [F, octahedronFacet, Set.mem_inter_iff, mem_affineHyperplane_iff, Set.mem_ofPred_eq,
      Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hFface : Convex.IsFace P F := by
    rw [hF_inter]
    exact isFace_inter_affineHyperplane fun x hx ↦ mem_posHalfspace_iff.mpr (by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      linarith [hle22 x hx])
  let j₀ : Fin 6 := if b₀ then 0 else 1
  let j₁ : Fin 6 := if b₁ then 2 else 3
  let j₂ : Fin 6 := if b₂ then 4 else 5
  let j_opp : Fin 6 := if b₀ then 1 else 0
  have hj₀F : octahedronVert j₀ ∈ F :=
    (octahedronVert_mem_octahedronFacet b₀ b₁ b₂ j₀).mpr (Or.inl rfl)
  have hj₁F : octahedronVert j₁ ∈ F :=
    (octahedronVert_mem_octahedronFacet b₀ b₁ b₂ j₁).mpr (Or.inr (Or.inl rfl))
  have hj₂F : octahedronVert j₂ ∈ F :=
    (octahedronVert_mem_octahedronFacet b₀ b₁ b₂ j₂).mpr (Or.inr (Or.inr rfl))
  have hFne_P : F ≠ P := fun heq ↦ by
    have hm : octahedronVert j_opp ∈ F := heq ▸ subset_supportHull _
      (mem_octahedronPosSupport_iff.mpr ⟨j_opp, rfl⟩)
    have hmem := (octahedronVert_mem_octahedronFacet b₀ b₁ b₂ j_opp).mp hm
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [j_opp] at hmem
  have hFlt : Convex.affineDim F < 3 := by
    have hlt := Convex.affineDim_lt_of_isFace_ne hPpoly.convex hFface ⟨_, hj₀F⟩ hFne_P
    dsimp [P] at hPdim; omega
  let S : Finset (Fin 3 → ℝ) := {octahedronVert j₀, octahedronVert j₁, octahedronVert j₂}
  have h01 : j₀ ≠ j₁ := by cases b₀ <;> cases b₁ <;> decide
  have h02 : j₀ ≠ j₂ := by cases b₀ <;> cases b₂ <;> decide
  have h12 : j₁ ≠ j₂ := by cases b₁ <;> cases b₂ <;> decide
  have hv01 : octahedronVert j₀ ≠ octahedronVert j₁ := octahedronVert_injective.ne h01
  have hv02 : octahedronVert j₀ ≠ octahedronVert j₂ := octahedronVert_injective.ne h02
  have hv12 : octahedronVert j₁ ≠ octahedronVert j₂ := octahedronVert_injective.ne h12
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv02]),
      Finset.card_insert_of_notMem (by simp [hv12]), Finset.card_singleton]
  have hSaff : AffineIndependent ℝ (Subtype.val : ↥S → (Fin 3 → ℝ)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_comb z
    rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
    have heq_s : ∑ x : ↥S, w x = w ⟨octahedronVert j₀, by simp [S]⟩ +
        w ⟨octahedronVert j₁, by simp [S]⟩ + w ⟨octahedronVert j₂, by simp [S]⟩ := by
      let g : (Fin 3 → ℝ) → ℝ := fun y ↦ if hy : y ∈ S then w ⟨y, hy⟩ else 0
      have h1 : ∑ x : ↥S, w x = ∑ y ∈ S, g y := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun x _ ↦ by simp only [g, x.2, ↓reduceDIte]
      rw [h1, Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_insert (by simp [hv12]),
        Finset.sum_singleton]
      simp only [g, S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceDIte]
      abel
    have heq_c : ∑ x : ↥S, w x • x.1 =
        w ⟨octahedronVert j₀, by simp [S]⟩ • octahedronVert j₀ +
        w ⟨octahedronVert j₁, by simp [S]⟩ • octahedronVert j₁ +
        w ⟨octahedronVert j₂, by simp [S]⟩ • octahedronVert j₂ := by
      let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ if hy : y ∈ S then w ⟨y, hy⟩ • y else 0
      have h1 : ∑ x : ↥S, w x • x.1 = ∑ y ∈ S, g y := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun x _ ↦ by simp only [g, x.2, ↓reduceDIte]
      rw [h1, Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_insert (by simp [hv12]),
        Finset.sum_singleton]
      simp only [g, S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceDIte]
      abel
    have hw_s := heq_s.symm.trans hw_sum
    have hw_c := heq_c.symm.trans hw_comb
    set w₀ := w ⟨octahedronVert j₀, by simp [S]⟩
    set w₁ := w ⟨octahedronVert j₁, by simp [S]⟩
    set w₂ := w ⟨octahedronVert j₂, by simp [S]⟩
    have hc0 := congrFun hw_c 0; have hc1 := congrFun hw_c 1; have hc2 := congrFun hw_c 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0 hc1 hc2
    cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp [j₀, j₁, j₂, octahedronVert] at hc0 hc1 hc2 <;>
      · have hw0 : w₀ = 0 := by linarith
        have hw1 : w₁ = 0 := by linarith
        have hw2 : w₂ = 0 := by linarith
        rcases z with ⟨y, hy⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
  have hSdim : Convex.affineDim (S : Set (Fin 3 → ℝ)) = 2 := by
    rw [Convex.affineDim_def, ← Subtype.range_coe (s := (S : Set (Fin 3 → ℝ)))]
    exact hSaff.finrank_vectorSpan (n := 2) (by simp [hScard])
  have hSsubF : (S : Set (Fin 3 → ℝ)) ⊆ F := fun y hy ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hj₀F
    · exact hj₁F
    · exact hj₂F
  have hFge : 2 ≤ Convex.affineDim F := hSdim ▸ Convex.affineDim_mono hSsubF
  exact Convex.isFacet_iff.mpr ⟨hFface, ⟨_, hj₀F⟩, hFne_P, by omega⟩

private lemma octahedronFacet_injective :
    Function.Injective (fun b : Bool × Bool × Bool ↦ octahedronFacet b.1 b.2.1 b.2.2) := by
  rintro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ heq
  dsimp only at heq
  have h0 : a₀ = b₀ := by
    have hm : octahedronVert (if a₀ then 0 else 1) ∈ octahedronFacet b₀ b₁ b₂ :=
      heq ▸ (octahedronVert_mem_octahedronFacet a₀ a₁ a₂ _).mpr (Or.inl rfl)
    rw [octahedronVert_mem_octahedronFacet] at hm
    cases a₀ <;> cases b₀ <;> first | rfl | (cases b₁ <;> cases b₂ <;> simp at hm)
  have h1 : a₁ = b₁ := by
    have hm : octahedronVert (if a₁ then 2 else 3) ∈ octahedronFacet b₀ b₁ b₂ :=
      heq ▸ (octahedronVert_mem_octahedronFacet a₀ a₁ a₂ _).mpr (Or.inr (Or.inl rfl))
    rw [octahedronVert_mem_octahedronFacet] at hm
    cases a₁ <;> cases b₁ <;> first | rfl | (cases b₀ <;> cases b₂ <;> simp at hm)
  have h2 : a₂ = b₂ := by
    have hm : octahedronVert (if a₂ then 4 else 5) ∈ octahedronFacet b₀ b₁ b₂ :=
      heq ▸ (octahedronVert_mem_octahedronFacet a₀ a₁ a₂ _).mpr (Or.inr (Or.inr rfl))
    rw [octahedronVert_mem_octahedronFacet] at hm
    cases a₂ <;> cases b₂ <;> first | rfl | (cases b₀ <;> cases b₁ <;> simp at hm)
  simp [h0, h1, h2]

/-- **Figure 3.3 vertex facet count (`main.tex:1621`)**: every
extreme vertex of the octahedron `supportHull octahedronPosSupport` lies in at least `4` facets,
under standard Lean axioms. -/
theorem octahedron_vertex_facets_ge_four :
    ∀ v ∈ (supportHull octahedronPosSupport).extremePoints ℝ,
      4 ≤ {F : Set (Fin 3 → ℝ) |
        Convex.IsFacet (supportHull octahedronPosSupport) F ∧ v ∈ F}.ncard := by
  classical
  intro v hv
  obtain ⟨i, rfl⟩ := mem_octahedronPosSupport_iff.mp
    (extremePoints_convexHull_subset (supportHull_def octahedronPosSupport ▸ hv))
  have hfin : {F : Set (Fin 3 → ℝ) |
      Convex.IsFacet (supportHull octahedronPosSupport) F ∧ octahedronVert i ∈ F}.Finite :=
    (isPolytope_supportHull octahedronPosSupport).finite_faces.subset fun _ h ↦ h.1.1
  let B : Finset (Bool × Bool × Bool) := Finset.univ.filter
    fun b : Bool × Bool × Bool ↦ octahedronVert i ∈ octahedronFacet b.1 b.2.1 b.2.2
  have hB_card : B.card = 4 := by
    have hB_eq : B = Finset.univ.filter fun b : Bool × Bool × Bool ↦
        (i = (if b.1 then 0 else 1) ∨ i = (if b.2.1 then 2 else 3) ∨
          i = (if b.2.2 then 4 else 5)) := by
      ext b; simp [B, octahedronVert_mem_octahedronFacet]
    rw [hB_eq]; fin_cases i <;> decide
  let S : Finset (Set (Fin 3 → ℝ)) := B.image fun b ↦ octahedronFacet b.1 b.2.1 b.2.2
  have hScard : S.card = 4 :=
    (Finset.card_image_of_injective B octahedronFacet_injective).trans hB_card
  have hSsub : (S : Set (Set (Fin 3 → ℝ))) ⊆ {F : Set (Fin 3 → ℝ) |
      Convex.IsFacet (supportHull octahedronPosSupport) F ∧ octahedronVert i ∈ F} := by
    intro F hF
    obtain ⟨⟨b₀, b₁, b₂⟩, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact ⟨isFacet_octahedronFacet b₀ b₁ b₂, (Finset.mem_filter.mp hb).2⟩
  simpa [Set.ncard_coe_finset S, hScard] using Set.ncard_le_ncard hSsub hfin

/-- **Figure 3.3 (`main.tex:1495, 1621`)**: the octahedron
`supportHull octahedronPosSupport` has no simple vertex (and in particular is not a simple
polytope), under standard Lean axioms. -/
theorem octahedron_no_simple_vertex :
    (∀ v ∈ (supportHull octahedronPosSupport).extremePoints ℝ,
      {F : Set (Fin 3 → ℝ) | Convex.IsFacet (supportHull octahedronPosSupport) F ∧ v ∈ F}.ncard ≠
        Module.finrank ℝ (vectorSpan ℝ (supportHull octahedronPosSupport))) ∧
      ¬ Convex.IsSimplePolytope (supportHull octahedronPosSupport) := by
  have hrank : Module.finrank ℝ (vectorSpan ℝ (supportHull octahedronPosSupport)) = 3 := by
    rw [← Convex.affineDim_def, ← supportDim_def]; exact supportDim_octahedronPosSupport
  have hne : ∀ v ∈ (supportHull octahedronPosSupport).extremePoints ℝ,
      {F : Set (Fin 3 → ℝ) | Convex.IsFacet (supportHull octahedronPosSupport) F ∧ v ∈ F}.ncard ≠
        Module.finrank ℝ (vectorSpan ℝ (supportHull octahedronPosSupport)) := fun v hv heq ↦ by
    have h4 := octahedron_vertex_facets_ge_four v hv; omega
  refine ⟨hne, fun hsimple ↦ ?_⟩
  have h0_ext : octahedronVert 0 ∈ (supportHull octahedronPosSupport).extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨subset_supportHull _ (mem_octahedronPosSupport_iff.mpr ⟨0, rfl⟩),
      fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hx0 := congrFun hcomb 0
    simp only [octahedronVert, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at hx0
    have hxp : |x 0| ≤ 2 := by
      have := supportHull_octahedronPosSupport_iff.mp hx
      linarith [abs_nonneg (x 1), abs_nonneg (x 2)]
    have hyp : |y 0| ≤ 2 := by
      have := supportHull_octahedronPosSupport_iff.mp hy
      linarith [abs_nonneg (y 1), abs_nonneg (y 2)]
    have hx_le : x 0 ≤ 2 := (le_abs_self _).trans hxp
    have hy_le : y 0 ≤ 2 := (le_abs_self _).trans hyp
    have hx_eq2 : x 0 = 2 := by nlinarith
    have hy_eq2 : y 0 = 2 := by nlinarith
    have hxi : x = ![2, 0, 0] := by
      have hxs := supportHull_octahedronPosSupport_iff.mp hx
      rw [hx_eq2, abs_of_pos (by norm_num)] at hxs
      have h1 : x 1 = 0 := abs_eq_zero.mp (by
        linarith [abs_nonneg (x 1), abs_nonneg (x 2)])
      have h2 : x 2 = 0 := abs_eq_zero.mp (by
        linarith [abs_nonneg (x 1), abs_nonneg (x 2)])
      ext k; fin_cases k <;> simp [hx_eq2, h1, h2]
    have hyi : y = ![2, 0, 0] := by
      have hys := supportHull_octahedronPosSupport_iff.mp hy
      rw [hy_eq2, abs_of_pos (by norm_num)] at hys
      have h1 : y 1 = 0 := abs_eq_zero.mp (by
        linarith [abs_nonneg (y 1), abs_nonneg (y 2)])
      have h2 : y 2 = 0 := abs_eq_zero.mp (by
        linarith [abs_nonneg (y 1), abs_nonneg (y 2)])
      ext k; fin_cases k <;> simp [hy_eq2, h1, h2]
    exact ⟨hxi, hyi⟩
  exact hne _ h0_ext ((Convex.isSimplePolytope_iff.mp hsimple).2 _ h0_ext)

end OctahedronFig33

end Papers.arxiv_2512_07373
