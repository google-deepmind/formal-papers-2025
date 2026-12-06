module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Filomena Di Tommaso,
   Ilde Ferrara, "The univariate multinode Shepard method for the Caputo fractional derivatives:
   from Approximation to the solution of Bagley-Torvik equation", arXiv:2508.08067,
   https://arxiv.org/abs/2508.08067v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2508_08067.MultinodeBasis

/-!
# Univariate Node Sets and Multinode Coverings on `[0, 1]`

This module builds on `Papers.arxiv_2508_08067.MultinodeBasis` to formalize the three concrete
families of univariate interpolation node sets and associated `MultinodeCovering` constructions on
`[0, 1]`, together with benchmark configurations and an index-formula erratum witness, in Lean with
standard axioms:

1. **Mixed Equispaced-Chebyshev coverings (`coarseStep`, `coarseNode`, `mixedECSubnode`,
   `mixedECCovering`, `mixedECBenchmarkCovering`)**: coarse equispaced partitions of `[0, 1]` into
   `n_e - 1` subintervals refined by affine-rescaled cosine/Chebyshev–Lobatto points of degree `d`,
   gluing into `d * (n_e - 1) + 1` strictly increasing global nodes covered by `n_e - 1` stencils
   overlapping at single shared coarse nodes.
2. **Equispaced sliding-window coverings (`equispacedNode`, `equispacedStencilCount`,
   `equispacedCovering`) and literal-formula erratum (`literalEquispacedIndexSet`)**: uniform nodes
   on `[0, 1]` covered by `s` sliding windows of size `d + 1` with interior overlap `q + 1` and a
   backward-adjusted final window `{x_{n-d-1}, ..., x_{n-1}}`, general interior and final-window
   overlap cardinality formulas, concrete benchmark verifications, and counterexamples to the
   displayed interior index range.
3. **Mixed Equispaced-Mock-Chebyshev coverings (`chebyshevLobattoUnit`, `fineSubgridNode`,
   `MockChebyshevSelector`, `mixedEMCCovering`, `canonicalMockChebyshevSelector`,
   `mixedEMCBenchmarkCovering`)**: fine uniform candidate subgrids of `n_s + 2` points per coarse
   subinterval, endpoint-preserving strictly increasing mock-Chebyshev selectors, a canonical
   sequential greedy nearest-grid selector for all `1 ≤ d ≤ n_s + 1`, and concrete verification
   where every selected index coincides with the unconstrained global closest grid point
   `round (11 * chebyshevLobattoUnit 6 r)`.

## Main declarations

* `Papers.arxiv_2508_08067.coarseStep`, `Papers.arxiv_2508_08067.coarseNode`,
  `Papers.arxiv_2508_08067.mixedECSubnode`, `Papers.arxiv_2508_08067.mixedECCovering`,
  `Papers.arxiv_2508_08067.mixedECBenchmarkCovering`.
* `Papers.arxiv_2508_08067.equispacedNode`,
  `Papers.arxiv_2508_08067.equispacedStencilCount`,
  `Papers.arxiv_2508_08067.equispacedCovering`,
  `Papers.arxiv_2508_08067.literalEquispacedIndexSet`.
* `Papers.arxiv_2508_08067.chebyshevLobattoUnit`,
  `Papers.arxiv_2508_08067.fineSubgridNode`,
  `Papers.arxiv_2508_08067.MockChebyshevSelector`,
  `Papers.arxiv_2508_08067.mixedEMCCovering`,
  `Papers.arxiv_2508_08067.canonicalMockChebyshevSelector`,
  `Papers.arxiv_2508_08067.mixedEMCBenchmarkCovering`.

## Source correspondence

`paper.tex`, Section 5 (`\label{sec:nodes}`, lines 638–718) and
Section 6.1 (`\label{sec:numerical_experiments}`, line 734):
* Section 5.1 — Mixed Equispaced-Chebyshev nodes: `coarseStep`, `coarseNode`, `mixedECSubnode`,
  `mixedECCovering`, `mixedECCovering_stencilNodes`, `card_mixedECCovering_stencilSet_inter_succ`,
  `mixedECBenchmarkCovering`, `mixedECBenchmark_overlap_castSucc_succ`.
* Section 5.2 & Section 6.1 — Equispaced nodes and sliding-window covering: `equispacedNode`,
  `equispacedStencilCount`, `equispacedCovering`,
  `card_equispacedCovering_stencilSet_inter_of_lt`,
  `card_equispacedCovering_stencilSet_inter_last`, `equispacedBenchmark40_7_0`,
  `equispacedBenchmark40_7_1`, `equispacedStencilCount_mul_add_one`,
  `equispacedCovering_mul_add_one_stencil`.
* Section 5.3 — Mixed Equispaced-Mock-Chebyshev nodes:
  `chebyshevLobattoUnit`, `fineSubgridNode`, `MockChebyshevSelector`, `mixedEMCSubnode`,
  `mixedEMCCovering`, `canonicalMockChebyshevSelector`, `standardMixedEMCCovering`,
  `mixedEMCBenchmarkCovering`, `mixedEMCBenchmarkSelector_idx_eq_round`,
  `mixedEMCBenchmarkSelector_global_closest`.

## Formalization Notes

* Section 5.2 (displayed formula for $F_k$, line 676): writes
  $F_k = \{x_{(k-1)(d+1-q)}, \dots, x_{k(d+1)-(k-1)q}\}$ for $k = 2, \dots, s - 1$, which has
  cardinality $d + 2$ rather than $d + 1$ (`card_literalEquispacedIndexSet`) and for $n = 40$,
  $d = 7$, $q = 1$ gives $|F_2| = 9 \ne 8$ (`card_literalEquispacedIndexSet_7_1_2`) and includes
  index $43 > 40$ at $k = 6$ (`mem_literalEquispacedIndexSet_7_1_6_out_of_range`). The sliding
  window starting at 0-based index $k(d - q)$ (1-based $k(d - q) + 1$) with $q + 1$ shared nodes is
  formalized in `equispacedCovering`.
-/

public section

open Set Function

namespace Papers.arxiv_2508_08067

/-! ### 1. Coarse Partition, Subinterval Gluing, and Mixed Equispaced-Chebyshev Coverings -/

/-- Uniform step size $h = 1 / (n_e - 1)$ of the coarse partition of `[0, 1]` into `n_e - 1`
subintervals. -/
@[expose] noncomputable def coarseStep (n_e : ℕ) : ℝ :=
  1 / ((n_e - 1 : ℕ) : ℝ)

/-- Unfolding equation for `coarseStep`. -/
theorem coarseStep_def (n_e : ℕ) : coarseStep n_e = 1 / ((n_e - 1 : ℕ) : ℝ) := rfl

/-- When `2 ≤ n_e`, the coarse step size `coarseStep n_e` is strictly positive. -/
theorem coarseStep_pos {n_e : ℕ} (hne : 2 ≤ n_e) : 0 < coarseStep n_e := by
  rw [coarseStep]
  have hpos : (0 : ℝ) < ((n_e - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n_e - 1 by omega)
  exact one_div_pos.mpr hpos

/-- Coarse equispaced node $x_i = i \cdot h$ on `[0, 1]` for `i : Fin n_e`. -/
@[expose] noncomputable def coarseNode (n_e : ℕ) (i : Fin n_e) : ℝ :=
  (i.1 : ℝ) * coarseStep n_e

/-- Unfolding equation for `coarseNode`. -/
theorem coarseNode_def (n_e : ℕ) (i : Fin n_e) :
    coarseNode n_e i = (i.1 : ℝ) * coarseStep n_e := rfl

/-- The initial coarse node `x_0` equals `0`. -/
theorem coarseNode_zero {n_e : ℕ} (hne : 1 ≤ n_e) : coarseNode n_e ⟨0, hne⟩ = 0 := by
  simp [coarseNode]

/-- When `2 ≤ n_e`, the final coarse node `x_{n_e - 1}` equals `1`. -/
theorem coarseNode_last {n_e : ℕ} (hne : 2 ≤ n_e) :
    coarseNode n_e ⟨n_e - 1, by omega⟩ = 1 := by
  rw [coarseNode, coarseStep]
  have hne0 : ((n_e - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n_e - 1 ≠ 0 by omega)
  exact mul_one_div_cancel hne0

/-- Consecutive coarse nodes differ by `coarseStep n_e`. -/
theorem coarseNode_succ_sub {n_e : ℕ} (i : Fin (n_e - 1)) :
    coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩ = coarseStep n_e := by
  simp only [coarseNode, Nat.cast_add, Nat.cast_one]
  ring

/-- For any subinterval index `i : Fin (n_e - 1)`, the subinterval length is strictly positive. -/
theorem coarseNode_sub_pos {n_e : ℕ} (i : Fin (n_e - 1)) :
    0 < coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩ := by
  rw [coarseNode_succ_sub]
  exact coarseStep_pos (by have := i.2; omega)

/-- When `2 ≤ n_e`, the coarse node sequence `coarseNode n_e` is strictly increasing. -/
theorem strictMono_coarseNode {n_e : ℕ} (hne : 2 ≤ n_e) : StrictMono (coarseNode n_e) := by
  intro i j hij
  rw [coarseNode, coarseNode]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (coarseStep_pos hne)

/-- When `2 ≤ n_e`, every coarse node lies in `[0, 1]`. -/
theorem coarseNode_mem_Icc {n_e : ℕ} (hne : 2 ≤ n_e) (i : Fin n_e) :
    coarseNode n_e i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← coarseNode_zero (show 1 ≤ n_e by omega)]
    exact (strictMono_coarseNode hne).monotone (by change 0 ≤ i.1; omega)
  · rw [← coarseNode_last hne]
    exact (strictMono_coarseNode hne).monotone (by change i.1 ≤ n_e - 1; have := i.2; omega)

/-! #### Private Helpers for Stencil Interval Intersections and Subinterval Gluing -/

private lemma strictMono_fin_of_lt_succ {N : ℕ} {α : Type*} [Preorder α] {f : Fin N → α}
    (h : ∀ m : ℕ, (hm : m + 1 < N) → f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩) : StrictMono f := by
  have hstep : ∀ k m : ℕ, (hm : m + k + 1 < N) → f ⟨m, by omega⟩ < f ⟨m + k + 1, hm⟩ := by
    intro k
    induction k with
    | zero => intro m hm; simpa using h m hm
    | succ k ih =>
      intro m hm
      exact (ih m (by omega)).trans (h (m + k + 1) (by omega))
  intro a b hab
  have hlt : a.1 < b.1 := hab
  have hgap : b.1 = a.1 + (b.1 - a.1 - 1) + 1 := by omega
  have hb : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, hgap ▸ b.2⟩ := Fin.ext hgap
  rw [hb]
  exact hstep (b.1 - a.1 - 1) a.1 (hgap ▸ b.2)

private lemma mem_stencilSet_offset_iff {n s d : ℕ} (C : MultinodeCovering n s (d + 1))
    {k : Fin s} {a : ℕ} (ha : ∀ r : Fin (d + 1), (C.stencil k r).1 = a + r.1) (i : Fin n) :
    i ∈ C.stencilSet k ↔ a ≤ i.1 ∧ i.1 ≤ a + d := by
  rw [C.mem_stencilSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl⟩; rw [ha r]; omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨i.1 - a, by omega⟩, Fin.ext ?_⟩
    rw [ha]; dsimp; omega

private lemma card_stencilSet_inter_of_offset {n s d : ℕ} (C : MultinodeCovering n s (d + 1))
    {k₁ k₂ : Fin s} {a b : ℕ} (ha : ∀ r : Fin (d + 1), (C.stencil k₁ r).1 = a + r.1)
    (hb : ∀ r : Fin (d + 1), (C.stencil k₂ r).1 = b + r.1)
    (hab : a ≤ b) (had : a + d < n) :
    (C.stencilSet k₁ ∩ C.stencilSet k₂).card = a + d + 1 - b := by
  have himg : (C.stencilSet k₁ ∩ C.stencilSet k₂).image Fin.val = Finset.Icc b (a + d) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_inter, mem_stencilSet_offset_iff C ha,
      mem_stencilSet_offset_iff C hb, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨_, hi₂⟩, ⟨hi₃, _⟩⟩, rfl⟩; exact ⟨hi₃, hi₂⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨m, by omega⟩, ⟨⟨by dsimp; omega, hhi⟩, ⟨hlo, by dsimp; omega⟩⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]

private lemma div_lt_pred_of_lt_mul {m d n_e : ℕ} (hd : 1 ≤ d) (hm : m < d * (n_e - 1)) :
    m / d < n_e - 1 :=
  (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)

private noncomputable def gluedSubintervalNodes (n_e d : ℕ)
    (sub : Fin (n_e - 1) → Fin (d + 1) → ℝ) (hd : 1 ≤ d)
    (m : Fin (d * (n_e - 1) + 1)) : ℝ :=
  if hm : m.1 < d * (n_e - 1) then
    sub ⟨m.1 / d, div_lt_pred_of_lt_mul hd hm⟩
      ⟨m.1 % d, lt_trans (Nat.mod_lt m.1 (by omega)) (Nat.lt_succ_self d)⟩
  else
    1

private lemma gluedSubintervalNodes_stencil {n_e d : ℕ}
    (sub : Fin (n_e - 1) → Fin (d + 1) → ℝ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (hzero : ∀ i : Fin (n_e - 1), sub i ⟨0, Nat.zero_lt_succ d⟩ = coarseNode n_e ⟨i.1, by omega⟩)
    (hlast : ∀ i : Fin (n_e - 1), sub i (Fin.last d) = coarseNode n_e ⟨i.1 + 1, by omega⟩)
    (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    gluedSubintervalNodes n_e d sub hd
      ⟨i.1 * d + r.1, by
        have hi : i.1 + 1 ≤ n_e - 1 := i.2
        have := Nat.mul_le_mul_right d hi
        nlinarith [r.2]⟩ = sub i r := by
  unfold gluedSubintervalNodes
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ r.2) with hrd | hrd
  · have hm : i.1 * d + r.1 < d * (n_e - 1) := by
      have hi : i.1 + 1 ≤ n_e - 1 := i.2
      have := Nat.mul_le_mul_right d hi
      nlinarith
    simp only [hm, ↓reduceDIte]
    have hdiv : (i.1 * d + r.1) / d = i.1 := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrd, add_zero]
    have hmod : (i.1 * d + r.1) % d = r.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrd]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  · have hr_eq : r = Fin.last d := Fin.ext hrd
    conv_rhs => rw [hr_eq]
    rcases lt_or_eq_of_le (show i.1 + 1 ≤ n_e - 1 from i.2) with hi | hi
    · have hm : i.1 * d + r.1 < d * (n_e - 1) := by
        rw [hrd]
        have : (i.1 + 1) * d < (n_e - 1) * d := Nat.mul_lt_mul_of_pos_right hi (by omega)
        nlinarith
      simp only [hm, ↓reduceDIte]
      have hval : i.1 * d + r.1 = d * (i.1 + 1) := by rw [hrd]; ring
      have hdiv : (i.1 * d + r.1) / d = i.1 + 1 := by
        rw [hval, Nat.mul_div_right _ (by omega)]
      have hmod : (i.1 * d + r.1) % d = 0 := by
        rw [hval, Nat.mul_mod_right]
      have hi_eq : (⟨(i.1 * d + r.1) / d, div_lt_pred_of_lt_mul hd hm⟩ : Fin (n_e - 1)) =
          ⟨i.1 + 1, hi⟩ := Fin.ext hdiv
      have hr0_eq : (⟨(i.1 * d + r.1) % d,
          lt_trans (Nat.mod_lt _ (by omega)) (Nat.lt_succ_self d)⟩ : Fin (d + 1)) =
          ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hmod
      rw [hi_eq, hr0_eq, hzero ⟨i.1 + 1, hi⟩, hlast i]
    · have hm : ¬ i.1 * d + r.1 < d * (n_e - 1) := by
        rw [hrd]
        have : (i.1 + 1) * d = (n_e - 1) * d := by rw [hi]
        nlinarith
      simp only [hm, ↓reduceDIte, hlast i]
      have hlast_eq : (⟨i.1 + 1, by omega⟩ : Fin n_e) = ⟨n_e - 1, by omega⟩ := Fin.ext hi
      rw [hlast_eq, coarseNode_last hne]

private noncomputable def gluedSubintervalCovering (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sub : Fin (n_e - 1) → Fin (d + 1) → ℝ)
    (hzero : ∀ i : Fin (n_e - 1), sub i ⟨0, Nat.zero_lt_succ d⟩ = coarseNode n_e ⟨i.1, by omega⟩)
    (hlast : ∀ i : Fin (n_e - 1), sub i (Fin.last d) = coarseNode n_e ⟨i.1 + 1, by omega⟩)
    (hmono : ∀ i : Fin (n_e - 1), StrictMono (sub i)) :
    MultinodeCovering (d * (n_e - 1) + 1) (n_e - 1) (d + 1) where
  nodes := gluedSubintervalNodes n_e d sub hd
  strictMono_nodes := by
    refine strictMono_fin_of_lt_succ fun m hm ↦ ?_
    have hlt : m < d * (n_e - 1) := by omega
    have hq_lt : m / d < n_e - 1 := div_lt_pred_of_lt_mul hd hlt
    have hrm : m % d < d := Nat.mod_lt m (by omega)
    have hm_eq : m = (m / d) * d + m % d := by have := Nat.div_add_mod m d; nlinarith
    have hm1_eq : m + 1 = (m / d) * d + (m % d + 1) := by omega
    let i : Fin (n_e - 1) := ⟨m / d, hq_lt⟩
    let r₀ : Fin (d + 1) := ⟨m % d, by omega⟩
    let r₁ : Fin (d + 1) := ⟨m % d + 1, by omega⟩
    have h0 : (⟨m, by omega⟩ : Fin (d * (n_e - 1) + 1)) =
        ⟨i.1 * d + r₀.1, by dsimp [i, r₀]; omega⟩ := Fin.ext hm_eq
    have h1 : (⟨m + 1, hm⟩ : Fin (d * (n_e - 1) + 1)) =
        ⟨i.1 * d + r₁.1, by dsimp [i, r₁]; omega⟩ := Fin.ext hm1_eq
    rw [h0, h1, gluedSubintervalNodes_stencil sub hne hd hzero hlast i r₀,
      gluedSubintervalNodes_stencil sub hne hd hzero hlast i r₁]
    exact hmono i (show r₀ < r₁ from Nat.lt_succ_self (m % d))
  stencil i r :=
    ⟨i.1 * d + r.1, by
      have hi : i.1 + 1 ≤ n_e - 1 := i.2
      have := Nat.mul_le_mul_right d hi
      nlinarith [r.2]⟩
  strictMono_stencil := by
    intro i r₁ r₂ hr
    change i.1 * d + r₁.1 < i.1 * d + r₂.1
    have : r₁.1 < r₂.1 := hr
    omega
  covered := by
    intro m
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.2) with hm | hm
    · refine ⟨⟨m.1 / d, div_lt_pred_of_lt_mul hd hm⟩,
        ⟨m.1 % d, lt_trans (Nat.mod_lt m.1 (by omega)) (Nat.lt_succ_self d)⟩, Fin.ext ?_⟩
      dsimp
      have := Nat.div_add_mod m.1 d
      nlinarith
    · refine ⟨⟨n_e - 2, by omega⟩, ⟨d, Nat.lt_succ_self d⟩, Fin.ext ?_⟩
      dsimp
      have : (n_e - 2 + 1) * d = (n_e - 1) * d := by congr 1; omega
      nlinarith

private lemma strictAnti_cos_pi_div {d : ℕ} (hd : 1 ≤ d) {r₁ r₂ : Fin (d + 1)} (hr : r₁ < r₂) :
    Real.cos ((r₂.1 : ℝ) * Real.pi / (d : ℝ)) < Real.cos ((r₁.1 : ℝ) * Real.pi / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hmem : ∀ r : Fin (d + 1), (r.1 : ℝ) * Real.pi / (d : ℝ) ∈ Icc 0 Real.pi := fun r ↦ by
    refine ⟨by positivity, (div_le_iff₀ hd_pos).mpr ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ r.2) Real.pi_pos.le
  refine Real.strictAntiOn_cos (hmem r₁) (hmem r₂) ?_
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hr) Real.pi_pos) hd_pos

/-! #### Section 5.1 Declarations: Mixed Equispaced-Chebyshev Set of Nodes -/

/-- Affine-rescaled cosine/Chebyshev–Lobatto subnode
$x_{i, r} = x_i + (-\cos(r \pi / d) + 1)(x_{i+1} - x_i) / 2$ on the `i`-th coarse subinterval
`[x_i, x_{i+1}]` for `r : Fin (d + 1)`. -/
@[expose] noncomputable def mixedECSubnode (n_e d : ℕ) (i : Fin (n_e - 1))
    (r : Fin (d + 1)) : ℝ :=
  coarseNode n_e ⟨i.1, by omega⟩ +
    (-Real.cos ((r.1 : ℝ) * Real.pi / (d : ℝ)) + 1) *
      (coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩) / 2

/-- Unfolding equation for `mixedECSubnode`. -/
theorem mixedECSubnode_def (n_e d : ℕ) (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    mixedECSubnode n_e d i r =
      coarseNode n_e ⟨i.1, by omega⟩ +
        (-Real.cos ((r.1 : ℝ) * Real.pi / (d : ℝ)) + 1) *
          (coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩) / 2 := rfl

/-- At `r = 0`, `mixedECSubnode n_e d i` equals the left coarse endpoint `x_i`. -/
theorem mixedECSubnode_zero (n_e d : ℕ) (i : Fin (n_e - 1)) :
    mixedECSubnode n_e d i ⟨0, Nat.zero_lt_succ d⟩ = coarseNode n_e ⟨i.1, by omega⟩ := by
  simp [mixedECSubnode]

/-- At `r = Fin.last d` (`r.1 = d`), `mixedECSubnode n_e d i` equals the right coarse endpoint
`x_{i+1}` whenever `1 ≤ d`. -/
theorem mixedECSubnode_last {n_e d : ℕ} (hd : 1 ≤ d) (i : Fin (n_e - 1)) :
    mixedECSubnode n_e d i (Fin.last d) = coarseNode n_e ⟨i.1 + 1, by omega⟩ := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpi : (d : ℝ) * Real.pi / (d : ℝ) = Real.pi := mul_div_cancel_left₀ Real.pi hd0
  rw [mixedECSubnode, Fin.val_last, hpi, Real.cos_pi]
  ring

/-- Every local subnode `mixedECSubnode n_e d i r` (in particular for interior indices
`1 ≤ r.1 ≤ d - 1`) evaluates to the affine-mapped Chebyshev formula with `coarseStep n_e`. -/
theorem mixedECSubnode_interior (n_e d : ℕ) (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    mixedECSubnode n_e d i r =
      coarseNode n_e ⟨i.1, by omega⟩ +
        (-Real.cos ((r.1 : ℝ) * Real.pi / (d : ℝ)) + 1) * (coarseStep n_e / 2) := by
  rw [mixedECSubnode, coarseNode_succ_sub, mul_div_assoc]

/-- When `1 ≤ d`, the subnode map `mixedECSubnode n_e d i` is strictly increasing on `Fin (d + 1)`.
-/
theorem strictMono_mixedECSubnode {n_e d : ℕ} (hd : 1 ≤ d) (i : Fin (n_e - 1)) :
    StrictMono (mixedECSubnode n_e d i) := by
  intro r₁ r₂ hr
  have hcos := strictAnti_cos_pi_div hd hr
  have hmul := mul_lt_mul_of_pos_right (show -Real.cos ((r₁.1 : ℝ) * Real.pi / (d : ℝ)) + 1 <
      -Real.cos ((r₂.1 : ℝ) * Real.pi / (d : ℝ)) + 1 by linarith) (coarseNode_sub_pos i)
  rw [mixedECSubnode, mixedECSubnode]
  linarith

/-- Every subnode `mixedECSubnode n_e d i r` lies in its coarse subinterval `[x_i, x_{i+1}]`. -/
theorem mixedECSubnode_mem_Icc {n_e d : ℕ} (hd : 1 ≤ d) (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    mixedECSubnode n_e d i r ∈
      Icc (coarseNode n_e ⟨i.1, by omega⟩) (coarseNode n_e ⟨i.1 + 1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · rw [← mixedECSubnode_zero n_e d i]
    exact (strictMono_mixedECSubnode hd i).monotone (by change 0 ≤ r.1; omega)
  · rw [← mixedECSubnode_last hd i]
    exact (strictMono_mixedECSubnode hd i).monotone (by change r.1 ≤ d; have := r.2; omega)

/-- Mixed Equispaced-Chebyshev `MultinodeCovering` of `d * (n_e - 1) + 1` global nodes on `[0, 1]`
by `n_e - 1` stencils of `d + 1` nodes each, for `2 ≤ n_e` and `1 ≤ d`. -/
noncomputable def mixedECCovering (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    MultinodeCovering (d * (n_e - 1) + 1) (n_e - 1) (d + 1) :=
  gluedSubintervalCovering n_e d hne hd (mixedECSubnode n_e d)
    (mixedECSubnode_zero n_e d) (mixedECSubnode_last hd) (strictMono_mixedECSubnode hd)

/-- Stencil index map of `mixedECCovering`: stencil `i` selects global indices `i * d + r`. -/
@[simp, grind =]
theorem mixedECCovering_stencil (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    (mixedECCovering n_e d hne hd).stencil i r =
      ⟨i.1 * d + r.1, by
        have hi : i.1 + 1 ≤ n_e - 1 := i.2
        have := Nat.mul_le_mul_right d hi
        nlinarith [r.2]⟩ := by rfl

/-- For `m.1 < d * (n_e - 1)`, the global node of `mixedECCovering` is given by Euclidean division
by `d` into subinterval `m / d` and local index `m % d`. -/
theorem mixedECCovering_nodes_of_lt (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    {m : Fin (d * (n_e - 1) + 1)} (hm : m.1 < d * (n_e - 1)) :
    (mixedECCovering n_e d hne hd).nodes m =
      mixedECSubnode n_e d
        ⟨m.1 / d, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)⟩
        ⟨m.1 % d, lt_trans (Nat.mod_lt m.1 (by omega)) (Nat.lt_succ_self d)⟩ := by
  change gluedSubintervalNodes n_e d (mixedECSubnode n_e d) hd m = _
  simp [gluedSubintervalNodes, hm]

/-- Local stencil nodes of `mixedECCovering` evaluate directly to `mixedECSubnode n_e d i r`. -/
@[simp, grind =]
theorem mixedECCovering_stencilNodes (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    (mixedECCovering n_e d hne hd).stencilNodes i r = mixedECSubnode n_e d i r :=
  gluedSubintervalNodes_stencil (mixedECSubnode n_e d) hne hd
    (mixedECSubnode_zero n_e d) (mixedECSubnode_last hd) i r

/-- The initial global node of `mixedECCovering` is `0`. -/
theorem mixedECCovering_nodes_zero (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    (mixedECCovering n_e d hne hd).nodes ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  have hst : (⟨0, Nat.zero_lt_succ _⟩ : Fin (d * (n_e - 1) + 1)) =
      (mixedECCovering n_e d hne hd).stencil ⟨0, by omega⟩ ⟨0, Nat.zero_lt_succ d⟩ := by
    ext; simp
  rw [hst, ← MultinodeCovering.stencilNodes_def, mixedECCovering_stencilNodes,
    mixedECSubnode_zero, coarseNode_zero (by omega)]

/-- The final global node of `mixedECCovering` at index `d * (n_e - 1)` is `1`. -/
theorem mixedECCovering_nodes_last (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    (mixedECCovering n_e d hne hd).nodes ⟨d * (n_e - 1), Nat.lt_succ_self _⟩ = 1 := by
  change gluedSubintervalNodes n_e d (mixedECSubnode n_e d) hd _ = 1
  simp [gluedSubintervalNodes]

/-- Every global node of `mixedECCovering` lies in `[0, 1]`. -/
theorem mixedECCovering_nodes_mem_Icc (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (m : Fin (d * (n_e - 1) + 1)) :
    (mixedECCovering n_e d hne hd).nodes m ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← mixedECCovering_nodes_zero n_e d hne hd]
    exact (mixedECCovering n_e d hne hd).strictMono_nodes.monotone (by change 0 ≤ m.1; omega)
  · rw [← mixedECCovering_nodes_last n_e d hne hd]
    exact (mixedECCovering n_e d hne hd).strictMono_nodes.monotone
      (by change m.1 ≤ d * (n_e - 1); have := m.2; omega)

/-- Consecutive stencils `k` and `k + 1` of `mixedECCovering` overlap in exact cardinality `1`
(the shared coarse endpoint at global index `(k + 1) * d`). -/
theorem card_mixedECCovering_stencilSet_inter_succ (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    {k : ℕ} (hk : k + 1 < n_e - 1) :
    ((mixedECCovering n_e d hne hd).stencilSet ⟨k, by omega⟩ ∩
      (mixedECCovering n_e d hne hd).stencilSet ⟨k + 1, hk⟩).card = 1 := by
  have hcard := card_stencilSet_inter_of_offset (mixedECCovering n_e d hne hd)
    (k₁ := ⟨k, by omega⟩) (k₂ := ⟨k + 1, hk⟩) (a := k * d) (b := (k + 1) * d)
    (fun r ↦ rfl) (fun r ↦ rfl) (Nat.mul_le_mul_right d (Nat.le_succ k))
    (by
      have hle : (k + 1) * d ≤ (n_e - 1) * d := Nat.mul_le_mul_right d (by omega)
      nlinarith)
  rw [hcard]
  have : (k + 1) * d = k * d + d := by ring
  omega

/-- Concrete mixed Equispaced-Chebyshev benchmark covering for `n_e = 6` and `d = 5`, yielding
`26` global nodes across `5` stencils of `6` nodes each. -/
noncomputable def mixedECBenchmarkCovering : MultinodeCovering 26 5 6 :=
  mixedECCovering 6 5 (by decide) (by decide)

/-- The benchmark `mixedECBenchmarkCovering` (`n_e = 6, d = 5`) generates a real node set `X` of
exact cardinality `26 = 5 * (6 - 1) + 1`. -/
theorem mixedECBenchmark_nodeCount :
    (Finset.univ.image mixedECBenchmarkCovering.nodes).card = 26 ∧ 5 * (6 - 1) + 1 = 26 := by
  refine ⟨?_, rfl⟩
  rw [Finset.card_image_of_injective _ mixedECBenchmarkCovering.injective_nodes, Finset.card_fin]

/-- Each of the `5` stencils in `mixedECBenchmarkCovering` contains `6` nodes. -/
theorem mixedECBenchmark_card_stencilSet (k : Fin 5) :
    (mixedECBenchmarkCovering.stencilSet k).card = 6 :=
  mixedECBenchmarkCovering.card_stencilSet k

/-- Consecutive stencils `k.castSucc` and `k.succ` in `mixedECBenchmarkCovering` overlap in `1`
shared coarse node. -/
theorem mixedECBenchmark_overlap_castSucc_succ (k : Fin 4) :
    (mixedECBenchmarkCovering.stencilSet k.castSucc ∩
      mixedECBenchmarkCovering.stencilSet k.succ).card = 1 :=
  card_mixedECCovering_stencilSet_inter_succ 6 5 (by decide) (by decide) (Nat.succ_lt_succ k.2)

/-- Consecutive stencils `k` and `k + 1` (for `k.1 + 1 < 5`) in `mixedECBenchmarkCovering` overlap
in `1` shared coarse node. -/
theorem mixedECBenchmark_overlap_add_one (k : Fin 5) (hk : k.1 + 1 < 5) :
    (mixedECBenchmarkCovering.stencilSet k ∩
      mixedECBenchmarkCovering.stencilSet (k + 1)).card = 1 := by
  have hk1 : k + 1 = ⟨k.1 + 1, hk⟩ := by ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
  rw [hk1]
  exact card_mixedECCovering_stencilSet_inter_succ 6 5 (by decide) (by decide) hk

/-! ### 2. Equispaced Nodes, Sliding-Window Covering, Benchmarks, and Index-Range Erratum -/

/-- Uniformly spaced node $x_i = i / (n - 1)$ on `[0, 1]` for `i : Fin n`. -/
@[expose] noncomputable def equispacedNode (n : ℕ) (i : Fin n) : ℝ :=
  (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ)

/-- Unfolding equation for `equispacedNode`. -/
theorem equispacedNode_def (n : ℕ) (i : Fin n) :
    equispacedNode n i = (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ) := rfl

/-- `coarseNode n` agrees pointwise with `equispacedNode n`. -/
theorem coarseNode_eq_equispacedNode (n : ℕ) (i : Fin n) :
    coarseNode n i = equispacedNode n i := by
  rw [coarseNode, coarseStep, equispacedNode, mul_one_div]

/-- The initial equispaced node `x_0` equals `0`. -/
theorem equispacedNode_zero {n : ℕ} (hn : 1 ≤ n) : equispacedNode n ⟨0, hn⟩ = 0 := by
  simp [equispacedNode]

/-- When `2 ≤ n`, the final equispaced node `x_{n - 1}` equals `1`. -/
theorem equispacedNode_last {n : ℕ} (hn : 2 ≤ n) :
    equispacedNode n ⟨n - 1, by omega⟩ = 1 := by
  rw [← coarseNode_eq_equispacedNode]
  exact coarseNode_last hn

/-- When `2 ≤ n`, the equispaced node map `equispacedNode n` is strictly increasing. -/
theorem strictMono_equispacedNode {n : ℕ} (hn : 2 ≤ n) : StrictMono (equispacedNode n) := by
  simpa [funext (coarseNode_eq_equispacedNode n)] using strictMono_coarseNode hn

/-- When `2 ≤ n`, every equispaced node lies in `[0, 1]`. -/
theorem equispacedNode_mem_Icc {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    equispacedNode n i ∈ Icc (0 : ℝ) 1 := by
  rw [← coarseNode_eq_equispacedNode]
  exact coarseNode_mem_Icc hn i

/-- Number of sliding-window stencils of size `d + 1` with interior step `d - q` covering `n`
nodes: `⌈(n - (d + 1)) / (d - q)⌉ + 1`. -/
@[expose] def equispacedStencilCount (n d q : ℕ) : ℕ :=
  (n - (d + 1) + (d - q) - 1) / (d - q) + 1

/-- Unfolding equation for `equispacedStencilCount`. -/
theorem equispacedStencilCount_def (n d q : ℕ) :
    equispacedStencilCount n d q = (n - (d + 1) + (d - q) - 1) / (d - q) + 1 := rfl

/-- `equispacedStencilCount n d q` is always at least `1`. -/
theorem equispacedStencilCount_pos (n d q : ℕ) : 1 ≤ equispacedStencilCount n d q :=
  Nat.le_add_left 1 _

/-- When `n = d + 1` and `q < d`, there is a single covering stencil (`s = 1`). -/
theorem equispacedStencilCount_self {d q : ℕ} (hq : q < d) :
    equispacedStencilCount (d + 1) d q = 1 := by
  rw [equispacedStencilCount, Nat.sub_self, zero_add, Nat.div_eq_of_lt (by omega)]

/-- When `d + 1 < n` and `q < d`, there are at least two covering stencils (`2 ≤ s`). -/
theorem two_le_equispacedStencilCount {n d q : ℕ} (hq : q < d) (hn : d + 1 < n) :
    2 ≤ equispacedStencilCount n d q := by
  rw [equispacedStencilCount]
  have hge : d - q ≤ n - (d + 1) + (d - q) - 1 := by omega
  have hdiv : 1 ≤ (n - (d + 1) + (d - q) - 1) / (d - q) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hge)
  exact Nat.add_le_add_right hdiv 1

private lemma equispaced_interior_offset_lt {n d q k : ℕ} (hq : q < d) (hn : d + 1 ≤ n)
    (hk : k + 1 < equispacedStencilCount n d q) :
    k * (d - q) < n - (d + 1) := by
  rw [equispacedStencilCount] at hk
  have hle : k + 1 ≤ (n - (d + 1) + (d - q) - 1) / (d - q) := Nat.le_of_lt_succ hk
  have hmul : (k + 1) * (d - q) ≤ n - (d + 1) + (d - q) - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).mp hle
  have hexp : (k + 1) * (d - q) = k * (d - q) + (d - q) := by ring
  omega

private lemma equispaced_rem_le_pred_count_mul {n d q : ℕ} (hq : q < d) :
    n - (d + 1) ≤ (equispacedStencilCount n d q - 1) * (d - q) := by
  rw [equispacedStencilCount, Nat.add_sub_cancel]
  set a := n - (d + 1) + (d - q) - 1
  have hdiv := Nat.div_add_mod a (d - q)
  have hmod : a % (d - q) < d - q := Nat.mod_lt a (by omega)
  have hmul : (d - q) * (a / (d - q)) = a / (d - q) * (d - q) := mul_comm _ _
  omega

/-- Sliding-window `MultinodeCovering` of `n` equispaced nodes on `[0, 1]` by
`equispacedStencilCount n d q` stencils of `d + 1` nodes, advancing by `d - q` on interior windows
(so consecutive interior stencils overlap in `q + 1` nodes) and ending with the backward-adjusted
final window `{n - (d + 1), ..., n - 1}`. -/
noncomputable def equispacedCovering (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d) (hn : d + 1 ≤ n) :
    MultinodeCovering n (equispacedStencilCount n d q) (d + 1) where
  nodes := equispacedNode n
  strictMono_nodes := by
    exact strictMono_equispacedNode ((Nat.succ_le_succ hd).trans hn)
  stencil k r :=
    if hk : k.1 + 1 < equispacedStencilCount n d q then
      ⟨k.1 * (d - q) + r.1, by
        have hlt := equispaced_interior_offset_lt hq hn hk
        omega⟩
    else
      ⟨n - (d + 1) + r.1, by omega⟩
  strictMono_stencil := by
    intro k r₁ r₂ hr
    have hlt : r₁.1 < r₂.1 := hr
    dsimp
    split_ifs <;> { simp only [Fin.lt_def]; omega }
  covered := by
    intro i
    rcases le_or_gt (n - (d + 1)) i.1 with hi | hi
    · have hpos := equispacedStencilCount_pos n d q
      refine ⟨⟨equispacedStencilCount n d q - 1, by omega⟩,
        ⟨i.1 - (n - (d + 1)), by have := i.2; omega⟩, ?_⟩
      ext
      have hnot : ¬ (equispacedStencilCount n d q - 1 + 1 < equispacedStencilCount n d q) := by
        omega
      simp only [Fin.val_mk, hnot, ↓reduceDIte]
      omega
    · have hrem := equispaced_rem_le_pred_count_mul (n := n) hq
      have hilt : i.1 < (equispacedStencilCount n d q - 1) * (d - q) := lt_of_lt_of_le hi hrem
      have hkdiv : i.1 / (d - q) < equispacedStencilCount n d q - 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hilt
      have hklt : i.1 / (d - q) + 1 < equispacedStencilCount n d q :=
        Nat.add_lt_of_lt_sub hkdiv
      refine ⟨⟨i.1 / (d - q), lt_trans hkdiv (Nat.sub_lt (equispacedStencilCount_pos n d q)
          Nat.one_pos)⟩,
        ⟨i.1 % (d - q), lt_of_lt_of_le (Nat.mod_lt i.1 (by omega)) (by omega)⟩, ?_⟩
      ext
      simp only [Fin.val_mk, hklt, ↓reduceDIte]
      have hdiv := Nat.div_add_mod i.1 (d - q)
      nlinarith

/-- Global nodes of `equispacedCovering` equal `equispacedNode n`. -/
@[simp, grind =]
theorem equispacedCovering_nodes (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d) (hn : d + 1 ≤ n) :
    (equispacedCovering n d q hd hq hn).nodes = equispacedNode n := by rfl

/-- On every interior stencil `k.1 + 1 < equispacedStencilCount n d q`, `equispacedCovering`
selects indices `k.1 * (d - q) + r.1`. -/
theorem equispacedCovering_stencil_of_lt (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d) (hn : d + 1 ≤ n)
    {k : Fin (equispacedStencilCount n d q)} (hk : k.1 + 1 < equispacedStencilCount n d q)
    (r : Fin (d + 1)) :
    (equispacedCovering n d q hd hq hn).stencil k r =
      ⟨k.1 * (d - q) + r.1, by
        have hlt := equispaced_interior_offset_lt hq hn hk
        omega⟩ := by
  change (if hk' : k.1 + 1 < equispacedStencilCount n d q then _ else _) = _
  simp only [hk, ↓reduceDIte]

/-- On the final stencil `k.1 + 1 = equispacedStencilCount n d q`, `equispacedCovering` selects the
backward-adjusted indices `n - (d + 1) + r.1`. -/
theorem equispacedCovering_stencil_last (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d) (hn : d + 1 ≤ n)
    {k : Fin (equispacedStencilCount n d q)} (hk : k.1 + 1 = equispacedStencilCount n d q)
    (r : Fin (d + 1)) :
    (equispacedCovering n d q hd hq hn).stencil k r = ⟨n - (d + 1) + r.1, by omega⟩ := by
  change (if hk' : k.1 + 1 < equispacedStencilCount n d q then _ else _) = _
  have hnot : ¬ k.1 + 1 < equispacedStencilCount n d q := by omega
  simp only [hnot, ↓reduceDIte]

/-- The first stencil (`k = 0`) of `equispacedCovering` always selects `{0, ..., d}`. -/
theorem equispacedCovering_stencil_zero (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d) (hn : d + 1 ≤ n)
    (r : Fin (d + 1)) :
    (equispacedCovering n d q hd hq hn).stencil
      ⟨0, equispacedStencilCount_pos n d q⟩ r = ⟨r.1, by omega⟩ := by
  rcases eq_or_lt_of_le hn with rfl | hn'
  · rw [equispacedCovering_stencil_last (d + 1) d q hd hq le_rfl]
    · ext; simp
    · simp [equispacedStencilCount_self hq]
  · rw [equispacedCovering_stencil_of_lt n d q hd hq hn]
    · ext; simp
    · have := two_le_equispacedStencilCount hq hn'; dsimp; omega

/-- Any two consecutive interior stencils `k` and `k + 1` (with `k + 2 < s`) of
`equispacedCovering` overlap in exact cardinality `q + 1`. -/
theorem card_equispacedCovering_stencilSet_inter_of_lt (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d)
    (hn : d + 1 ≤ n) {k : ℕ} (hk : k + 2 < equispacedStencilCount n d q) :
    ((equispacedCovering n d q hd hq hn).stencilSet ⟨k, by omega⟩ ∩
      (equispacedCovering n d q hd hq hn).stencilSet ⟨k + 1, by omega⟩).card = q + 1 := by
  have hk₁ : k + 1 < equispacedStencilCount n d q := by omega
  have hk₂ : (k + 1) + 1 < equispacedStencilCount n d q := by omega
  have hlt₁ := equispaced_interior_offset_lt hq hn hk₁
  have hcard := card_stencilSet_inter_of_offset (equispacedCovering n d q hd hq hn)
    (k₁ := ⟨k, by omega⟩) (k₂ := ⟨k + 1, by omega⟩)
    (a := k * (d - q)) (b := (k + 1) * (d - q))
    (fun r ↦ by rw [equispacedCovering_stencil_of_lt n d q hd hq hn hk₁ r])
    (fun r ↦ by rw [equispacedCovering_stencil_of_lt n d q hd hq hn hk₂ r])
    (Nat.mul_le_mul_right (d - q) (Nat.le_succ k)) (by omega)
  rw [hcard]
  have : (k + 1) * (d - q) = k * (d - q) + (d - q) := by ring
  omega

/-- When `d + 1 < n`, the penultimate stencil `s - 2` and the final stencil `s - 1` of
`equispacedCovering` overlap in exact cardinality `(s - 2) * (d - q) + d + 1 - (n - (d + 1))`. -/
theorem card_equispacedCovering_stencilSet_inter_last (n d q : ℕ) (hd : 1 ≤ d) (hq : q < d)
    (hn : d + 1 < n) :
    ((equispacedCovering n d q hd hq hn.le).stencilSet
        ⟨equispacedStencilCount n d q - 2, by
          have := two_le_equispacedStencilCount hq hn; omega⟩ ∩
      (equispacedCovering n d q hd hq hn.le).stencilSet
        ⟨equispacedStencilCount n d q - 1, by
          have := two_le_equispacedStencilCount hq hn; omega⟩).card =
      (equispacedStencilCount n d q - 2) * (d - q) + d + 1 - (n - (d + 1)) := by
  have hs2 : 2 ≤ equispacedStencilCount n d q := two_le_equispacedStencilCount hq hn
  have hk₁ : equispacedStencilCount n d q - 2 + 1 < equispacedStencilCount n d q := by omega
  have hk₂ : equispacedStencilCount n d q - 1 + 1 = equispacedStencilCount n d q := by omega
  have hlt₁ := equispaced_interior_offset_lt hq hn.le hk₁
  exact card_stencilSet_inter_of_offset (equispacedCovering n d q hd hq hn.le)
    (k₁ := ⟨equispacedStencilCount n d q - 2, by omega⟩)
    (k₂ := ⟨equispacedStencilCount n d q - 1, by omega⟩)
    (a := (equispacedStencilCount n d q - 2) * (d - q)) (b := n - (d + 1))
    (fun r ↦ by rw [equispacedCovering_stencil_of_lt n d q hd hq hn.le hk₁ r])
    (fun r ↦ by rw [equispacedCovering_stencil_last n d q hd hq hn.le hk₂ r])
    hlt₁.le (by omega)

/-! #### Equispaced Benchmark Configurations (`n = 40, d = 7, q = 0/1` and `n = (n_e - 1) d + 1`) -/

/-- For `n = 40, d = 7, q = 0`, the sliding-window covering has `6` stencils. -/
theorem equispacedStencilCount_40_7_0 : equispacedStencilCount 40 7 0 = 6 := rfl

/-- Concrete equispaced benchmark covering for `n = 40, d = 7, q = 0` (`6` stencils of size `8`).
-/
noncomputable def equispacedBenchmark40_7_0 : MultinodeCovering 40 6 8 :=
  equispacedCovering 40 7 0 (by decide) (by decide) (by decide)

/-- Consecutive interior stencils `0..4` of `equispacedBenchmark40_7_0` overlap in `1` node. -/
theorem card_equispacedBenchmark40_7_0_inter_interior (k : Fin 4) :
    (equispacedBenchmark40_7_0.stencilSet ⟨k.1, by have := k.2; omega⟩ ∩
      equispacedBenchmark40_7_0.stencilSet ⟨k.1 + 1, by have := k.2; omega⟩).card = 1 :=
  card_equispacedCovering_stencilSet_inter_of_lt 40 7 0 (by decide) (by decide) (by decide)
    (by change k.1 + 2 < 6; have := k.2; omega)

/-- In `equispacedBenchmark40_7_0` (`n = 40, d = 7, q = 0`), the final stencil `5` overlaps stencil
`4` in exact cardinality `4`. -/
theorem card_equispacedBenchmark40_7_0_inter_last :
    (equispacedBenchmark40_7_0.stencilSet 4 ∩ equispacedBenchmark40_7_0.stencilSet 5).card = 4 :=
  card_equispacedCovering_stencilSet_inter_last 40 7 0 (by decide) (by decide) (by decide)

/-- For `n = 40, d = 7, q = 1`, the sliding-window covering has `7` stencils. -/
theorem equispacedStencilCount_40_7_1 : equispacedStencilCount 40 7 1 = 7 := rfl

/-- Concrete equispaced benchmark covering for `n = 40, d = 7, q = 1` (`7` stencils of size `8`).
-/
noncomputable def equispacedBenchmark40_7_1 : MultinodeCovering 40 7 8 :=
  equispacedCovering 40 7 1 (by decide) (by decide) (by decide)

/-- Consecutive interior stencils `0..5` of `equispacedBenchmark40_7_1` overlap in exact
cardinality `2`. -/
theorem card_equispacedBenchmark40_7_1_inter_interior (k : Fin 5) :
    (equispacedBenchmark40_7_1.stencilSet ⟨k.1, by have := k.2; omega⟩ ∩
      equispacedBenchmark40_7_1.stencilSet ⟨k.1 + 1, by have := k.2; omega⟩).card = 2 :=
  card_equispacedCovering_stencilSet_inter_of_lt 40 7 1 (by decide) (by decide) (by decide)
    (by change k.1 + 2 < 7; have := k.2; omega)

/-- In `equispacedBenchmark40_7_1` (`n = 40, d = 7, q = 1`), the final stencil `6` overlaps stencil
`5` in exact cardinality `6`. -/
theorem card_equispacedBenchmark40_7_1_inter_last :
    (equispacedBenchmark40_7_1.stencilSet 5 ∩ equispacedBenchmark40_7_1.stencilSet 6).card = 6 :=
  card_equispacedCovering_stencilSet_inter_last 40 7 1 (by decide) (by decide) (by decide)

/-- When `n = (n_e - 1) * d + 1` (`2 ≤ n_e`, `1 ≤ d`) and `q = 0`, the equispaced stencil count
equals `n_e - 1`. -/
theorem equispacedStencilCount_mul_add_one {n_e d : ℕ} (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    equispacedStencilCount ((n_e - 1) * d + 1) d 0 = n_e - 1 := by
  rw [equispacedStencilCount, Nat.sub_zero]
  have hsub : (n_e - 1) * d + 1 - (d + 1) + d - 1 = d * (n_e - 2) + (d - 1) := by
    have : (n_e - 1) * d = d * (n_e - 2) + d := by
      have h1 : n_e - 1 = (n_e - 2) + 1 := by omega
      rw [h1]; ring
    omega
  rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
  omega

/-- When `n = (n_e - 1) * d + 1` (`2 ≤ n_e`, `1 ≤ d`) and `q = 0`, every stencil `k` of
`equispacedCovering` (including the final stencil) is `r ↦ ⟨k.1 * d + r.1, ...⟩`. -/
theorem equispacedCovering_mul_add_one_stencil {n_e d : ℕ} (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (k : Fin (equispacedStencilCount ((n_e - 1) * d + 1) d 0)) (r : Fin (d + 1)) :
    (equispacedCovering ((n_e - 1) * d + 1) d 0 hd (by omega)
        (by have := Nat.mul_le_mul_right d (show 1 ≤ n_e - 1 by omega); omega)).stencil k r =
      ⟨k.1 * d + r.1, by
        have hklt : k.1 < n_e - 1 := by
          simpa [equispacedStencilCount_mul_add_one hne hd] using k.2
        have hle : (k.1 + 1) * d ≤ (n_e - 1) * d := Nat.mul_le_mul_right d hklt
        nlinarith [r.2]⟩ := by
  have hcnt := equispacedStencilCount_mul_add_one hne hd
  rcases lt_or_eq_of_le (show k.1 + 1 ≤ equispacedStencilCount ((n_e - 1) * d + 1) d 0 from k.2)
    with hk | hk
  · rw [equispacedCovering_stencil_of_lt _ d 0 hd (by omega) _ hk r]; ext; simp
  · rw [equispacedCovering_stencil_last _ d 0 hd (by omega) _ hk r]
    ext; dsimp
    have hk_val : k.1 = n_e - 2 := by omega
    rw [hk_val]
    have hexp : (n_e - 1) * d = (n_e - 2) * d + d := by
      have h1 : n_e - 1 = (n_e - 2) + 1 := by omega
      rw [h1]; ring
    omega

/-! #### Erratum Witnesses for the Literal 1-Based Interior Index Set -/

/-- Literal 1-based index interval $\{(k - 1)(d + 1 - q), \dots, k(d + 1) - (k - 1)q\}$ written in
the displayed interior stencil formula. -/
@[expose] def literalEquispacedIndexSet (d q k : ℕ) : Finset ℕ :=
  Finset.Icc ((k - 1) * (d + 1 - q)) (k * (d + 1) - (k - 1) * q)

/-- Unfolding equation for `literalEquispacedIndexSet`. -/
theorem literalEquispacedIndexSet_def (d q k : ℕ) :
    literalEquispacedIndexSet d q k =
      Finset.Icc ((k - 1) * (d + 1 - q)) (k * (d + 1) - (k - 1) * q) := rfl

/-- For all `q ≤ d` and `2 ≤ k`, `literalEquispacedIndexSet d q k` has cardinality `d + 2` rather
than the stencil size `d + 1`. -/
theorem card_literalEquispacedIndexSet {d q k : ℕ} (hq : q ≤ d) (hk : 2 ≤ k) :
    (literalEquispacedIndexSet d q k).card = d + 2 := by
  rw [literalEquispacedIndexSet, Nat.card_Icc]
  have hsub := Nat.mul_sub_left_distrib (k - 1) (d + 1) q
  have hq_le : (k - 1) * q ≤ (k - 1) * (d + 1) := Nat.mul_le_mul_left (k - 1) (by omega)
  have hk_eq : k * (d + 1) = (k - 1) * (d + 1) + (d + 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1]
    ring
  omega

/-- For all `1 ≤ d`, `q ≤ d`, and `2 ≤ k`, the cardinality of `literalEquispacedIndexSet d q k` is
at least `3` and strictly distinct from `d + 1`, whereas `Finset.Icc 1 (d + 1)` has cardinality
`d + 1`. -/
theorem card_literalEquispacedIndexSet_ne_and_first {d q k : ℕ} (hd : 1 ≤ d) (hq : q ≤ d)
    (hk : 2 ≤ k) :
    3 ≤ (literalEquispacedIndexSet d q k).card ∧
      (literalEquispacedIndexSet d q k).card ≠ d + 1 ∧
      (Finset.Icc 1 (d + 1)).card = d + 1 := by
  rw [card_literalEquispacedIndexSet hq hk, Nat.card_Icc]
  omega

/-- On the benchmark `n = 40, d = 7, q = 1` at `k = 2`, `literalEquispacedIndexSet 7 1 2` has
cardinality `9` (`≠ 8`). -/
theorem card_literalEquispacedIndexSet_7_1_2 :
    (literalEquispacedIndexSet 7 1 2).card = 9 ∧ (literalEquispacedIndexSet 7 1 2).card ≠ 8 := by
  decide

/-- On the benchmark `n = 40, d = 7, q = 1` (`s = 7`) at `k = 6` (`2 ≤ 6 ≤ s - 1`),
`literalEquispacedIndexSet 7 1 6` contains `43`, which exceeds `n = 40`. -/
theorem mem_literalEquispacedIndexSet_7_1_6_out_of_range :
    43 ∈ literalEquispacedIndexSet 7 1 6 ∧ 43 ∉ Finset.Icc 1 40 := by
  decide

/-! ### 3. Mixed Equispaced-Mock-Chebyshev Coverings and Canonical Greedy Selector -/

/-- Reference Chebyshev–Lobatto node $(-\cos(r \pi / d) + 1) / 2$ on `[0, 1]` for
`r : Fin (d + 1)`. -/
@[expose] noncomputable def chebyshevLobattoUnit (d : ℕ) (r : Fin (d + 1)) : ℝ :=
  (-Real.cos ((r.1 : ℝ) * Real.pi / (d : ℝ)) + 1) / 2

/-- Unfolding equation for `chebyshevLobattoUnit`. -/
theorem chebyshevLobattoUnit_def (d : ℕ) (r : Fin (d + 1)) :
    chebyshevLobattoUnit d r = (-Real.cos ((r.1 : ℝ) * Real.pi / (d : ℝ)) + 1) / 2 := rfl

/-- `mixedECSubnode` is the affine image of `chebyshevLobattoUnit` on `[x_i, x_{i+1}]`. -/
theorem mixedECSubnode_eq_affine_chebyshevLobattoUnit (n_e d : ℕ) (i : Fin (n_e - 1))
    (r : Fin (d + 1)) :
    mixedECSubnode n_e d i r =
      coarseNode n_e ⟨i.1, by omega⟩ +
        chebyshevLobattoUnit d r *
          (coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩) := by
  rw [mixedECSubnode, chebyshevLobattoUnit]
  ring

/-- At `r = 0`, `chebyshevLobattoUnit d` equals `0`. -/
theorem chebyshevLobattoUnit_zero (d : ℕ) :
    chebyshevLobattoUnit d ⟨0, Nat.zero_lt_succ d⟩ = 0 := by
  simp [chebyshevLobattoUnit]

/-- At `r = Fin.last d`, `chebyshevLobattoUnit d` equals `1` whenever `1 ≤ d`. -/
theorem chebyshevLobattoUnit_last {d : ℕ} (hd : 1 ≤ d) :
    chebyshevLobattoUnit d (Fin.last d) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpi : (d : ℝ) * Real.pi / (d : ℝ) = Real.pi := mul_div_cancel_left₀ Real.pi hd0
  rw [chebyshevLobattoUnit, Fin.val_last, hpi, Real.cos_pi]
  norm_num

/-- When `1 ≤ d`, `chebyshevLobattoUnit d` is strictly increasing on `Fin (d + 1)`. -/
theorem strictMono_chebyshevLobattoUnit {d : ℕ} (hd : 1 ≤ d) :
    StrictMono (chebyshevLobattoUnit d) := by
  intro r₁ r₂ hr
  have hcos := strictAnti_cos_pi_div hd hr
  rw [chebyshevLobattoUnit, chebyshevLobattoUnit]
  linarith

/-- When `1 ≤ d`, every `chebyshevLobattoUnit d r` lies in `[0, 1]`. -/
theorem chebyshevLobattoUnit_mem_Icc {d : ℕ} (hd : 1 ≤ d) (r : Fin (d + 1)) :
    chebyshevLobattoUnit d r ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← chebyshevLobattoUnit_zero d]
    exact (strictMono_chebyshevLobattoUnit hd).monotone (by change 0 ≤ r.1; omega)
  · rw [← chebyshevLobattoUnit_last hd]
    exact (strictMono_chebyshevLobattoUnit hd).monotone (by change r.1 ≤ d; have := r.2; omega)

/-- Fine uniform candidate grid of `n_s + 2` points (`0, ..., n_s + 1`) on the `i`-th coarse
subinterval `[x_i, x_{i+1}]`. -/
@[expose] noncomputable def fineSubgridNode (n_e n_s : ℕ) (i : Fin (n_e - 1))
    (m : Fin (n_s + 2)) : ℝ :=
  coarseNode n_e ⟨i.1, by omega⟩ +
    ((m.1 : ℝ) / ((n_s + 1 : ℕ) : ℝ)) *
      (coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩)

/-- Unfolding equation for `fineSubgridNode`. -/
theorem fineSubgridNode_def (n_e n_s : ℕ) (i : Fin (n_e - 1)) (m : Fin (n_s + 2)) :
    fineSubgridNode n_e n_s i m =
      coarseNode n_e ⟨i.1, by omega⟩ +
        ((m.1 : ℝ) / ((n_s + 1 : ℕ) : ℝ)) *
          (coarseNode n_e ⟨i.1 + 1, by omega⟩ - coarseNode n_e ⟨i.1, by omega⟩) := rfl

/-- At `m = 0`, `fineSubgridNode n_e n_s i` equals the left coarse endpoint `x_i`. -/
theorem fineSubgridNode_zero (n_e n_s : ℕ) (i : Fin (n_e - 1)) :
    fineSubgridNode n_e n_s i ⟨0, Nat.zero_lt_succ (n_s + 1)⟩ =
      coarseNode n_e ⟨i.1, by omega⟩ := by
  simp [fineSubgridNode]

/-- At `m = Fin.last (n_s + 1)` (`m.1 = n_s + 1`), `fineSubgridNode n_e n_s i` equals the right
coarse endpoint `x_{i+1}`. -/
theorem fineSubgridNode_last (n_e n_s : ℕ) (i : Fin (n_e - 1)) :
    fineSubgridNode n_e n_s i (Fin.last (n_s + 1)) = coarseNode n_e ⟨i.1 + 1, by omega⟩ := by
  have hns : ((n_s + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n_s
  rw [fineSubgridNode, Fin.val_last, div_self hns, one_mul, add_sub_cancel]

/-- The fine subgrid map `fineSubgridNode n_e n_s i` is strictly increasing on `Fin (n_s + 2)`. -/
theorem strictMono_fineSubgridNode (n_e n_s : ℕ) (i : Fin (n_e - 1)) :
    StrictMono (fineSubgridNode n_e n_s i) := by
  intro m₁ m₂ hm
  have hns : (0 : ℝ) < ((n_s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n_s
  have hdiv : (m₁.1 : ℝ) / ((n_s + 1 : ℕ) : ℝ) < (m₂.1 : ℝ) / ((n_s + 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hm) hns
  have hmul := mul_lt_mul_of_pos_right hdiv (coarseNode_sub_pos i)
  rw [fineSubgridNode, fineSubgridNode]
  linarith

/-- Every fine candidate point `fineSubgridNode n_e n_s i m` lies in `[x_i, x_{i+1}]`. -/
theorem fineSubgridNode_mem_Icc (n_e n_s : ℕ) (i : Fin (n_e - 1)) (m : Fin (n_s + 2)) :
    fineSubgridNode n_e n_s i m ∈
      Icc (coarseNode n_e ⟨i.1, by omega⟩) (coarseNode n_e ⟨i.1 + 1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · rw [← fineSubgridNode_zero n_e n_s i]
    exact (strictMono_fineSubgridNode n_e n_s i).monotone (by change 0 ≤ m.1; omega)
  · rw [← fineSubgridNode_last n_e n_s i]
    exact (strictMono_fineSubgridNode n_e n_s i).monotone
      (by change m.1 ≤ n_s + 1; have := m.2; omega)

/-- Endpoint-preserving strictly increasing selector of `d + 1` mock-Chebyshev grid indices from
the `n_s + 2` uniform candidate points `{0, ..., n_s + 1}`. -/
@[ext]
structure MockChebyshevSelector (d n_s : ℕ) where
  /-- Strictly increasing map from local stencil index `Fin (d + 1)` to fine-grid index
  `Fin (n_s + 2)`. -/
  idx : Fin (d + 1) → Fin (n_s + 2)
  /-- Strict monotonicity of the selected fine-grid indices. -/
  strictMono_idx : StrictMono idx
  /-- Preservation of the left subinterval endpoint (`idx 0 = 0`). -/
  idx_zero : idx ⟨0, Nat.zero_lt_succ d⟩ = ⟨0, Nat.zero_lt_succ (n_s + 1)⟩
  /-- Preservation of the right subinterval endpoint (`idx d = n_s + 1`). -/
  idx_last : idx ⟨d, Nat.lt_succ_self d⟩ = ⟨n_s + 1, Nat.lt_succ_self (n_s + 1)⟩

/-- Existence of a `MockChebyshevSelector d n_s` implies `d ≤ n_s + 1`. -/
theorem MockChebyshevSelector.le_succ {d n_s : ℕ} (sel : MockChebyshevSelector d n_s) :
    d ≤ n_s + 1 := by
  simpa using Fintype.card_le_of_injective sel.idx sel.strictMono_idx.injective

/-- Local mock-Chebyshev subnode on `[x_i, x_{i+1}]` determined by `sel : MockChebyshevSelector d
n_s`. -/
@[expose] noncomputable def mixedEMCSubnode (n_e d n_s : ℕ) (sel : MockChebyshevSelector d n_s)
    (i : Fin (n_e - 1)) (r : Fin (d + 1)) : ℝ :=
  fineSubgridNode n_e n_s i (sel.idx r)

/-- Unfolding equation for `mixedEMCSubnode`. -/
theorem mixedEMCSubnode_def (n_e d n_s : ℕ) (sel : MockChebyshevSelector d n_s)
    (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    mixedEMCSubnode n_e d n_s sel i r = fineSubgridNode n_e n_s i (sel.idx r) := rfl

/-- At `r = 0`, `mixedEMCSubnode` equals the left coarse endpoint `x_i`. -/
theorem mixedEMCSubnode_zero (n_e d n_s : ℕ) (sel : MockChebyshevSelector d n_s)
    (i : Fin (n_e - 1)) :
    mixedEMCSubnode n_e d n_s sel i ⟨0, Nat.zero_lt_succ d⟩ =
      coarseNode n_e ⟨i.1, by omega⟩ := by
  rw [mixedEMCSubnode, sel.idx_zero, fineSubgridNode_zero]

/-- At `r = Fin.last d`, `mixedEMCSubnode` equals the right coarse endpoint `x_{i+1}`. -/
theorem mixedEMCSubnode_last (n_e d n_s : ℕ) (sel : MockChebyshevSelector d n_s)
    (i : Fin (n_e - 1)) :
    mixedEMCSubnode n_e d n_s sel i (Fin.last d) = coarseNode n_e ⟨i.1 + 1, by omega⟩ := by
  rw [mixedEMCSubnode]
  change fineSubgridNode n_e n_s i (sel.idx ⟨d, Nat.lt_succ_self d⟩) = _
  rw [sel.idx_last]
  exact fineSubgridNode_last n_e n_s i

/-- `mixedEMCSubnode n_e d n_s sel i` is strictly increasing on `Fin (d + 1)`. -/
theorem strictMono_mixedEMCSubnode (n_e d n_s : ℕ) (sel : MockChebyshevSelector d n_s)
    (i : Fin (n_e - 1)) :
    StrictMono (mixedEMCSubnode n_e d n_s sel i) :=
  (strictMono_fineSubgridNode n_e n_s i).comp sel.strictMono_idx

/-- Mixed Equispaced-Mock-Chebyshev `MultinodeCovering` of `d * (n_e - 1) + 1` global nodes on
`[0, 1]` by `n_e - 1` stencils of `d + 1` nodes each, built from any
`sel : MockChebyshevSelector d n_s`. -/
noncomputable def mixedEMCCovering (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) :
    MultinodeCovering (d * (n_e - 1) + 1) (n_e - 1) (d + 1) :=
  gluedSubintervalCovering n_e d hne hd (mixedEMCSubnode n_e d n_s sel)
    (mixedEMCSubnode_zero n_e d n_s sel) (mixedEMCSubnode_last n_e d n_s sel)
    (strictMono_mixedEMCSubnode n_e d n_s sel)

/-- Stencil index map of `mixedEMCCovering`: stencil `i` selects global indices `i * d + r`. -/
@[simp, grind =]
theorem mixedEMCCovering_stencil (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    (mixedEMCCovering n_e d n_s hne hd sel).stencil i r =
      ⟨i.1 * d + r.1, by
        have hi : i.1 + 1 ≤ n_e - 1 := i.2
        have := Nat.mul_le_mul_right d hi
        nlinarith [r.2]⟩ := by rfl

/-- Local stencil nodes of `mixedEMCCovering` evaluate directly to `mixedEMCSubnode`. -/
@[simp, grind =]
theorem mixedEMCCovering_stencilNodes (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) (i : Fin (n_e - 1)) (r : Fin (d + 1)) :
    (mixedEMCCovering n_e d n_s hne hd sel).stencilNodes i r =
      mixedEMCSubnode n_e d n_s sel i r :=
  gluedSubintervalNodes_stencil (mixedEMCSubnode n_e d n_s sel) hne hd
    (mixedEMCSubnode_zero n_e d n_s sel) (mixedEMCSubnode_last n_e d n_s sel) i r

/-- The initial global node of `mixedEMCCovering` is `0`. -/
theorem mixedEMCCovering_nodes_zero (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) :
    (mixedEMCCovering n_e d n_s hne hd sel).nodes ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  have hst : (⟨0, Nat.zero_lt_succ _⟩ : Fin (d * (n_e - 1) + 1)) =
      (mixedEMCCovering n_e d n_s hne hd sel).stencil ⟨0, by omega⟩ ⟨0, Nat.zero_lt_succ d⟩ := by
    ext; simp
  rw [hst, ← MultinodeCovering.stencilNodes_def, mixedEMCCovering_stencilNodes,
    mixedEMCSubnode_zero, coarseNode_zero (by omega)]

/-- The final global node of `mixedEMCCovering` at index `d * (n_e - 1)` is `1`. -/
theorem mixedEMCCovering_nodes_last (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) :
    (mixedEMCCovering n_e d n_s hne hd sel).nodes ⟨d * (n_e - 1), Nat.lt_succ_self _⟩ = 1 := by
  change gluedSubintervalNodes n_e d (mixedEMCSubnode n_e d n_s sel) hd _ = 1
  simp [gluedSubintervalNodes]

/-- Every global node of `mixedEMCCovering` lies in `[0, 1]`. -/
theorem mixedEMCCovering_nodes_mem_Icc (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) (m : Fin (d * (n_e - 1) + 1)) :
    (mixedEMCCovering n_e d n_s hne hd sel).nodes m ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← mixedEMCCovering_nodes_zero n_e d n_s hne hd sel]
    exact (mixedEMCCovering n_e d n_s hne hd sel).strictMono_nodes.monotone
      (by change 0 ≤ m.1; omega)
  · rw [← mixedEMCCovering_nodes_last n_e d n_s hne hd sel]
    exact (mixedEMCCovering n_e d n_s hne hd sel).strictMono_nodes.monotone
      (by change m.1 ≤ d * (n_e - 1); have := m.2; omega)

/-- Consecutive stencils `k` and `k + 1` of `mixedEMCCovering` overlap in `1` shared coarse node.
-/
theorem card_mixedEMCCovering_stencilSet_inter_succ (n_e d n_s : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (sel : MockChebyshevSelector d n_s) {k : ℕ} (hk : k + 1 < n_e - 1) :
    ((mixedEMCCovering n_e d n_s hne hd sel).stencilSet ⟨k, by omega⟩ ∩
      (mixedEMCCovering n_e d n_s hne hd sel).stencilSet ⟨k + 1, hk⟩).card = 1 := by
  have hcard := card_stencilSet_inter_of_offset (mixedEMCCovering n_e d n_s hne hd sel)
    (k₁ := ⟨k, by omega⟩) (k₂ := ⟨k + 1, hk⟩) (a := k * d) (b := (k + 1) * d)
    (fun r ↦ rfl) (fun r ↦ rfl) (Nat.mul_le_mul_right d (Nat.le_succ k))
    (by
      have hle : (k + 1) * d ≤ (n_e - 1) * d := Nat.mul_le_mul_right d (by omega)
      nlinarith)
  rw [hcard]
  have : (k + 1) * d = k * d + d := by ring
  omega

/-! #### Canonical Sequential Greedy Nearest-Grid Selector and Benchmark -/

/-- Reference distance $|m / (n_s + 1) - \mathrm{chebyshevLobattoUnit}(d, r)|$ on `[0, 1]` between
fine-grid index `m` and the `r`-th Chebyshev–Lobatto target node. -/
@[expose] noncomputable def mockChebyshevGridDist (d n_s : ℕ) (r : Fin (d + 1)) (m : ℕ) : ℝ :=
  |(m : ℝ) / ((n_s + 1 : ℕ) : ℝ) - chebyshevLobattoUnit d r|

/-- Unfolding equation for `mockChebyshevGridDist`. -/
theorem mockChebyshevGridDist_def (d n_s : ℕ) (r : Fin (d + 1)) (m : ℕ) :
    mockChebyshevGridDist d n_s r m =
      |(m : ℝ) / ((n_s + 1 : ℕ) : ℝ) - chebyshevLobattoUnit d r| := rfl

private noncomputable def argminGridDist (d n_s : ℕ) (r : Fin (d + 1)) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | k + 1 =>
    let best := argminGridDist d n_s r lo k
    let cand := lo + (k + 1)
    if mockChebyshevGridDist d n_s r cand ≤ mockChebyshevGridDist d n_s r best then cand else best

private lemma argminGridDist_bounds (d n_s : ℕ) (r : Fin (d + 1)) (lo : ℕ) :
    ∀ k : ℕ, lo ≤ argminGridDist d n_s r lo k ∧ argminGridDist d n_s r lo k ≤ lo + k
  | 0 => ⟨le_rfl, Nat.le_add_right lo 0⟩
  | k + 1 => by
    obtain ⟨hlo, hhi⟩ := argminGridDist_bounds d n_s r lo k
    dsimp [argminGridDist]
    split_ifs <;> omega

private lemma argminGridDist_dist_le (d n_s : ℕ) (r : Fin (d + 1)) (lo : ℕ) :
    ∀ (k m : ℕ), lo ≤ m → m ≤ lo + k →
      mockChebyshevGridDist d n_s r (argminGridDist d n_s r lo k) ≤
        mockChebyshevGridDist d n_s r m
  | 0, m, hlo, hhi => by
    obtain rfl : m = lo := by omega
    exact le_rfl
  | k + 1, m, hlo, hhi => by
    dsimp [argminGridDist]
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
    · have ih := argminGridDist_dist_le d n_s r lo k m hlo (by omega)
      split_ifs with h
      · exact h.trans ih
      · exact ih

private lemma argminGridDist_le_of_dist_le (d n_s : ℕ) (r : Fin (d + 1)) (lo : ℕ) :
    ∀ (k m : ℕ), lo ≤ m → m ≤ lo + k →
      mockChebyshevGridDist d n_s r m ≤
        mockChebyshevGridDist d n_s r (argminGridDist d n_s r lo k) →
      m ≤ argminGridDist d n_s r lo k
  | 0, m, _, hhi, _ => by dsimp [argminGridDist]; omega
  | k + 1, m, hlo, hhi, hdist => by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · dsimp [argminGridDist] at hdist ⊢
      split_ifs with h
      · exact le_rfl
      · exfalso
        simp only [h, ↓reduceIte] at hdist
    · dsimp [argminGridDist] at hdist ⊢
      split_ifs with h
      · omega
      · simp only [h, ↓reduceIte] at hdist
        exact argminGridDist_le_of_dist_le d n_s r lo k m hlo (by omega) hdist

private lemma mockChebyshevGridDist_eq_abs_sub_div (d n_s : ℕ) (r : Fin (d + 1)) (m : ℕ) :
    mockChebyshevGridDist d n_s r m =
      |((n_s + 1 : ℕ) : ℝ) * chebyshevLobattoUnit d r - (m : ℝ)| / ((n_s + 1 : ℕ) : ℝ) := by
  have hns : (0 : ℝ) < ((n_s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n_s
  have heq : (m : ℝ) / ((n_s + 1 : ℕ) : ℝ) - chebyshevLobattoUnit d r =
      -((((n_s + 1 : ℕ) : ℝ) * chebyshevLobattoUnit d r - (m : ℝ)) / ((n_s + 1 : ℕ) : ℝ)) := by
    field_simp [hns.ne']
    ring
  rw [mockChebyshevGridDist, heq, abs_neg, abs_div, abs_of_pos hns]

private lemma argminGridDist_eq_of_round (d n_s : ℕ) (r : Fin (d + 1)) (lo k m₀ : ℕ)
    (hlo : lo ≤ m₀) (hhi : m₀ ≤ lo + k)
    (hround : round (((n_s + 1 : ℕ) : ℝ) * chebyshevLobattoUnit d r) = (m₀ : ℤ)) :
    argminGridDist d n_s r lo k = m₀ := by
  set x := ((n_s + 1 : ℕ) : ℝ) * chebyshevLobattoUnit d r
  have hns : (0 : ℝ) < ((n_s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n_s
  have hglob : ∀ m : ℕ, mockChebyshevGridDist d n_s r m₀ ≤ mockChebyshevGridDist d n_s r m := by
    intro m
    rw [mockChebyshevGridDist_eq_abs_sub_div, mockChebyshevGridDist_eq_abs_sub_div]
    apply div_le_div_of_nonneg_right _ hns.le
    have hr := round_le x (m : ℤ)
    rw [hround, Int.cast_natCast, Int.cast_natCast] at hr
    exact hr
  have hstrict : ∀ m : ℕ, m₀ < m →
      mockChebyshevGridDist d n_s r m₀ < mockChebyshevGridDist d n_s r m := by
    intro m hm
    rw [mockChebyshevGridDist_eq_abs_sub_div, mockChebyshevGridDist_eq_abs_sub_div]
    apply div_lt_div_of_pos_right _ hns
    obtain ⟨hx_lo, hx_hi⟩ := round_eq_iff.mp hround
    rw [Int.cast_natCast] at hx_lo hx_hi
    have hm1 : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have habs₀ : |x - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have habs_m : 1 / 2 < |x - (m : ℝ)| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact lt_of_le_of_lt habs₀ habs_m
  set best := argminGridDist d n_s r lo k
  have hm₀_le_best : m₀ ≤ best :=
    argminGridDist_le_of_dist_le d n_s r lo k m₀ hlo hhi (hglob best)
  rcases eq_or_lt_of_le hm₀_le_best with h | hlt
  · exact h.symm
  · exfalso
    exact not_lt_of_ge (argminGridDist_dist_le d n_s r lo k m₀ hlo hhi) (hstrict best hlt)

private noncomputable def greedyMockChebyshevNat (d n_s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    if hr : r + 1 < d then
      let lo := greedyMockChebyshevNat d n_s r + 1
      let hi := n_s + 1 - (d - (r + 1))
      argminGridDist d n_s ⟨r + 1, Nat.lt_succ_of_lt hr⟩ lo (hi - lo)
    else
      n_s + 1

private lemma greedyMockChebyshevNat_succ_lt {d n_s r : ℕ} (hr : r + 1 < d) :
    greedyMockChebyshevNat d n_s (r + 1) =
      argminGridDist d n_s ⟨r + 1, Nat.lt_succ_of_lt hr⟩
        (greedyMockChebyshevNat d n_s r + 1)
        (n_s + 1 - (d - (r + 1)) - (greedyMockChebyshevNat d n_s r + 1)) := by
  simp [greedyMockChebyshevNat, hr]

private lemma greedyMockChebyshevNat_succ_ge {d n_s r : ℕ} (hr : ¬ r + 1 < d) :
    greedyMockChebyshevNat d n_s (r + 1) = n_s + 1 := by
  simp [greedyMockChebyshevNat, hr]

private lemma greedyMockChebyshevNat_le {d n_s : ℕ} (hdns : d ≤ n_s + 1) :
    ∀ r : ℕ, r ≤ d → greedyMockChebyshevNat d n_s r ≤ n_s + 1 - (d - r)
  | 0, _ => by simp [greedyMockChebyshevNat]
  | r + 1, hr => by
    rcases lt_or_eq_of_le hr with hlt | rfl
    · have ih := greedyMockChebyshevNat_le hdns r (by omega)
      have hb := (argminGridDist_bounds d n_s ⟨r + 1, Nat.lt_succ_of_lt hlt⟩
        (greedyMockChebyshevNat d n_s r + 1)
        (n_s + 1 - (d - (r + 1)) - (greedyMockChebyshevNat d n_s r + 1))).2
      rw [greedyMockChebyshevNat_succ_lt hlt]
      omega
    · rw [greedyMockChebyshevNat_succ_ge (by omega)]
      omega

private lemma greedyMockChebyshevNat_lt_succ {d n_s : ℕ} (hdns : d ≤ n_s + 1) {r : ℕ}
    (hr : r < d) :
    greedyMockChebyshevNat d n_s r < greedyMockChebyshevNat d n_s (r + 1) := by
  have hle := greedyMockChebyshevNat_le hdns r hr.le
  rcases lt_or_eq_of_le (show r + 1 ≤ d from hr) with hlt | heq
  · have hb := (argminGridDist_bounds d n_s ⟨r + 1, Nat.lt_succ_of_lt hlt⟩
      (greedyMockChebyshevNat d n_s r + 1)
      (n_s + 1 - (d - (r + 1)) - (greedyMockChebyshevNat d n_s r + 1))).1
    rw [greedyMockChebyshevNat_succ_lt hlt]
    omega
  · rw [greedyMockChebyshevNat_succ_ge (by omega)]
    omega

/-- Canonical sequential greedy mock-Chebyshev selector on `{0, ..., n_s + 1}` for any `1 ≤ d` and
`d ≤ n_s + 1`: sets `idx 0 = 0`, `idx d = n_s + 1`, and for `1 ≤ r < d` picks in
`{idx (r - 1) + 1, ..., n_s + 1 - (d - r)}` the grid index minimizing distance to
`chebyshevLobattoUnit d r` (breaking ties consistently with `round`). -/
noncomputable def canonicalMockChebyshevSelector (d n_s : ℕ) (hd : 1 ≤ d) (hdns : d ≤ n_s + 1) :
    MockChebyshevSelector d n_s where
  idx r :=
    ⟨greedyMockChebyshevNat d n_s r.1, by
      have hle := greedyMockChebyshevNat_le hdns r.1 (Nat.le_of_lt_succ r.2)
      omega⟩
  strictMono_idx := by
    refine strictMono_fin_of_lt_succ fun r hr ↦ ?_
    change greedyMockChebyshevNat d n_s r < greedyMockChebyshevNat d n_s (r + 1)
    exact greedyMockChebyshevNat_lt_succ hdns (by omega)
  idx_zero := by
    ext
    simp [greedyMockChebyshevNat]
  idx_last := by
    ext
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp [greedyMockChebyshevNat]

/-- For every interior local index `1 ≤ r.1 < d`, `canonicalMockChebyshevSelector` chooses an
admissible grid index in `[idx (r - 1) + 1, n_s + 1 - (d - r)]` minimizing
`mockChebyshevGridDist d n_s r`. -/
theorem canonicalMockChebyshevSelector_dist_le (d n_s : ℕ) (hd : 1 ≤ d) (hdns : d ≤ n_s + 1)
    {r : Fin (d + 1)} (hr₁ : 1 ≤ r.1) (hr₂ : r.1 < d) {m : ℕ}
    (hlo : ((canonicalMockChebyshevSelector d n_s hd hdns).idx ⟨r.1 - 1, by omega⟩).1 + 1 ≤ m)
    (hhi : m ≤ n_s + 1 - (d - r.1)) :
    mockChebyshevGridDist d n_s r ((canonicalMockChebyshevSelector d n_s hd hdns).idx r).1 ≤
      mockChebyshevGridDist d n_s r m := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r.1 = k + 1 := ⟨r.1 - 1, by omega⟩
  have hprev : (⟨r.1 - 1, by omega⟩ : Fin (d + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hprev] at hlo
  change greedyMockChebyshevNat d n_s k + 1 ≤ m at hlo
  have hprev_le := greedyMockChebyshevNat_le hdns k (by omega)
  have hk_lt : k + 1 < d := by omega
  have hr_eq : r = ⟨k + 1, Nat.lt_succ_of_lt hk_lt⟩ := Fin.ext hk
  rw [hr_eq]
  change mockChebyshevGridDist d n_s ⟨k + 1, Nat.lt_succ_of_lt hk_lt⟩
      (greedyMockChebyshevNat d n_s (k + 1)) ≤ _
  rw [greedyMockChebyshevNat_succ_lt hk_lt]
  exact argminGridDist_dist_le d n_s ⟨k + 1, Nat.lt_succ_of_lt hk_lt⟩
    (greedyMockChebyshevNat d n_s k + 1)
    (n_s + 1 - (d - (k + 1)) - (greedyMockChebyshevNat d n_s k + 1)) m hlo (by omega)

/-- Standard Mixed Equispaced-Mock-Chebyshev covering using `n_s = 3 * (d + 1)` interior candidate
points and `canonicalMockChebyshevSelector`. -/
noncomputable def standardMixedEMCCovering (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    MultinodeCovering (d * (n_e - 1) + 1) (n_e - 1) (d + 1) :=
  mixedEMCCovering n_e d (3 * (d + 1)) hne hd
    (canonicalMockChebyshevSelector d (3 * (d + 1)) hd (by omega))

/-- Unfolding equation for `standardMixedEMCCovering`. -/
theorem standardMixedEMCCovering_def (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    standardMixedEMCCovering n_e d hne hd =
      mixedEMCCovering n_e d (3 * (d + 1)) hne hd
        (canonicalMockChebyshevSelector d (3 * (d + 1)) hd (by omega)) := by rfl

/-- The initial global node of `standardMixedEMCCovering` is `0`. -/
theorem standardMixedEMCCovering_nodes_zero (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    (standardMixedEMCCovering n_e d hne hd).nodes ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  exact mixedEMCCovering_nodes_zero n_e d (3 * (d + 1)) hne hd _

/-- The final global node of `standardMixedEMCCovering` at index `d * (n_e - 1)` is `1`. -/
theorem standardMixedEMCCovering_nodes_last (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d) :
    (standardMixedEMCCovering n_e d hne hd).nodes ⟨d * (n_e - 1), Nat.lt_succ_self _⟩ = 1 := by
  exact mixedEMCCovering_nodes_last n_e d (3 * (d + 1)) hne hd _

/-! #### Concrete Mock-Chebyshev Benchmark (`n_e = 4, n_s = 10, d = 6`) -/

/-- Canonical mock-Chebyshev selector for the benchmark parameters `d = 6, n_s = 10`. -/
noncomputable def mixedEMCBenchmarkSelector : MockChebyshevSelector 6 10 :=
  canonicalMockChebyshevSelector 6 10 (by decide) (by decide)

/-- Concrete Mixed Equispaced-Mock-Chebyshev benchmark covering for `n_e = 4, n_s = 10, d = 6`,
yielding `19` global nodes across `3` stencils of `7` nodes each. -/
noncomputable def mixedEMCBenchmarkCovering : MultinodeCovering 19 3 7 :=
  mixedEMCCovering 4 6 10 (by decide) (by decide) mixedEMCBenchmarkSelector

/-- The benchmark `mixedEMCBenchmarkCovering` (`n_e = 4, n_s = 10, d = 6`) generates a real node
set `X` of exact cardinality `19 = 6 * (4 - 1) + 1`. -/
theorem mixedEMCBenchmark_nodeCount :
    (Finset.univ.image mixedEMCBenchmarkCovering.nodes).card = 19 ∧ 6 * (4 - 1) + 1 = 19 := by
  refine ⟨?_, rfl⟩
  rw [Finset.card_image_of_injective _ mixedEMCBenchmarkCovering.injective_nodes, Finset.card_fin]

/-- Each of the `3` stencils in `mixedEMCBenchmarkCovering` contains `7` nodes. -/
theorem mixedEMCBenchmark_card_stencilSet (k : Fin 3) :
    (mixedEMCBenchmarkCovering.stencilSet k).card = 7 :=
  mixedEMCBenchmarkCovering.card_stencilSet k

/-- Consecutive stencils `k.castSucc` and `k.succ` in `mixedEMCBenchmarkCovering` overlap in `1`
shared coarse node. -/
theorem mixedEMCBenchmark_overlap_castSucc_succ (k : Fin 2) :
    (mixedEMCBenchmarkCovering.stencilSet k.castSucc ∩
      mixedEMCBenchmarkCovering.stencilSet k.succ).card = 1 :=
  card_mixedEMCCovering_stencilSet_inter_succ 4 6 10 (by decide) (by decide)
    mixedEMCBenchmarkSelector (Nat.succ_lt_succ k.2)

private lemma eleven_mul_sqrt_three_bounds :
    (18 : ℝ) < 11 * Real.sqrt 3 ∧ 11 * Real.sqrt 3 < 20 := by
  have h18 : (18 : ℝ) = Real.sqrt 324 := by
    rw [show (324 : ℝ) = 18 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h11 : 11 * Real.sqrt 3 = Real.sqrt 363 := by
    rw [show (363 : ℝ) = 11 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h20 : (20 : ℝ) = Real.sqrt 400 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h18, h11, h20]
  exact ⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma round_11_chebyshevLobattoUnit_6_0 :
    round (11 * chebyshevLobattoUnit 6 ⟨0, by decide⟩) = 0 := by
  rw [chebyshevLobattoUnit_zero, mul_zero, round_zero]

private lemma round_11_chebyshevLobattoUnit_6_1 :
    round (11 * chebyshevLobattoUnit 6 ⟨1, by decide⟩) = 1 := by
  obtain ⟨hlo, hhi⟩ := eleven_mul_sqrt_three_bounds
  rw [chebyshevLobattoUnit]; dsimp
  rw [Nat.cast_one, show (1 : ℝ) * Real.pi / (6 : ℝ) = Real.pi / 6 by ring,
    Real.cos_pi_div_six, round_eq_iff]
  constructor <;> linarith

private lemma round_11_chebyshevLobattoUnit_6_2 :
    round (11 * chebyshevLobattoUnit 6 ⟨2, by decide⟩) = 3 := by
  rw [chebyshevLobattoUnit]; dsimp
  rw [show (2 : ℝ) * Real.pi / (6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three, round_eq_iff]
  norm_num

private lemma round_11_chebyshevLobattoUnit_6_3 :
    round (11 * chebyshevLobattoUnit 6 ⟨3, by decide⟩) = 6 := by
  rw [chebyshevLobattoUnit]; dsimp
  rw [show (3 : ℝ) * Real.pi / (6 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, round_eq_iff]
  norm_num

private lemma round_11_chebyshevLobattoUnit_6_4 :
    round (11 * chebyshevLobattoUnit 6 ⟨4, by decide⟩) = 8 := by
  rw [chebyshevLobattoUnit]; dsimp
  rw [show (4 : ℝ) * Real.pi / (6 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three, round_eq_iff]
  norm_num

private lemma round_11_chebyshevLobattoUnit_6_5 :
    round (11 * chebyshevLobattoUnit 6 ⟨5, by decide⟩) = 10 := by
  obtain ⟨hlo, hhi⟩ := eleven_mul_sqrt_three_bounds
  rw [chebyshevLobattoUnit]; dsimp
  rw [show (5 : ℝ) * Real.pi / (6 : ℝ) = Real.pi - Real.pi / 6 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_six, round_eq_iff]
  constructor <;> linarith

private lemma round_11_chebyshevLobattoUnit_6_6 :
    round (11 * chebyshevLobattoUnit 6 ⟨6, by decide⟩) = 11 := by
  rw [show (⟨6, by decide⟩ : Fin 7) = Fin.last 6 from rfl,
    chebyshevLobattoUnit_last (by decide), mul_one]
  norm_num

/-- Explicit fine-grid indices selected by `mixedEMCBenchmarkSelector` (`d = 6, n_s = 10`):
`[0, 1, 3, 6, 8, 10, 11]` inside `{0, ..., 11}`. -/
theorem mixedEMCBenchmarkSelector_idx_vals :
    (mixedEMCBenchmarkSelector.idx 0).1 = 0 ∧
      (mixedEMCBenchmarkSelector.idx 1).1 = 1 ∧
      (mixedEMCBenchmarkSelector.idx 2).1 = 3 ∧
      (mixedEMCBenchmarkSelector.idx 3).1 = 6 ∧
      (mixedEMCBenchmarkSelector.idx 4).1 = 8 ∧
      (mixedEMCBenchmarkSelector.idx 5).1 = 10 ∧
      (mixedEMCBenchmarkSelector.idx 6).1 = 11 := by
  have h0 : greedyMockChebyshevNat 6 10 0 = 0 := rfl
  have h1 : greedyMockChebyshevNat 6 10 1 = 1 := by
    rw [greedyMockChebyshevNat_succ_lt (by decide), h0]
    exact argminGridDist_eq_of_round 6 10 ⟨1, by decide⟩ 1 5 1 (by decide) (by decide)
      (by simpa using round_11_chebyshevLobattoUnit_6_1)
  have h2 : greedyMockChebyshevNat 6 10 2 = 3 := by
    rw [greedyMockChebyshevNat_succ_lt (by decide), h1]
    exact argminGridDist_eq_of_round 6 10 ⟨2, by decide⟩ 2 5 3 (by decide) (by decide)
      (by simpa using round_11_chebyshevLobattoUnit_6_2)
  have h3 : greedyMockChebyshevNat 6 10 3 = 6 := by
    rw [greedyMockChebyshevNat_succ_lt (by decide), h2]
    exact argminGridDist_eq_of_round 6 10 ⟨3, by decide⟩ 4 4 6 (by decide) (by decide)
      (by simpa using round_11_chebyshevLobattoUnit_6_3)
  have h4 : greedyMockChebyshevNat 6 10 4 = 8 := by
    rw [greedyMockChebyshevNat_succ_lt (by decide), h3]
    exact argminGridDist_eq_of_round 6 10 ⟨4, by decide⟩ 7 2 8 (by decide) (by decide)
      (by simpa using round_11_chebyshevLobattoUnit_6_4)
  have h5 : greedyMockChebyshevNat 6 10 5 = 10 := by
    rw [greedyMockChebyshevNat_succ_lt (by decide), h4]
    exact argminGridDist_eq_of_round 6 10 ⟨5, by decide⟩ 9 1 10 (by decide) (by decide)
      (by simpa using round_11_chebyshevLobattoUnit_6_5)
  have h6 : greedyMockChebyshevNat 6 10 6 = 11 := greedyMockChebyshevNat_succ_ge (by decide)
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- On the benchmark `d = 6, n_s = 10`, every selected mock-Chebyshev grid index coincides with
`round (11 * chebyshevLobattoUnit 6 r)`. -/
theorem mixedEMCBenchmarkSelector_idx_eq_round (r : Fin 7) :
    ((mixedEMCBenchmarkSelector.idx r).1 : ℤ) = round (11 * chebyshevLobattoUnit 6 r) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := mixedEMCBenchmarkSelector_idx_vals
  match r with
  | ⟨0, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 0).1 : ℤ) = _
    rw [h0, round_11_chebyshevLobattoUnit_6_0]; rfl
  | ⟨1, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 1).1 : ℤ) = _
    rw [h1, round_11_chebyshevLobattoUnit_6_1]; rfl
  | ⟨2, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 2).1 : ℤ) = _
    rw [h2, round_11_chebyshevLobattoUnit_6_2]; rfl
  | ⟨3, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 3).1 : ℤ) = _
    rw [h3, round_11_chebyshevLobattoUnit_6_3]; rfl
  | ⟨4, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 4).1 : ℤ) = _
    rw [h4, round_11_chebyshevLobattoUnit_6_4]; rfl
  | ⟨5, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 5).1 : ℤ) = _
    rw [h5, round_11_chebyshevLobattoUnit_6_5]; rfl
  | ⟨6, _⟩ =>
    change ((mixedEMCBenchmarkSelector.idx 6).1 : ℤ) = _
    rw [h6, round_11_chebyshevLobattoUnit_6_6]; rfl
  | ⟨r + 7, hr⟩ => omega

/-- On the benchmark `d = 6, n_s = 10`, every selected mock-Chebyshev index is an unconstrained
global closest fine-grid point to `chebyshevLobattoUnit 6 r` across all `m : Fin 12`. -/
theorem mixedEMCBenchmarkSelector_global_closest (r : Fin 7) (m : Fin 12) :
    |((mixedEMCBenchmarkSelector.idx r).1 : ℝ) / 11 - chebyshevLobattoUnit 6 r| ≤
      |(m.1 : ℝ) / 11 - chebyshevLobattoUnit 6 r| := by
  have hdist₁ := mockChebyshevGridDist_eq_abs_sub_div 6 10 r (mixedEMCBenchmarkSelector.idx r).1
  have hdist₂ := mockChebyshevGridDist_eq_abs_sub_div 6 10 r m.1
  simp only [mockChebyshevGridDist, show ((10 + 1 : ℕ) : ℝ) = 11 by norm_num] at hdist₁ hdist₂
  rw [hdist₁, hdist₂]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hround := mixedEMCBenchmarkSelector_idx_eq_round r
  have hr := round_le (11 * chebyshevLobattoUnit 6 r) (m.1 : ℤ)
  rw [← hround, Int.cast_natCast, Int.cast_natCast] at hr
  exact hr

end Papers.arxiv_2508_08067
