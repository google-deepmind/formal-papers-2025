module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2511_21696.HilbertSpace

import Mathlib.Tactic.Positivity

/-!
# Interval-Valued Functions, Continuity, and the Banach Space `C([a, b], RI)`

This module formalizes Section 3 of Liu, Ali, and An, *New Interval Calculus with Application to
Interval Differential Equations* (`arXiv:2511.21696v1`):

- Pointwise arithmetic of interval-valued functions (IVFs) and mixed real-interval functions,
  plus Example `\label{ex3}` comparing `[0, 2] - [-1, 1] * |x - 2|` against its generalized
  Hukuhara counterpart.
- Continuity characterization: an IVF `f` is continuous on
  `Set.Icc a b` if and only if its endpoints `f_l, f_r` (equivalently center and radius `f_c, f_w`)
  are continuous on `Set.Icc a b`.
- Sup-norm and completeness
  of the Banach space `C(Set.Icc a b, RI)`.

## Main declarations

- `Papers.arxiv_2511_21696.example_ex3_ivf_vs_gh`.
- `Papers.arxiv_2511_21696.continuousWithinAt_ri_iff_c_w`,
  `Papers.arxiv_2511_21696.continuousOn_ri_iff_c_w`,
  `Papers.arxiv_2511_21696.continuousOn_ri_iff_lo_hi`.
- `Papers.arxiv_2511_21696.continuousMap_norm_attained`,
  `Papers.arxiv_2511_21696.continuousMap_norm_props`,
  `Papers.arxiv_2511_21696.instCompleteSpace_continuousMap_Icc`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L1184–1304):
- L1194–1224: pointwise IVF arithmetic via `RI` operations and `RI.ofReal`.
- `\label{ex3}` (L1201–1217): `example_ex3_ivf_vs_gh` (with corrected piecewise endpoint order).
- `\label{CIdef}`–`\label{thmcont}` (L1229–1261): `continuousWithinAt_ri_iff_c_w`,
  `continuousOn_ri_iff_c_w`, `continuousOn_ri_iff_lo_hi`.
- `\label{cnorm}`–`\label{thm3.22}` (L1263–1302): `continuousMap_norm_attained`,
  `continuousMap_norm_props`, `instCompleteSpace_continuousMap_Icc`.

## Formalization Notes

- Example `\label{ex3}` (L1205–1208): swaps the piecewise endpoint branches for `g(x) =
  [0, 2] ⊖_{gH} ([-1, 1] ⊙ |x - 2|)` on `[0, 1) ∪ (3, 4]` and `[1, 3]` (yielding invalid
  reversed endpoints `[2, 0]` at `x = 0` and `x = 2`). Formalized with the exact true branches
  in `example_ex3_ivf_vs_gh` (disproved in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2511_21696

open Real Filter Set
open NumericalAnalysis (RealInterval)
open scoped Topology

noncomputable section

/-- Example `\label{ex3}` (L1201–1217), corrected branches: on `[0, 4]`,
`f(x) = [0, 2] - [-1, 1] * |x - 2|` equals `[0, 2]`, whereas `g(x) = [0, 2] ⊖_{gH}
([-1, 1] ⊙ |x - 2|)` equals `[2 - |x - 2|, |x - 2|]` on `[0, 1) ∪ (3, 4]` and
`[|x - 2|, 2 - |x - 2|]` on `[1, 3]`. -/
theorem example_ex3_ivf_vs_gh :
    let base : RI := ⟨0, 2, by norm_num⟩
    let z : RI := ⟨-1, 1, by norm_num⟩
    let f : ℝ → RI := fun x ↦ base - z * RI.ofReal |x - 2|
    let g : ℝ → RealInterval :=
      fun x ↦ base.toRealInterval.gHSub (RealInterval.smul |x - 2| z.toRealInterval)
    (∀ x : ℝ, f x = base) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 4, (x < 1 ∨ 3 < x) →
      (g x).lo = 2 - |x - 2| ∧ (g x).hi = |x - 2|) ∧
    (∀ x ∈ Set.Icc (1 : ℝ) 3,
      (g x).lo = |x - 2| ∧ (g x).hi = 2 - |x - 2|) := by
  intro base z f g
  have hz : z = 0 := by apply RI.ext_cr <;> simp [z, RI.c_def, RI.w_def]
  refine ⟨fun x ↦ ?_, fun x hx hxt ↦ ?_, fun x hx ↦ ?_⟩
  · simp [f, hz]
  · have h1 : 1 < |x - 2| := by
      rcases hxt with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hs_lo : (RealInterval.smul |x - 2| z.toRealInterval).lo = -|x - 2| := by
      rw [RealInterval.smul_lo_of_nonneg (abs_nonneg _)]; simp [z]
    have hs_hi : (RealInterval.smul |x - 2| z.toRealInterval).hi = |x - 2| := by
      rw [RealInterval.smul_hi_of_nonneg (abs_nonneg _)]; simp [z]
    have hlo_eq : (g x).lo = min (base.lo - -|x - 2|) (base.hi - |x - 2|) := by
      simp only [g, RealInterval.gHSub_lo, RI.toRealInterval_lo, RI.toRealInterval_hi,
        hs_lo, hs_hi]
    have hhi_eq : (g x).hi = max (base.lo - -|x - 2|) (base.hi - |x - 2|) := by
      simp only [g, RealInterval.gHSub_hi, RI.toRealInterval_lo, RI.toRealInterval_hi,
        hs_lo, hs_hi]
    rw [hlo_eq, hhi_eq]
    constructor
    · simp only [base]; rw [sub_neg_eq_add, zero_add]; exact min_eq_right (by linarith)
    · simp only [base]; rw [sub_neg_eq_add, zero_add]; exact max_eq_left (by linarith)
  · have h1 : |x - 2| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hs_lo : (RealInterval.smul |x - 2| z.toRealInterval).lo = -|x - 2| := by
      rw [RealInterval.smul_lo_of_nonneg (abs_nonneg _)]; simp [z]
    have hs_hi : (RealInterval.smul |x - 2| z.toRealInterval).hi = |x - 2| := by
      rw [RealInterval.smul_hi_of_nonneg (abs_nonneg _)]; simp [z]
    have hlo_eq : (g x).lo = min (base.lo - -|x - 2|) (base.hi - |x - 2|) := by
      simp only [g, RealInterval.gHSub_lo, RI.toRealInterval_lo, RI.toRealInterval_hi,
        hs_lo, hs_hi]
    have hhi_eq : (g x).hi = max (base.lo - -|x - 2|) (base.hi - |x - 2|) := by
      simp only [g, RealInterval.gHSub_hi, RI.toRealInterval_lo, RI.toRealInterval_hi,
        hs_lo, hs_hi]
    rw [hlo_eq, hhi_eq]
    constructor
    · simp only [base]; rw [sub_neg_eq_add, zero_add]; exact min_eq_left (by linarith)
    · simp only [base]; rw [sub_neg_eq_add, zero_add]; exact max_eq_right (by linarith)

/-- Continuity at a point within a subset `s` in terms of `f_c` and `f_w`. -/
theorem continuousWithinAt_ri_iff_c_w {f : ℝ → RI} {s : Set ℝ} {x : ℝ} :
    ContinuousWithinAt f s x ↔
      ContinuousWithinAt (fun t ↦ (f t).c) s x ∧ ContinuousWithinAt (fun t ↦ (f t).w) s x :=
  RI.tendsto_iff_c_w

/-- Continuity at a point within a subset `s` in terms of endpoints `f_l` and `f_r`. -/
theorem continuousWithinAt_ri_iff_lo_hi {f : ℝ → RI} {s : Set ℝ} {x : ℝ} :
    ContinuousWithinAt f s x ↔
      ContinuousWithinAt (fun t ↦ (f t).lo) s x ∧ ContinuousWithinAt (fun t ↦ (f t).hi) s x := by
  rw [continuousWithinAt_ri_iff_c_w]
  constructor
  · rintro ⟨hc, hw⟩
    refine ⟨?_, ?_⟩
    · have hfn : (fun t ↦ (f t).lo) = (fun t ↦ (f t).c) - (fun t ↦ (f t).w) := by
        ext t; simp [RI.lo_eq_c_sub_w]
      rw [hfn]; exact hc.sub hw
    · have hfn : (fun t ↦ (f t).hi) = (fun t ↦ (f t).c) + (fun t ↦ (f t).w) := by
        ext t; simp [RI.hi_eq_c_add_w]
      rw [hfn]; exact hc.add hw
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · simpa [RI.c_def] using (hlo.add hhi).div_const 2
    · simpa [RI.w_def] using (hhi.sub hlo).div_const 2

/-- Theorem `\label{thmcont}` (center-radius form): `f` is continuous on `Set.Icc a b` iff
`f_c` and `f_w` are continuous on `Set.Icc a b`. -/
theorem continuousOn_ri_iff_c_w {f : ℝ → RI} {a b : ℝ} :
    ContinuousOn f (Set.Icc a b) ↔
      ContinuousOn (fun t ↦ (f t).c) (Set.Icc a b) ∧
      ContinuousOn (fun t ↦ (f t).w) (Set.Icc a b) := by
  simp only [ContinuousOn, continuousWithinAt_ri_iff_c_w, forall_and]

/-- Theorem `\label{thmcont}` (endpoint form): `f` is continuous on `Set.Icc a b` iff
`f_l` and `f_r` are continuous on `Set.Icc a b`. -/
theorem continuousOn_ri_iff_lo_hi {f : ℝ → RI} {a b : ℝ} :
    ContinuousOn f (Set.Icc a b) ↔
      ContinuousOn (fun t ↦ (f t).lo) (Set.Icc a b) ∧
      ContinuousOn (fun t ↦ (f t).hi) (Set.Icc a b) := by
  simp only [ContinuousOn, continuousWithinAt_ri_iff_lo_hi, forall_and]

/-- Convert a function continuous on `Set.Icc a b` into `C(Set.Icc a b, RI)`. -/
@[expose]
def toContinuousMapIcc {f : ℝ → RI} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    C(Set.Icc a b, RI) :=
  ⟨fun x ↦ f x.1, continuousOn_iff_continuous_domRestrict.mp hf⟩

@[simp]
theorem toContinuousMapIcc_apply {f : ℝ → RI} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (x : Set.Icc a b) :
    toContinuousMapIcc hf x = f x.1 := rfl

/-- Definition `\label{cnorm}`: on a nonempty compact interval `Set.Icc a b` (`a ≤ b`), the
canonical sup-norm `‖F‖` on `C(Set.Icc a b, RI)` equals `⨆ x, ‖F x‖` and is attained at some
point `x₀ ∈ Set.Icc a b`. -/
theorem continuousMap_norm_attained {a b : ℝ} (hab : a ≤ b) (F : C(Set.Icc a b, RI)) :
    (‖F‖ = ⨆ x : Set.Icc a b, ‖F x‖) ∧ ∃ x₀ : Set.Icc a b, ‖F‖ = ‖F x₀‖ := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  refine ⟨ContinuousMap.norm_eq_iSup_norm F, ?_⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp F.continuous).continuousOn
  refine ⟨x₀, le_antisymm ?_ (F.norm_coe_le_norm x₀)⟩
  rw [ContinuousMap.norm_le F (norm_nonneg (F x₀))]
  intro x
  exact hx₀ (Set.mem_univ x)

/-- Proposition `\label{cp3}`: norm axioms on `C(Set.Icc a b, RI)`. -/
theorem continuousMap_norm_props (a b : ℝ) (F G : C(Set.Icc a b, RI)) (k : ℝ) :
    0 ≤ ‖F‖ ∧ (‖F‖ = 0 ↔ F = 0) ∧ ‖k • F‖ = |k| * ‖F‖ ∧ ‖F + G‖ ≤ ‖F‖ + ‖G‖ :=
  ⟨norm_nonneg F, norm_eq_zero, norm_smul k F, norm_add_le F G⟩

/-- Theorem `\label{thm3.22}` (and Lemma `\label{thm3.21}`): `C(Set.Icc a b, RI)` is a Banach
space under the sup-norm. -/
noncomputable instance instCompleteSpace_continuousMap_Icc (a b : ℝ) :
    CompleteSpace C(Set.Icc a b, RI) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) RI).completeSpace_iff.mpr
    inferInstance

end

end Papers.arxiv_2511_21696
