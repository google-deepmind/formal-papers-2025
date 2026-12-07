module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.SingularPoints

/-!
# Relevant Intersection Points and Pitkow Reconstruction

Formalization of Lemma 4 and Pitkow's four-set reconstruction `\bar{δ}_r` from
Section 3.1.2 (`prior.tex`) of Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation
of Dead Leaves Images"* (`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `IsRelevantPoint`, `relevantIPBool`, `IsNonEmptyRelevantPoint`, `nonEmptyRelevantIPBool`:
  relevance indicators `δ_{r,v}` and non-empty relevance indicators.
* `isRelevantPoint_of_mem_frontier_possiblePos`, `mem_frontier_possiblePos_of_inter`,
  `relevantIPBool_eq_one_iff_mem_frontier`, `mem_frontier_nonEmptyPos_of_inter`,
  `nonEmptyRelevantIPBool_eq_one_iff_mem_frontier`: forward frontier implications and sharp
  non-degenerate converses (Lemma 4).
* `pitkowDeltaBar`, `pitkowPixelSet`, `pitkowPixelSet_spec`: Pitkow's four-set reconstruction
  `\bar{δ}_r` (`prior.tex:735-748`).

## Source correspondence

* Section 3.1.2 (`prior.tex`): Lemma 4 (`prior.tex:670-680`) and Pitkow's `\bar{δ}_r`
  (`prior.tex:735-748`).

## Formalization notes

* `prior.tex:670-680, 735-748`: both clauses of Lemma 4 and Pitkow's four-set reconstruction
  fail when a third pixel `z ∈ a \ {x, y}` lies on the circle of radius `r` around `p`
  (`dist p z = r`), even when `dist x y < 2 * r` (counterexamples in
  `DiscrepancyCounterexamples.lean`). All converse, biconditional, and Pitkow theorems below
  require only the sharp non-cospherical hypothesis `hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r`
  (with `dist x y ≤ 2 * r` for `circleInterPointPos`/`circleInterPointNeg` intersection existence,
  including tangency `dist x y = 2 * r`).
-/

public section

namespace Papers.arxiv_2512_05539

open Metric Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Relevant intersection points and Pitkow reconstruction (`lem:relevant ip`) -/

section RelevantIntersections

/-- Relevance condition for `(a, v, r)`: `dist p x ≤ r` on `v` and `r ≤ dist p x` on `a \ v`. -/
def IsRelevantPoint (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ x ∈ v, dist p x ≤ r) ∧ (∀ x ∈ a \ v, r ≤ dist p x)

lemma isRelevantPoint_def (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsRelevantPoint a v r p = ((∀ x ∈ v, dist p x ≤ r) ∧ (∀ x ∈ a \ v, r ≤ dist p x)) := by rfl

@[simp, grind =]
lemma isRelevantPoint_iff {a v : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsRelevantPoint a v r p ↔ (∀ x ∈ v, dist p x ≤ r) ∧ (∀ x ∈ a \ v, r ≤ dist p x) := by
  exact Iff.rfl

/-- Indicator `δ_{r,v}(p) ∈ {0, 1}` recording whether `IsRelevantPoint a v r p` holds. -/
noncomputable def relevantIPBool (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if IsRelevantPoint a v r p then 1 else 0

lemma relevantIPBool_def (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    relevantIPBool a v r p = by classical exact if IsRelevantPoint a v r p then 1 else 0 := by rfl

@[simp, grind =]
lemma relevantIPBool_eq_one_iff {a v : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    relevantIPBool a v r p = 1 ↔ IsRelevantPoint a v r p := by classical simp [relevantIPBool]

@[simp]
lemma relevantIPBool_eq_zero_iff {a v : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    relevantIPBool a v r p = 0 ↔ ¬ IsRelevantPoint a v r p := by classical simp [relevantIPBool]

/-- Relevance condition for `nonEmptyPos a r`: `r ≤ dist p x` for every `x ∈ a`. -/
def IsNonEmptyRelevantPoint (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop := ∀ x ∈ a, r ≤ dist p x

lemma isNonEmptyRelevantPoint_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsNonEmptyRelevantPoint a r p = (∀ x ∈ a, r ≤ dist p x) := by rfl

@[simp, grind =]
lemma isNonEmptyRelevantPoint_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsNonEmptyRelevantPoint a r p ↔ ∀ x ∈ a, r ≤ dist p x := by exact Iff.rfl

/-- Indicator `{0, 1}` recording whether `IsNonEmptyRelevantPoint a r p` holds. -/
noncomputable def nonEmptyRelevantIPBool (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if IsNonEmptyRelevantPoint a r p then 1 else 0

lemma nonEmptyRelevantIPBool_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    nonEmptyRelevantIPBool a r p =
      by classical exact if IsNonEmptyRelevantPoint a r p then 1 else 0 := by rfl

@[simp, grind =]
lemma nonEmptyRelevantIPBool_eq_one_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    nonEmptyRelevantIPBool a r p = 1 ↔ IsNonEmptyRelevantPoint a r p := by
  classical simp [nonEmptyRelevantIPBool]

@[simp]
lemma nonEmptyRelevantIPBool_eq_zero_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    nonEmptyRelevantIPBool a r p = 0 ↔ ¬ IsNonEmptyRelevantPoint a r p := by
  classical simp [nonEmptyRelevantIPBool]

lemma nonEmptyRelevantIPBool_eq_relevantIPBool_empty
    (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    nonEmptyRelevantIPBool a r p = relevantIPBool a ∅ r p := by
  classical
  simp [nonEmptyRelevantIPBool, relevantIPBool]

/-- Forward direction of Lemma 4: `closure (possiblePos a v r)` satisfies
`IsRelevantPoint`. -/
theorem isRelevantPoint_of_mem_closure_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ closure (possiblePos a v r)) :
    IsRelevantPoint a v r p := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | (∀ x ∈ v, dist q x ≤ r) ∧ (∀ x ∈ a \ v, r ≤ dist q x)}
  have hc1 : IsClosed (⋂ x ∈ v, {q : EuclideanSpace ℝ (Fin 2) | dist q x ≤ r}) :=
    isClosed_biInter fun _ _ ↦ isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hc2 : IsClosed (⋂ x ∈ a \ v, {q : EuclideanSpace ℝ (Fin 2) | r ≤ dist q x}) :=
    isClosed_biInter fun _ _ ↦ isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hS : S = (⋂ x ∈ v, {q : EuclideanSpace ℝ (Fin 2) | dist q x ≤ r}) ∩
      (⋂ x ∈ a \ v, {q : EuclideanSpace ℝ (Fin 2) | r ≤ dist q x}) := by ext q; simp [S]
  exact closure_minimal (t := S) (fun q hq ↦
    ⟨(mem_possiblePos_iff.mp hq).1, fun x hx ↦ ((mem_possiblePos_iff.mp hq).2 x hx).le⟩)
    (hS ▸ hc1.inter hc2) hp

theorem isRelevantPoint_of_mem_frontier_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (possiblePos a v r)) :
    IsRelevantPoint a v r p :=
  isRelevantPoint_of_mem_closure_possiblePos (frontier_subset_closure hp)

theorem isNonEmptyRelevantPoint_of_mem_frontier_nonEmptyPos
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (nonEmptyPos a r)) : IsNonEmptyRelevantPoint a r p := by
  intro x hxa; by_contra hlt; push Not at hlt
  exact hp.2 (interior_maximal (fun q hq ↦ mem_nonEmptyPos_iff.mpr
    ⟨x, hxa, (Metric.mem_ball.mp hq).le⟩) Metric.isOpen_ball (Metric.mem_ball.mpr hlt))

private lemma exists_inward_dir_of_two_spheres {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hne : x ≠ y) (hdist : dist x y < 2 * r) (hx : dist p x = r) (hy : dist p y = r)
    (inX inY : Bool) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      (if inX then 0 < ⟪x - p, w⟫_ℝ else ⟪x - p, w⟫_ℝ < 0) ∧
      (if inY then 0 < ⟪y - p, w⟫_ℝ else ⟪y - p, w⟫_ℝ < 0) := by
  let u := x - p; let v := y - p
  have hu : ‖u‖ = r := by rw [← dist_eq_norm, dist_comm, hx]
  have hv : ‖v‖ = r := by rw [← dist_eq_norm, dist_comm, hy]
  have hdiff : ‖u - v‖ = dist x y := by
    rw [show u - v = x - y by dsimp [u, v]; abel, ← dist_eq_norm]
  have hinner : 2 * ⟪u, v⟫_ℝ = 2 * r ^ 2 - dist x y ^ 2 := by
    have hsq := norm_sub_sq_real u v; rw [hu, hv, hdiff] at hsq; linarith
  have hvu : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
  have hadd_pos : 0 < 4 * r ^ 2 - dist x y ^ 2 := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hdiff_pos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
  have hu_add : ⟪u, u + v⟫_ℝ = (4 * r ^ 2 - dist x y ^ 2) / 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hu]; linarith
  have hv_add : ⟪v, u + v⟫_ℝ = (4 * r ^ 2 - dist x y ^ 2) / 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hvu, hv]; linarith
  have hu_sub : ⟪u, u - v⟫_ℝ = dist x y ^ 2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]; linarith
  have hv_sub : ⟪v, u - v⟫_ℝ = -(dist x y ^ 2 / 2) := by
    rw [inner_sub_right, hvu, real_inner_self_eq_norm_sq, hv]; linarith
  cases inX <;> cases inY <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨-(u + v), fun h0 ↦ by rw [neg_eq_zero.mp h0, inner_zero_right] at hu_add; linarith,
      by change ⟪u, -(u + v)⟫_ℝ < 0; rw [inner_neg_right]; linarith,
      by change ⟪v, -(u + v)⟫_ℝ < 0; rw [inner_neg_right]; linarith⟩
  · refine ⟨v - u, fun h0 ↦ ?_,
      by change ⟪u, v - u⟫_ℝ < 0; rw [show v - u = -(u - v) by abel, inner_neg_right]; linarith,
      by change 0 < ⟪v, v - u⟫_ℝ; rw [show v - u = -(u - v) by abel, inner_neg_right]; linarith⟩
    have h0' : u - v = 0 := by rw [← neg_eq_zero, show -(u - v) = v - u by abel, h0]
    rw [h0', norm_zero] at hdiff; linarith [dist_pos.mpr hne]
  · refine ⟨u - v, fun h0 ↦ by rw [h0, norm_zero] at hdiff; linarith [dist_pos.mpr hne],
      by change 0 < ⟪u, u - v⟫_ℝ; linarith, by change ⟪v, u - v⟫_ℝ < 0; linarith⟩
  · refine ⟨u + v, fun h0 ↦ by rw [h0, inner_zero_right] at hu_add; linarith,
      by change 0 < ⟪u, u + v⟫_ℝ; linarith, by change 0 < ⟪v, u + v⟫_ℝ; linarith⟩

private lemma dist_add_smul_sq {p q w : EuclideanSpace ℝ (Fin 2)} {r ε : ℝ}
    (hpq : dist p q = r) (hε : 0 ≤ ε) :
    dist (p + ε • w) q ^ 2 = r ^ 2 + ε ^ 2 * ‖w‖ ^ 2 - 2 * ε * ⟪q - p, w⟫_ℝ := by
  rw [dist_eq_norm, show p + ε • w - q = ε • w - (q - p) by abel, norm_sub_sq_real, norm_smul,
    Real.norm_of_nonneg hε, mul_pow, real_inner_smul_left, real_inner_comm w (q - p),
    ← dist_eq_norm, dist_comm, hpq]; ring

private lemma dist_step_lt_of_inner_pos {p q w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hpq : dist p q = r) (hpos : 0 < ⟪q - p, w⟫_ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, dist (p + ε • w) q < r := by
  have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by rintro rfl; simp at hpos))
  refine ⟨2 * ⟪q - p, w⟫_ℝ / ‖w‖ ^ 2, div_pos (by linarith) hw2, fun ε hε ↦ ?_⟩
  have hsq := dist_add_smul_sq (w := w) hpq hε.1.le
  have hεw : ε * ‖w‖ ^ 2 < 2 * ⟪q - p, w⟫_ℝ := (lt_div_iff₀ hw2).mp hε.2
  nlinarith [hε.1, dist_nonneg (x := p + ε • w) (y := q), hpq ▸ dist_nonneg (x := p) (y := q)]

private lemma dist_step_gt_of_inner_neg {p q w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hpq : dist p q = r) (hneg : ⟪q - p, w⟫_ℝ < 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, r < dist (p + ε • w) q := by
  refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
  have hsq := dist_add_smul_sq (w := w) hpq hε.1.le
  nlinarith [hε.1, show 0 ≤ ε ^ 2 * ‖w‖ ^ 2 by positivity,
    dist_nonneg (x := p + ε • w) (y := q), hpq ▸ dist_nonneg (x := p) (y := q)]

private lemma exists_margin_strict_other {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {p x y w : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∀ z ∈ a, z ≠ x → z ≠ y →
      (dist p z < r → dist (p + ε • w) z < r) ∧
      (r < dist p z → r < dist (p + ε • w) z) := by
  classical
  let s := (a.erase x).erase y
  by_cases hw : w = 0
  · exact ⟨1, zero_lt_one, fun ε _ z _ _ _ ↦ by simp [hw]⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    by_cases hs : s.Nonempty
    · let gap : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |dist p z - r|
      have hgap_pos : 0 < s.inf' hs gap := (Finset.lt_inf'_iff hs).mpr fun z hz ↦ by
        rcases Finset.mem_erase.mp hz with ⟨hzy, hzx_mem⟩
        rcases Finset.mem_erase.mp hzx_mem with ⟨hzx, hza⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (hother z hza hzx hzy))
      refine ⟨s.inf' hs gap / ‖w‖, div_pos hgap_pos hw_pos, fun ε hε z hza hzx hzy ↦ ?_⟩
      have hle := Finset.inf'_le gap
        (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hza⟩⟩)
      have hstep : dist (p + ε • w) p = ε * ‖w‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.1.le]
      have hεw : ε * ‖w‖ < |dist p z - r| := lt_of_lt_of_le ((lt_div_iff₀ hw_pos).mp hε.2) hle
      have htri1 := dist_triangle (p + ε • w) p z
      have htri2 := dist_triangle p (p + ε • w) z; rw [dist_comm p (p + ε • w)] at htri2
      exact ⟨fun hlt ↦ by rw [abs_of_neg (sub_neg.mpr hlt)] at hεw; linarith,
        fun hgt ↦ by rw [abs_of_pos (sub_pos.mpr hgt)] at hεw; linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨r, hr, fun _ _ z hza hzx hzy ↦ ?_⟩
      have hz_mem : z ∈ s := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hza⟩⟩
      rw [hs] at hz_mem
      exact False.elim (Finset.notMem_empty _ hz_mem)

private lemma half_min4_spec {δ wnorm ε₁ ε₂ ε₃ : ℝ} (hδ : 0 < δ) (hw : 0 < wnorm)
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (h₃ : 0 < ε₃) :
    let ε := min (δ / (2 * wnorm)) (min ε₁ (min ε₂ ε₃)) / 2
    0 < ε ∧ ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃ ∧ ε * wnorm < δ := by
  intro ε
  have hm : 0 < min (δ / (2 * wnorm)) (min ε₁ (min ε₂ ε₃)) :=
    lt_min (div_pos hδ (by positivity)) (lt_min h₁ (lt_min h₂ h₃))
  refine ⟨by dsimp only [ε]; positivity,
    by have := (min_le_right (δ / (2 * wnorm)) (min ε₁ (min ε₂ ε₃))).trans (min_le_left _ _)
       dsimp only [ε]; linarith,
    by have := (min_le_right (δ / (2 * wnorm)) (min ε₁ (min ε₂ ε₃))).trans
         ((min_le_right _ _).trans (min_le_left _ _)); dsimp only [ε]; linarith,
    by have := (min_le_right (δ / (2 * wnorm)) (min ε₁ (min ε₂ ε₃))).trans
         ((min_le_right _ _).trans (min_le_right _ _)); dsimp only [ε]; linarith, ?_⟩
  have hle : ε ≤ (δ / (2 * wnorm)) / 2 := by
    have := min_le_left (δ / (2 * wnorm)) (min ε₁ (min ε₂ ε₃)); dsimp only [ε]; linarith
  calc ε * wnorm ≤ ((δ / (2 * wnorm)) / 2) * wnorm := mul_le_mul_of_nonneg_right hle hw.le
    _ = δ / 4 := by field_simp [hw.ne']; norm_num
    _ < δ := by linarith

private lemma notMem_interior_possiblePos_of_mem_sphere {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hr : 0 < r) (hp : dist p x = r) :
    p ∉ interior (possiblePos a v r) := by
  classical
  intro hint
  rcases Metric.isOpen_iff.mp isOpen_interior p hint with ⟨δ, hδ, hball⟩
  let ε := min (δ / (2 * r)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hδ (by linarith)) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  have hε_δ : ε * r < δ := by
    calc ε * r ≤ (δ / (2 * r)) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ = δ / 2 := by field_simp [hr.ne']
      _ < δ := by linarith
  by_cases hxv : x ∈ v
  · let q := p + ε • (p - x)
    have hq_le := (mem_possiblePos_iff.mp (interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = ε • (p - x) by dsimp [q]; abel,
        norm_smul, Real.norm_of_nonneg hε_pos.le, ← dist_eq_norm, hp]; exact hε_δ)))).1 x hxv
    have hq_dist : dist q x = (1 + ε) * r := by
      rw [dist_eq_norm, show q - x = (1 + ε) • (p - x) by dsimp [q]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hp]
    nlinarith
  · let q := p + ε • (x - p)
    have hq_gt := (mem_possiblePos_iff.mp (interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = ε • (x - p) by dsimp [q]; abel,
        norm_smul, Real.norm_of_nonneg hε_pos.le, ← dist_eq_norm, dist_comm, hp]; exact hε_δ)))).2
      x (Finset.mem_sdiff.mpr ⟨hxa, hxv⟩)
    have hq_dist : dist q x = (1 - ε) * r := by
      rw [dist_eq_norm, show q - x = (1 - ε) • (p - x) by dsimp [q]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hp]
    nlinarith

private lemma exists_tangency_strict_outside_dir {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (heq : dist x y = 2 * r) (hpx : dist p x = r) (hpy : dist p y = r) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      ∀ ε : ℝ, 0 < ε → r < dist (p + ε • w) x ∧ r < dist (p + ε • w) y := by
  let u := x - p
  let v := y - p
  have hu : ‖u‖ = r := by rw [← dist_eq_norm, dist_comm, hpx]
  have hv : ‖v‖ = r := by rw [← dist_eq_norm, dist_comm, hpy]
  have hdiff : ‖u - v‖ = 2 * r := by
    rw [show u - v = x - y by dsimp [u, v]; abel, ← dist_eq_norm, heq]
  have hsum : ‖u + v‖ ^ 2 = 0 := by
    have hsq := norm_add_sq_real u v
    have hsub := norm_sub_sq_real u v
    rw [hu, hv] at hsq
    rw [hu, hv, hdiff] at hsub
    linarith
  have hanti : v = -u := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint (-(u 1)) (u 0)
  have hw_norm_sq : ‖w‖ ^ 2 = r ^ 2 := by
    rw [← dist_zero_right w, EuclideanGeometry.dist_sq_eq]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = r ^ 2 := by
      calc u 0 ^ 2 + u 1 ^ 2 = dist u 0 ^ 2 := by rw [EuclideanGeometry.dist_sq_eq]; simp
        _ = ‖u‖ ^ 2 := by rw [dist_zero_right]
        _ = r ^ 2 := by rw [hu]
    simpa [w] using by linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hw_norm_sq
    linarith [sq_pos_of_pos hr]
  have hinner_u : ⟪x - p, w⟫_ℝ = 0 := by
    change ⟪u, w⟫_ℝ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [w]
    ring
  have hinner_v : ⟪y - p, w⟫_ℝ = 0 := by
    change ⟪v, w⟫_ℝ = 0
    rw [hanti, inner_neg_left, hinner_u, neg_zero]
  refine ⟨w, hw_ne, fun ε hε ↦ ?_⟩
  have hpos : 0 < ε ^ 2 * ‖w‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
  have hdx : r ^ 2 < dist (p + ε • w) x ^ 2 := by
    rw [dist_add_smul_sq (w := w) hpx hε.le, hinner_u, mul_zero, sub_zero]
    linarith
  have hdy : r ^ 2 < dist (p + ε • w) y ^ 2 := by
    rw [dist_add_smul_sq (w := w) hpy hε.le, hinner_v, mul_zero, sub_zero]
    linarith
  exact ⟨(sq_lt_sq₀ hr.le dist_nonneg).mp hdx, (sq_lt_sq₀ hr.le dist_nonneg).mp hdy⟩

/-- Sharp converse of Lemma 4 at two-circle intersections (including tangency `dist x y = 2 * r`,
guarded against a third cospherical pixel via `hother`). -/
theorem mem_frontier_possiblePos_of_inter {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hya : y ∈ a)
    (hne : x ≠ y) (hr : 0 < r) (hpx : dist p x = r) (hpy : dist p y = r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r) (hrel : IsRelevantPoint a v r p) :
    p ∈ frontier (possiblePos a v r) := by
  classical
  have hnot_int : p ∉ interior (possiblePos a v r) :=
    notMem_interior_possiblePos_of_mem_sphere hxa hr hpx
  have hle : dist x y ≤ 2 * r := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = 2 * r := by rw [dist_comm x p, hpx, hpy]; ring
  rcases lt_or_eq_of_le hle with hlt | heq
  · refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, hnot_int⟩
    obtain ⟨w, hw, hwx, hwy⟩ := exists_inward_dir_of_two_spheres hne hlt hpx hpy
      (decide (x ∈ v)) (decide (y ∈ v))
    have hwx' : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Set.Ioo 0 ε₁,
        if x ∈ v then dist (p + ε • w) x < r else r < dist (p + ε • w) x := by
      by_cases hxv : x ∈ v
      · simp only [hxv, decide_true, ↓reduceIte] at hwx ⊢; exact dist_step_lt_of_inner_pos hpx hwx
      · simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte] at hwx ⊢
        exact dist_step_gt_of_inner_neg hpx hwx
    have hwy' : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε ∈ Set.Ioo 0 ε₂,
        if y ∈ v then dist (p + ε • w) y < r else r < dist (p + ε • w) y := by
      by_cases hyv : y ∈ v
      · simp only [hyv, decide_true, ↓reduceIte] at hwy ⊢; exact dist_step_lt_of_inner_pos hpy hwy
      · simp only [hyv, decide_false, Bool.false_eq_true, ↓reduceIte] at hwy ⊢
        exact dist_step_gt_of_inner_neg hpy hwy
    obtain ⟨ε₁, hε₁, hε₁_spec⟩ := hwx'
    obtain ⟨ε₂, hε₂, hε₂_spec⟩ := hwy'
    obtain ⟨ε₃, hε₃, hε₃_spec⟩ := exists_margin_strict_other (w := w) hr hother
    let ε := min (δ / (2 * ‖w‖)) (min ε₁ (min ε₂ ε₃)) / 2
    obtain ⟨hε_pos, hε1_lt, hε2_lt, hε3_lt, hε_δ⟩ :=
      half_min4_spec hδ (norm_pos_iff.mpr hw) hε₁ hε₂ hε₃
    refine ⟨p + ε • w, mem_possiblePos_iff.mpr ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩, ?_⟩
    · rcases eq_or_ne z x with rfl | hzx
      · have hs := hε₁_spec ε ⟨hε_pos, hε1_lt⟩; simp only [hzv, ↓reduceIte] at hs; exact hs.le
      · rcases eq_or_ne z y with rfl | hzy
        · have hs := hε₂_spec ε ⟨hε_pos, hε2_lt⟩; simp only [hzv, ↓reduceIte] at hs; exact hs.le
        · exact ((hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z (hva hzv) hzx hzy).1
            (lt_of_le_of_ne (hrel.1 z hzv) (hother z (hva hzv) hzx hzy))).le
    · rcases eq_or_ne z x with rfl | hzx
      · have hs := hε₁_spec ε ⟨hε_pos, hε1_lt⟩
        simp only [(Finset.mem_sdiff.mp hzav).2, ↓reduceIte] at hs; exact hs
      · rcases eq_or_ne z y with rfl | hzy
        · have hs := hε₂_spec ε ⟨hε_pos, hε2_lt⟩
          simp only [(Finset.mem_sdiff.mp hzav).2, ↓reduceIte] at hs; exact hs
        · have hza := (Finset.mem_sdiff.mp hzav).1
          exact (hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z hza hzx hzy).2
            (lt_of_le_of_ne (hrel.2 z hzav) (hother z hza hzx hzy).symm)
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
      exact hε_δ
  · by_cases hxv : x ∈ v <;> by_cases hyv : y ∈ v
    · refine ⟨subset_closure (mem_possiblePos_iff.mpr ⟨hrel.1, fun z hzav ↦ ?_⟩), hnot_int⟩
      rcases Finset.mem_sdiff.mp hzav with ⟨hza, hznot⟩
      have hzx : z ≠ x := fun h ↦ hznot (h ▸ hxv)
      have hzy : z ≠ y := fun h ↦ hznot (h ▸ hyv)
      exact lt_of_le_of_ne (hrel.2 z hzav) (hother z hza hzx hzy).symm
    · refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, hnot_int⟩
      let u := x - p; let v₀ := y - p
      have hu_norm : ‖u‖ = r := by rw [← dist_eq_norm, dist_comm, hpx]
      have hv_norm : ‖v₀‖ = r := by rw [← dist_eq_norm, dist_comm, hpy]
      have hdiff_norm : ‖u - v₀‖ = dist x y := by
        rw [show u - v₀ = x - y by dsimp [u, v₀]; abel, ← dist_eq_norm]
      have hinner : 2 * ⟪u, v₀⟫_ℝ = 2 * r ^ 2 - dist x y ^ 2 := by
        have hsq := norm_sub_sq_real u v₀; rw [hu_norm, hv_norm, hdiff_norm] at hsq; linarith
      have hdiff_pos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
      let w := u - v₀
      have hw : w ≠ 0 := fun h0 ↦ by
        change u - v₀ = 0 at h0
        rw [h0, norm_zero] at hdiff_norm
        linarith [dist_pos.mpr hne]
      have hwx : 0 < ⟪x - p, w⟫_ℝ := by
        change 0 < ⟪u, u - v₀⟫_ℝ
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_norm]; linarith
      have hwy : ⟪y - p, w⟫_ℝ < 0 := by
        change ⟪v₀, u - v₀⟫_ℝ < 0
        have hvu : ⟪v₀, u⟫_ℝ = ⟪u, v₀⟫_ℝ := real_inner_comm u v₀
        rw [inner_sub_right, hvu, real_inner_self_eq_norm_sq, hv_norm]; linarith
      obtain ⟨ε₁, hε₁, hε₁_spec⟩ := dist_step_lt_of_inner_pos hpx hwx
      obtain ⟨ε₂, hε₂, hε₂_spec⟩ := dist_step_gt_of_inner_neg hpy hwy
      obtain ⟨ε₃, hε₃, hε₃_spec⟩ := exists_margin_strict_other (w := w) hr hother
      let ε := min (δ / (2 * ‖w‖)) (min ε₁ (min ε₂ ε₃)) / 2
      obtain ⟨hε_pos, hε1_lt, hε2_lt, hε3_lt, hε_δ⟩ :=
        half_min4_spec hδ (norm_pos_iff.mpr hw) hε₁ hε₂ hε₃
      refine ⟨p + ε • w, mem_possiblePos_iff.mpr ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩, ?_⟩
      · rcases eq_or_ne z x with rfl | hzx
        · exact (hε₁_spec ε ⟨hε_pos, hε1_lt⟩).le
        · have hzy : z ≠ y := fun h ↦ hyv (h ▸ hzv)
          exact ((hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z (hva hzv) hzx hzy).1
            (lt_of_le_of_ne (hrel.1 z hzv) (hother z (hva hzv) hzx hzy))).le
      · rcases eq_or_ne z y with rfl | hzy
        · exact hε₂_spec ε ⟨hε_pos, hε2_lt⟩
        · have hzx : z ≠ x := fun h ↦ (Finset.mem_sdiff.mp hzav).2 (h ▸ hxv)
          have hza := (Finset.mem_sdiff.mp hzav).1
          exact (hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z hza hzx hzy).2
            (lt_of_le_of_ne (hrel.2 z hzav) (hother z hza hzx hzy).symm)
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        exact hε_δ
    · refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, hnot_int⟩
      let u := x - p; let v₀ := y - p
      have hu_norm : ‖u‖ = r := by rw [← dist_eq_norm, dist_comm, hpx]
      have hv_norm : ‖v₀‖ = r := by rw [← dist_eq_norm, dist_comm, hpy]
      have hdiff_norm : ‖u - v₀‖ = dist x y := by
        rw [show u - v₀ = x - y by dsimp [u, v₀]; abel, ← dist_eq_norm]
      have hinner : 2 * ⟪u, v₀⟫_ℝ = 2 * r ^ 2 - dist x y ^ 2 := by
        have hsq := norm_sub_sq_real u v₀; rw [hu_norm, hv_norm, hdiff_norm] at hsq; linarith
      have hdiff_pos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
      let w := v₀ - u
      have hw : w ≠ 0 := fun h0 ↦ by
        change v₀ - u = 0 at h0
        have h0' : u - v₀ = 0 := by rw [← neg_eq_zero, show -(u - v₀) = v₀ - u by abel, h0]
        rw [h0', norm_zero] at hdiff_norm; linarith [dist_pos.mpr hne]
      have hwx : ⟪x - p, w⟫_ℝ < 0 := by
        change ⟪u, v₀ - u⟫_ℝ < 0
        rw [show v₀ - u = -(u - v₀) by abel, inner_neg_right, inner_sub_right,
          real_inner_self_eq_norm_sq, hu_norm]; linarith
      have hwy : 0 < ⟪y - p, w⟫_ℝ := by
        change 0 < ⟪v₀, v₀ - u⟫_ℝ
        have hvu : ⟪v₀, u⟫_ℝ = ⟪u, v₀⟫_ℝ := real_inner_comm u v₀
        rw [show v₀ - u = -(u - v₀) by abel, inner_neg_right, inner_sub_right,
          hvu, real_inner_self_eq_norm_sq, hv_norm]; linarith
      obtain ⟨ε₁, hε₁, hε₁_spec⟩ := dist_step_gt_of_inner_neg hpx hwx
      obtain ⟨ε₂, hε₂, hε₂_spec⟩ := dist_step_lt_of_inner_pos hpy hwy
      obtain ⟨ε₃, hε₃, hε₃_spec⟩ := exists_margin_strict_other (w := w) hr hother
      let ε := min (δ / (2 * ‖w‖)) (min ε₁ (min ε₂ ε₃)) / 2
      obtain ⟨hε_pos, hε1_lt, hε2_lt, hε3_lt, hε_δ⟩ :=
        half_min4_spec hδ (norm_pos_iff.mpr hw) hε₁ hε₂ hε₃
      refine ⟨p + ε • w, mem_possiblePos_iff.mpr ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩, ?_⟩
      · rcases eq_or_ne z y with rfl | hzy
        · exact (hε₂_spec ε ⟨hε_pos, hε2_lt⟩).le
        · have hzx : z ≠ x := fun h ↦ hxv (h ▸ hzv)
          exact ((hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z (hva hzv) hzx hzy).1
            (lt_of_le_of_ne (hrel.1 z hzv) (hother z (hva hzv) hzx hzy))).le
      · rcases eq_or_ne z x with rfl | hzx
        · exact hε₁_spec ε ⟨hε_pos, hε1_lt⟩
        · have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp hzav).2 (h ▸ hyv)
          have hza := (Finset.mem_sdiff.mp hzav).1
          exact (hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z hza hzx hzy).2
            (lt_of_le_of_ne (hrel.2 z hzav) (hother z hza hzx hzy).symm)
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        exact hε_δ
    · refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, hnot_int⟩
      obtain ⟨w, hw, hwx_gt⟩ := exists_tangency_strict_outside_dir hr heq hpx hpy
      obtain ⟨ε₃, hε₃, hε₃_spec⟩ := exists_margin_strict_other (w := w) hr hother
      let ε := min (δ / (2 * ‖w‖)) (min 1 (min 1 ε₃)) / 2
      obtain ⟨hε_pos, _, _, hε3_lt, hε_δ⟩ :=
        half_min4_spec hδ (norm_pos_iff.mpr hw) zero_lt_one zero_lt_one hε₃
      refine ⟨p + ε • w, mem_possiblePos_iff.mpr ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩, ?_⟩
      · have hzx : z ≠ x := fun h ↦ hxv (h ▸ hzv)
        have hzy : z ≠ y := fun h ↦ hyv (h ▸ hzv)
        exact ((hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z (hva hzv) hzx hzy).1
          (lt_of_le_of_ne (hrel.1 z hzv) (hother z (hva hzv) hzx hzy))).le
      · rcases eq_or_ne z x with rfl | hzx
        · exact (hwx_gt ε hε_pos).1
        · rcases eq_or_ne z y with rfl | hzy
          · exact (hwx_gt ε hε_pos).2
          · have hza := (Finset.mem_sdiff.mp hzav).1
            exact (hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z hza hzx hzy).2
              (lt_of_le_of_ne (hrel.2 z hzav) (hother z hza hzx hzy).symm)
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        exact hε_δ

theorem relevantIPBool_eq_one_iff_mem_frontier {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hya : y ∈ a)
    (hne : x ≠ y) (hr : 0 < r) (hpx : dist p x = r) (hpy : dist p y = r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r) :
    relevantIPBool a v r p = 1 ↔ p ∈ frontier (possiblePos a v r) := by
  rw [relevantIPBool_eq_one_iff]
  exact ⟨mem_frontier_possiblePos_of_inter hva hxa hya hne hr hpx hpy hother,
    isRelevantPoint_of_mem_frontier_possiblePos⟩

theorem circleInterPointPos_mem_frontier_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hya : y ∈ a)
    (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist (circleInterPointPos x y r) z ≠ r)
    (hrel : IsRelevantPoint a v r (circleInterPointPos x y r)) :
    circleInterPointPos x y r ∈ frontier (possiblePos a v r) :=
  mem_frontier_possiblePos_of_inter hva hxa hya hne hr
    (dist_circleInterPointPos_left hne hr hle)
    (dist_circleInterPointPos_right hne hr hle) hother hrel

theorem circleInterPointNeg_mem_frontier_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hya : y ∈ a)
    (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist (circleInterPointNeg x y r) z ≠ r)
    (hrel : IsRelevantPoint a v r (circleInterPointNeg x y r)) :
    circleInterPointNeg x y r ∈ frontier (possiblePos a v r) :=
  mem_frontier_possiblePos_of_inter hva hxa hya hne hr
    (dist_circleInterPointNeg_left hne hr hle)
    (dist_circleInterPointNeg_right hne hr hle) hother hrel

/-- Sharp converse of Lemma 4 for `nonEmptyPos a r` (including tangency `dist x y = 2 * r`,
guarded against a third cospherical pixel via `hother`). -/
theorem mem_frontier_nonEmptyPos_of_inter {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hne : x ≠ y) (hr : 0 < r)
    (hpx : dist p x = r) (hpy : dist p y = r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r) (hrel : IsNonEmptyRelevantPoint a r p) :
    p ∈ frontier (nonEmptyPos a r) := by
  refine ⟨subset_closure (mem_nonEmptyPos_iff.mpr ⟨x, hxa, hpx.le⟩), fun hint ↦ ?_⟩
  rcases Metric.isOpen_iff.mp isOpen_interior p hint with ⟨δ, hδ, hball⟩
  have hle : dist x y ≤ 2 * r := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = 2 * r := by rw [dist_comm x p, hpx, hpy]; ring
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨w, hw, hwx, hwy⟩ := exists_inward_dir_of_two_spheres hne hlt hpx hpy false false
    simp only [Bool.false_eq_true, ↓reduceIte] at hwx hwy
    obtain ⟨ε₁, hε₁, hε₁_spec⟩ := dist_step_gt_of_inner_neg hpx hwx
    obtain ⟨ε₂, hε₂, hε₂_spec⟩ := dist_step_gt_of_inner_neg hpy hwy
    obtain ⟨ε₃, hε₃, hε₃_spec⟩ := exists_margin_strict_other (w := w) hr hother
    let ε := min (δ / (2 * ‖w‖)) (min ε₁ (min ε₂ ε₃)) / 2
    obtain ⟨hε_pos, hε1_lt, hε2_lt, hε3_lt, hε_δ⟩ :=
      half_min4_spec hδ (norm_pos_iff.mpr hw) hε₁ hε₂ hε₃
    have hq_ball : p + ε • w ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε_pos.le]; exact hε_δ
    rcases mem_nonEmptyPos_iff.mp (interior_subset (hball hq_ball)) with ⟨z, hza, hdz⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact absurd hdz (not_le.mpr (hε₁_spec ε ⟨hε_pos, hε1_lt⟩))
    · rcases eq_or_ne z y with rfl | hzy
      · exact absurd hdz (not_le.mpr (hε₂_spec ε ⟨hε_pos, hε2_lt⟩))
      · exact absurd hdz (not_le.mpr ((hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z hza hzx hzy).2
          (lt_of_le_of_ne (hrel z hza) (hother z hza hzx hzy).symm)))
  · obtain ⟨w, hw, hwx_gt⟩ := exists_tangency_strict_outside_dir hr heq hpx hpy
    obtain ⟨ε₃, hε₃, hε₃_spec⟩ := exists_margin_strict_other (w := w) hr hother
    let ε := min (δ / (2 * ‖w‖)) (min 1 (min 1 ε₃)) / 2
    obtain ⟨hε_pos, _, _, hε3_lt, hε_δ⟩ :=
      half_min4_spec hδ (norm_pos_iff.mpr hw) zero_lt_one zero_lt_one hε₃
    have hq_ball : p + ε • w ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε_pos.le]; exact hε_δ
    rcases mem_nonEmptyPos_iff.mp (interior_subset (hball hq_ball)) with ⟨z, hza, hdz⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact absurd hdz (not_le.mpr (hwx_gt ε hε_pos).1)
    · rcases eq_or_ne z y with rfl | hzy
      · exact absurd hdz (not_le.mpr (hwx_gt ε hε_pos).2)
      · exact absurd hdz (not_le.mpr ((hε₃_spec ε ⟨hε_pos, hε3_lt⟩ z hza hzx hzy).2
          (lt_of_le_of_ne (hrel z hza) (hother z hza hzx hzy).symm)))

theorem nonEmptyRelevantIPBool_eq_one_iff_mem_frontier {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hne : x ≠ y) (hr : 0 < r)
    (hpx : dist p x = r) (hpy : dist p y = r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r) :
    nonEmptyRelevantIPBool a r p = 1 ↔ p ∈ frontier (nonEmptyPos a r) := by
  rw [nonEmptyRelevantIPBool_eq_one_iff]
  exact ⟨mem_frontier_nonEmptyPos_of_inter hxa hne hr hpx hpy hother,
    isNonEmptyRelevantPoint_of_mem_frontier_nonEmptyPos⟩

/-- Pitkow's indicator `\bar{δ}_r(z; x, y, inX, inY) ∈ {0, 1}` (`prior.tex:740-748`). -/
noncomputable def pitkowDeltaBar (p x y z : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (inX inY : Bool) : ℝ := by
  classical
  exact if z = x then (if inX then 1 else 0)
    else if z = y then (if inY then 1 else 0)
    else if dist p z < r then 1 else 0

lemma pitkowDeltaBar_def (p x y z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (inX inY : Bool) :
    pitkowDeltaBar p x y z r inX inY =
      by
        classical
        exact if z = x then (if inX then 1 else 0)
          else if z = y then (if inY then 1 else 0)
          else if dist p z < r then 1 else 0 := by rfl

/-- Pixel set `v = {z ∈ a | \bar{δ}_r(z; x, y, inX, inY) = 1}` for `(inX, inY) ∈ Bool × Bool`. -/
noncomputable def pitkowPixelSet (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (p x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (inX inY : Bool) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact a.filter (fun z ↦ pitkowDeltaBar p x y z r inX inY = 1)

lemma pitkowPixelSet_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (p x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (inX inY : Bool) :
    pitkowPixelSet a p x y r inX inY =
      by classical exact a.filter (fun z ↦ pitkowDeltaBar p x y z r inX inY = 1) := by rfl

@[simp, grind =]
lemma mem_pitkowPixelSet_iff {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {p x y z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {inX inY : Bool} :
    z ∈ pitkowPixelSet a p x y r inX inY ↔
      z ∈ a ∧ ((z = x ∧ inX = true) ∨ (z ≠ x ∧ z = y ∧ inY = true) ∨
        (z ≠ x ∧ z ≠ y ∧ dist p z < r)) := by
  classical
  rw [pitkowPixelSet, Finset.mem_filter, pitkowDeltaBar]
  by_cases hzx : z = x
  · subst hzx; cases inX <;> simp
  · by_cases hzy : z = y
    · subst hzy; cases inY <;> simp [hzx]
    · by_cases hlt : dist p z < r <;> simp [hzx, hzy, hlt]

/-- Exact Pitkow characterization (`prior.tex:735-748`, under the sharp non-cospherical
hypothesis `hother` including tangency `dist x y = 2 * r`). -/
theorem pitkowPixelSet_spec {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hxa : x ∈ a) (hya : y ∈ a) (hne : x ≠ y)
    (hr : 0 < r) (hpx : dist p x = r) (hpy : dist p y = r)
    (hother : ∀ z ∈ a, z ≠ x → z ≠ y → dist p z ≠ r) :
    (∀ inX inY : Bool,
      pitkowPixelSet a p x y r inX inY ⊆ a ∧
      p ∈ frontier (possiblePos a (pitkowPixelSet a p x y r inX inY) r)) ∧
    (∀ inX₁ inY₁ inX₂ inY₂ : Bool,
      pitkowPixelSet a p x y r inX₁ inY₁ = pitkowPixelSet a p x y r inX₂ inY₂ →
      inX₁ = inX₂ ∧ inY₁ = inY₂) ∧
    (∀ v : Finset (EuclideanSpace ℝ (Fin 2)), v ⊆ a → IsRelevantPoint a v r p →
      ∃ inX inY : Bool, v = pitkowPixelSet a p x y r inX inY) := by
  classical
  refine ⟨fun inX inY ↦ ⟨fun z hz ↦ (mem_pitkowPixelSet_iff.mp hz).1, ?_⟩, ?_, ?_⟩
  · refine mem_frontier_possiblePos_of_inter (fun z hz ↦ (mem_pitkowPixelSet_iff.mp hz).1)
      hxa hya hne hr hpx hpy hother ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases mem_pitkowPixelSet_iff.mp hz with ⟨_, ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, hltz⟩⟩ <;>
        [exact hpx.le; exact hpy.le; exact hltz.le]
    · rcases Finset.mem_sdiff.mp hz with ⟨hza, hznot⟩
      rcases eq_or_ne z x with rfl | hzx; · exact hpx.ge
      rcases eq_or_ne z y with rfl | hzy; · exact hpy.ge
      by_contra hltz; push Not at hltz
      exact hznot (mem_pitkowPixelSet_iff.mpr ⟨hza, Or.inr (Or.inr ⟨hzx, hzy, hltz⟩)⟩)
  · intro inX₁ inY₁ inX₂ inY₂ heq
    have hx_iff := Finset.ext_iff.mp heq x; have hy_iff := Finset.ext_iff.mp heq y
    simp only [mem_pitkowPixelSet_iff, hxa, hya, true_and, ne_eq, not_true_eq_false, false_and,
      or_false, hne.symm, not_false_eq_true] at hx_iff hy_iff
    constructor <;> [cases inX₁ <;> cases inX₂ <;> simp_all; cases inY₁ <;> cases inY₂ <;> simp_all]
  · intro v hva hrel
    refine ⟨decide (x ∈ v), decide (y ∈ v), ?_⟩
    ext z; rw [mem_pitkowPixelSet_iff]
    constructor
    · intro hzv; refine ⟨hva hzv, ?_⟩
      rcases eq_or_ne z x with rfl | hzx; · exact Or.inl ⟨rfl, decide_eq_true hzv⟩
      rcases eq_or_ne z y with rfl | hzy; · exact Or.inr (Or.inl ⟨hzx, rfl, decide_eq_true hzv⟩)
      exact Or.inr (Or.inr ⟨hzx, hzy, lt_of_le_of_ne (hrel.1 z hzv) (hother z (hva hzv) hzx hzy)⟩)
    · rintro ⟨hza, ⟨rfl, hx⟩ | ⟨_, rfl, hy⟩ | ⟨hzx, hzy, hltz⟩⟩
      · exact of_decide_eq_true hx
      · exact of_decide_eq_true hy
      · by_contra hzv; exact absurd (hrel.2 z (Finset.mem_sdiff.mpr ⟨hza, hzv⟩)) (not_le.mpr hltz)

end RelevantIntersections

end Papers.arxiv_2512_05539
