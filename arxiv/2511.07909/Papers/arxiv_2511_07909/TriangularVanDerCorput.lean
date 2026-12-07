module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengjun Xu, Takashi Goda, "Constructive
   quasi-uniform sequences over triangles", arXiv:2511.07909 (v2),
   https://arxiv.org/abs/2511.07909v2, DOI: https://doi.org/10.1090/mcom/4259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07909.Defs

/-!
# Triangular van der Corput Sequences for `arXiv:2511.07909v2`

This module formalizes Section 3.2.1 (Algorithm 3, Lemmas 3.7–3.8, repaired Theorem 3.9, and
Remark 3.10 on the exact equilateral mesh ratio along `n = 4^k`) of Hengjun Xu and Takashi Goda,
*"Constructive quasi-uniform sequences over triangles"* (`arXiv:2511.07909v2`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Triangular van der Corput sequence (Algorithm 3, `alg:vdC`)**: `vdCStepPts`,
  `vdCSubtriangle`, `vdCLoop`, `vdCSeq`, the self-similar recursion `vdCSeq_four_mul_add`,
  domain containment `vdCSeq_mem_closedInterior`, and injectivity `vdCSeq_injective`.
* **Four-point covering and separation radii (Lemmas 3.7 and 3.8)**: `vdC_four_fillDistance` and
  `vdC_four_separationRadius`.
* **Repaired Theorem 3.9, quasi-uniformity, and Remark 3.10 equilateral exactness**:
  `vdC_pow_four_fillDistance`, `vdC_pow_four_separationRadius_ge`, `vdC_meshRatio_le_repaired`,
  `vdC_isQuasiUniformSeq`, and `vdC_pow_four_meshRatio_equilateral`.
-/

public section

open EuclideanGeometry Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2511_07909

/-! ### Triangular van der Corput sequence (Section 3.2.1, Algorithm 3) -/

section VanDerCorput

/-- One midpoint-subdivision step in Algorithm 3 (`alg:vdC`) choosing one of the four congruent
subtriangles (`d = 0` central, `d = 1, 2, 3` corner subtriangles). -/
noncomputable def vdCStepPts (d : Fin 4) (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  match d with
  | 0 => ![(1 / 2 : ℝ) • (pts 1 + pts 2), (1 / 2 : ℝ) • (pts 2 + pts 0),
      (1 / 2 : ℝ) • (pts 0 + pts 1)]
  | 1 => ![pts 0, (1 / 2 : ℝ) • (pts 0 + pts 1), (1 / 2 : ℝ) • (pts 0 + pts 2)]
  | 2 => ![pts 1, (1 / 2 : ℝ) • (pts 1 + pts 2), (1 / 2 : ℝ) • (pts 1 + pts 0)]
  | 3 => ![pts 2, (1 / 2 : ℝ) • (pts 2 + pts 0), (1 / 2 : ℝ) • (pts 2 + pts 1)]

/-- Definitional unfolding of `vdCStepPts`. -/
theorem vdCStepPts_def (d : Fin 4) (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vdCStepPts d pts =
      match d with
      | 0 => ![(1 / 2 : ℝ) • (pts 1 + pts 2), (1 / 2 : ℝ) • (pts 2 + pts 0),
          (1 / 2 : ℝ) • (pts 0 + pts 1)]
      | 1 => ![pts 0, (1 / 2 : ℝ) • (pts 0 + pts 1), (1 / 2 : ℝ) • (pts 0 + pts 2)]
      | 2 => ![pts 1, (1 / 2 : ℝ) • (pts 1 + pts 2), (1 / 2 : ℝ) • (pts 1 + pts 0)]
      | 3 => ![pts 2, (1 / 2 : ℝ) • (pts 2 + pts 0), (1 / 2 : ℝ) • (pts 2 + pts 1)] := by
  rfl

/-- Evaluation of `vdCStepPts` at `d = 0` (central subtriangle). -/
@[simp] theorem vdCStepPts_zero (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vdCStepPts 0 pts = ![(1 / 2 : ℝ) • (pts 1 + pts 2),
      (1 / 2 : ℝ) • (pts 2 + pts 0), (1 / 2 : ℝ) • (pts 0 + pts 1)] := by rfl

/-- Evaluation of `vdCStepPts` at `d = 1` (corner `0` subtriangle). -/
@[simp] theorem vdCStepPts_one (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vdCStepPts 1 pts =
      ![pts 0, (1 / 2 : ℝ) • (pts 0 + pts 1), (1 / 2 : ℝ) • (pts 0 + pts 2)] := by rfl

/-- Evaluation of `vdCStepPts` at `d = 2` (corner `1` subtriangle). -/
@[simp] theorem vdCStepPts_two (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vdCStepPts 2 pts =
      ![pts 1, (1 / 2 : ℝ) • (pts 1 + pts 2), (1 / 2 : ℝ) • (pts 1 + pts 0)] := by rfl

/-- Evaluation of `vdCStepPts` at `d = 3` (corner `2` subtriangle). -/
@[simp] theorem vdCStepPts_three (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vdCStepPts 3 pts =
      ![pts 2, (1 / 2 : ℝ) • (pts 2 + pts 0), (1 / 2 : ℝ) • (pts 2 + pts 1)] := by rfl

/-- Midpoint subdivision preserves affine independence in `ℝ²`. -/
theorem vdCStepPts_affineIndependent {pts : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hpts : AffineIndependent ℝ pts) (d : Fin 4) :
    AffineIndependent ℝ (vdCStepPts d pts) := by
  have hpts_eq : ![pts 0, pts 1, pts 2] = pts := by ext i; fin_cases i <;> rfl
  have h0 : stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) ≠ 0 :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent (pts 0) (pts 1) (pts 2)).mpr
      (hpts_eq ▸ hpts)
  have harea : stdPlaneOrientation.areaForm (vdCStepPts d pts 1 -ᵥ vdCStepPts d pts 0)
      (vdCStepPts d pts 2 -ᵥ vdCStepPts d pts 0) =
      (1 / 4 : ℝ) * stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) := by
    fin_cases d <;>
      simp [vsub_eq_sub, stdPlaneOrientation_areaForm_apply] <;> ring
  have hne : stdPlaneOrientation.areaForm (vdCStepPts d pts 1 -ᵥ vdCStepPts d pts 0)
      (vdCStepPts d pts 2 -ᵥ vdCStepPts d pts 0) ≠ 0 := by
    rw [harea]
    exact mul_ne_zero (by norm_num) h0
  have hind := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (vdCStepPts d pts 0) (vdCStepPts d pts 1) (vdCStepPts d pts 2)).mp hne
  have hstep_eq : ![vdCStepPts d pts 0, vdCStepPts d pts 1, vdCStepPts d pts 2] =
      vdCStepPts d pts := by ext i; fin_cases i <;> rfl
  exact hstep_eq ▸ hind

/-- The `d`-th congruent subtriangle produced by one midpoint-subdivision step of Algorithm 3. -/
noncomputable def vdCSubtriangle (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : Fin 4) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨vdCStepPts d t.points, vdCStepPts_affineIndependent t.independent d⟩

/-- Definitional unfolding of `vdCSubtriangle`. -/
theorem vdCSubtriangle_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : Fin 4) :
    vdCSubtriangle t d =
      ⟨vdCStepPts d t.points, vdCStepPts_affineIndependent t.independent d⟩ := by rfl

/-- Vertex family of `vdCSubtriangle t d`. -/
@[simp] theorem vdCSubtriangle_points (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (d : Fin 4) :
    (vdCSubtriangle t d).points = vdCStepPts d t.points := by rfl

/-- The `while i > 0` subdivision loop of Algorithm 3 (`alg:vdC`), extracting the base-4 digits
from least significant to most significant. -/
noncomputable def vdCLoop (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  if hi : i = 0 then pts
  else vdCLoop (vdCStepPts ⟨i % 4, Nat.mod_lt i (by decide)⟩ pts) (i / 4)
termination_by i
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hi) (by decide)

/-- Base case `i = 0` for `vdCLoop`. -/
@[simp] theorem vdCLoop_zero (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    vdCLoop pts 0 = pts := by rw [vdCLoop]; simp

/-- Recursive step for `vdCLoop` when `4 * m + d.1 ≠ 0`. -/
theorem vdCLoop_four_mul_add (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) {m : ℕ} {d : Fin 4}
    (h : 4 * m + d.1 ≠ 0) :
    vdCLoop pts (4 * m + d.1) = vdCLoop (vdCStepPts d pts) m := by
  conv_lhs => rw [vdCLoop]
  rw [dite_eq_right_of_eq_false (eq_false h)]
  have hd4 : d.1 < 4 := d.isLt
  have hd : (⟨(4 * m + d.1) % 4, Nat.mod_lt (4 * m + d.1) (by decide)⟩ : Fin 4) = d :=
    Fin.ext (by change (4 * m + d.1) % 4 = d.1; omega)
  rw [hd, show (4 * m + d.1) / 4 = m by omega]

/-- The triangular van der Corput sequence `(x_n)_{n ≥ 0}` on `t` generated by Algorithm 3. -/
noncomputable def vdCSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • (vdCLoop t.points n 0 + vdCLoop t.points n 1 + vdCLoop t.points n 2)

/-- Definitional unfolding of `vdCSeq`. -/
theorem vdCSeq_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    vdCSeq t n =
      (1 / 3 : ℝ) • (vdCLoop t.points n 0 + vdCLoop t.points n 1 + vdCLoop t.points n 2) := by
  rfl

private lemma centroid_eq_one_third_sum (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.centroid = (1 / 3 : ℝ) • (t.points 0 + t.points 1 + t.points 2) := by
  rw [← baryPoint_triangle_one_one_one, baryPoint_one_one_one, centroid_three_eq_smul_add]

/-- At `n = 0`, `vdCSeq t 0` equals the centroid of `t`. -/
@[simp] theorem vdCSeq_zero (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    vdCSeq t 0 = t.centroid := by
  rw [vdCSeq_def, vdCLoop_zero, centroid_eq_one_third_sum]

/-- Self-similarity recursion for `vdCSeq`: for all `m : ℕ` and `d : Fin 4`,
`vdCSeq t (4 * m + d.1) = vdCSeq (vdCSubtriangle t d) m`. -/
theorem vdCSeq_four_mul_add (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    (d : Fin 4) :
    vdCSeq t (4 * m + d.1) = vdCSeq (vdCSubtriangle t d) m := by
  by_cases h : 4 * m + d.1 = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ d = 0 := ⟨by omega, Fin.ext (by omega)⟩
    rw [Nat.mul_zero, Fin.val_zero, Nat.add_zero, vdCSeq_zero, vdCSeq_zero,
      centroid_eq_one_third_sum, centroid_eq_one_third_sum, vdCSubtriangle_points,
      vdCStepPts_zero]
    ext c; fin_cases c <;> simp <;> ring
  · rw [vdCSeq_def, vdCLoop_four_mul_add t.points h, vdCSeq_def, vdCSubtriangle_points]

private noncomputable def stepBaryWeights (d : Fin 4) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  match d with
  | 0 => ![(1 - w 0) / 2, (1 - w 1) / 2, (1 - w 2) / 2]
  | 1 => ![(1 + w 0) / 2, w 1 / 2, w 2 / 2]
  | 2 => ![w 2 / 2, (1 + w 0) / 2, w 1 / 2]
  | 3 => ![w 1 / 2, w 2 / 2, (1 + w 0) / 2]

private noncomputable def vdCBaryWeights (n : ℕ) : Fin 3 → ℝ :=
  if hn : n = 0 then ![1 / 3, 1 / 3, 1 / 3]
  else stepBaryWeights ⟨n % 4, Nat.mod_lt n (by decide)⟩ (vdCBaryWeights (n / 4))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

private lemma vdCBaryWeights_zero : vdCBaryWeights 0 = ![1 / 3, 1 / 3, 1 / 3] := by
  rw [vdCBaryWeights]; simp

private lemma vdCBaryWeights_four_mul_add (m : ℕ) (d : Fin 4) :
    vdCBaryWeights (4 * m + d.1) = stepBaryWeights d (vdCBaryWeights m) := by
  by_cases h : 4 * m + d.1 = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ d = 0 := ⟨by omega, Fin.ext (by omega)⟩
    ext i; fin_cases i <;> dsimp <;> simp [vdCBaryWeights_zero, stepBaryWeights] <;> norm_num
  · conv_lhs => rw [vdCBaryWeights]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    have hd4 : d.1 < 4 := d.isLt
    have hd : (⟨(4 * m + d.1) % 4, Nat.mod_lt (4 * m + d.1) (by decide)⟩ : Fin 4) = d :=
      Fin.ext (by change (4 * m + d.1) % 4 = d.1; omega)
    rw [hd, show (4 * m + d.1) / 4 = m by omega]

private lemma stepBaryWeights_comb (pts : Fin 3 → EuclideanSpace ℝ (Fin 2)) (d : Fin 4)
    {u : Fin 3 → ℝ} (hu_sum : ∑ m, u m = 1) (hu_nn : ∀ m, 0 ≤ u m) :
    (∑ m, stepBaryWeights d u m = 1) ∧ (∀ m, 0 ≤ stepBaryWeights d u m) ∧
      (∑ m, u m • vdCStepPts d pts m = ∑ m, stepBaryWeights d u m • pts m) ∧
      (∀ i : Fin 3, d.1 ≠ i.1 + 1 → stepBaryWeights d u i ≤ 1 / 2) := by
  rw [Fin.sum_univ_three] at hu_sum
  have hs0 : (1 - u 0) / 2 = (u 1 + u 2) / 2 := by linarith
  have hs1 : (1 - u 1) / 2 = (u 0 + u 2) / 2 := by linarith
  have hs2 : (1 - u 2) / 2 = (u 0 + u 1) / 2 := by linarith
  have ha0 : (1 + u 0) / 2 = u 0 + (u 1 + u 2) / 2 := by linarith
  refine ⟨by fin_cases d <;> simp [Fin.sum_univ_three, stepBaryWeights] <;> linarith,
    fun m ↦ by fin_cases d <;> fin_cases m <;> simp [stepBaryWeights] <;>
      linarith [hu_nn 0, hu_nn 1, hu_nn 2],
    ?_, fun i hi ↦ ?_⟩
  · fin_cases d <;> simp only [Fin.sum_univ_three, stepBaryWeights, hs0, hs1, hs2, ha0] <;>
      (ext c; fin_cases c <;> simp <;> ring)
  · fin_cases d <;> fin_cases i <;> dsimp only at hi ⊢ <;>
      first | exact absurd rfl hi | (simp [stepBaryWeights]; linarith [hu_nn 0, hu_nn 1, hu_nn 2])

private lemma vdCBaryWeights_pos_and_sum (n : ℕ) :
    (∀ i : Fin 3, 0 < vdCBaryWeights n i) ∧ ∑ i : Fin 3, vdCBaryWeights n i = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨fun i ↦ by fin_cases i <;> dsimp <;> simp [vdCBaryWeights_zero],
        by simp [vdCBaryWeights_zero, Fin.sum_univ_three]; norm_num⟩
    · let d : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
      obtain ⟨hpos, hsum⟩ := ih (n / 4) (Nat.div_lt_self hn_pos (by decide))
      rw [Fin.sum_univ_three] at hsum
      rw [show n = 4 * (n / 4) + d.1 by dsimp [d]; omega, vdCBaryWeights_four_mul_add]
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
          hmod | hmod | hmod | hmod
      · have hd0 : d = 0 := Fin.ext (by dsimp [d]; omega)
        rw [hd0]; refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simp [stepBaryWeights]; linarith⟩
        fin_cases i <;> dsimp <;> simp [stepBaryWeights] <;> linarith [hpos 0, hpos 1, hpos 2]
      · have hd1 : d = 1 := Fin.ext (by dsimp [d]; omega)
        rw [hd1]; refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simp [stepBaryWeights]; linarith⟩
        fin_cases i <;> dsimp <;> simp [stepBaryWeights] <;> linarith [hpos 0, hpos 1, hpos 2]
      · have hd2 : d = 2 := Fin.ext (by dsimp [d]; omega)
        rw [hd2]; refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simp [stepBaryWeights]; linarith⟩
        fin_cases i <;> dsimp <;> simp [stepBaryWeights] <;> linarith [hpos 0, hpos 1, hpos 2]
      · have hd3 : d = 3 := Fin.ext (by dsimp [d]; omega)
        rw [hd3]; refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simp [stepBaryWeights]; linarith⟩
        fin_cases i <;> dsimp <;> simp [stepBaryWeights] <;> linarith [hpos 0, hpos 1, hpos 2]

private lemma vdCSeq_eq_barySum (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    vdCSeq t n = ∑ i : Fin 3, vdCBaryWeights n i • t.points i := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [vdCSeq_zero, centroid_eq_one_third_sum, Fin.sum_univ_three, vdCBaryWeights_zero]
      ext c; fin_cases c <;> simp
    · let d : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
      rw [show n = 4 * (n / 4) + d.1 by dsimp [d]; omega, vdCSeq_four_mul_add,
        ih (n / 4) (Nat.div_lt_self hn_pos (by decide)) (vdCSubtriangle t d),
        vdCBaryWeights_four_mul_add, vdCSubtriangle_points]
      exact (stepBaryWeights_comb t.points d (vdCBaryWeights_pos_and_sum _).2
        (fun m ↦ ((vdCBaryWeights_pos_and_sum _).1 m).le)).2.2.1

private lemma stepBaryWeights_eq_iff {d d' : Fin 4} {u v : Fin 3 → ℝ}
    (hu : ∀ i, 0 < u i) (hu1 : ∑ i, u i = 1) (hv : ∀ i, 0 < v i) (hv1 : ∑ i, v i = 1) :
    stepBaryWeights d u = stepBaryWeights d' v ↔ d = d' ∧ u = v := by
  rw [Fin.sum_univ_three] at hu1 hv1
  refine ⟨fun hEq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := congr_fun hEq 0; have h1 := congr_fun hEq 1; have h2 := congr_fun hEq 2
  have hd : d = d' := by
    fin_cases d <;> fin_cases d' <;> simp [stepBaryWeights] at h0 h1 h2 <;>
      first | rfl | linarith [hu 0, hu 1, hu 2, hv 0, hv 1, hv 2]
  subst hd
  refine ⟨rfl, ?_⟩
  fin_cases d <;> simp [stepBaryWeights] at h0 h1 h2 <;> ext i <;> fin_cases i <;> simp <;>
    linarith

private lemma vdCBaryWeights_injective : Function.Injective vdCBaryWeights := by
  suffices h : ∀ N n n' : ℕ, n + n' ≤ N → vdCBaryWeights n = vdCBaryWeights n' → n = n' from
    fun n n' hEq ↦ h (n + n') n n' le_rfl hEq
  intro N; induction N with
  | zero => intro n n' _ _; omega
  | succ N ih =>
    intro n n' hle hEq
    by_cases hboth0 : n = 0 ∧ n' = 0
    · omega
    · let d : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
      let d' : Fin 4 := ⟨n' % 4, Nat.mod_lt n' (by decide)⟩
      rw [show n = 4 * (n / 4) + d.1 by dsimp [d]; omega,
        show n' = 4 * (n' / 4) + d'.1 by dsimp [d']; omega,
        vdCBaryWeights_four_mul_add, vdCBaryWeights_four_mul_add] at hEq
      obtain ⟨hd, hm_eq⟩ := (stepBaryWeights_eq_iff (vdCBaryWeights_pos_and_sum (n / 4)).1
        (vdCBaryWeights_pos_and_sum (n / 4)).2 (vdCBaryWeights_pos_and_sum (n' / 4)).1
        (vdCBaryWeights_pos_and_sum (n' / 4)).2).mp hEq
      have hd_val : n % 4 = n' % 4 := by
        simpa [d, d'] using congrArg Fin.val hd
      have hm_n : n / 4 = n' / 4 := ih (n / 4) (n' / 4) (by omega) hm_eq
      omega

/-- Every point of the triangular van der Corput sequence lies in `t.closedInterior`. -/
theorem vdCSeq_mem_closedInterior (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    vdCSeq t n ∈ t.closedInterior := by
  have ⟨hpos, hsum⟩ := vdCBaryWeights_pos_and_sum n
  rw [vdCSeq_eq_barySum, ← Finset.univ.affineCombination_eq_linear_combination t.points _ hsum]
  refine (Affine.Simplex.affineCombination_mem_closedInterior_iff hsum).mpr fun i ↦
    ⟨(hpos i).le, ?_⟩
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> dsimp <;> linarith [(hpos 0).le, (hpos 1).le, (hpos 2).le]

/-- The triangular van der Corput sequence `vdCSeq t` is injective. -/
theorem vdCSeq_injective (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (vdCSeq t) := by
  intro m n hmn
  have hsum_m := (vdCBaryWeights_pos_and_sum m).2
  have hsum_n := (vdCBaryWeights_pos_and_sum n).2
  rw [vdCSeq_eq_barySum, vdCSeq_eq_barySum,
    ← Finset.univ.affineCombination_eq_linear_combination t.points _ hsum_m,
    ← Finset.univ.affineCombination_eq_linear_combination t.points _ hsum_n] at hmn
  exact vdCBaryWeights_injective (funext fun i ↦
    (t.independent.affineCombination_eq_iff_eq hsum_m hsum_n).mp hmn i (Finset.mem_univ i))

end VanDerCorput

/-! ### Covering, separation, and repaired mesh-ratio bounds (Lemmas 3.7–3.8, Theorem 3.9) -/

section VanDerCorputBounds

/-- The initial 4-point van der Corput prefix set `{O, P_A, P_B, P_C}` of `t`. -/
noncomputable def vdCFourSet (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  seqPrefixSet (vdCSeq t) 4

/-- Definitional unfolding of `vdCFourSet`. -/
theorem vdCFourSet_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    vdCFourSet t = seqPrefixSet (vdCSeq t) 4 := by rfl

/-- Maximum median length `m_{\max} = \max\{m_0, m_1, m_2\}` of a planar triangle `t`. -/
noncomputable def maxMedLength (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  max (t.medLength 0) (max (t.medLength 1) (t.medLength 2))

/-- Definitional unfolding of `maxMedLength`. -/
theorem maxMedLength_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    maxMedLength t = max (t.medLength 0) (max (t.medLength 1) (t.medLength 2)) := by rfl

/-- Every median length of `t` is bounded above by `maxMedLength t`. -/
theorem medLength_le_maxMedLength (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    t.medLength i ≤ maxMedLength t := by
  rw [maxMedLength_def]; fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- `maxMedLength t` is strictly positive for any nondegenerate planar triangle `t`. -/
theorem maxMedLength_pos (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < maxMedLength t := (t.medLength_pos 0).trans_le (medLength_le_maxMedLength t 0)

/-- Minimum median length `m_{\min} = \min\{m_0, m_1, m_2\}` of a planar triangle `t`. -/
noncomputable def minMedLength (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  min (t.medLength 0) (min (t.medLength 1) (t.medLength 2))

/-- Definitional unfolding of `minMedLength`. -/
theorem minMedLength_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    minMedLength t = min (t.medLength 0) (min (t.medLength 1) (t.medLength 2)) := by rfl

/-- `minMedLength t` is at most every median length of `t`. -/
theorem minMedLength_le_medLength (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    minMedLength t ≤ t.medLength i := by
  rw [minMedLength_def]; fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- `minMedLength t` is strictly positive for any nondegenerate planar triangle `t`. -/
theorem minMedLength_pos (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < minMedLength t :=
  lt_min (t.medLength_pos 0) (lt_min (t.medLength_pos 1) (t.medLength_pos 2))

private lemma dist_point_centroid_eq_two_thirds_medLength
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    dist (t.points i) t.centroid = (2 / 3 : ℝ) * t.medLength i := by
  fin_cases i <;> dsimp
  · rw [t.dist_point_centroid_eq_two_thirds_dist_midpoint (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide),
      t.medLength_eq_dist_midpoint (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  · rw [t.dist_point_centroid_eq_two_thirds_dist_midpoint (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide),
      t.medLength_eq_dist_midpoint (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)]
  · rw [t.dist_point_centroid_eq_two_thirds_dist_midpoint (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide),
      t.medLength_eq_dist_midpoint (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)]

private lemma dist_centroid_le_two_thirds_maxMedLength
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ t.closedInterior) :
    dist x t.centroid ≤ (2 / 3 : ℝ) * maxMedLength t := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior,
    convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, dist_eq_norm,
    show (∑ i ∈ s, w i • t.points i) - t.centroid = ∑ i ∈ s, w i • (t.points i - t.centroid) by
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]]
  refine (norm_sum_le s _).trans ?_
  calc ∑ i ∈ s, ‖w i • (t.points i - t.centroid)‖
      = ∑ i ∈ s, w i * dist (t.points i) t.centroid := Finset.sum_congr rfl fun i hi ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw_nn i hi), dist_eq_norm]
    _ ≤ ∑ i ∈ s, w i * ((2 / 3 : ℝ) * maxMedLength t) := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (by
            rw [dist_point_centroid_eq_two_thirds_medLength]
            exact mul_le_mul_of_nonneg_left (medLength_le_maxMedLength t i) (by norm_num))
            (hw_nn i hi)
    _ = (2 / 3 : ℝ) * maxMedLength t := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma medLength_eq_norm_finRotate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    T.medLength i = ‖T.points i - (1 / 2 : ℝ) •
      (T.points (finRotate 3 i) + T.points (finRotate 3 (finRotate 3 i)))‖ := by
  have h01 : finRotate 3 0 = 1 := rfl
  have h12 : finRotate 3 1 = 2 := rfl
  have h20 : finRotate 3 2 = 0 := rfl
  fin_cases i <;> dsimp
  · rw [T.medLength_eq_dist_midpoint (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide),
      dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, h01, h12]; congr 1; module
  · rw [T.medLength_eq_dist_midpoint (i := 1) (j := 2) (k := 0)
        (by decide) (by decide) (by decide),
      dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, h12, h20]; congr 1; module
  · rw [T.medLength_eq_dist_midpoint (i := 2) (j := 0) (k := 1)
        (by decide) (by decide) (by decide),
      dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, h20, h01]; congr 1; module

private lemma vdCSubtriangle_medLength_eq
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : Fin 4) (i : Fin 3) :
    match d with
    | 0 => (vdCSubtriangle t 0).medLength i = t.medLength i / 2
    | 1 => (vdCSubtriangle t 1).medLength i = t.medLength i / 2
    | 2 => (vdCSubtriangle t 2).medLength i = t.medLength (finRotate 3 i) / 2
    | 3 => (vdCSubtriangle t 3).medLength i =
        t.medLength (finRotate 3 (finRotate 3 i)) / 2 := by
  have hsc : ∀ s : ℝ, |s| = 1 / 2 → ∀ u v : EuclideanSpace ℝ (Fin 2),
      u = s • v → ‖u‖ = ‖v‖ / 2 := by
    rintro s hs u v rfl; rw [norm_smul, Real.norm_eq_abs, hs]; ring
  fin_cases d <;> dsimp <;> fin_cases i <;>
    simp only [medLength_eq_norm_finRotate, vdCSubtriangle_points, vdCStepPts_zero,
      vdCStepPts_one, vdCStepPts_two, vdCStepPts_three]
  · exact hsc (-(1 / 2)) (by norm_num) _ _ (by ext c; fin_cases c <;> simp <;> ring)
  · exact hsc (-(1 / 2)) (by norm_num) _ _ (by ext c; fin_cases c <;> simp <;> ring)
  · exact hsc (-(1 / 2)) (by norm_num) _ _ (by ext c; fin_cases c <;> simp <;> ring)
  all_goals exact hsc (1 / 2) (by norm_num) _ _ (by ext c; fin_cases c <;> simp <;> ring)

private lemma maxMedLength_vdCSubtriangle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : Fin 4) :
    maxMedLength (vdCSubtriangle t d) = maxMedLength t / 2 := by
  have hdiv : ∀ x y z : ℝ, max (x / 2) (max (y / 2) (z / 2)) = max x (max y z) / 2 := fun x y z ↦ by
    simp only [div_eq_mul_inv]
    rw [← max_mul_of_nonneg _ _ (by norm_num), ← max_mul_of_nonneg _ _ (by norm_num)]
  have h0 := vdCSubtriangle_medLength_eq t d 0
  have h1 := vdCSubtriangle_medLength_eq t d 1
  have h2 := vdCSubtriangle_medLength_eq t d 2
  fin_cases d <;> dsimp at * <;>
    rw [maxMedLength_def, maxMedLength_def]
  · rw [h0, h1, h2, hdiv]
  · rw [h0, h1, h2, hdiv]
  · rw [h0, h1, h2, hdiv]
    change max (t.medLength 1) (max (t.medLength 2) (t.medLength 0)) / 2 = _; congr 1; ac_rfl
  · rw [h0, h1, h2, hdiv]
    change max (t.medLength 2) (max (t.medLength 0) (t.medLength 1)) / 2 = _; congr 1; ac_rfl

private lemma mem_vdCSubtriangle_exists_of_mem_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ t.closedInterior) :
    ∃ d : Fin 4, x ∈ (vdCSubtriangle t d).closedInterior := by
  rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq] at hx
  obtain ⟨w, hw_sum, hw_mem, rfl⟩ := hx
  rw [Finset.univ.affineCombination_eq_linear_combination t.points w hw_sum, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hw_sum
  have hw0 := Set.mem_Icc.mp (hw_mem 0); have hw1 := Set.mem_Icc.mp (hw_mem 1)
  have hw2 := Set.mem_Icc.mp (hw_mem 2)
  have hmem : ∀ (d : Fin 4) (u : Fin 3 → ℝ), (∑ i, u i = 1) → (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ i, u i • (vdCSubtriangle t d).points i =
        w 0 • t.points 0 + w 1 • t.points 1 + w 2 • t.points 2) →
      ∃ d' : Fin 4, (w 0 • t.points 0 + w 1 • t.points 1 + w 2 • t.points 2) ∈
        (vdCSubtriangle t d').closedInterior := fun d u h1 hm heq ↦
    ⟨d, by rw [← heq, ← Finset.univ.affineCombination_eq_linear_combination _ u h1]
           exact (Affine.Simplex.affineCombination_mem_closedInterior_iff h1).mpr hm⟩
  by_cases h0 : 1 / 2 ≤ w 0
  · refine hmem 1 ![w 0 - w 1 - w 2, 2 * w 1, 2 * w 2] (by simp [Fin.sum_univ_three]; linarith)
      (fun i ↦ by fin_cases i <;> simp <;> constructor <;> linarith)
      (by ext c; fin_cases c <;> simp [Fin.sum_univ_three, vdCSubtriangle_points] <;> ring)
  · by_cases h1 : 1 / 2 ≤ w 1
    · refine hmem 2 ![w 1 - w 2 - w 0, 2 * w 2, 2 * w 0] (by simp [Fin.sum_univ_three]; linarith)
        (fun i ↦ by fin_cases i <;> simp <;> constructor <;> linarith)
        (by ext c; fin_cases c <;> simp [Fin.sum_univ_three, vdCSubtriangle_points] <;> ring)
    · by_cases h2 : 1 / 2 ≤ w 2
      · refine hmem 3 ![w 2 - w 0 - w 1, 2 * w 0, 2 * w 1]
          (by simp [Fin.sum_univ_three]; linarith)
          (fun i ↦ by fin_cases i <;> simp <;> constructor <;> linarith)
          (by ext c; fin_cases c <;> simp [Fin.sum_univ_three, vdCSubtriangle_points] <;> ring)
      · refine hmem 0 ![w 1 + w 2 - w 0, w 0 + w 2 - w 1, w 0 + w 1 - w 2]
          (by simp [Fin.sum_univ_three]; linarith)
          (fun i ↦ by fin_cases i <;> simp <;> constructor <;> linarith)
          (by ext c; fin_cases c <;> simp [Fin.sum_univ_three, vdCSubtriangle_points] <;> ring)

private lemma seqPrefixSet_vdCSeq_pow_four_succ
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    seqPrefixSet (vdCSeq t) (4 ^ (k + 1)) =
      ⋃ d : Fin 4, seqPrefixSet (vdCSeq (vdCSubtriangle t d)) (4 ^ k) := by
  ext y; simp only [mem_seqPrefixSet_iff, Set.mem_iUnion]; constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨n % 4, Nat.mod_lt n (by decide)⟩, n / 4,
      Nat.div_lt_of_lt_mul (pow_succ' 4 k ▸ hn), ?_⟩
    rw [← vdCSeq_four_mul_add]; congr 1
    have hmod : (⟨n % 4, Nat.mod_lt n (by decide)⟩ : Fin 4).1 = n % 4 := rfl; omega
  · rintro ⟨d, m, hm, rfl⟩; have hd4 : d.1 < 4 := d.isLt
    refine ⟨4 * m + d.1, ?_, vdCSeq_four_mul_add t m d⟩; rw [pow_succ']; omega

private lemma quad_nonneg_on_unit_of_shortest_opp {a b c s : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hac : a ≤ c) (htri_b : b ≤ a + c) (htri_c : c ≤ a + b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 ≤
      9 * ((1 - s) * c ^ 2 + s * b ^ 2 - s * (1 - s) * a ^ 2) := by
  have hQ0 : 0 ≤ 7 * c ^ 2 - 2 * b ^ 2 + a ^ 2 := by
    have hbc : b ^ 2 ≤ (a + c) ^ 2 := sq_le_sq' (by linarith) htri_b
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (by linarith : 0 ≤ 5 * c + a)]
  have hQ1 : 0 ≤ 7 * b ^ 2 - 2 * c ^ 2 + a ^ 2 := by
    have hcb : c ^ 2 ≤ (a + b) ^ 2 := sq_le_sq' (by linarith) htri_c
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ 5 * b + a)]
  by_cases hc1 : a ^ 2 < b ^ 2 - c ^ 2
  · nlinarith [mul_nonneg hs0 (add_nonneg (by positivity : 0 ≤ 9 * a ^ 2 * s)
      (by linarith : 0 ≤ 9 * (b ^ 2 - c ^ 2 - a ^ 2)))]
  · by_cases hc2 : a ^ 2 < c ^ 2 - b ^ 2
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs1)
        (add_nonneg (by positivity : 0 ≤ 9 * a ^ 2 * (1 - s))
          (by linarith : 0 ≤ 9 * (c ^ 2 - b ^ 2 - a ^ 2)))]
    · set x := b ^ 2 - a ^ 2; set y := c ^ 2 - a ^ 2
      have hsq : (x - y) ^ 2 ≤ (a ^ 2) ^ 2 := by
        nlinarith [show x - y ≤ a ^ 2 by dsimp [x, y]; linarith,
          show -(a ^ 2) ≤ x - y by dsimp [x, y]; linarith]
      have hconst : 0 ≤ 4 * a ^ 2 * (7 * c ^ 2 - 2 * b ^ 2 + a ^ 2) -
          9 * (b ^ 2 - c ^ 2 - a ^ 2) ^ 2 := by
        have hx : 0 ≤ x := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
        have hy : 0 ≤ y := sub_nonneg.mpr (sq_le_sq' (by linarith) hac)
        nlinarith [show 4 * a ^ 2 * (7 * c ^ 2 - 2 * b ^ 2 + a ^ 2) -
          9 * (b ^ 2 - c ^ 2 - a ^ 2) ^ 2 =
          6 * a ^ 4 + 10 * a ^ 2 * (x + y) + 9 * ((a ^ 2) ^ 2 - (x - y) ^ 2) by
            dsimp [x, y]; ring]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp at hconst ⊢; nlinarith
      · have hmul : 0 ≤ 4 * a ^ 2 * (9 * ((1 - s) * c ^ 2 + s * b ^ 2 - s * (1 - s) * a ^ 2) -
            (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2)) := by
          nlinarith [sq_nonneg (6 * a ^ 2 * s + 3 * (b ^ 2 - c ^ 2 - a ^ 2))]
        linarith [nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 4 * a ^ 2)]

private lemma norm_convex_comb_sq (u v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ‖(1 - s) • u + s • v‖ ^ 2 =
      (1 - s) * ‖u‖ ^ 2 + s * ‖v‖ ^ 2 - s * (1 - s) * ‖u - v‖ ^ 2 := by
  have hinner : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by rw [norm_sub_sq_real]; ring
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (s * (1 - s)) * hinner

private lemma dist_vertex_ge_of_bary_le_half
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {i : Fin 3}
    (hi : t.medLength i = maxMedLength t) {y : EuclideanSpace ℝ (Fin 2)} {w : Fin 3 → ℝ}
    (hw_sum : ∑ m : Fin 3, w m = 1) (hw_nn : ∀ m : Fin 3, 0 ≤ w m)
    (hy : y = ∑ m : Fin 3, w m • t.points m) (hwi : w i ≤ 1 / 2) :
    maxMedLength t / 3 ≤ dist (t.points i) y := by
  have helper : ∀ j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      maxMedLength t / 3 ≤ dist (t.points i) y := fun j k hij hjk hik ↦ by
    have hperm : Finset.univ = ({i, j, k} : Finset (Fin 3)) := by
      ext m; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
    have hw_sum3 : w i + w j + w k = 1 := by
      rw [hperm, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
        Finset.sum_singleton] at hw_sum; linarith
    have hy3 : y = w i • t.points i + w j • t.points j + w k • t.points k := by
      rw [hy, hperm, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
        Finset.sum_singleton, add_assoc]
    set τ := w j + w k; have hτ : 1 / 2 ≤ τ := by dsimp [τ]; linarith
    have hτ_pos : 0 < τ := by linarith
    set s := w k / τ; have hs0 : 0 ≤ s := div_nonneg (hw_nn k) hτ_pos.le
    have hs1 : s ≤ 1 := (div_le_one hτ_pos).mpr (by dsimp [τ]; linarith [hw_nn j])
    set u := t.points i - t.points j; set v := t.points i - t.points k
    have h1s : 1 - s = w j / τ := by dsimp [s]; rw [one_sub_div hτ_pos.ne']; dsimp [τ]; ring
    have hdiff : t.points i - y = τ • ((1 - s) • u + s • v) := by
      calc t.points i - y = (1 - w i) • t.points i - w j • t.points j - w k • t.points k := by
            rw [hy3]; module
        _ = τ • ((1 - s) • u + s • v) := by
            rw [show 1 - w i = w j + w k by linarith, h1s, smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hτ_pos.ne', mul_div_cancel₀ _ hτ_pos.ne']; dsimp [u, v]; module
    set a := dist (t.points j) (t.points k)
    set b := dist (t.points i) (t.points k); set c := dist (t.points i) (t.points j)
    have hmi := t.apollonius_medLength hij hjk hik
    have hmj := t.apollonius_medLength hij.symm hik hjk
    have hmk := t.apollonius_medLength hik.symm hij hjk.symm
    rw [dist_comm (t.points j) (t.points i)] at hmj
    rw [dist_comm (t.points k) (t.points i), dist_comm (t.points k) (t.points j)] at hmk
    have hab : a ≤ b := (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by
      nlinarith [pow_le_pow_left₀ (t.medLength_pos j).le (hi ▸ medLength_le_maxMedLength t j) 2])
    have hac : a ≤ c := (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by
      nlinarith [pow_le_pow_left₀ (t.medLength_pos k).le (hi ▸ medLength_le_maxMedLength t k) 2])
    have hcomb := norm_convex_comb_sq u v s
    rw [show ‖u - v‖ = a by dsimp [a, u, v]; rw [dist_comm, dist_eq_norm]; congr 1; abel,
      ← dist_eq_norm, ← dist_eq_norm] at hcomb
    have hquad := quad_nonneg_on_unit_of_shortest_opp dist_nonneg hab hac
      ((dist_triangle (t.points i) (t.points j) (t.points k)).trans_eq (by dsimp [a, b, c]; ring))
      ((dist_triangle (t.points i) (t.points k) (t.points j)).trans_eq
        (by dsimp [a, b, c]; rw [dist_comm (t.points k) (t.points j)]; ring)) hs0 hs1
    have hroot : (2 / 3 : ℝ) * t.medLength i ≤ ‖(1 - s) • u + s • v‖ := by
      nlinarith [t.medLength_pos i, norm_nonneg ((1 - s) • u + s • v)]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hτ_pos.le, ← hi]
    nlinarith [t.medLength_pos i]
  fin_cases i <;> [exact helper 1 2 (by decide) (by decide) (by decide);
    exact helper 0 2 (by decide) (by decide) (by decide);
    exact helper 0 1 (by decide) (by decide) (by decide)]

private lemma dist_max_vertex_vdC_pow_four_ge
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {i : Fin 3}
    (hi : t.medLength i = maxMedLength t) {k : ℕ} (hk : 1 ≤ k) :
    ∀ y ∈ seqPrefixSet (vdCSeq t) (4 ^ k),
      maxMedLength t / (3 * 2 ^ (k - 1)) ≤ dist (t.points i) y := by
  induction k generalizing t i with
  | zero => omega
  | succ k ih =>
    intro y hy; rw [seqPrefixSet_vdCSeq_pow_four_succ, Set.mem_iUnion] at hy
    obtain ⟨d, hy_sub⟩ := hy
    by_cases hd_eq : d.1 = i.1 + 1
    · have hd_lt : i.1 + 1 < 4 := by omega
      rw [show d = ⟨i.1 + 1, hd_lt⟩ from Fin.ext hd_eq] at hy_sub
      let t' := vdCSubtriangle t ⟨i.1 + 1, hd_lt⟩
      have ht'0 : t'.points 0 = t.points i := by fin_cases i <;> rfl
      have hm0 : t'.medLength 0 = t.medLength i / 2 := by
        fin_cases i <;> [exact vdCSubtriangle_medLength_eq t 1 0;
          exact vdCSubtriangle_medLength_eq t 2 0; exact vdCSubtriangle_medLength_eq t 3 0]
      have ht'_max : t'.medLength 0 = maxMedLength t' := by
        rw [hm0, hi, maxMedLength_vdCSubtriangle]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [pow_zero, mem_seqPrefixSet_iff, Nat.lt_one_iff] at hy_sub
        obtain ⟨m, rfl, rfl⟩ := hy_sub
        rw [vdCSeq_zero, ← ht'0, dist_point_centroid_eq_two_thirds_medLength, hm0, hi]; norm_num
      · have hrec := ih t' ht'_max hk_pos y hy_sub
        rw [ht'0, maxMedLength_vdCSubtriangle] at hrec
        have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          cases k with | zero => omega | succ m => simp [pow_succ']
        simpa [hpow, div_div, mul_comm, mul_assoc, mul_left_comm] using hrec
    · have hy_ci : y ∈ (vdCSubtriangle t d).closedInterior := by
        rw [mem_seqPrefixSet_iff] at hy_sub; obtain ⟨m, -, rfl⟩ := hy_sub
        exact vdCSeq_mem_closedInterior (vdCSubtriangle t d) m
      rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq] at hy_ci
      obtain ⟨u, hu_sum, hu_mem, rfl⟩ := hy_ci
      rw [Finset.univ.affineCombination_eq_linear_combination _ u hu_sum, vdCSubtriangle_points]
      obtain ⟨hw_sum, hw_nn, hw_eq, hwi⟩ :=
        stepBaryWeights_comb t.points d hu_sum (fun m ↦ (Set.mem_Icc.mp (hu_mem m)).1)
      have hge := dist_vertex_ge_of_bary_le_half t hi hw_sum hw_nn hw_eq (hwi i hd_eq)
      have hpow_ge : (1 : ℝ) ≤ 2 ^ (k + 1 - 1) := one_le_pow₀ (by norm_num)
      exact (div_le_div_of_nonneg_left
        (maxMedLength_pos t).le (by norm_num) (by linarith)).trans hge

private lemma triangle_closedInterior_isBounded
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded t.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact (Set.finite_range t.points).isCompact_convexHull ℝ |>.isBounded

private lemma vdC_pow_four_fillDistance_le
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 1 ≤ k) :
    Metric.fillDistance (seqPrefixSet (vdCSeq t) (4 ^ k)) t.closedInterior ≤
      maxMedLength t / (3 * 2 ^ (k - 1)) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    have hne_ci : t.closedInterior.Nonempty := ⟨t.points 0,
      triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩
    rw [Metric.fillDistance_le_iff hne_ci (triangle_closedInterior_isBounded t)]
    intro x hx; obtain ⟨d, hxd⟩ := mem_vdCSubtriangle_exists_of_mem_closedInterior t hx
    have hsub_P : seqPrefixSet (vdCSeq (vdCSubtriangle t d)) (4 ^ k) ⊆
        seqPrefixSet (vdCSeq t) (4 ^ (k + 1)) := by
      rw [seqPrefixSet_vdCSeq_pow_four_succ]
      exact Set.subset_iUnion
        (fun d' : Fin 4 ↦ seqPrefixSet (vdCSeq (vdCSubtriangle t d')) (4 ^ k)) d
    refine (Metric.infDist_le_infDist_of_subset hsub_P
      (seqPrefixSet_nonempty _ (by positivity))).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0_mem : (vdCSubtriangle t d).centroid ∈
          seqPrefixSet (vdCSeq (vdCSubtriangle t d)) (4 ^ 0) :=
        mem_seqPrefixSet_iff.mpr ⟨0, by norm_num, vdCSeq_zero _⟩
      have hd := dist_centroid_le_two_thirds_maxMedLength (vdCSubtriangle t d) hxd
      rw [maxMedLength_vdCSubtriangle] at hd
      exact (Metric.infDist_le_dist_of_mem h0_mem).trans (hd.trans_eq (by norm_num))
    · have hfd := Metric.le_fillDistance_of_mem (triangle_closedInterior_isBounded _) hxd
        (X := seqPrefixSet (vdCSeq (vdCSubtriangle t d)) (4 ^ k))
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        cases k with | zero => omega | succ m => simp [pow_succ']
      refine hfd.trans ((ih (vdCSubtriangle t d) hk_pos).trans_eq ?_)
      rw [maxMedLength_vdCSubtriangle]; simp only [Nat.add_sub_cancel, hpow]; ring

/-- **Theorem 3.9 (exact covering radius for `4^k` points)** and **Lemma 3.7**:
for all `k ≥ 1`, `h(P_{4^k}; T) = m_{\max} / (3 * 2^{k-1})`. -/
theorem vdC_pow_four_fillDistance (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    Metric.fillDistance (seqPrefixSet (vdCSeq t) (4 ^ k)) t.closedInterior =
      maxMedLength t / (3 * 2 ^ (k - 1)) := by
  refine le_antisymm (vdC_pow_four_fillDistance_le t hk) ?_
  have ⟨i, hi_eq⟩ : ∃ i : Fin 3, t.medLength i = maxMedLength t := by
    rw [maxMedLength_def]
    rcases le_total (t.medLength 0) (max (t.medLength 1) (t.medLength 2)) with h0 | h0
    · rcases le_total (t.medLength 1) (t.medLength 2) with h1 | h1
      · exact ⟨2, by rw [max_eq_right h0, max_eq_right h1]⟩
      · exact ⟨1, by rw [max_eq_right h0, max_eq_left h1]⟩
    · exact ⟨0, by rw [max_eq_left h0]⟩
  exact ((Metric.le_infDist (seqPrefixSet_nonempty _ (by positivity))).mpr
    (dist_max_vertex_vdC_pow_four_ge t hi_eq hk)).trans
    (Metric.le_fillDistance_of_mem (triangle_closedInterior_isBounded t)
      (triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨i, rfl⟩)))

/-- **Lemma 3.7 (`lem:vdC_covering`)**: `h(P_4; T) = m_{\max} / 3`. -/
theorem vdC_four_fillDistance (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Metric.fillDistance (vdCFourSet t) t.closedInterior = maxMedLength t / 3 := by
  simpa [vdCFourSet_def] using vdC_pow_four_fillDistance t (k := 1) le_rfl

/-- **Lemma 3.8 (`lem:vdC_separation`)**: `q(P_4; T) = \min\{m_{\min} / 6, c_{\min} / 4\}`. -/
theorem vdC_four_separationRadius (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Metric.separationRadius (vdCFourSet t) =
      min (minMedLength t / 6) (t.shortestSide / 4) := by
  have hpt : ∀ i : Fin 3,
      vdCSeq t (i.1 + 1) = (1 / 2 : ℝ) • t.points i + (1 / 2 : ℝ) • t.centroid := fun i ↦ by
    have h := (vdCSeq_four_mul_add t 0 ⟨i.1 + 1, by omega⟩).trans (vdCSeq_zero _)
    rw [Nat.mul_zero, Nat.zero_add, centroid_eq_one_third_sum, vdCSubtriangle_points] at h
    rw [h, centroid_eq_one_third_sum]; fin_cases i <;> ext c <;> simp [Fin.mk_one] <;> ring
  have hm_eq : ∀ j : Fin 3,
      dist (vdCSeq t 0) (vdCSeq t (j.1 + 1)) = t.medLength j / 3 := fun j ↦ by
    rw [vdCSeq_zero, hpt j, dist_eq_norm,
      show t.centroid - ((1 / 2 : ℝ) • t.points j + (1 / 2 : ℝ) • t.centroid) =
        (1 / 2 : ℝ) • (t.centroid - t.points j) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm,
      dist_point_centroid_eq_two_thirds_medLength]; ring
  have hp_eq : ∀ i j : Fin 3,
      dist (vdCSeq t (i.1 + 1)) (vdCSeq t (j.1 + 1)) = dist (t.points i) (t.points j) / 2 :=
    fun i j ↦ by
      rw [hpt i, hpt j, dist_eq_norm,
        show (1 / 2 : ℝ) • t.points i + (1 / 2 : ℝ) • t.centroid -
          ((1 / 2 : ℝ) • t.points j + (1 / 2 : ℝ) • t.centroid) =
          (1 / 2 : ℝ) • (t.points i - t.points j) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]; ring
  let S := (fun p : vdCFourSet t × vdCFourSet t ↦ dist p.1.1 p.2.1) ''
    {p : vdCFourSet t × vdCFourSet t | p.1 ≠ p.2}
  have hS_ne : S.Nonempty := ⟨dist (vdCSeq t 0) (vdCSeq t 1),
    ⟨⟨vdCSeq t 0, vdCFourSet_def t ▸ mem_seqPrefixSet_iff.mpr ⟨0, by decide, rfl⟩⟩,
      ⟨vdCSeq t 1, vdCFourSet_def t ▸ mem_seqPrefixSet_iff.mpr ⟨1, by decide, rfl⟩⟩⟩,
    fun h ↦ absurd (vdCSeq_injective t (congrArg Subtype.val h)) (by decide), rfl⟩
  rw [Metric.separationRadius_def]; refine le_antisymm ?_ ?_
  · have hpair : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j →
        sInf S ≤ dist (vdCSeq t i) (vdCSeq t j) := fun i j hi hj hij ↦
      csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
        ⟨⟨⟨vdCSeq t i, vdCFourSet_def t ▸ mem_seqPrefixSet_iff.mpr ⟨i, hi, rfl⟩⟩,
          ⟨vdCSeq t j, vdCFourSet_def t ▸ mem_seqPrefixSet_iff.mpr ⟨j, hj, rfl⟩⟩⟩,
          fun h ↦ hij (vdCSeq_injective t (congrArg Subtype.val h)), rfl⟩
    have hm_le : sInf S ≤ minMedLength t / 3 := by
      rw [minMedLength_def, le_div_iff₀ (by norm_num), le_min_iff]
      exact ⟨by linarith [(hpair 0 1 (by decide) (by decide) (by decide)).trans_eq (hm_eq 0)],
        le_min (by linarith [(hpair 0 2 (by decide) (by decide) (by decide)).trans_eq (hm_eq 1)])
          (by linarith [(hpair 0 3 (by decide) (by decide) (by decide)).trans_eq (hm_eq 2)])⟩
    have hc_le : sInf S ≤ t.shortestSide / 2 := by
      rw [t.shortestSide_def, le_div_iff₀ (by norm_num), le_min_iff]
      exact ⟨by linarith [(hpair 1 2 (by decide) (by decide) (by decide)).trans_eq (hp_eq 0 1)],
        le_min (by linarith [(hpair 2 3 (by decide) (by decide) (by decide)).trans_eq (hp_eq 1 2)])
          (by linarith [(hpair 3 1 (by decide) (by decide) (by decide)).trans_eq (hp_eq 2 0)])⟩
    exact le_min (by linarith) (by linarith)
  · suffices h : min (minMedLength t / 3) (t.shortestSide / 2) ≤ sInf S by
      rcases min_le_iff.mp h with h1 | h2
      · linarith [min_le_left (minMedLength t / 6) (t.shortestSide / 4)]
      · linarith [min_le_right (minMedLength t / 6) (t.shortestSide / 4)]
    refine le_csInf hS_ne ?_; rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, rfl⟩
    rw [vdCFourSet_def, mem_seqPrefixSet_iff] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (congrArg (vdCSeq t) h))
    have hcase : ∀ a b : ℕ, a < 4 → b < 4 → a < b →
        min (minMedLength t / 3) (t.shortestSide / 2) ≤ dist (vdCSeq t a) (vdCSeq t b) := by
      intro a b ha hb hab
      have hm_b : ∀ k : Fin 3, min (minMedLength t / 3) (t.shortestSide / 2) ≤
          t.medLength k / 3 := fun k ↦ (min_le_left _ _).trans
        (div_le_div_of_nonneg_right (minMedLength_le_medLength t k) (by norm_num))
      have hc_b : ∀ p q : Fin 3, p ≠ q → min (minMedLength t / 3) (t.shortestSide / 2) ≤
          dist (t.points p) (t.points q) / 2 := fun p q hpq ↦
        (min_le_right _ _).trans
          (div_le_div_of_nonneg_right (t.shortestSide_le_dist hpq) (by norm_num))
      interval_cases a <;> interval_cases b <;> try omega
      · exact (hm_b 0).trans_eq (hm_eq 0).symm
      · exact (hm_b 1).trans_eq (hm_eq 1).symm
      · exact (hm_b 2).trans_eq (hm_eq 2).symm
      · exact (hc_b 0 1 (by decide)).trans_eq (hp_eq 0 1).symm
      · exact (hc_b 0 2 (by decide)).trans_eq (hp_eq 0 2).symm
      · exact (hc_b 1 2 (by decide)).trans_eq (hp_eq 1 2).symm
    dsimp only; rcases hij.lt_or_gt with hlt | hgt
    · exact hcase i j hi hj hlt
    · rw [dist_comm]; exact hcase j i hj hi hgt

private lemma vdCBaryWeights_int_repr (k n : ℕ) (hn : n < 4 ^ k) :
    ∃ w : Fin 3 → ℤ, (∑ i : Fin 3, w i = 3 * (2 : ℤ) ^ k) ∧
      (3 ∣ w 0 - w 1) ∧ (3 ∣ w 1 - w 2) ∧
      ∀ i : Fin 3, vdCBaryWeights n i = (w i : ℝ) / (3 * (2 : ℝ) ^ k) := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    exact ⟨![1, 1, 1], by simp [Fin.sum_univ_three], by simp, by simp,
      fun i ↦ by fin_cases i <;> simp [vdCBaryWeights_zero]⟩
  | succ k ih =>
    let d : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
    obtain ⟨u, hu_sum, h01, h12, hu_eq⟩ := ih (n / 4) (Nat.div_lt_of_lt_mul (pow_succ' 4 k ▸ hn))
    have h20 : (3 : ℤ) ∣ u 2 - u 0 := by
      have h : u 2 - u 0 = -(u 0 - u 1) - (u 1 - u 2) := by ring
      rw [h]
      exact dvd_sub (dvd_neg.mpr h01) h12
    rw [show n = 4 * (n / 4) + d.1 by dsimp [d]; omega, vdCBaryWeights_four_mul_add]
    have hu_sum' : u 0 + u 1 + u 2 = 3 * (2 : ℤ) ^ k := by
      simpa [Fin.sum_univ_three, add_assoc] using hu_sum
    have hden_ne : (3 * (2 : ℝ) ^ k) ≠ 0 := by positivity
    have hpow_real : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
    have hpow_int : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
        hmod | hmod | hmod | hmod
    · have hd0 : d = 0 := Fin.ext (by dsimp [d]; omega)
      refine ⟨![3 * (2 : ℤ) ^ k - u 0, 3 * (2 : ℤ) ^ k - u 1, 3 * (2 : ℤ) ^ k - u 2],
        by simp [Fin.sum_univ_three, hpow_int]; linarith, ?_, ?_,
        fun i ↦ by rw [hd0]; fin_cases i <;> dsimp <;>
          simp [stepBaryWeights, hu_eq, hpow_real] <;> field_simp [hden_ne]⟩
      · change (3 : ℤ) ∣ (3 * 2 ^ k - u 0) - (3 * 2 ^ k - u 1)
        rw [show (3 * (2 : ℤ) ^ k - u 0) - (3 * (2 : ℤ) ^ k - u 1) = -(u 0 - u 1) by ring]
        exact dvd_neg.mpr h01
      · change (3 : ℤ) ∣ (3 * 2 ^ k - u 1) - (3 * 2 ^ k - u 2)
        rw [show (3 * (2 : ℤ) ^ k - u 1) - (3 * (2 : ℤ) ^ k - u 2) = -(u 1 - u 2) by ring]
        exact dvd_neg.mpr h12
    · have hd1 : d = 1 := Fin.ext (by dsimp [d]; omega)
      refine ⟨![3 * (2 : ℤ) ^ k + u 0, u 1, u 2],
        by simp [Fin.sum_univ_three, hpow_int]; linarith, ?_, h12,
        fun i ↦ by rw [hd1]; fin_cases i <;> dsimp <;>
          simp [stepBaryWeights, hu_eq, hpow_real] <;> field_simp [hden_ne]⟩
      change (3 : ℤ) ∣ (3 * 2 ^ k + u 0) - u 1
      rw [show 3 * (2 : ℤ) ^ k + u 0 - u 1 = 3 * 2 ^ k + (u 0 - u 1) by ring]
      exact dvd_add (dvd_mul_right 3 _) h01
    · have hd2 : d = 2 := Fin.ext (by dsimp [d]; omega)
      refine ⟨![u 2, 3 * (2 : ℤ) ^ k + u 0, u 1],
        by simp [Fin.sum_univ_three, hpow_int]; linarith, ?_, ?_,
        fun i ↦ by rw [hd2]; fin_cases i <;> dsimp <;>
          simp [stepBaryWeights, hu_eq, hpow_real] <;> field_simp [hden_ne]⟩
      · change (3 : ℤ) ∣ u 2 - (3 * 2 ^ k + u 0)
        rw [show u 2 - (3 * (2 : ℤ) ^ k + u 0) = (u 2 - u 0) - 3 * 2 ^ k by ring]
        exact dvd_sub h20 (dvd_mul_right 3 _)
      · change (3 : ℤ) ∣ (3 * 2 ^ k + u 0) - u 1
        rw [show 3 * (2 : ℤ) ^ k + u 0 - u 1 = 3 * 2 ^ k + (u 0 - u 1) by ring]
        exact dvd_add (dvd_mul_right 3 _) h01
    · have hd3 : d = 3 := Fin.ext (by dsimp [d]; omega)
      refine ⟨![u 1, u 2, 3 * (2 : ℤ) ^ k + u 0],
        by simp [Fin.sum_univ_three, hpow_int]; linarith, h12, ?_,
        fun i ↦ by rw [hd3]; fin_cases i <;> dsimp <;>
          simp [stepBaryWeights, hu_eq, hpow_real] <;> field_simp [hden_ne]⟩
      change (3 : ℤ) ∣ u 2 - (3 * 2 ^ k + u 0)
      rw [show u 2 - (3 * (2 : ℤ) ^ k + u 0) = (u 2 - u 0) - 3 * 2 ^ k by ring]
      exact dvd_sub h20 (dvd_mul_right 3 _)

private lemma norm_int_comb_ge_two_area_div_longestSide
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m₀ m₁ : ℤ} (hm : m₀ ≠ 0 ∨ m₁ ≠ 0) :
    2 * t.area / t.longestSide ≤
      ‖(m₀ : ℝ) • (t.points 0 - t.points 2) + (m₁ : ℝ) • (t.points 1 - t.points 2)‖ := by
  set v := (m₀ : ℝ) • (t.points 0 - t.points 2) + (m₁ : ℝ) • (t.points 1 - t.points 2)
  have harea_eq : |stdPlaneOrientation.areaForm (t.points 0 - t.points 2)
      (t.points 1 - t.points 2)| = 2 * t.area := by
    have h1 : t.area = |t.toPolygon.signedArea stdPlaneOrientation| := by
      rw [t.area_def, t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]
    have h2 := Polygon.signedArea_three stdPlaneOrientation t.toPolygon
    have h3 : stdPlaneOrientation.areaForm (t.points 0 - t.points 2) (t.points 1 - t.points 2) =
        stdPlaneOrientation.areaForm (t.points 1 -ᵥ t.points 0) (t.points 2 -ᵥ t.points 0) := by
      simp [vsub_eq_sub, stdPlaneOrientation_areaForm_apply]; ring
    have hv0 : t.toPolygon.vertices 0 = t.points 0 := rfl
    have hv1 : t.toPolygon.vertices 1 = t.points 1 := rfl
    have hv2 : t.toPolygon.vertices 2 = t.points 2 := rfl
    rw [h1, h2, hv0, hv1, hv2, h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring
  have hlong_pos : 0 < t.longestSide :=
    (t.dist_points_pos (by decide : (0 : Fin 3) ≠ 1)).trans_le (t.dist_le_longestSide 0 1)
  have hbound : ∀ (p q : Fin 3) (m : ℤ), m ≠ 0 →
      |stdPlaneOrientation.areaForm (t.points q - t.points 2) (t.points p - t.points 2)| =
        2 * t.area →
      stdPlaneOrientation.areaForm (t.points q - t.points 2) v =
        (m : ℝ) * stdPlaneOrientation.areaForm (t.points q - t.points 2)
          (t.points p - t.points 2) →
      2 * t.area / t.longestSide ≤ ‖v‖ := fun p q m hm_ne hq_area hform ↦ by
    have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    have h1 : 2 * t.area ≤ |stdPlaneOrientation.areaForm (t.points q - t.points 2) v| := by
      rw [hform, abs_mul, hq_area]
      exact le_mul_of_one_le_left (mul_nonneg (by norm_num) t.area_pos.le) hm_ge
    have h2 : |stdPlaneOrientation.areaForm (t.points q - t.points 2) v| ≤
        ‖t.points q - t.points 2‖ * ‖v‖ := by
      rw [stdPlaneOrientation.abs_areaForm_eq_norm_mul_norm_mul_sin_angle]
      exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
    exact (div_le_iff₀' hlong_pos).mpr (h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (by rw [← dist_eq_norm]; exact t.dist_le_longestSide q 2) (norm_nonneg v))))
  rcases hm with hm0 | hm1
  · exact hbound 0 1 m₀ hm0 (by rw [stdPlaneOrientation.areaForm_swap, abs_neg, harea_eq])
      (by dsimp [v]; rw [map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self,
        smul_zero, add_zero, smul_eq_mul])
  · exact hbound 1 0 m₁ hm1 harea_eq
      (by dsimp [v]; rw [map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self,
        smul_zero, zero_add, smul_eq_mul])

/-- Lower bound on the separation radius of `P_{4^k}` for `k ≥ 1` (repaired Theorem 3.9). -/
theorem vdC_pow_four_separationRadius_ge (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    t.area / (3 * 2 ^ k * t.longestSide) ≤
      Metric.separationRadius (seqPrefixSet (vdCSeq t) (4 ^ k)) := by
  let X := seqPrefixSet (vdCSeq t) (4 ^ k)
  let S := (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := seqPrefixSet_nontrivial
      (le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hk))
      (vdCSeq_injective t).injOn
    exact ⟨dist x y, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, fun h ↦ hxy (congrArg Subtype.val h), rfl⟩
  have hlong_pos : 0 < t.longestSide :=
    (t.dist_points_pos (by decide : (0 : Fin 3) ≠ 1)).trans_le (t.dist_le_longestSide 0 1)
  have hpair : 2 * (t.area / (3 * (2 : ℝ) ^ k * t.longestSide)) ≤ sInf S := by
    refine le_csInf hS_ne ?_; rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, rfl⟩
    rw [mem_seqPrefixSet_iff] at hx hy; obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (congrArg (vdCSeq t) h))
    obtain ⟨ui, hui_sum, -, -, hui_eq⟩ := vdCBaryWeights_int_repr k i hi
    obtain ⟨uj, huj_sum, -, -, huj_eq⟩ := vdCBaryWeights_int_repr k j hj
    have hsum_ui : ui 0 + ui 1 + ui 2 = 3 * (2 : ℤ) ^ k := by
      simpa [Fin.sum_univ_three, add_assoc] using hui_sum
    have hsum_uj : uj 0 + uj 1 + uj 2 = 3 * (2 : ℤ) ^ k := by
      simpa [Fin.sum_univ_three, add_assoc] using huj_sum
    have hne_pair : ui 0 - uj 0 ≠ 0 ∨ ui 1 - uj 1 ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hu0 := sub_eq_zero.mp hzero.1; have hu1 := sub_eq_zero.mp hzero.2
      exact hij (vdCBaryWeights_injective
        (by ext m; fin_cases m <;> simp [hui_eq, huj_eq, hu0, hu1, show ui 2 = uj 2 by linarith]))
    have hdiff : vdCSeq t i - vdCSeq t j = (1 / (3 * (2 : ℝ) ^ k)) •
        (((ui 0 - uj 0 : ℤ) : ℝ) • (t.points 0 - t.points 2) +
          ((ui 1 - uj 1 : ℤ) : ℝ) • (t.points 1 - t.points 2)) := by
      rw [vdCSeq_eq_barySum, vdCSeq_eq_barySum, Fin.sum_univ_three, Fin.sum_univ_three,
        hui_eq 0, hui_eq 1, hui_eq 2, huj_eq 0, huj_eq 1, huj_eq 2]
      have hu2R : (ui 2 : ℝ) - (uj 2 : ℝ) = -((ui 0 : ℝ) - (uj 0 : ℝ)) -
          ((ui 1 : ℝ) - (uj 1 : ℝ)) := by exact_mod_cast (by linarith : ui 2 - uj 2 = _)
      ext c; fin_cases c <;> simp <;>
        [linear_combination ((t.points 2).ofLp 0 / (3 * (2 : ℝ) ^ k)) * hu2R;
         linear_combination ((t.points 2).ofLp 1 / (3 * (2 : ℝ) ^ k)) * hu2R]
    dsimp only; rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * (t.area / (3 * (2 : ℝ) ^ k * t.longestSide))
        = (1 / (3 * (2 : ℝ) ^ k)) * (2 * t.area / t.longestSide) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (norm_int_comb_ge_two_area_div_longestSide t hne_pair) (by positivity)
  rw [Metric.separationRadius_def]; linarith

private lemma separationRadius_anti_subset {E : Type*} [PseudoMetricSpace E]
    {X Y : Set E} (hXY : X ⊆ Y) (hX_nt : X.Nontrivial) :
    Metric.separationRadius Y ≤ Metric.separationRadius X := by
  let SX := (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}
  let SY := (fun p : Y × Y ↦ dist p.1.1 p.2.1) '' {p : Y × Y | p.1 ≠ p.2}
  have hSX_ne : SX.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hX_nt
    exact ⟨dist x y, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, fun h ↦ hxy (congrArg Subtype.val h), rfl⟩
  rw [Metric.separationRadius_def, Metric.separationRadius_def]
  exact mul_le_mul_of_nonneg_left (csInf_le_csInf ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
    hSX_ne (by rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, rfl⟩
               exact ⟨⟨⟨x, hXY hx⟩, ⟨y, hXY hy⟩⟩,
                 fun h ↦ hxy (Subtype.ext (by simpa using congrArg Subtype.val h)), rfl⟩))
    (by norm_num)

private lemma exists_pow_four_sandwich {n : ℕ} (hn : 4 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 4 ^ k ≤ n ∧ n < 4 ^ (k + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · exact ⟨1, le_rfl, by omega, by omega⟩
    · obtain ⟨k, hk, hlo, hhi⟩ := ih (n / 4) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      exact ⟨k + 1, by omega, by rw [pow_succ']; omega, by rw [pow_succ']; omega⟩

/-- **Repaired Theorem 3.9 (`thm:vdC`)**: for all `n ≥ 4`, the mesh ratio of the first `n`
points of the triangular van der Corput sequence satisfies
`ρ(P_n; T) ≤ 4 m_{\max} \max\{2/(3 c_{\min}), c_{\max} / \mathrm{Area}(T)\}` where
`c_{\max} = \text{longestSide}(T)`. -/
theorem vdC_meshRatio_le_repaired (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} (hn : 4 ≤ n) :
    Metric.meshRatio (seqPrefixSet (vdCSeq t) n) t.closedInterior ≤
      4 * maxMedLength t * max (2 / (3 * t.shortestSide)) (t.longestSide / t.area) := by
  obtain ⟨k, hk, hlo, hhi⟩ := exists_pow_four_sandwich hn
  have hh := (Metric.fillDistance_anti_left (seqPrefixSet_nonempty _ (by positivity))
    (seqPrefixSet_mono (vdCSeq t) hlo) (triangle_closedInterior_isBounded t)).trans
    (vdC_pow_four_fillDistance t hk).le
  have hq := (vdC_pow_four_separationRadius_ge t (k := k + 1) (by omega)).trans
    (separationRadius_anti_subset (seqPrefixSet_mono (vdCSeq t) hhi.le)
      (seqPrefixSet_nontrivial (by omega) (vdCSeq_injective t).injOn))
  have hlong_pos : 0 < t.longestSide :=
    (t.dist_points_pos (by decide : (0 : Fin 3) ≠ 1)).trans_le (t.dist_le_longestSide 0 1)
  have hq_pos : 0 < t.area / (3 * 2 ^ (k + 1) * t.longestSide) :=
    div_pos t.area_pos (by positivity)
  have hpow_ratio : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
    cases k with | zero => omega | succ m => simp [pow_succ']; ring
  rw [Metric.meshRatio_def]
  calc Metric.fillDistance (seqPrefixSet (vdCSeq t) n) t.closedInterior /
        Metric.separationRadius (seqPrefixSet (vdCSeq t) n)
      ≤ (maxMedLength t / (3 * 2 ^ (k - 1))) / (t.area / (3 * 2 ^ (k + 1) * t.longestSide)) :=
        div_le_div₀ (div_nonneg (maxMedLength_pos t).le (by positivity)) hh hq_pos hq
    _ = 4 * maxMedLength t * (t.longestSide / t.area) := by
        rw [hpow_ratio]; have hk_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have ha_ne : t.area ≠ 0 := t.area_pos.ne'; field_simp [hk_ne, ha_ne]
    _ ≤ 4 * maxMedLength t * max (2 / (3 * t.shortestSide)) (t.longestSide / t.area) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [(maxMedLength_pos t).le])

/-- The triangular van der Corput sequence `vdCSeq t` is a quasi-uniform infinite sequence over
`t.closedInterior`. -/
theorem vdC_isQuasiUniformSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsQuasiUniformSeq (vdCSeq t) t.closedInterior := by
  rw [isQuasiUniformSeq_iff]; refine ⟨vdCSeq_mem_closedInterior t, vdCSeq_injective t, ?_⟩
  let C : ℝ := max 1 (max (Metric.meshRatio (seqPrefixSet (vdCSeq t) 2) t.closedInterior)
    (max (Metric.meshRatio (seqPrefixSet (vdCSeq t) 3) t.closedInterior)
      (4 * maxMedLength t * max (2 / (3 * t.shortestSide)) (t.longestSide / t.area))))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (vdC_meshRatio_le_repaired t hn4).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma int_eisenstein_ge_three_of_dvd {m₀ m₁ : ℤ}
    (hdvd : (3 : ℤ) ∣ m₀ - m₁) (hne : m₀ ≠ 0 ∨ m₁ ≠ 0) :
    3 ≤ m₀ ^ 2 + m₀ * m₁ + m₁ ^ 2 := by
  rcases hdvd with ⟨q, hq⟩
  have hm0 : m₀ = m₁ + 3 * q := by linarith
  have hid : m₀ ^ 2 + m₀ * m₁ + m₁ ^ 2 = 3 * (m₁ ^ 2 + 3 * q * m₁ + 3 * q ^ 2) := by
    rw [hm0]; ring
  have hpos : 1 ≤ m₁ ^ 2 + 3 * q * m₁ + 3 * q ^ 2 := by
    by_contra! hle
    have h4 : 4 * (m₁ ^ 2 + 3 * q * m₁ + 3 * q ^ 2) ≤ 0 := by omega
    have hsq : (2 * m₁ + 3 * q) ^ 2 + 3 * q ^ 2 = 4 * (m₁ ^ 2 + 3 * q * m₁ + 3 * q ^ 2) := by ring
    have hq0 : q = 0 := by nlinarith [sq_nonneg (2 * m₁ + 3 * q)]
    have hm10 : m₁ = 0 := by nlinarith [sq_nonneg q, hq0]
    have hm00 : m₀ = 0 := by linarith
    rcases hne with h | h <;> exact h (by assumption)
  linarith

private lemma vdCSeq_four_mul (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    vdCSeq t (4 * m) = (1 / 2 : ℝ) • (t.points 0 + t.points 1 + t.points 2) -
      (1 / 2 : ℝ) • vdCSeq t m := by
  have hs := vdCSeq_eq_barySum (vdCSubtriangle t 0) m
  have hm : 4 * m = 4 * m + (0 : Fin 4).val := by simp
  rw [hm, vdCSeq_four_mul_add t m 0, hs, Fin.sum_univ_three, vdCSubtriangle_points,
    vdCStepPts_zero, vdCSeq_eq_barySum t m, Fin.sum_univ_three]
  have hp0 : (![(1 / 2 : ℝ) • (t.points 1 + t.points 2),
      (1 / 2 : ℝ) • (t.points 2 + t.points 0),
      (1 / 2 : ℝ) • (t.points 0 + t.points 1)] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 0 =
      (1 / 2 : ℝ) • (t.points 1 + t.points 2) := rfl
  have hp1 : (![(1 / 2 : ℝ) • (t.points 1 + t.points 2),
      (1 / 2 : ℝ) • (t.points 2 + t.points 0),
      (1 / 2 : ℝ) • (t.points 0 + t.points 1)] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 1 =
      (1 / 2 : ℝ) • (t.points 2 + t.points 0) := rfl
  have hp2 : (![(1 / 2 : ℝ) • (t.points 1 + t.points 2),
      (1 / 2 : ℝ) • (t.points 2 + t.points 0),
      (1 / 2 : ℝ) • (t.points 0 + t.points 1)] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 2 =
      (1 / 2 : ℝ) • (t.points 0 + t.points 1) := rfl
  have hsum := (vdCBaryWeights_pos_and_sum m).2
  rw [Fin.sum_univ_three] at hsum
  have hv : vdCBaryWeights m 0 • ((1 / 2 : ℝ) • (t.points 1 + t.points 2)) +
      vdCBaryWeights m 1 • ((1 / 2 : ℝ) • (t.points 2 + t.points 0)) +
      vdCBaryWeights m 2 • ((1 / 2 : ℝ) • (t.points 0 + t.points 1)) =
      (1 / 2 : ℝ) • ((vdCBaryWeights m 0 + vdCBaryWeights m 1 + vdCBaryWeights m 2) •
        (t.points 0 + t.points 1 + t.points 2)) -
        (1 / 2 : ℝ) • (vdCBaryWeights m 0 • t.points 0 + vdCBaryWeights m 1 • t.points 1 +
          vdCBaryWeights m 2 • t.points 2) := by
    module
  rw [hp0, hp1, hp2, hv, hsum, one_smul]

private lemma vdCSeq_central_sub (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m₁ m₂ : ℕ) :
    vdCSeq t (4 * m₁) - vdCSeq t (4 * m₂) = -(1 / 2 : ℝ) • (vdCSeq t m₁ - vdCSeq t m₂) := by
  rw [vdCSeq_four_mul, vdCSeq_four_mul]; module

private lemma vdCSeq_dist_zero_pow_four_pred
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 1 ≤ k) :
    dist (vdCSeq t 0) (vdCSeq t (4 ^ (k - 1))) = t.medLength 0 / (3 * 2 ^ (k - 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      have h1 : vdCSeq t 1 = (1 / 2 : ℝ) • t.points 0 + (1 / 2 : ℝ) • t.centroid := by
        have h := (vdCSeq_four_mul_add t 0 1).trans (vdCSeq_zero _)
        rw [Nat.mul_zero, Fin.val_one, Nat.zero_add, centroid_eq_one_third_sum,
          vdCSubtriangle_points, vdCStepPts_one] at h
        rw [h, centroid_eq_one_third_sum]; ext c; fin_cases c <;> simp <;> ring
      rw [vdCSeq_zero, h1, dist_eq_norm,
        show t.centroid - ((1 / 2 : ℝ) • t.points 0 + (1 / 2 : ℝ) • t.centroid) =
          (1 / 2 : ℝ) • (t.centroid - t.points 0) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm,
        dist_point_centroid_eq_two_thirds_medLength]; ring
    · have hrec := ih hk_pos
      have hdiff : vdCSeq t 0 - vdCSeq t (4 ^ k) =
          -(1 / 2 : ℝ) • (vdCSeq t 0 - vdCSeq t (4 ^ (k - 1))) := by
        have h4 : 4 ^ k = 4 * 4 ^ (k - 1) := by
          cases k with | zero => omega | succ m => simp [pow_succ']
        rw [h4]
        exact vdCSeq_central_sub t 0 (4 ^ (k - 1))
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        cases k with | zero => omega | succ m => simp [pow_succ']
      calc dist (vdCSeq t 0) (vdCSeq t (4 ^ k))
          = ‖vdCSeq t 0 - vdCSeq t (4 ^ k)‖ := dist_eq_norm _ _
        _ = (1 / 2 : ℝ) * dist (vdCSeq t 0) (vdCSeq t (4 ^ (k - 1))) := by
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← dist_eq_norm]
        _ = t.medLength 0 / (3 * 2 ^ k) := by rw [hrec, hpow]; ring

/-- **Repaired equilateral mesh ratio along `n = 4^k`**: for every equilateral planar triangle `t`
and every `k ≥ 1`, `ρ(P_{4^k}; T) = 2` (correcting Remark 3.10 after Theorem 3.9, which claimed
`2 / √3`). -/
theorem vdC_pow_four_meshRatio_equilateral
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ht : t.Equilateral)
    {k : ℕ} (hk : 1 ≤ k) :
    Metric.meshRatio (seqPrefixSet (vdCSeq t) (4 ^ k)) t.closedInterior = 2 := by
  obtain ⟨a, ha_pos, hdist⟩ := ht.exists_pos_dist_eq
  have hmed_eq : ∀ i : Fin 3, t.medLength i = Real.sqrt 3 / 2 * a := by
    intro i
    have hap : 4 * t.medLength i ^ 2 = 3 * a ^ 2 := by
      fin_cases i <;> dsimp
      · have h := t.apollonius_medLength (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide)
        rw [hdist 0 1 (by decide), hdist 0 2 (by decide), hdist 1 2 (by decide)] at h; linarith
      · have h := t.apollonius_medLength (i := 1) (j := 2) (k := 0)
          (by decide) (by decide) (by decide)
        rw [hdist 1 2 (by decide), hdist 1 0 (by decide), hdist 2 0 (by decide)] at h; linarith
      · have h := t.apollonius_medLength (i := 2) (j := 0) (k := 1)
          (by decide) (by decide) (by decide)
        rw [hdist 2 0 (by decide), hdist 2 1 (by decide), hdist 0 1 (by decide)] at h; linarith
    have hsq : t.medLength i ^ 2 = (Real.sqrt 3 / 2 * a) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_eq_sq₀ (t.medLength_pos i).le (by positivity)).mp hsq
  have hmax_med : maxMedLength t = Real.sqrt 3 / 2 * a := by
    rw [maxMedLength_def, hmed_eq 0, hmed_eq 1, hmed_eq 2, max_self, max_self]
  have hfill : Metric.fillDistance (seqPrefixSet (vdCSeq t) (4 ^ k)) t.closedInterior =
      Real.sqrt 3 * a / (3 * 2 ^ k) := by
    rw [vdC_pow_four_fillDistance t hk, hmax_med]
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      cases k with | zero => omega | succ m => simp [pow_succ']
    rw [hpow]; ring
  let X := seqPrefixSet (vdCSeq t) (4 ^ k)
  let S := (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}
  have h4pred_lt : 4 ^ (k - 1) < 4 ^ k :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h0_lt : 0 < 4 ^ k := by positivity
  have h0_ne_pred : (0 : ℕ) ≠ 4 ^ (k - 1) := by
    have : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ 4 (by decide); omega
  have hsInf_le : sInf S ≤ Real.sqrt 3 * a / (3 * 2 ^ k) := by
    have hbdd : BddBelow S := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
    have hmem : dist (vdCSeq t 0) (vdCSeq t (4 ^ (k - 1))) ∈ S :=
      ⟨(⟨vdCSeq t 0, mem_seqPrefixSet_iff.mpr ⟨0, h0_lt, rfl⟩⟩,
        ⟨vdCSeq t (4 ^ (k - 1)), mem_seqPrefixSet_iff.mpr ⟨4 ^ (k - 1), h4pred_lt, rfl⟩⟩),
        fun h ↦ h0_ne_pred (vdCSeq_injective t (congrArg Subtype.val h)), rfl⟩
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      cases k with | zero => omega | succ m => simp [pow_succ']
    refine (csInf_le hbdd hmem).trans_eq ?_
    rw [vdCSeq_dist_zero_pow_four_pred t hk, hmed_eq 0, hpow]; ring
  have hle_sInf : Real.sqrt 3 * a / (3 * 2 ^ k) ≤ sInf S := by
    have hS_ne : S.Nonempty := ⟨dist (vdCSeq t 0) (vdCSeq t (4 ^ (k - 1))),
      ⟨⟨vdCSeq t 0, mem_seqPrefixSet_iff.mpr ⟨0, h0_lt, rfl⟩⟩,
       ⟨vdCSeq t (4 ^ (k - 1)), mem_seqPrefixSet_iff.mpr ⟨4 ^ (k - 1), h4pred_lt, rfl⟩⟩⟩,
      fun h ↦ h0_ne_pred (vdCSeq_injective t (congrArg Subtype.val h)), rfl⟩
    refine le_csInf hS_ne ?_; rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, rfl⟩
    rw [mem_seqPrefixSet_iff] at hx hy; obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (congrArg (vdCSeq t) h))
    obtain ⟨ui, hui_sum, hi01, -, hui_eq⟩ := vdCBaryWeights_int_repr k i hi
    obtain ⟨uj, huj_sum, hj01, -, huj_eq⟩ := vdCBaryWeights_int_repr k j hj
    have hsum_ui : ui 0 + ui 1 + ui 2 = 3 * (2 : ℤ) ^ k := by
      simpa [Fin.sum_univ_three, add_assoc] using hui_sum
    have hsum_uj : uj 0 + uj 1 + uj 2 = 3 * (2 : ℤ) ^ k := by
      simpa [Fin.sum_univ_three, add_assoc] using huj_sum
    have hne_pair : ui 0 - uj 0 ≠ 0 ∨ ui 1 - uj 1 ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hu0 := sub_eq_zero.mp hzero.1; have hu1 := sub_eq_zero.mp hzero.2
      exact hij (vdCBaryWeights_injective
        (by ext m; fin_cases m <;> simp [hui_eq, huj_eq, hu0, hu1, show ui 2 = uj 2 by linarith]))
    have hdvd : (3 : ℤ) ∣ (ui 0 - uj 0) - (ui 1 - uj 1) := by
      rw [show (ui 0 - uj 0) - (ui 1 - uj 1) = (ui 0 - ui 1) - (uj 0 - uj 1) by ring]
      exact dvd_sub hi01 hj01
    have h3 : (3 : ℝ) ≤ ((ui 0 - uj 0 : ℤ) : ℝ) ^ 2 +
        ((ui 0 - uj 0 : ℤ) : ℝ) * ((ui 1 - uj 1 : ℤ) : ℝ) + ((ui 1 - uj 1 : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast int_eisenstein_ge_three_of_dvd hdvd hne_pair
    set u := t.points 0 - t.points 2; set v := t.points 1 - t.points 2
    have hu_n : ‖u‖ = a := by
      dsimp [u]; rw [← dist_eq_norm]; exact hdist 0 2 (by decide)
    have hv_n : ‖v‖ = a := by
      dsimp [v]; rw [← dist_eq_norm]; exact hdist 1 2 (by decide)
    have huv_n : ‖u - v‖ = a := by
      dsimp [u, v]; rw [show t.points 0 - t.points 2 - (t.points 1 - t.points 2) =
        t.points 0 - t.points 1 by module, ← dist_eq_norm]
      exact hdist 0 1 (by decide)
    have hinner : 2 * ⟪u, v⟫_ℝ = a ^ 2 := by
      have h := norm_sub_sq_real u v
      rw [hu_n, hv_n, huv_n] at h; linarith
    have hdiff : vdCSeq t i - vdCSeq t j = (1 / (3 * (2 : ℝ) ^ k)) •
        (((ui 0 - uj 0 : ℤ) : ℝ) • u + ((ui 1 - uj 1 : ℤ) : ℝ) • v) := by
      rw [vdCSeq_eq_barySum, vdCSeq_eq_barySum, Fin.sum_univ_three, Fin.sum_univ_three,
        hui_eq 0, hui_eq 1, hui_eq 2, huj_eq 0, huj_eq 1, huj_eq 2]
      have hu2R : (ui 2 : ℝ) - (uj 2 : ℝ) = -((ui 0 : ℝ) - (uj 0 : ℝ)) -
          ((ui 1 : ℝ) - (uj 1 : ℝ)) := by exact_mod_cast (by linarith : ui 2 - uj 2 = _)
      ext c; fin_cases c <;> simp [u, v] <;>
        [linear_combination ((t.points 2).ofLp 0 / (3 * (2 : ℝ) ^ k)) * hu2R;
         linear_combination ((t.points 2).ofLp 1 / (3 * (2 : ℝ) ^ k)) * hu2R]
    set m₀R : ℝ := ((ui 0 - uj 0 : ℤ) : ℝ); set m₁R : ℝ := ((ui 1 - uj 1 : ℤ) : ℝ)
    have hnorm_sq : ‖m₀R • u + m₁R • v‖ ^ 2 = (m₀R ^ 2 + m₀R * m₁R + m₁R ^ 2) * a ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hu_n, hv_n, real_inner_smul_left, real_inner_smul_right]
      linear_combination (m₀R * m₁R) * hinner
    have hnorm_ge : Real.sqrt 3 * a ≤ ‖m₀R • u + m₁R • v‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [hnorm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
    dsimp only; rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc Real.sqrt 3 * a / (3 * (2 : ℝ) ^ k)
        = (1 / (3 * (2 : ℝ) ^ k)) * (Real.sqrt 3 * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
  have hsep : Metric.separationRadius (seqPrefixSet (vdCSeq t) (4 ^ k)) =
      Real.sqrt 3 * a / (6 * 2 ^ k) := by
    have hsInf_eq : sInf S = Real.sqrt 3 * a / (3 * 2 ^ k) := le_antisymm hsInf_le hle_sInf
    rw [Metric.separationRadius_def]
    change (1 / 2 : ℝ) * sInf S = _
    rw [hsInf_eq]; ring
  rw [Metric.meshRatio_def, hfill, hsep]
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [ha_ne, hsq3_ne, hpow_ne]; norm_num

end VanDerCorputBounds

end Papers.arxiv_2511_07909
