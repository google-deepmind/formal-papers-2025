module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19381.OrthantMinimumSegment

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nonexistence Outside the Orthant Interior and Concrete $\mathbb{R}^3$ Witnesses

Formalization under standard Lean axioms of the non-interior nonexistence remark from Section 3
of Mushkarov–Nikolov (`arXiv:2502.19381v2`) and concrete $\mathbb{R}^3$ witnesses for Proposition 8
and its counting, uniqueness, and nonexistence corollaries:

* `not_exists_min_segment_nonnegOrthant_of_notMem_interior`: for any $A \notin \mathrm{int}(K)$,
  no 1-dimensional affine line $l \not\ni 0$ through $A$ cuts a nondegenerate segment of minimal
  length from $K = (\mathbb{R}_0^+)^n$.
* `exampleVec123_min_segment_and_unique`, `ncard_orthantMinSegmentLines_exampleVec122`,
  `ncard_orthantMinSegmentLines_exampleVec111`, `not_exists_min_segment_exampleVec110`: concrete
  $\mathbb{R}^3$ witnesses realizing $(1, 2, 3)$, $(1, 2, 2)$, $(1, 1, 1)$, and $(1, 1, 0)$.

## Source correspondence

* Section 3 (`cone.tex`, lines 466–474, `arXiv:2502.19381v2`):
  non-interior nonexistence remark and concrete $\mathbb{R}^3$ examples.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_19381

/-! ### Nonexistence of a minimum-length segment for points outside the interior -/

section NonInteriorNonexistence

private lemma mem_mk'_span_singleton_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P u x : E} : x ∈ AffineSubspace.mk' P (ℝ ∙ u) ↔ ∃ t : ℝ, P + t • u = x := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht]; abel⟩⟩

private lemma dist_left_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B C x : E} (hx : x ∈ segment ℝ B C) : dist B x ≤ dist B C := by
  rw [segment_eq_image'] at hx; rcases hx with ⟨t, ht, rfl⟩; dsimp only
  rw [dist_eq_norm, show B - (B + t • (C - B)) = (-t) • (C - B) by module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1, ← dist_eq_norm, dist_comm C B]
  nlinarith [dist_nonneg (x := B) (y := C), ht.2]

private lemma not_min_segment_of_mem_orthant_notMem_interior {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n)} (hAK : A ∈ ProperCone.nonnegOrthant (Fin n))
    (hA : A ∉ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    {l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {B₀ C₀ : EuclideanSpace ℝ (Fin n)}
    (hA_l₀ : A ∈ l₀) (h0_l₀ : (0 : EuclideanSpace ℝ (Fin n)) ∉ l₀)
    (hseg₀ : (ProperCone.nonnegOrthant (Fin n) : Set _) ∩ (l₀ : Set _) = segment ℝ B₀ C₀)
    (hBC₀ : B₀ ≠ C₀)
    (hmin : ∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B C : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l.direction = 1 → A ∈ l → (0 : EuclideanSpace ℝ (Fin n)) ∉ l →
      (ProperCone.nonnegOrthant (Fin n) : Set _) ∩ (l : Set _) = segment ℝ B C →
      B ≠ C → dist B₀ C₀ ≤ dist B C) : False := by
  let K := ProperCone.nonnegOrthant (Fin n); let δ := dist B₀ C₀
  have hδ_pos : 0 < δ := dist_pos.mpr hBC₀
  have hA_ne0 : A ≠ 0 := fun h0 ↦ h0_l₀ (h0 ▸ hA_l₀)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, A.ofLp j₀ = 0 := by_contra fun hnone ↦ by
    push Not at hnone
    exact hA (ProperCone.mem_interior_nonnegOrthant_iff.mpr fun m ↦
      lt_of_le_of_ne (ProperCone.mem_nonnegOrthant_iff.mp hAK m) (hnone m).symm)
  have hS_A : (Finset.univ.filter (fun m : Fin n ↦ 0 < A.ofLp m)).Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    refine hA_ne0 (WithLp.ofLp_injective 2 (funext fun m ↦ le_antisymm
      (not_lt.mp fun hgt ↦ by
        have : m ∈ (∅ : Finset (Fin n)) := hEmp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩
        simp at this) (ProperCone.mem_nonnegOrthant_iff.mp hAK m)))
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    (Finset.univ.filter (fun m : Fin n ↦ 0 < A.ofLp m)).exists_min_image A.ofLp hS_A
  have hi₀_pos : 0 < A.ofLp i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hij₀ : i₀ ≠ j₀ := fun hEq ↦ by subst hEq; linarith
  have ha_lt_δ : A.ofLp i₀ < δ := by
    obtain ⟨P₀, Q₀, hseg_PQ, hdist_PQ, hQA⟩ : ∃ P Q : EuclideanSpace ℝ (Fin n),
        (K : Set _) ∩ (l₀ : Set _) = segment ℝ P Q ∧ dist P Q = δ ∧ Q ≠ A := by
      by_cases hCA : C₀ ≠ A
      · exact ⟨B₀, C₀, hseg₀, rfl, hCA⟩
      · push Not at hCA
        exact ⟨C₀, B₀, hseg₀.trans (segment_symm ℝ B₀ C₀), dist_comm C₀ B₀,
          fun hBA ↦ hBC₀ (hBA.trans hCA.symm)⟩
    have hP₀_seg := hseg_PQ.symm.subset (left_mem_segment ℝ P₀ Q₀)
    have hQ₀_seg := hseg_PQ.symm.subset (right_mem_segment ℝ P₀ Q₀)
    have hnot_K : ∀ t : ℝ, 0 < t → Q₀ + t • (Q₀ - P₀) ∉ K := fun t ht hKt ↦ by
      have hmem_l : Q₀ + t • (Q₀ - P₀) ∈ l₀ := by
        rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction
          (l₀.direction.smul_mem t (l₀.vsub_mem_direction hQ₀_seg.2 hP₀_seg.2)) hQ₀_seg.2
      have hdle := dist_left_le_of_mem_segment (hseg_PQ.subset ⟨hKt, hmem_l⟩)
      have hdeq : dist P₀ (Q₀ + t • (Q₀ - P₀)) = (1 + t) * δ := by
        rw [dist_eq_norm, show P₀ - (Q₀ + t • (Q₀ - P₀)) = (-(1 + t)) • (Q₀ - P₀) by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith),
          ← dist_eq_norm, dist_comm Q₀ P₀, hdist_PQ]
      nlinarith
    obtain ⟨i, hQi0, hQP_lt⟩ : ∃ i : Fin n, Q₀.ofLp i = 0 ∧ Q₀.ofLp i < P₀.ofLp i := by
      by_contra hno; push Not at hno
      let S := Finset.univ.filter (fun k : Fin n ↦ Q₀.ofLp k < P₀.ofLp k)
      by_cases hS : S.Nonempty
      · let t := S.inf' hS (fun k ↦ Q₀.ofLp k / (P₀.ofLp k - Q₀.ofLp k))
        obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
          S.exists_mem_eq_inf' hS (fun k ↦ Q₀.ofLp k / (P₀.ofLp k - Q₀.ofLp k))
        have hk₀_lt := (Finset.mem_filter.mp hk₀_mem).2
        have hk₀_ne : Q₀.ofLp k₀ ≠ 0 := fun h0 ↦ absurd hk₀_lt (not_lt.mpr (hno k₀ h0))
        have hk₀_pos : 0 < Q₀.ofLp k₀ :=
          lt_of_le_of_ne (ProperCone.mem_nonnegOrthant_iff.mp hQ₀_seg.1 k₀) hk₀_ne.symm
        have ht_pos : 0 < t := by
          change 0 < S.inf' hS _; rw [hk₀_eq]; exact div_pos hk₀_pos (by linarith)
        refine hnot_K t ht_pos (ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ ?_)
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        by_cases hm : Q₀.ofLp m < P₀.ofLp m
        · have hle : t ≤ Q₀.ofLp m / (P₀.ofLp m - Q₀.ofLp m) :=
            Finset.inf'_le (f := fun k ↦ Q₀.ofLp k / (P₀.ofLp k - Q₀.ofLp k))
              (show m ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
          have := (le_div_iff₀ (by linarith)).mp hle; linarith
        · push Not at hm; nlinarith [ProperCone.mem_nonnegOrthant_iff.mp hQ₀_seg.1 m]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine hnot_K 1 zero_lt_one (ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ ?_)
        have hm : P₀.ofLp m ≤ Q₀.ofLp m := not_lt.mp fun hlt ↦ by
          have : m ∈ (∅ : Finset (Fin n)) := hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩
          simp at this
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linarith [ProperCone.mem_nonnegOrthant_iff.mp hQ₀_seg.1 m]
    rcases (segment_eq_image ℝ P₀ Q₀ ▸ hseg_PQ.subset ⟨hAK, hA_l₀⟩) with ⟨s₀, hs₀, hs₀_eq⟩
    dsimp only at hs₀_eq
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun hs1 ↦
      hQA (by subst hs1; simpa only [sub_self, zero_smul, one_smul, zero_add] using hs₀_eq)
    have hAi_eq : A.ofLp i = (1 - s₀) * P₀.ofLp i := by
      simpa [hQi0] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hs₀_eq.symm
    have hAi_pos : 0 < A.ofLp i := by rw [hAi_eq]; nlinarith
    have hi₀_le_Ai := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hAi_pos⟩)
    have hAi_le_Pi : A.ofLp i ≤ P₀.ofLp i := by rw [hAi_eq]; nlinarith [hs₀.1]
    have hPi_le_δ : P₀.ofLp i ≤ δ := by
      calc P₀.ofLp i = ⟪P₀ - Q₀, stdBasis n i⟫ := by simp [inner_stdBasis_right, hQi0]
        _ ≤ ‖P₀ - Q₀‖ * ‖stdBasis n i‖ := real_inner_le_norm _ _
        _ = δ := by rw [(orthonormal_stdBasis n).norm_eq_one i, mul_one, ← dist_eq_norm, hdist_PQ]
    refine lt_of_le_of_ne (hi₀_le_Ai.trans (hAi_le_Pi.trans hPi_le_δ)) fun hEq ↦ ?_
    have hPQ_std : P₀ - Q₀ = δ • stdBasis n i := by
      have hsq0 : ‖(P₀ - Q₀) - δ • stdBasis n i‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ← dist_eq_norm, hdist_PQ, real_inner_smul_right,
          inner_stdBasis_right, PiLp.sub_apply, show P₀.ofLp i = δ by linarith, hQi0, norm_smul,
          (orthonormal_stdBasis n).norm_eq_one i, mul_one, Real.norm_of_nonneg hδ_pos.le]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have h2_mem : P₀ + (P₀ - Q₀) ∈ (K : Set _) ∩ (l₀ : Set _) := by
      refine ⟨hPQ_std ▸ K.add_mem hP₀_seg.1 (ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ by
        simp only [PiLp.smul_apply, stdBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs <;> positivity), ?_⟩
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (l₀.vsub_mem_direction hP₀_seg.2 hQ₀_seg.2) hP₀_seg.2
    have hdle := dist_left_le_of_mem_segment
      ((hseg_PQ.trans (segment_symm ℝ P₀ Q₀)).subset h2_mem)
    rw [dist_comm Q₀ P₀, hdist_PQ] at hdle
    have hdeq : dist Q₀ (P₀ + (P₀ - Q₀)) = 2 * δ := by
      rw [dist_eq_norm, show Q₀ - (P₀ + (P₀ - Q₀)) = (-2 : ℝ) • (P₀ - Q₀) by module,
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hdist_PQ]; norm_num
    linarith
  let a := A.ofLp i₀; let ε := (δ - a) / 2
  have hε_pos : 0 < ε := by dsimp [ε, a]; linarith
  let v := (-a) • stdBasis n i₀ + ε • stdBasis n j₀
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i₀) h0
    simp [v, stdBasis_apply, hij₀] at this; linarith
  let l := AffineSubspace.mk' A (ℝ ∙ v); let Q := A + v
  have h0_l : (0 : EuclideanSpace ℝ (Fin n)) ∉ l := fun h0_mem ↦ by
    rcases mem_mk'_span_singleton_iff.mp h0_mem with ⟨t, ht⟩
    have hj : t * ε = 0 := by
      simpa [v, stdBasis_apply, hij₀.symm, hj₀] using
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j₀) ht
    have ht0 : t = 0 := (mul_eq_zero.mp hj).resolve_right hε_pos.ne'
    exact hA_ne0 (by simpa only [ht0, zero_smul, add_zero] using ht)
  have hseg_v : (K : Set _) ∩ (l : Set _) = segment ℝ A Q := by
    ext x; simp only [mem_inter_iff, SetLike.mem_coe, l, mem_mk'_span_singleton_iff,
      segment_eq_image']
    refine ⟨fun ⟨hxK, ⟨t, htx⟩⟩ ↦ ?_, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    · subst htx
      have hxj := ProperCone.mem_nonnegOrthant_iff.mp hxK j₀
      have hxi := ProperCone.mem_nonnegOrthant_iff.mp hxK i₀
      simp only [v, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply, hij₀, hij₀.symm,
        ↓reduceIte, hj₀, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hxj hxi
      exact ⟨t, ⟨by nlinarith, by nlinarith⟩, by dsimp [Q]; rw [add_sub_cancel_left]⟩
    · subst htx; dsimp only [Q]; rw [add_sub_cancel_left]
      refine ⟨ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ ?_, ⟨t, rfl⟩⟩
      by_cases hmi : m = i₀
      · subst hmi; simp [v, stdBasis_apply, hij₀]; dsimp [a]; nlinarith
      · by_cases hmj : m = j₀
        · subst hmj
          simp only [v, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply, hmi, ↓reduceIte, hj₀,
            smul_eq_mul, mul_zero, mul_one, zero_add]
          positivity
        · simp [v, stdBasis_apply, hmi, hmj, ProperCone.mem_nonnegOrthant_iff.mp hAK m]
  have hAQ_ne : A ≠ Q := fun hEq ↦ hv_ne (by
    calc v = (A + v) - A := by abel
      _ = A - A := by dsimp [Q] at hEq; rw [← hEq]
      _ = 0 := sub_self A)
  have hdist_AQ : dist A Q < δ := by
    have horth := orthonormal_stdBasis n
    calc dist A Q = ‖v‖ := by
            dsimp [Q]; rw [dist_eq_norm, show A - (A + v) = -v by abel, norm_neg]
      _ ≤ ‖(-a) • stdBasis n i₀‖ + ‖ε • stdBasis n j₀‖ := norm_add_le _ _
      _ = a + ε := by
        rw [norm_smul, norm_smul, horth.norm_eq_one i₀, horth.norm_eq_one j₀, mul_one, mul_one,
          Real.norm_eq_abs, abs_neg, abs_of_pos hi₀_pos, Real.norm_of_nonneg hε_pos.le]
      _ < δ := by dsimp [ε]; linarith
  exact not_le_of_gt hdist_AQ (hmin l A Q
    (by rw [AffineSubspace.direction_mk', finrank_span_singleton hv_ne])
    (AffineSubspace.self_mem_mk' A (ℝ ∙ v)) h0_l hseg_v hAQ_ne)

private lemma not_min_segment_of_notMem_orthant {n : ℕ} {A : EuclideanSpace ℝ (Fin n)}
    (hAK : A ∉ ProperCone.nonnegOrthant (Fin n))
    {l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {B₀ C₀ : EuclideanSpace ℝ (Fin n)}
    (hA_l₀ : A ∈ l₀)
    (hseg₀ : (ProperCone.nonnegOrthant (Fin n) : Set _) ∩ (l₀ : Set _) = segment ℝ B₀ C₀)
    (hBC₀ : B₀ ≠ C₀)
    (hmin : ∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B C : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l.direction = 1 → A ∈ l → (0 : EuclideanSpace ℝ (Fin n)) ∉ l →
      (ProperCone.nonnegOrthant (Fin n) : Set _) ∩ (l : Set _) = segment ℝ B C →
      B ≠ C → dist B₀ C₀ ≤ dist B C) : False := by
  let K := ProperCone.nonnegOrthant (Fin n); let δ := dist B₀ C₀
  have hδ_pos : 0 < δ := dist_pos.mpr hBC₀
  obtain ⟨j, hj_neg⟩ : ∃ j : Fin n, A.ofLp j < 0 := by_contra fun hnone ↦ by
    push Not at hnone; exact hAK (ProperCone.mem_nonnegOrthant_iff.mpr hnone)
  obtain ⟨i, hi_pos⟩ : ∃ i : Fin n, 0 < A.ofLp i := by_contra fun hnone ↦ by
    push Not at hnone
    have hB₀ := hseg₀.symm.subset (left_mem_segment ℝ B₀ C₀)
    have hne : B₀ - A ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hAK (hEq ▸ hB₀.1)
    refine not_ray_subset_segment B₀ B₀ C₀ hne fun t ht ↦ hseg₀.subset ⟨?_, ?_⟩
    · refine ProperCone.mem_nonnegOrthant_iff.mpr fun k ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      nlinarith [ProperCone.mem_nonnegOrthant_iff.mp hB₀.1 k, hnone k]
    · rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (l₀.direction.smul_mem t (l₀.vsub_mem_direction hB₀.2 hA_l₀)) hB₀.2
  have hij : i ≠ j := fun hEq ↦ by subst hEq; linarith
  let M : ℝ := (2 / A.ofLp i + 1 / (-A.ofLp j)) * ((n : ℝ) + ‖A‖) + 1
  have hM_pos : 0 < M := by
    have : 0 < -A.ofLp j := neg_pos.mpr hj_neg
    have : 0 ≤ (n : ℝ) + ‖A‖ := by positivity
    positivity
  let ε : ℝ := min 1 (min (A.ofLp i / 2) (δ / (2 * M)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (by linarith) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_ai : ε ≤ A.ofLp i / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_δ : ε ≤ δ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hε2_le : ε ^ 2 ≤ ε :=
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε_le1 hε_pos.le
      _ = ε := mul_one ε
  let P : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun m ↦ if m = i then ε ^ 2 else ε)
  have hP_int : P ∈ interior (K : Set _) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun m ↦ by
      change 0 < (if m = i then ε ^ 2 else ε); split_ifs <;> positivity
  let v := P - A
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hAK (hEq ▸ interior_subset hP_int)
  have hvi_neg : v.ofLp i < 0 := by
    change (if i = i then ε ^ 2 else ε) - A.ofLp i < 0; simp; linarith
  have hvj_pos : 0 < v.ofLp j := by
    change 0 < (if j = i then ε ^ 2 else ε) - A.ofLp j; simp [hij.symm]; linarith
  have hS_pos : (Finset.univ.filter (fun k : Fin n ↦ 0 < v.ofLp k)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj_pos⟩⟩
  have hS_neg : (Finset.univ.filter (fun k : Fin n ↦ v.ofLp k < 0)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi_neg⟩⟩
  let l := AffineSubspace.mk' P (ℝ ∙ v)
  have h0_l : (0 : EuclideanSpace ℝ (Fin n)) ∉ l := fun h0_mem ↦ by
    rcases mem_mk'_span_singleton_iff.mp h0_mem with ⟨t, hPt⟩
    have hj0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) hPt
    have hi0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hPt
    change (if j = i then ε ^ 2 else ε) +
      t * ((if j = i then ε ^ 2 else ε) - A.ofLp j) = 0 at hj0
    change (if i = i then ε ^ 2 else ε) +
      t * ((if i = i then ε ^ 2 else ε) - A.ofLp i) = 0 at hi0
    simp only [hij.symm, ↓reduceIte] at hj0 hi0
    have ht_neg : t < 0 := by_contra fun hnn ↦ by
      push Not at hnn
      linarith [add_pos_of_pos_of_nonneg hε_pos
        (mul_nonneg hnn (show 0 ≤ ε - A.ofLp j by linarith))]
    have h1t_pos : 0 < 1 + t := by_contra fun hnp ↦ by
      push Not at hnp
      have : ε + t * (ε - A.ofLp j) < 0 :=
        calc ε + t * (ε - A.ofLp j) = (1 + t) * ε + t * (-A.ofLp j) := by ring
          _ < 0 := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hnp hε_pos.le)
              (mul_neg_of_neg_of_pos ht_neg (neg_pos.mpr hj_neg))
      linarith
    have hpos_i : 0 < ε ^ 2 + t * (ε ^ 2 - A.ofLp i) :=
      calc (0 : ℝ) < (1 + t) * ε ^ 2 + (-t) * A.ofLp i :=
            add_pos (mul_pos h1t_pos (sq_pos_of_pos hε_pos)) (mul_pos (neg_pos.mpr ht_neg) hi_pos)
        _ = ε ^ 2 + t * (ε ^ 2 - A.ofLp i) := by ring
    linarith
  obtain ⟨ht₁_neg, ht₂_pos, _, _, hseg_P⟩ := orthant_line_cut_interval hP_int hS_pos hS_neg
  set t₁ := (Finset.univ.filter (fun k : Fin n ↦ 0 < v.ofLp k)).sup' hS_pos
    (fun k ↦ -P.ofLp k / v.ofLp k)
  set t₂ := (Finset.univ.filter (fun k : Fin n ↦ v.ofLp k < 0)).inf' hS_neg
    (fun k ↦ -P.ofLp k / v.ofLp k)
  let B := P + t₁ • v; let C := P + t₂ • v
  have hBC_ne : B ≠ C := fun hEq ↦ by
    have h1 : (t₂ - t₁) • v = 0 := by
      calc (t₂ - t₁) • v = C - B := by dsimp [B, C]; module
        _ = 0 := sub_eq_zero.mpr hEq.symm
    exact (smul_eq_zero.mp h1).elim (fun h0 ↦ by linarith) hv_ne
  have ht1_ge : -ε / (-A.ofLp j) ≤ t₁ := by
    have hj_le : -P.ofLp j / v.ofLp j ≤ t₁ := Finset.le_sup' (f := fun k ↦ -P.ofLp k / v.ofLp k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj_pos⟩)
    rw [show P.ofLp j = ε by simp [P, hij.symm], show v.ofLp j = ε - A.ofLp j by
      simp [v, P, hij.symm], neg_div] at hj_le
    rw [neg_div]
    exact (neg_le_neg (div_le_div_of_nonneg_left hε_pos.le (neg_pos.mpr hj_neg)
      (by linarith))).trans hj_le
  have ht2_le : t₂ ≤ 2 * ε / A.ofLp i := by
    have hi_le : t₂ ≤ -P.ofLp i / v.ofLp i :=
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi_neg⟩)
    rw [show P.ofLp i = ε ^ 2 by simp [P],
      show v.ofLp i = ε ^ 2 - A.ofLp i by simp [v, P]] at hi_le
    have hden : 0 < A.ofLp i - ε ^ 2 := by linarith
    have hrew : -ε ^ 2 / (ε ^ 2 - A.ofLp i) = ε ^ 2 / (A.ofLp i - ε ^ 2) := by
      field_simp [hden.ne', (show ε ^ 2 - A.ofLp i ≠ 0 by linarith)]; ring
    exact hi_le.trans (hrew.le.trans (calc ε ^ 2 / (A.ofLp i - ε ^ 2)
        ≤ ε / (A.ofLp i / 2) := div_le_div₀ hε_pos.le hε2_le (by linarith) (by linarith)
      _ = 2 * ε / A.ofLp i := by ring))
  have hnorm_v : ‖v‖ ≤ (n : ℝ) + ‖A‖ := by
    refine (norm_sub_le P A).trans (add_le_add_left ?_ ‖A‖)
    rw [← sum_ofLp_smul_stdBasis n P]
    have hsum_le : ∑ m : Fin n, ‖P.ofLp m • stdBasis n m‖ ≤ ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ by
        rw [norm_smul, (orthonormal_stdBasis n).norm_eq_one m, mul_one, Real.norm_eq_abs,
          abs_of_pos (ProperCone.mem_interior_nonnegOrthant_iff.mp hP_int m)]
        change (if m = i then ε ^ 2 else ε) ≤ 1; split_ifs <;> linarith
    exact (norm_sum_le _ _).trans (hsum_le.trans (by simp))
  have hdist_BC : dist B C < δ := by
    have hdiff_pos : 0 < t₂ - t₁ := by linarith
    have hdiff_le : t₂ - t₁ ≤ (2 / A.ofLp i + 1 / (-A.ofLp j)) * ε := by
      have h1 : 2 * ε / A.ofLp i = (2 / A.ofLp i) * ε := by ring
      have h2 : -ε / (-A.ofLp j) = -((1 / (-A.ofLp j)) * ε) := by ring
      linarith
    calc dist B C = (t₂ - t₁) * ‖v‖ := by
          dsimp [B, C]; rw [dist_eq_norm, show (P + t₁ • v) - (P + t₂ • v) =
            -((t₂ - t₁) • v) by module, norm_neg, norm_smul, Real.norm_of_nonneg hdiff_pos.le]
      _ ≤ ((2 / A.ofLp i + 1 / (-A.ofLp j)) * ε) * ((n : ℝ) + ‖A‖) :=
          mul_le_mul hdiff_le hnorm_v (norm_nonneg v) (by
            have : 0 < -A.ofLp j := neg_pos.mpr hj_neg; positivity)
      _ < M * ε := by dsimp [M]; linarith
      _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hε_le_δ hM_pos.le
      _ = δ / 2 := by field_simp [hM_pos.ne']
      _ < δ := by linarith
  exact not_le_of_gt hdist_BC (hmin l B C
    (by rw [AffineSubspace.direction_mk', finrank_span_singleton hv_ne])
    (mem_mk'_span_singleton_iff.mpr ⟨(-1 : ℝ), by dsimp [v]; module⟩) h0_l hseg_P hBC_ne)

/-- **Nonexistence of a shortest orthant cut outside the interior**: for any `n` and
$A \notin \mathrm{interior}(K)$, among all 1-dimensional affine lines $l \not\ni 0$ through $A$
there is none that cuts from $K$ a nondegenerate segment of minimal length. -/
theorem not_exists_min_segment_nonnegOrthant_of_notMem_interior {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∉ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) :
    ¬ ∃ (l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
        (B₀ C₀ : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l₀.direction = 1 ∧ A ∈ l₀ ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∉ l₀ ∧
      (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
        (l₀ : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B₀ C₀ ∧
      B₀ ≠ C₀ ∧
      ∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
          (B C : EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ l.direction = 1 → A ∈ l →
        (0 : EuclideanSpace ℝ (Fin n)) ∉ l →
        (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
          (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C →
        B ≠ C → dist B₀ C₀ ≤ dist B C := by
  rintro ⟨l₀, B₀, C₀, _, hA_l₀, h0_l₀, hseg₀, hBC₀, hmin⟩
  by_cases hAK : A ∈ ProperCone.nonnegOrthant (Fin n)
  · exact not_min_segment_of_mem_orthant_notMem_interior hAK hA hA_l₀ h0_l₀ hseg₀ hBC₀ hmin
  · exact not_min_segment_of_notMem_orthant hAK hA_l₀ hseg₀ hBC₀ hmin

end NonInteriorNonexistence

/-! ### Concrete witnesses in $\mathbb{R}^3$ -/

section ConcreteWitnessesFinThree

/-- Concrete interior vector `(1, 2, 3)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleVec123 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]

/-- Concrete interior vector `(1, 2, 2)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleVec122 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 2]

/-- Concrete interior vector `(1, 1, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleVec111 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]

/-- Concrete boundary vector `(1, 1, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleVec110 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]

private lemma monotone_exampleVec123 : Monotone exampleVec123.ofLp := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [exampleVec123] at hij ⊢; norm_num

private lemma monotone_exampleVec122 : Monotone exampleVec122.ofLp := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [exampleVec122] at hij ⊢

private lemma monotone_exampleVec111 : Monotone exampleVec111.ofLp := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [exampleVec111] at hij ⊢

/-- For `A = (1, 2, 3)`, the minimal orthant cut length is `(1 + 2 ^ (2 / 3)) ^ (3 / 2)` and the
minimizing line is unique (`ncard = 1`). -/
theorem exampleVec123_min_segment_and_unique :
    (∃ (l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (B₀ C₀ : EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ l₀.direction = 1 ∧ exampleVec123 ∈ l₀ ∧
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ l₀ ∧
        (ProperCone.nonnegOrthant (Fin 3) : Set _) ∩ (l₀ : Set _) = segment ℝ B₀ C₀ ∧
        B₀ ≠ C₀ ∧ dist B₀ C₀ = (1 + (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ∧
    (orthantMinSegmentLines 3 (by decide) exampleVec123).ncard = 1 ∧
    ∃! l, l ∈ orthantMinSegmentLines 3 (by decide) exampleVec123 := by
  have hpos : 0 < exampleVec123.ofLp ⟨0, by decide⟩ := by simp [exampleVec123]
  have hlt12 : exampleVec123.ofLp ⟨1, by decide⟩ < exampleVec123.ofLp ⟨2, by decide⟩ := by
    simp [exampleVec123]; norm_num
  obtain ⟨_, l₀, B₀, C₀, hl₀, hA, h0, hseg, hBC, hdist⟩ :=
    prop_dfl (by decide : 2 ≤ 3) hpos monotone_exampleVec123
  have hL : (exampleVec123.ofLp ⟨0, by decide⟩ ^ (2 / 3 : ℝ) +
      exampleVec123.ofLp ⟨1, by decide⟩ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      (1 + (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by simp [exampleVec123]
  exact ⟨⟨l₀, B₀, C₀, hl₀, hA, h0, hseg, hBC, hdist.trans hL⟩,
    (ncard_orthantMinSegmentLines_eq_one_iff (by decide) hpos monotone_exampleVec123).mpr hlt12,
    (existsUnique_orthantMinSegmentLine_iff (by decide) hpos monotone_exampleVec123).mpr hlt12⟩

/-- For `A = (1, 2, 2)` ($a_1 < a_2 = a_3$, $k = 3$), there are exactly `2` minimizing lines. -/
theorem ncard_orthantMinSegmentLines_exampleVec122 :
    (orthantMinSegmentLines 3 (by decide) exampleVec122).ncard = 2 := by
  simpa using ncard_orthantMinSegmentLines_of_lt (n := 3) (k := 3) (by decide) (by decide)
    (le_refl 3) (A := exampleVec122) (by simp [exampleVec122]) monotone_exampleVec122
    (by simp [exampleVec122]) (by simp [exampleVec122]) (fun m hm ↦ absurd hm (by omega))

/-- For `A = (1, 1, 1)` ($a_1 = a_2 = a_3$, $k = 3$), there are exactly `3` minimizing lines. -/
theorem ncard_orthantMinSegmentLines_exampleVec111 :
    (orthantMinSegmentLines 3 (by decide) exampleVec111).ncard = 3 := by
  simpa using ncard_orthantMinSegmentLines_of_eq (n := 3) (k := 3) (by decide) (by decide)
    (le_refl 3) (A := exampleVec111) (by simp [exampleVec111]) monotone_exampleVec111
    (by simp [exampleVec111]) (fun m hm ↦ absurd hm (by omega))

/-- For the boundary point `A = (1, 1, 0) ∉ interior K`, no line avoiding `0` through `A` cuts a
segment of minimal length from `K`. -/
theorem not_exists_min_segment_exampleVec110 :
    exampleVec110 ∉ interior (ProperCone.nonnegOrthant (Fin 3) : Set _) ∧
    ¬ ∃ (l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
        (B₀ C₀ : EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ l₀.direction = 1 ∧ exampleVec110 ∈ l₀ ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ l₀ ∧
      (ProperCone.nonnegOrthant (Fin 3) : Set _) ∩ (l₀ : Set _) = segment ℝ B₀ C₀ ∧
      B₀ ≠ C₀ ∧
      ∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
          (B C : EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ l.direction = 1 → exampleVec110 ∈ l →
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ l →
        (ProperCone.nonnegOrthant (Fin 3) : Set _) ∩ (l : Set _) = segment ℝ B C →
        B ≠ C → dist B₀ C₀ ≤ dist B C := by
  have hnot : exampleVec110 ∉ interior (ProperCone.nonnegOrthant (Fin 3) : Set _) := fun hint ↦ by
    have h2 := ProperCone.mem_interior_nonnegOrthant_iff.mp hint 2
    simp [exampleVec110] at h2
  exact ⟨hnot, not_exists_min_segment_nonnegOrthant_of_notMem_interior hnot⟩

end ConcreteWitnessesFinThree

end Papers.arxiv_2502_19381
