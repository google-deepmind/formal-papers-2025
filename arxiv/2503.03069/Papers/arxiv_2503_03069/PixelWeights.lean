module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pixel-Driven Weight Support, Detector Interpolation, and Spatial Pixel Sums

This module establishes the detector-support structure, partition-of-unity detector sums, unit
integral, and spatial pixel-center sum bounds for the pixel-driven hat kernel `pixelWeight` under
standard Lean axioms.

## Main declarations

- **Detector support, detector sums, and unit integral**:
  `activePixelDetectors`, `activePixelDetectors_of_eq_detectorCenter`,
  `activePixelDetectors_of_mem_Ioo_detectorCenter`,
  `activePixelDetectors_of_notMem_Icc_detectorCenter`,
  `activeBackprojDetectors_pixelWeight_cases`, `card_activePixelDetectors_le_two`,
  `card_activeBackprojDetectors_pixelWeight_le_two`,
  `sum_pixelWeight_detectorCenter_eq_inv_of_mem_Icc_detectorCenter`,
  `sum_pixelWeight_detectorCenter_eq_inv`, `sum_pixelWeight_detectorCenter_le_inv`,
  `integral_pixelWeight`.
- **Spatial pixel sums and strip counts**:
  `activeStripPixels`, `card_pixelCenter_strip_le`, `sum_pixelWeight_pixelCenter_le`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{Lemma_weight_length}`, `\label{equ_lemma_relevant_p_pd}`,
  `\label{equ_lemma_pixel_sum_s}`: active detector characterization and detector-sum interpolation
  identities for `pixelWeight`.
- `\label{Lemma_sums_weights}`, `\label{equ_lemma_pixel_sum}`: spatial pixel sum bound for
  `pixelWeight`.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section DetectorSupportAndSums

variable {a b : ℝ}

/-- Continuity of `t ↦ pixelWeight δs t`. -/
theorem continuous_pixelWeight (δs : ℝ) : Continuous (pixelWeight δs) := by
  rw [pixelWeight_def]
  exact continuous_const.mul ((continuous_const.sub continuous_abs).max continuous_const)

/-- Integrability of `pixelWeight δs` on $\mathbb{R}$ when $0 < \delta_s$. -/
theorem integrable_pixelWeight {δs : ℝ} (hδ : 0 < δs) : Integrable (pixelWeight δs) volume :=
  (continuous_pixelWeight δs).integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δs) (b := δs)) fun _ ht ↦
      abs_le.mp ((pixelWeight_ne_zero_iff hδ _).mp ht).le

/-- Detector indices $p \in [N_s]$ at which `pixelWeight G.deltaS (t - G.detectorCenter p)` is
nonzero. -/
noncomputable def activePixelDetectors (G : LimitedAngleGrid a b) (t : ℝ) : Finset (Fin G.ns) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun p ↦ pixelWeight G.deltaS (t - G.detectorCenter p) ≠ 0

/-- Definitional unfolding of `activePixelDetectors`. -/
lemma activePixelDetectors_def (G : LimitedAngleGrid a b) (t : ℝ) :
    activePixelDetectors G t = let _ := Classical.propDecidable
      Finset.univ.filter fun p ↦ pixelWeight G.deltaS (t - G.detectorCenter p) ≠ 0 := by rfl

/-- Membership characterization for `activePixelDetectors`. -/
@[simp, grind =]
theorem mem_activePixelDetectors_iff (G : LimitedAngleGrid a b) (t : ℝ) (p : Fin G.ns) :
    p ∈ activePixelDetectors G t ↔ pixelWeight G.deltaS (t - G.detectorCenter p) ≠ 0 := by
  classical simp [activePixelDetectors_def]

/-- Identification of `activeBackprojDetectors` for `pixelWeight` with `activePixelDetectors`. -/
theorem activeBackprojDetectors_pixelWeight_eq (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) :
    activeBackprojDetectors G (fun _ u ↦ pixelWeight G.deltaS u) i j q =
      activePixelDetectors G ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ := by ext p; simp

/-- When $t$ coincides with a detector center $s_{p_0}$, $p_0$ is the unique detector index at
which `pixelWeight` is nonzero. -/
theorem activePixelDetectors_of_eq_detectorCenter (G : LimitedAngleGrid a b) (p₀ : Fin G.ns) :
    activePixelDetectors G (G.detectorCenter p₀) = {p₀} := by
  have hδ : 0 < G.deltaS := G.deltaS_pos
  ext p; simp only [mem_activePixelDetectors_iff, Finset.mem_singleton, pixelWeight_ne_zero_iff hδ]
  rw [G.detectorCenter_eq_first_add p₀, G.detectorCenter_eq_first_add p,
    show G.detectorCenter ⟨0, G.ns_pos⟩ + (p₀.1 : ℝ) * G.deltaS -
      (G.detectorCenter ⟨0, G.ns_pos⟩ + (p.1 : ℝ) * G.deltaS) =
      ((p₀.1 : ℝ) - (p.1 : ℝ)) * G.deltaS by ring, abs_mul, abs_of_pos hδ]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simp [hδ]⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
  · have hle : (1 : ℝ) ≤ |(p₀.1 : ℝ) - p.1| := (le_abs_self _).trans'
      (by linarith [show (p.1 : ℝ) + 1 ≤ p₀.1 by exact_mod_cast h1])
    nlinarith
  · have hle : (1 : ℝ) ≤ |(p₀.1 : ℝ) - p.1| := (neg_le_abs _).trans'
      (by linarith [show (p₀.1 : ℝ) + 1 ≤ p.1 by exact_mod_cast h2])
    nlinarith

/-- When $t$ lies strictly between consecutive detector centers $s_{p_0}$ and $s_{p_0 + 1}$, the
active detector indices are precisely $p_0$ and $p_0 + 1$. -/
theorem activePixelDetectors_of_mem_Ioo_detectorCenter (G : LimitedAngleGrid a b)
    (p₀ : Fin G.ns) (hp : p₀.1 + 1 < G.ns) {t : ℝ}
    (ht : t ∈ Set.Ioo (G.detectorCenter p₀) (G.detectorCenter ⟨p₀.1 + 1, hp⟩)) :
    activePixelDetectors G t = {p₀, ⟨p₀.1 + 1, hp⟩} := by
  have hδ : 0 < G.deltaS := G.deltaS_pos
  let p₁ : Fin G.ns := ⟨p₀.1 + 1, hp⟩
  have hp₁_eq : G.detectorCenter p₁ = G.detectorCenter p₀ + G.deltaS := by
    rw [G.detectorCenter_eq_first_add p₁, G.detectorCenter_eq_first_add p₀]
    change G.detectorCenter ⟨0, G.ns_pos⟩ + ((p₀.1 + 1 : ℕ) : ℝ) * G.deltaS = _; push_cast; ring
  ext p; simp only [mem_activePixelDetectors_iff, Finset.mem_insert, Finset.mem_singleton,
    pixelWeight_ne_zero_iff hδ]
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hne0, hne1⟩
    have hval0 : p.1 ≠ p₀.1 := Fin.val_ne_of_ne hne0
    have hval1 : p.1 ≠ p₀.1 + 1 := Fin.val_ne_of_ne hne1
    rw [G.detectorCenter_eq_first_add p] at hlt; have hs0 := G.detectorCenter_eq_first_add p₀
    rcases lt_or_gt_of_ne hval0 with hlt0 | hgt0
    · have hk : (p.1 : ℝ) + 1 ≤ p₀.1 := by exact_mod_cast hlt0
      nlinarith [(abs_lt.mp hlt).2, ht.1]
    · have hk : (p₀.1 : ℝ) + 2 ≤ p.1 := by exact_mod_cast (show p₀.1 + 2 ≤ p.1 by omega)
      nlinarith [(abs_lt.mp hlt).1, ht.2, hp₁_eq]
  · rintro (rfl | rfl)
    · exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2, hp₁_eq]⟩
    · exact abs_lt.mpr ⟨by linarith [ht.1, hp₁_eq], by linarith [ht.2]⟩

/-- When $t$ lies outside $[s_0, s_{N_s - 1}]$, `activePixelDetectors G t` is either $\{0\}$,
$\{N_s - 1\}$, or $\emptyset$. -/
theorem activePixelDetectors_of_notMem_Icc_detectorCenter (G : LimitedAngleGrid a b) {t : ℝ}
    (ht : t ∉ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
      (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩)) :
    activePixelDetectors G t ∈
      ({{⟨0, G.ns_pos⟩}, {⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩}, ∅} :
        Set (Finset (Fin G.ns))) := by
  have hδ : 0 < G.deltaS := G.deltaS_pos
  let pFirst : Fin G.ns := ⟨0, G.ns_pos⟩
  let pLast : Fin G.ns := ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩
  have hout : t < G.detectorCenter pFirst ∨ G.detectorCenter pLast < t := by
    by_contra h; push Not at h; exact ht ⟨h.1, h.2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hout with hlow | hhigh
  · have hsub : activePixelDetectors G t ⊆ {pFirst} := fun p hp ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
      have hlt := (pixelWeight_ne_zero_iff hδ _).mp ((mem_activePixelDetectors_iff G t p).mp hp)
      rw [G.detectorCenter_eq_first_add p] at hlt; nlinarith [(abs_lt.mp hlt).1]
    rcases Finset.subset_singleton_iff.mp hsub with h | h; exacts [Or.inr (Or.inr h), Or.inl h]
  · have hsub : activePixelDetectors G t ⊆ {pLast} := fun p hp ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      have hval_ne : p.1 ≠ G.ns - 1 := Fin.val_ne_of_ne hne
      have hlt_last' : (p.1 : ℝ) + 1 ≤ pLast.1 := by
        dsimp [pLast]; exact_mod_cast (show p.1 + 1 ≤ G.ns - 1 by have := p.2; omega)
      have hlt := (pixelWeight_ne_zero_iff hδ _).mp ((mem_activePixelDetectors_iff G t p).mp hp)
      rw [G.detectorCenter_eq_first_add p] at hlt; have hsL := G.detectorCenter_eq_first_add pLast
      nlinarith [(abs_lt.mp hlt).2]
    rcases Finset.subset_singleton_iff.mp hsub with h | h
    exacts [Or.inr (Or.inr h), Or.inr (Or.inl h)]

private lemma mem_Icc_detectorCenter_cases (G : LimitedAngleGrid a b) {t : ℝ}
    (ht : t ∈ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
      (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩)) :
    (∃ p₀ : Fin G.ns, t = G.detectorCenter p₀) ∨
      ∃ (p₀ : Fin G.ns) (hp : p₀.1 + 1 < G.ns),
        t ∈ Set.Ioo (G.detectorCenter p₀) (G.detectorCenter ⟨p₀.1 + 1, hp⟩) := by
  classical
  by_cases hex : ∃ p₀ : Fin G.ns, t = G.detectorCenter p₀
  · exact Or.inl hex
  · right; push Not at hex
    let B : Finset (Fin G.ns) := Finset.univ.filter fun p ↦ G.detectorCenter p ≤ t
    have hB : B.Nonempty := ⟨⟨0, G.ns_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩
    let p₀ : Fin G.ns := B.max' hB
    have hp₀_lt : G.detectorCenter p₀ < t :=
      lt_of_le_of_ne (Finset.mem_filter.mp (Finset.max'_mem B hB)).2 (hex p₀).symm
    have hp : p₀.1 + 1 < G.ns := by
      by_contra hnot
      have heq : p₀ = ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩ := by ext; simp; omega
      rw [heq] at hp₀_lt; linarith [ht.2]
    refine ⟨p₀, hp, hp₀_lt, ?_⟩; by_contra hnot
    have hmax := Finset.le_max' B (⟨p₀.1 + 1, hp⟩ : Fin G.ns)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩)
    change p₀.1 + 1 ≤ p₀.1 at hmax; omega

/-- Exhaustive three-branch characterization of `activeBackprojDetectors` for `pixelWeight`. -/
theorem activeBackprojDetectors_pixelWeight_cases (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) :
    let t := ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ
    let P := activeBackprojDetectors G (fun _ u ↦ pixelWeight G.deltaS u) i j q
    (∃ p₀ : Fin G.ns, t = G.detectorCenter p₀ ∧ P = {p₀}) ∨
      (∃ (p₀ : Fin G.ns) (hp : p₀.1 + 1 < G.ns),
        t ∈ Set.Ioo (G.detectorCenter p₀) (G.detectorCenter ⟨p₀.1 + 1, hp⟩) ∧
          P = {p₀, ⟨p₀.1 + 1, hp⟩}) ∨
      (t ∉ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
          (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩) ∧
        P ∈ ({{⟨0, G.ns_pos⟩}, {⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩}, ∅} :
          Set (Finset (Fin G.ns)))) := by
  dsimp only; rw [activeBackprojDetectors_pixelWeight_eq]
  set t := ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ
  by_cases ht : t ∈ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
      (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩)
  · rcases mem_Icc_detectorCenter_cases G ht with ⟨p₀, htp⟩ | ⟨p₀, hp, htp⟩
    · exact Or.inl ⟨p₀, htp, htp ▸ activePixelDetectors_of_eq_detectorCenter G p₀⟩
    · exact Or.inr (Or.inl ⟨p₀, hp, htp,
        activePixelDetectors_of_mem_Ioo_detectorCenter G p₀ hp htp⟩)
  · exact Or.inr (Or.inr ⟨ht, activePixelDetectors_of_notMem_Icc_detectorCenter G ht⟩)

/-- For every $t \in \mathbb{R}$, `pixelWeight` is nonzero at most at two detector centers. -/
theorem card_activePixelDetectors_le_two (G : LimitedAngleGrid a b) (t : ℝ) :
    (activePixelDetectors G t).card ≤ 2 := by
  by_cases ht : t ∈ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
      (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩)
  · rcases mem_Icc_detectorCenter_cases G ht with ⟨p₀, rfl⟩ | ⟨p₀, hp, htp⟩
    · rw [activePixelDetectors_of_eq_detectorCenter]; simp
    · rw [activePixelDetectors_of_mem_Ioo_detectorCenter G p₀ hp htp]; exact Finset.card_le_two
  · have hmem := activePixelDetectors_of_notMem_Icc_detectorCenter G ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> simp

/-- At most two detector bins receive nonzero weight in pixel-driven backprojection per pixel and
angle. -/
theorem card_activeBackprojDetectors_pixelWeight_le_two (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) :
    (activeBackprojDetectors G (fun _ u ↦ pixelWeight G.deltaS u) i j q).card ≤ 2 := by
  rw [activeBackprojDetectors_pixelWeight_eq]; exact card_activePixelDetectors_le_two G _

private lemma sum_pixelWeight_eq_sum_activePixelDetectors (G : LimitedAngleGrid a b) (t : ℝ) :
    (∑ p : Fin G.ns, pixelWeight G.deltaS (t - G.detectorCenter p)) =
      ∑ p ∈ activePixelDetectors G t, pixelWeight G.deltaS (t - G.detectorCenter p) := by
  classical rw [activePixelDetectors_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs with h; · rfl
  push Not at h; exact h

/-- Partition-of-unity sum $\sum_{p=0}^{N_s - 1} \omega^{\mathrm{pd}}_{\delta_s}(t - s_p) =
1 / \delta_s$ for $t \in [s_0, s_{N_s - 1}]$. -/
theorem sum_pixelWeight_detectorCenter_eq_inv_of_mem_Icc_detectorCenter
    (G : LimitedAngleGrid a b) {t : ℝ}
    (ht : t ∈ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
      (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩)) :
    (∑ p : Fin G.ns, pixelWeight G.deltaS (t - G.detectorCenter p)) = 1 / G.deltaS := by
  classical
  have hδ : 0 < G.deltaS := G.deltaS_pos
  rw [sum_pixelWeight_eq_sum_activePixelDetectors]
  rcases mem_Icc_detectorCenter_cases G ht with ⟨p₀, rfl⟩ | ⟨p₀, hp, htp⟩
  · rw [activePixelDetectors_of_eq_detectorCenter, Finset.sum_singleton, sub_self,
      pixelWeight_zero hδ]
  · rw [activePixelDetectors_of_mem_Ioo_detectorCenter G p₀ hp htp]
    let p₁ : Fin G.ns := ⟨p₀.1 + 1, hp⟩
    have hne : p₀ ≠ p₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [p₁] at this; omega
    rw [Finset.sum_pair hne, pixelWeight_apply, pixelWeight_apply]
    have hp₁_eq : G.detectorCenter p₁ = G.detectorCenter p₀ + G.deltaS := by
      rw [G.detectorCenter_eq_first_add p₁, G.detectorCenter_eq_first_add p₀]
      change G.detectorCenter ⟨0, G.ns_pos⟩ + ((p₀.1 + 1 : ℕ) : ℝ) * G.deltaS = _; push_cast; ring
    rw [abs_of_pos (sub_pos.mpr htp.1), abs_of_neg (sub_neg.mpr htp.2), hp₁_eq,
      max_eq_left (by linarith [htp.2, hp₁_eq]), max_eq_left (by linarith [htp.1])]
    field_simp; ring

/-- Partition-of-unity sum $\sum_{p=0}^{N_s - 1} \omega^{\mathrm{pd}}_{\delta_s}(t - s_p) =
1 / \delta_s$ for $t \in [-1 + \delta_s / 2, 1 - \delta_s / 2]$. -/
theorem sum_pixelWeight_detectorCenter_eq_inv (G : LimitedAngleGrid a b) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 + G.deltaS / 2) (1 - G.deltaS / 2)) :
    (∑ p : Fin G.ns, pixelWeight G.deltaS (t - G.detectorCenter p)) = 1 / G.deltaS := by
  rw [← G.detectorCenter_zero, ← G.detectorCenter_last] at ht
  exact sum_pixelWeight_detectorCenter_eq_inv_of_mem_Icc_detectorCenter G ht

/-- Global upper bound $\sum_{p=0}^{N_s - 1} \omega^{\mathrm{pd}}_{\delta_s}(t - s_p) \le
1 / \delta_s$ for all $t \in \mathbb{R}$. -/
theorem sum_pixelWeight_detectorCenter_le_inv (G : LimitedAngleGrid a b) (t : ℝ) :
    (∑ p : Fin G.ns, pixelWeight G.deltaS (t - G.detectorCenter p)) ≤ 1 / G.deltaS := by
  by_cases ht : t ∈ Set.Icc (G.detectorCenter ⟨0, G.ns_pos⟩)
      (G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩)
  · exact (sum_pixelWeight_detectorCenter_eq_inv_of_mem_Icc_detectorCenter G ht).le
  · rw [sum_pixelWeight_eq_sum_activePixelDetectors]
    have hmem := activePixelDetectors_of_notMem_Icc_detectorCenter G ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h]
    · simp only [Finset.sum_singleton]; exact pixelWeight_le_inv G.deltaS_pos _
    · simp only [Finset.sum_singleton]; exact pixelWeight_le_inv G.deltaS_pos _
    · simp only [Finset.sum_empty]; exact div_nonneg zero_le_one G.deltaS_pos.le

private lemma integral_pixelWeight_Icc_zero {δs : ℝ} (hδ : 0 < δs) :
    ∫ t in (0 : ℝ)..δs, pixelWeight δs t = 1 / 2 := by
  have hcongr : Set.EqOn (pixelWeight δs) (fun t ↦ (1 / δs ^ 2) * (δs - t)) (Set.uIcc 0 δs) := by
    rw [Set.uIcc_of_le hδ.le]; intro t ht
    rw [pixelWeight_apply, abs_of_nonneg ht.1, max_eq_left (sub_nonneg.mpr ht.2)]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ (1 / δs ^ 2) * (δs * t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.uIcc 0 δs, HasDerivAt F ((1 / δs ^ 2) * (δs - t)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ δs * u) δs t := by simpa using (hasDerivAt_id t).const_mul _
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    exact (hd1.sub hd2).const_mul (1 / δs ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  dsimp [F]; field_simp; ring

private lemma setIntegral_pixelWeight_Iic_zero {δs : ℝ} (hδ : 0 < δs) :
    ∫ t in Set.Iic (0 : ℝ), pixelWeight δs t = 1 / 2 := by
  have heq : ∫ t in Set.Iic (0 : ℝ), pixelWeight δs t =
      ∫ t in Set.Ioc (-δs) (0 : ℝ), pixelWeight δs t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
    congr 1 with t
    by_cases ht : t ∈ Set.Iic (0 : ℝ)
    · by_cases h2 : t ∈ Set.Ioc (-δs) 0
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem h2]
      · have hle : t ≤ -δs := by by_contra hgt; exact h2 ⟨not_le.mp hgt, ht⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_notMem h2,
          (pixelWeight_eq_zero_iff hδ t).mpr (by rw [abs_of_nonpos ht]; linarith)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h : t ∈ Set.Ioc (-δs) 0 ↦
        ht h.2)]
  rw [heq, ← intervalIntegral.integral_of_le (by linarith : -δs ≤ 0)]
  have hneg : ∫ t in (-δs)..(0 : ℝ), pixelWeight δs t = ∫ t in (0 : ℝ)..δs, pixelWeight δs t := by
    have hcomp := intervalIntegral.integral_comp_neg (pixelWeight δs) (a := 0) (b := δs)
    rw [neg_zero] at hcomp
    simpa [pixelWeight_neg] using hcomp.symm
  rw [hneg, integral_pixelWeight_Icc_zero hδ]

/-- The hat kernel `pixelWeight δs` has unit integral $\int_{\mathbb{R}} \omega^{\mathrm{pd}} = 1$
for $0 < \delta_s$. -/
theorem integral_pixelWeight {δs : ℝ} (hδ : 0 < δs) : ∫ t : ℝ, pixelWeight δs t = 1 := by
  rw [← integral_add_compl measurableSet_Iic (integrable_pixelWeight hδ),
    setIntegral_pixelWeight_Iic_zero hδ]
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
  have hpos : ∫ t in Set.Ioi (0 : ℝ), pixelWeight δs t = 1 / 2 := by
    have heq : ∫ t in Set.Ioi (0 : ℝ), pixelWeight δs t =
        ∫ t in Set.Ioc (0 : ℝ) δs, pixelWeight δs t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1 with t
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · by_cases h2 : t ∈ Set.Ioc 0 δs
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem h2]
        · have hge : δs ≤ t := by by_contra hlt; exact h2 ⟨ht, (not_le.mp hlt).le⟩
          rw [Set.indicator_of_mem ht, Set.indicator_of_notMem h2,
            (pixelWeight_eq_zero_iff hδ t).mpr (by rw [abs_of_pos ht]; exact hge)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h : t ∈ Set.Ioc 0 δs ↦
          ht h.1)]
    rw [heq, ← intervalIntegral.integral_of_le hδ.le, integral_pixelWeight_Icc_zero hδ]
  rw [hcompl, hpos]; norm_num

end DetectorSupportAndSums

section SpatialPixelSums

variable {a b : ℝ}

private lemma card_filter_abs_add_mul_lt (n : ℕ) {d : ℝ} (hd : 0 < d) (t₀ R : ℝ) :
    let _ := Classical.propDecidable
    (Finset.univ.filter fun k : Fin n ↦ |t₀ + (k.1 : ℝ) * d| < R).card ≤
      Nat.floor (2 * R / d) + 1 := by
  classical dsimp only
  set S := Finset.univ.filter fun k : Fin n ↦ |t₀ + (k.1 : ℝ) * d| < R
  by_cases hS : S.Nonempty
  · let kMin := S.min' hS; let kMax := S.max' hS
    have hle_k : kMin.1 ≤ kMax.1 := Finset.min'_le S kMax (Finset.max'_mem S hS)
    have hcard_img : S.card ≤ kMax.1 - kMin.1 + 1 := by
      have hsub : S.image Fin.val ⊆ Finset.Icc kMin.1 kMax.1 := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      have h1 := (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
        (Finset.card_le_card hsub)
      rw [Nat.card_Icc] at h1; omega
    have hmin_lt := abs_lt.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hmax_lt := abs_lt.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hdiff : ((kMax.1 - kMin.1 : ℕ) : ℝ) * d < 2 * R := by rw [Nat.cast_sub hle_k]; linarith
    exact hcard_img.trans (Nat.add_le_add_right (Nat.le_floor ((le_div_iff₀ hd).mpr hdiff.le)) 1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma sum_pixelCenter_radonDir_le (G : LimitedAngleGrid a b) (q : Fin G.nphi) (c : ℝ)
    (F : ℝ → ℝ) {B : ℝ} (hEven : ∀ u, F (-u) = F u)
    (h1D : ∀ t₀ d : ℝ, G.deltaX / Real.sqrt 2 ≤ d →
      (∑ k : Fin G.nx, F (t₀ + (k.1 : ℝ) * d)) ≤ B) :
    (∑ i : Fin G.nx, ∑ j : Fin G.nx,
      F (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - c)) ≤ (G.nx : ℝ) * B := by
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have h1Dsigned : ∀ t₀ s : ℝ, G.deltaX / Real.sqrt 2 ≤ |s| →
      (∑ k : Fin G.nx, F (t₀ + (k.1 : ℝ) * s)) ≤ B := fun t₀ s hs ↦ by
    rcases le_or_gt 0 s with hpos | hneg
    · rw [abs_of_nonneg hpos] at hs; exact h1D t₀ s hs
    · have hrew : (∑ k : Fin G.nx, F (t₀ + (k.1 : ℝ) * s)) =
          ∑ k : Fin G.nx, F (-t₀ + (k.1 : ℝ) * |s|) := Finset.sum_congr rfl fun k _ ↦ by
        rw [← hEven (t₀ + (k.1 : ℝ) * s), abs_of_neg hneg]; congr 1; ring
      rw [hrew]; exact h1D (-t₀) |s| hs
  have hinner : ∀ i j : Fin G.nx, ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ =
      gridCenter G.nx i * Real.cos (G.phi q) + gridCenter G.nx j * Real.sin (G.phi q) := fun _ _ ↦
    by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hgc : ∀ k : Fin G.nx, gridCenter G.nx k = (G.deltaX / 2 - 1) + (k.1 : ℝ) * G.deltaX :=
    fun k ↦ by rw [gridCenter_def, ← LimitedAngleGrid.deltaX_def]; ring
  rcases le_max_iff.mp (max_abs_cos_sin_ge_inv_sqrt_two (G.phi q)) with hc | hs
  · rw [Finset.sum_comm]
    have hstep : G.deltaX / Real.sqrt 2 ≤ |G.deltaX * Real.cos (G.phi q)| := by
      rw [abs_mul, abs_of_pos hδx, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hc hδx.le
    refine (Finset.sum_le_sum (g := fun _ ↦ B) fun j _ ↦ ?_).trans_eq (by simp)
    have hrew : (∑ i : Fin G.nx, F (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - c)) =
        ∑ i : Fin G.nx, F (((G.deltaX / 2 - 1) * Real.cos (G.phi q) +
          gridCenter G.nx j * Real.sin (G.phi q) - c) +
          (i.1 : ℝ) * (G.deltaX * Real.cos (G.phi q))) :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; rw [hinner, hgc i]; ring
    rw [hrew]; exact h1Dsigned _ _ hstep
  · have hstep : G.deltaX / Real.sqrt 2 ≤ |G.deltaX * Real.sin (G.phi q)| := by
      rw [abs_mul, abs_of_pos hδx, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hs hδx.le
    refine (Finset.sum_le_sum (g := fun _ ↦ B) fun i _ ↦ ?_).trans_eq (by simp)
    have hrew : (∑ j : Fin G.nx, F (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - c)) =
        ∑ j : Fin G.nx, F ((gridCenter G.nx i * Real.cos (G.phi q) +
          (G.deltaX / 2 - 1) * Real.sin (G.phi q) - c) +
          (j.1 : ℝ) * (G.deltaX * Real.sin (G.phi q))) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; rw [hinner, hgc j]; ring
    rw [hrew]; exact h1Dsigned _ _ hstep

/-- Spatial pixel indices $(i, j)$ whose center $x_{ij}$ lies within signed distance $R$ of the
line $\langle x, \vartheta_q \rangle = c$. -/
noncomputable def activeStripPixels (G : LimitedAngleGrid a b) (q : Fin G.nphi) (c R : ℝ) :
    Finset (Fin G.nx × Fin G.nx) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun ij ↦ |⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi q)⟫_ℝ - c| < R

/-- Definitional unfolding of `activeStripPixels`. -/
lemma activeStripPixels_def (G : LimitedAngleGrid a b) (q : Fin G.nphi) (c R : ℝ) :
    activeStripPixels G q c R = let _ := Classical.propDecidable
      Finset.univ.filter fun ij ↦
        |⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi q)⟫_ℝ - c| < R := by rfl

/-- Membership characterization for `activeStripPixels`. -/
@[simp, grind =]
theorem mem_activeStripPixels_iff (G : LimitedAngleGrid a b) (q : Fin G.nphi) (c R : ℝ)
    (ij : Fin G.nx × Fin G.nx) :
    ij ∈ activeStripPixels G q c R ↔
      |⟪pixelCenter G.nx ij.1 ij.2, radonDir (G.phi q)⟫_ℝ - c| < R := by
  classical simp [activeStripPixels_def]

/-- Strip pixel-count bound: at angle $\phi_q$, the number of pixel centers $x_{ij}$ within
signed distance $R > 0$ of a line $\langle x, \vartheta_q \rangle = c$ is at most
$N_x (\lfloor 2\sqrt{2} R / \delta_x \rfloor + 1)$. -/
theorem card_pixelCenter_strip_le (G : LimitedAngleGrid a b) (q : Fin G.nphi) (c : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (activeStripPixels G q c R).card ≤
      G.nx * (Nat.floor (2 * Real.sqrt 2 * R / G.deltaX) + 1) := by
  classical
  have hδx : 0 < G.deltaX := G.deltaX_pos
  suffices hreal : ((activeStripPixels G q c R).card : ℝ) ≤
      (G.nx : ℝ) * ((Nat.floor (2 * Real.sqrt 2 * R / G.deltaX) + 1 : ℕ) : ℝ) by
    exact_mod_cast hreal
  have hcard : ((activeStripPixels G q c R).card : ℝ) =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        if |⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - c| < R then (1 : ℝ) else 0 := by
    rw [activeStripPixels_def]; dsimp only
    rw [← Finset.univ_product_univ, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  rw [hcard]
  refine sum_pixelCenter_radonDir_le G q c (fun u ↦ if |u| < R then (1 : ℝ) else 0)
    (fun u ↦ by rw [abs_neg]) fun t₀ d hd ↦ ?_
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hsum_card : (∑ k : Fin G.nx, if |t₀ + (k.1 : ℝ) * d| < R then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun k : Fin G.nx ↦ |t₀ + (k.1 : ℝ) * d| < R).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  rw [hsum_card]; norm_cast
  have hmono : Nat.floor (2 * R / d) ≤ Nat.floor (2 * Real.sqrt 2 * R / G.deltaX) := by
    refine Nat.floor_mono ?_
    calc
      2 * R / d ≤ 2 * R / (G.deltaX / Real.sqrt 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = 2 * Real.sqrt 2 * R / G.deltaX := by field_simp
  exact (card_filter_abs_add_mul_lt G.nx hd_pos t₀ R).trans (Nat.add_le_add_right hmono 1)

private lemma sum_pixelWeight_filter_nonpos_le {n : ℕ} {δs d : ℝ} (hδs : 0 < δs) (hd : 0 < d)
    (t₀ : ℝ) :
    let _ := Classical.propDecidable
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t₀ + (k.1 : ℝ) * d ≤ 0),
      pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ 1 / (2 * d) + 1 / δs := by
  classical dsimp only
  set L := Finset.univ.filter fun k : Fin n ↦ t₀ + (k.1 : ℝ) * d ≤ 0
  by_cases hL : L.Nonempty
  · let kMax := L.max' hL; let L' := L.erase kMax
    have hmem : kMax ∈ L := Finset.max'_mem L hL
    have hkMax_le : t₀ + (kMax.1 : ℝ) * d ≤ 0 := (Finset.mem_filter.mp hmem).2
    rw [← Finset.add_sum_erase L _ hmem]
    have hhead : pixelWeight δs (t₀ + (kMax.1 : ℝ) * d) ≤ 1 / δs := pixelWeight_le_inv hδs _
    have hstep_le : ∀ k ∈ L', t₀ + (k.1 : ℝ) * d + d ≤ 0 := fun k hk ↦ by
      have hk_lt : k < kMax :=
        lt_of_le_of_ne (Finset.le_max' L k (Finset.mem_erase.mp hk).2) (Finset.mem_erase.mp hk).1
      have hk_lt' : (k.1 : ℝ) + 1 ≤ kMax.1 := by exact_mod_cast (Nat.succ_le_of_lt hk_lt)
      nlinarith
    have htail : d * (∑ k ∈ L', pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ 1 / 2 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ L', d * pixelWeight δs (t₀ + (k.1 : ℝ) * d) ≤
          ∫ u in Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d), pixelWeight δs u := by
        intro k hk
        have hupper := hstep_le k hk
        have hmono : ∀ u ∈ Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d),
            pixelWeight δs (t₀ + (k.1 : ℝ) * d) ≤ pixelWeight δs u := fun u hu ↦ by
          rcases Set.mem_Ioc.mp hu with ⟨hu1, hu2⟩
          rw [← pixelWeight_neg δs (t₀ + (k.1 : ℝ) * d), ← pixelWeight_neg δs u]
          exact antitoneOn_pixelWeight_Ici δs (Set.mem_Ici.mpr (by linarith))
            (Set.mem_Ici.mpr (by linarith)) (by linarith)
        have hconst : ∫ _u in Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d),
            pixelWeight δs (t₀ + (k.1 : ℝ) * d) = d * pixelWeight δs (t₀ + (k.1 : ℝ) * d) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (hs := by simp))
          (integrable_pixelWeight hδs).integrableOn measurableSet_Ioc hmono
      have hdisj : Set.PairwiseDisjoint (L' : Set (Fin n))
          (fun k : Fin n ↦ Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d)) := by
        intro k₁ _ k₂ _ hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le
            (by nlinarith [show (k₁.1 : ℝ) + 1 ≤ k₂.1 by exact_mod_cast hlt])
        · exact (Set.Ioc_disjoint_Ioc_of_le
            (by nlinarith [show (k₂.1 : ℝ) + 1 ≤ k₁.1 by exact_mod_cast hgt])).symm
      have hsub : (⋃ k ∈ L', Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d)) ⊆
          Set.Iic 0 :=
        Set.iUnion₂_subset fun k hk _ hu ↦ (Set.mem_Ioc.mp hu).2.trans (hstep_le k hk)
      calc
        (∑ k ∈ L', d * pixelWeight δs (t₀ + (k.1 : ℝ) * d))
          ≤ ∑ k ∈ L', ∫ u in Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d),
              pixelWeight δs u := Finset.sum_le_sum hterm
        _ = ∫ u in ⋃ k ∈ L', Set.Ioc (t₀ + (k.1 : ℝ) * d) (t₀ + (k.1 : ℝ) * d + d),
              pixelWeight δs u :=
            (integral_biUnion_finset L' (fun _ _ ↦ measurableSet_Ioc) hdisj
              (fun _ _ ↦ (integrable_pixelWeight hδs).integrableOn)).symm
        _ ≤ ∫ u in Set.Iic (0 : ℝ), pixelWeight δs u :=
            setIntegral_mono_set (integrable_pixelWeight hδs).integrableOn
              (Filter.Eventually.of_forall (pixelWeight_nonneg δs)) hsub.eventuallySubset
        _ = 1 / 2 := setIntegral_pixelWeight_Iic_zero hδs
    linarith [show (∑ k ∈ L', pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ 1 / (2 * d) by
      rw [div_mul_eq_div_div]; exact (le_div_iff₀' hd).mpr htail]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.sum_empty]; positivity

private lemma sum_pixelWeight_arith_le {n : ℕ} {δx δs d : ℝ} (hδx : 0 < δx) (hδs : 0 < δs)
    (hd : δx / Real.sqrt 2 ≤ d) (t₀ : ℝ) :
    (∑ k : Fin n, pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤
      (Nat.ceil (δs / δx) : ℝ) * (2 * Real.sqrt 2 / δs) := by
  classical
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  let m : ℕ := Nat.ceil (δs / δx)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
  · have hm_eq : m = 1 := hm1.symm
    have hδ_le : δs ≤ δx := (div_le_one hδx).mp
      (by simpa [hm_eq] using (Nat.ceil_le.mp (le_of_eq hm_eq) : δs / δx ≤ (1 : ℕ)))
    have hd_δs : δs / Real.sqrt 2 ≤ d :=
      (div_le_div_of_nonneg_right hδ_le (Real.sqrt_nonneg 2)).trans hd
    let S := Finset.univ.filter fun k : Fin n ↦ |t₀ + (k.1 : ℝ) * d| < δs
    have hsum_S : (∑ k : Fin n, pixelWeight δs (t₀ + (k.1 : ℝ) * d)) =
        ∑ k ∈ S, pixelWeight δs (t₀ + (k.1 : ℝ) * d) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h; · rfl
      exact (pixelWeight_eq_zero_iff hδs _).mpr (not_lt.mp h)
    have hcard_le3 : S.card ≤ 3 := by
      have h1 : S.card ≤ Nat.floor (2 * δs / d) + 1 := card_filter_abs_add_mul_lt n hd_pos t₀ δs
      have hdiv_le : 2 * δs / d ≤ 2 * Real.sqrt 2 :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_δs).trans_eq (by field_simp)
      have h2sqrt_lt3 : 2 * Real.sqrt 2 < (3 : ℕ) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      have hfl_lt3 := (Nat.floor_lt (by positivity)).mpr (hdiv_le.trans_lt h2sqrt_lt3)
      omega
    rw [hsum_S, show (Nat.ceil (δs / δx) : ℝ) = 1 by exact_mod_cast hm_eq, one_mul]
    rcases le_or_gt S.card 2 with hc2 | hc3
    · have hle_each : (∑ k ∈ S, pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ S.card * (1 / δs) := by
        simpa using Finset.sum_le_card_nsmul S _ (1 / δs) fun k _ ↦ pixelWeight_le_inv hδs _
      have hc2' : (S.card : ℝ) ≤ 2 := by exact_mod_cast hc2
      exact (hle_each.trans (mul_le_mul_of_nonneg_right hc2' (by positivity))).trans
        (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hδs.le)
    · have hc_eq3 : S.card = 3 := by omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let k₁ := S.min' hS_ne; let k₃ := S.max' hS_ne
      have hk1_mem : k₁ ∈ S := Finset.min'_mem S hS_ne
      have hk3_mem : k₃ ∈ S := Finset.max'_mem S hS_ne
      have hgap_nat : 2 ≤ k₃.1 - k₁.1 := by
        have hsub : S.image Fin.val ⊆ Finset.Icc k₁.1 k₃.1 := fun u hu ↦ by
          rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
        have h1 := (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
          (Finset.card_le_card hsub)
        have hle13 : k₁.1 ≤ k₃.1 := Finset.min'_le S k₃ hk3_mem
        rw [hc_eq3, Nat.card_Icc] at h1; omega
      have hne13 : k₃ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; omega
      have hk3_er : k₃ ∈ S.erase k₁ := Finset.mem_erase.mpr ⟨hne13, hk3_mem⟩
      let T := (S.erase k₁).erase k₃
      have hT_card : T.card = 1 := by
        rw [Finset.card_erase_of_mem hk3_er, Finset.card_erase_of_mem hk1_mem, hc_eq3]
      rw [← Finset.add_sum_erase S _ hk1_mem, ← Finset.add_sum_erase (S.erase k₁) _ hk3_er]
      have hT_le : (∑ k ∈ T, pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ 1 / δs := by
        have h1 : (∑ k ∈ T, pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ T.card * (1 / δs) := by
          simpa using Finset.sum_le_card_nsmul T _ (1 / δs) fun k _ ↦ pixelWeight_le_inv hδs _
        simpa [hT_card] using h1
      have hk1_lt : |t₀ + (k₁.1 : ℝ) * d| < δs := (Finset.mem_filter.mp hk1_mem).2
      have hk3_lt : |t₀ + (k₃.1 : ℝ) * d| < δs := (Finset.mem_filter.mp hk3_mem).2
      have hgap_real : Real.sqrt 2 * δs ≤
          |t₀ + (k₁.1 : ℝ) * d| + |t₀ + (k₃.1 : ℝ) * d| := by
        have h2le : (2 : ℝ) ≤ (k₃.1 : ℝ) - k₁.1 := by
          rw [← Nat.cast_sub (Finset.min'_le S k₃ hk3_mem)]; exact_mod_cast hgap_nat
        have h2d : Real.sqrt 2 * δs ≤ 2 * d := by
          have hmul := mul_le_mul_of_nonneg_left hd_δs (show (0 : ℝ) ≤ 2 by norm_num)
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hne_s2 : Real.sqrt 2 ≠ 0 := by positivity
          have hlhs : 2 * (δs / Real.sqrt 2) = Real.sqrt 2 * δs := by field_simp; nlinarith [hsq2]
          linarith
        have hdiff : ((k₃.1 : ℝ) - k₁.1) * d ≤
            |t₀ + (k₁.1 : ℝ) * d| + |t₀ + (k₃.1 : ℝ) * d| := by
          linarith [neg_le_abs (t₀ + (k₁.1 : ℝ) * d), le_abs_self (t₀ + (k₃.1 : ℝ) * d)]
        exact h2d.trans ((mul_le_mul_of_nonneg_right h2le hd_pos.le).trans hdiff)
      have h13_le : pixelWeight δs (t₀ + (k₁.1 : ℝ) * d) +
          pixelWeight δs (t₀ + (k₃.1 : ℝ) * d) ≤ (2 - Real.sqrt 2) / δs := by
        rw [pixelWeight_apply, max_eq_left (by linarith), pixelWeight_apply,
          max_eq_left (by linarith), ← mul_add]
        exact (mul_le_mul_of_nonneg_left (c := (2 - Real.sqrt 2) * δs)
          (by linarith) (by positivity)).trans_eq (by field_simp)
      calc
        pixelWeight δs (t₀ + (k₁.1 : ℝ) * d) +
            (pixelWeight δs (t₀ + (k₃.1 : ℝ) * d) +
              ∑ k ∈ T, pixelWeight δs (t₀ + (k.1 : ℝ) * d))
          ≤ (2 - Real.sqrt 2) / δs + 1 / δs := by linarith
        _ = (3 - Real.sqrt 2) / δs := by ring
        _ ≤ 2 * Real.sqrt 2 / δs := div_le_div_of_nonneg_right (by linarith) hδs.le
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin n ↦ t₀ + (k.1 : ℝ) * d ≤ 0)]
      have hL_le : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t₀ + (k.1 : ℝ) * d ≤ 0),
          pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ 1 / (2 * d) + 1 / δs :=
        sum_pixelWeight_filter_nonpos_le hδs hd_pos t₀
      let t₀' : ℝ := -t₀ - ((n : ℝ) - 1) * d
      have hR_le : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬(t₀ + (k.1 : ℝ) * d ≤ 0)),
          pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤ 1 / (2 * d) + 1 / δs := by
        have hrev_val : ∀ k : Fin n, ((Fin.rev k).1 : ℝ) = (n : ℝ) - 1 - k.1 := fun k ↦ by
          have hnat : (Fin.rev k).1 + (k.1 + 1) = n := by have := Fin.val_rev k; have := k.2; omega
          have hcast : ((Fin.rev k).1 : ℝ) + ((k.1 : ℝ) + 1) = n := by exact_mod_cast hnat
          linarith
        have hsum_rev : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬(t₀ + (k.1 : ℝ) * d ≤ 0)),
            pixelWeight δs (t₀ + (k.1 : ℝ) * d)) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ t₀' + (j.1 : ℝ) * d ≤ 0),
              pixelWeight δs (t₀' + (j.1 : ℝ) * d) := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp Fin.revPerm]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Fin.revPerm_apply]
          have heq_arg : -(t₀ + ((Fin.rev j).1 : ℝ) * d) = t₀' + (j.1 : ℝ) * d := by
            rw [hrev_val j]; dsimp [t₀']; ring
          by_cases h1 : t₀ + ((Fin.rev j).1 : ℝ) * d ≤ 0
          · simp only [h1, not_true_eq_false, ↓reduceIte]
            split_ifs; exacts [pixelWeight_nonneg _ _, le_rfl]
          · have h2 : t₀' + (j.1 : ℝ) * d ≤ 0 := by rw [← heq_arg]; linarith [not_le.mp h1]
            simp only [h1, not_false_eq_true, ↓reduceIte, h2]
            rw [← heq_arg, pixelWeight_neg]
        exact hsum_rev.trans (sum_pixelWeight_filter_nonpos_le hδs hd_pos t₀')
      have h1d : 1 / d ≤ Real.sqrt 2 / δx := by
        rw [one_div]; exact (inv_anti₀ (by positivity) hd).trans_eq (inv_div δx (Real.sqrt 2))
      have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      have hm_ceil : δs / δx ≤ m := Nat.le_ceil _
      calc
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t₀ + (k.1 : ℝ) * d ≤ 0),
            pixelWeight δs (t₀ + (k.1 : ℝ) * d)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬(t₀ + (k.1 : ℝ) * d ≤ 0)),
            pixelWeight δs (t₀ + (k.1 : ℝ) * d))
          ≤ 1 / d + 2 / δs := by
            linarith [show (1 / (2 * d) + 1 / δs) + (1 / (2 * d) + 1 / δs) = 1 / d + 2 / δs by
              field_simp; ring]
        _ ≤ Real.sqrt 2 / δx + 2 / δs := by linarith
        _ = (Real.sqrt 2 * (δs / δx) + 2) / δs := by field_simp
        _ ≤ (Real.sqrt 2 * m + Real.sqrt 2 * m) / δs :=
          div_le_div_of_nonneg_right (by
            have h1 := mul_le_mul_of_nonneg_left hm_ceil (Real.sqrt_nonneg 2)
            nlinarith [hsqrt2_ge, hm_ge2]) hδs.le
        _ = (m : ℝ) * (2 * Real.sqrt 2 / δs) := by ring

/-- Spatial sum bound for the pixel-driven hat weight:
$\sum_{i, j} \omega^{\mathrm{pd}}_{\delta_s}(x_{ij} \cdot \vartheta_q - s_p) \le
\lceil \delta_s / \delta_x \rceil \frac{4\sqrt{2}}{\delta_x \delta_s}$. -/
theorem sum_pixelWeight_pixelCenter_le (G : LimitedAngleGrid a b) (q : Fin G.nphi)
    (p : Fin G.ns) :
    (∑ i : Fin G.nx, ∑ j : Fin G.nx,
      pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
        G.detectorCenter p)) ≤
      (Nat.ceil (G.deltaS / G.deltaX) : ℝ) * (4 * Real.sqrt 2 / (G.deltaX * G.deltaS)) := by
  have hδx : 0 < G.deltaX := G.deltaX_pos
  have hδs : 0 < G.deltaS := G.deltaS_pos
  have hnx_eq : (G.nx : ℝ) = 2 / G.deltaX := by
    rw [LimitedAngleGrid.deltaX_def, gridStep_def]
    have hnx_ne : (G.nx : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.nx_pos).ne'; field_simp
  refine (sum_pixelCenter_radonDir_le G q (G.detectorCenter p) (pixelWeight G.deltaS)
    (pixelWeight_neg G.deltaS)
    fun t₀ d hd ↦ sum_pixelWeight_arith_le hδx hδs hd t₀).trans_eq ?_
  rw [hnx_eq]; field_simp; ring

end SpatialPixelSums

end Papers.arxiv_2503_03069
