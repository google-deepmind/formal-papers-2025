module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_00999.RiemannIntegration

import PaperLib.Analysis.BoxIntegral.Hierarchy

/-!
# Trisection Partitions and Partition Additivity for Box Riemann Integrals

This module formalizes translated sub-blocks, the $3^{k+1}$-box trisection partition of a
rectangular $(k+1)$-box, finite partition additivity for the Riemann box integral in
$\mathbb{R}^d$, and translation invariance of the Riemann box integral.

## Main declarations

- `translatedBox`, `trisectionStep`, `trisectionSubBox`, `trisectionPartition`,
  `isPartition_trisectionPartition`, `sum_trisectionPartition_boxes`: translated sub-blocks and
  the $3^{k+1}$ trisection partition of a $(k+1)$-box.
- `hasIntegral_riemann_of_isPartition`, `integrable_riemann_of_isPartition`,
  `integral_riemann_of_isPartition`: Riemann integrability and finite additivity over arbitrary
  finite box partitions in `Fin d → ℝ`.
- `shiftBox`, `integral_riemann_shiftBox`: translation invariance of the Riemann box integral.

## Source correspondence

Supports `sections/repercussions-of-trisection-lemma.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Translated Sub-Blocks and Trisection Partition -/

section TrisectionGeometry

/-- Translated `(k + 1)`-box with lower corner `x` and side-length vector `h`. -/
def translatedBox {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) (h : Fin (k + 1) → ℝ)
    (hh : ∀ i, 0 < h i) : BoxIntegral.Box (Fin (k + 1)) :=
  ⟨fun i ↦ x i, fun i ↦ x i + h i, fun i ↦ lt_add_of_pos_right (x i) (hh i)⟩
@[simp, grind =] theorem translatedBox_lower {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1)))
    (h : Fin (k + 1) → ℝ) (hh : ∀ i, 0 < h i) (i : Fin (k + 1)) :
    (translatedBox x h hh).lower i = x i := by rfl
@[simp, grind =] theorem translatedBox_upper {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1)))
    (h : Fin (k + 1) → ℝ) (hh : ∀ i, 0 < h i) (i : Fin (k + 1)) :
    (translatedBox x h hh).upper i = x i + h i := by rfl

/-- Membership in the closed lifted box of `translatedBox x h hh`. -/
theorem mem_boxIccEuc_translatedBox {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1)))
    (h : Fin (k + 1) → ℝ) (hh : ∀ i, 0 < h i) (z : EuclideanSpace ℝ (Fin (k + 1))) :
    z ∈ boxIccEuc (translatedBox x h hh) ↔ ∀ i, x i ≤ z i ∧ z i ≤ x i + h i := by
  simp [mem_boxIccEuc]

/-- Volume of `translatedBox x h hh` as the product of side lengths `h i`. -/
@[simp] theorem boxVolume_translatedBox {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1)))
    (h : Fin (k + 1) → ℝ) (hh : ∀ i, 0 < h i) :
    boxVolume (translatedBox x h hh) = ∏ i : Fin (k + 1), h i := by rw [boxVolume_def]; simp

/-- Sub-box inclusion criterion for `translatedBox`. -/
theorem translatedBox_le_iff {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {x : EuclideanSpace ℝ (Fin (k + 1))} {h : Fin (k + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    translatedBox x h hh ≤ B ↔ ∀ i, B.lower i ≤ x i ∧ x i + h i ≤ B.upper i := by
  simp [BoxIntegral.Box.le_iff_bounds, Pi.le_def, forall_and]

/-- Coordinatewise one-third side lengths of a `(k + 1)`-box `B`. -/
def trisectionStep {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) : Fin (k + 1) → ℝ :=
  fun i ↦ (B.upper i - B.lower i) / 3
/-- Unfolding formula for `trisectionStep`. -/
theorem trisectionStep_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    trisectionStep B = fun i ↦ (B.upper i - B.lower i) / 3 := by rfl
@[simp] theorem trisectionStep_apply {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (i : Fin (k + 1)) : trisectionStep B i = (B.upper i - B.lower i) / 3 := by rfl
/-- Positivity of each trisection step length. -/
theorem trisectionStep_pos {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) :
    0 < trisectionStep B i := div_pos (sub_pos.mpr (B.lower_lt_upper i)) (by norm_num)
/-- Each trisection step length is strictly smaller than the side length of `B`. -/
theorem trisectionStep_lt {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) (i : Fin (k + 1)) :
    trisectionStep B i < B.upper i - B.lower i := by
  rw [trisectionStep_apply]; linarith [B.lower_lt_upper i]

/-- The `c`-th sub-box (`c : Fin (k + 1) → Fin 3`) in the trisection grid of `B`. -/
def trisectionSubBox {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) : BoxIntegral.Box (Fin (k + 1)) :=
  ⟨fun i ↦ B.lower i + (c i : ℝ) * trisectionStep B i,
   fun i ↦ B.lower i + ((c i : ℝ) + 1) * trisectionStep B i,
   fun i ↦ by linarith [trisectionStep_pos B i]⟩
@[simp, grind =] theorem trisectionSubBox_lower {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) (i : Fin (k + 1)) :
    (trisectionSubBox B c).lower i = B.lower i + (c i : ℝ) * trisectionStep B i := by rfl
@[simp, grind =] theorem trisectionSubBox_upper {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) (i : Fin (k + 1)) :
    (trisectionSubBox B c).upper i = B.lower i + ((c i : ℝ) + 1) * trisectionStep B i := by rfl

/-- Every trisection sub-box is a sub-box of `B`. -/
theorem trisectionSubBox_le {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) : trisectionSubBox B c ≤ B := by
  rw [BoxIntegral.Box.le_iff_bounds]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [trisectionSubBox_lower]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (trisectionStep_pos B i).le)
  · rw [trisectionSubBox_upper]; have hstep := trisectionStep_pos B i
    have hc : (c i : ℝ) + 1 ≤ 3 :=
      by simpa using (show ((c i).val : ℝ) + 1 ≤ 3 by exact_mod_cast (c i).isLt)
    have h3 : 3 * trisectionStep B i = B.upper i - B.lower i := by rw [trisectionStep_apply]; ring
    nlinarith

/-- Each side of `trisectionSubBox B c` has length `(B.upper i - B.lower i) / 3`. -/
theorem trisectionSubBox_sides {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) (i : Fin (k + 1)) :
    (trisectionSubBox B c).upper i - (trisectionSubBox B c).lower i =
      (B.upper i - B.lower i) / 3 := by
  rw [trisectionSubBox_upper, trisectionSubBox_lower, trisectionStep_apply]; ring

/-- Volume of each trisection sub-box is `boxVolume B / 3 ^ (k + 1)`. -/
theorem boxVolume_trisectionSubBox {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) : boxVolume (trisectionSubBox B c) = boxVolume B / 3 ^ (k + 1) := by
  rw [boxVolume_def, boxVolume_def]; simp_rw [trisectionSubBox_sides, div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- Express a trisection sub-box as a `translatedBox`. -/
theorem trisectionSubBox_eq_translatedBox {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (c : Fin (k + 1) → Fin 3) : trisectionSubBox B c = translatedBox
      (WithLp.toLp 2 fun i ↦ B.lower i + (c i : ℝ) * trisectionStep B i)
      (trisectionStep B) (trisectionStep_pos B) := by
  refine BoxIntegral.Box.injective_coe ?_; ext x
  simp only [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def, trisectionSubBox_lower,
    trisectionSubBox_upper, translatedBox_lower, translatedBox_upper]
  exact forall_congr' fun i ↦ by rw [show B.lower i + (c i : ℝ) * trisectionStep B i +
    trisectionStep B i = B.lower i + ((c i : ℝ) + 1) * trisectionStep B i by ring]

private lemma disjoint_trisectionSubBox {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {c₁ c₂ : Fin (k + 1) → Fin 3} (hne : c₁ ≠ c₂) :
    Disjoint (trisectionSubBox B c₁ : Set (Fin (k + 1) → ℝ)) (trisectionSubBox B c₂) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hx₁i := hx₁ i; have hx₂i := hx₂ i
  rw [trisectionSubBox_lower, trisectionSubBox_upper] at hx₁i hx₂i
  have hstep := trisectionStep_pos B i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hle : (c₁ i : ℝ) + 1 ≤ (c₂ i : ℝ) := by exact_mod_cast hlt
    nlinarith [hx₁i.2, hx₂i.1]
  · have hle : (c₂ i : ℝ) + 1 ≤ (c₁ i : ℝ) := by exact_mod_cast hgt
    nlinarith [hx₂i.2, hx₁i.1]

private lemma injective_trisectionSubBox {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    Function.Injective (trisectionSubBox B) := fun _ _ h ↦ by
  by_contra hne; exact (disjoint_trisectionSubBox B hne).ne (BoxIntegral.Box.coe_ne_empty _)
    (by rw [h])

/-- The `3^{k+1}`-box trisection partition of `B`. -/
def trisectionPartition {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    BoxIntegral.Prepartition B :=
  ⟨Finset.univ.map ⟨trisectionSubBox B, injective_trisectionSubBox B⟩,
   fun _ hJ ↦ by obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hJ; exact trisectionSubBox_le B c,
   fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    exact disjoint_trisectionSubBox B fun h ↦ hne (congrArg (trisectionSubBox B) h)⟩

/-- Membership in `trisectionPartition B`. -/
@[simp] theorem mem_trisectionPartition {k : ℕ} {B J : BoxIntegral.Box (Fin (k + 1))} :
    J ∈ trisectionPartition B ↔ ∃ c : Fin (k + 1) → Fin 3, trisectionSubBox B c = J := by
  change J ∈ Finset.univ.map ⟨trisectionSubBox B, injective_trisectionSubBox B⟩ ↔ _; simp

/-- `trisectionPartition B` is a partition of `B`. -/
theorem isPartition_trisectionPartition {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1))) :
    (trisectionPartition B).IsPartition := fun x hx ↦ by
  have choose_coord (i : Fin (k + 1)) : ∃ c : Fin 3,
      B.lower i + (c : ℝ) * trisectionStep B i < x i ∧
      x i ≤ B.lower i + ((c : ℝ) + 1) * trisectionStep B i := by
    have hxi := hx i
    have h3 : B.lower i + 3 * trisectionStep B i = B.upper i := by rw [trisectionStep_apply]; ring
    by_cases h1 : x i ≤ B.lower i + trisectionStep B i
    · exact ⟨0, by simpa using hxi.1, by simpa using h1⟩
    · by_cases h2 : x i ≤ B.lower i + 2 * trisectionStep B i
      · exact ⟨1, by simpa using lt_of_not_ge h1,
          by simpa [two_mul, one_add_one_eq_two] using by linarith⟩
      · exact ⟨2, by simpa using lt_of_not_ge h2,
          by rw [show ((2 : Fin 3) : ℝ) = 2 by simp]; linarith [hxi.2]⟩
  choose c hc using choose_coord
  refine ⟨trisectionSubBox B c, mem_trisectionPartition.mpr ⟨c, rfl⟩, fun i ↦ ?_⟩
  rw [trisectionSubBox_lower, trisectionSubBox_upper]; exact hc i
/-- Summing over the boxes of `trisectionPartition B` equals summing over `Fin 3` tuples. -/
theorem sum_trisectionPartition_boxes {k : ℕ} {M : Type*} [AddCommMonoid M]
    (B : BoxIntegral.Box (Fin (k + 1))) (f : BoxIntegral.Box (Fin (k + 1)) → M) :
    ∑ J ∈ (trisectionPartition B).boxes, f J =
      ∑ c : Fin (k + 1) → Fin 3, f (trisectionSubBox B c) := by
  change ∑ J ∈ Finset.univ.map ⟨trisectionSubBox B, injective_trisectionSubBox B⟩, f J = _
  rw [Finset.sum_map]; rfl
/-- Faces of trisection sub-boxes are trisection sub-boxes of the corresponding face. -/
theorem trisectionSubBox_face_eq {k : ℕ} (B : BoxIntegral.Box (Fin (k + 2)))
    (c : Fin (k + 2) → Fin 3) (i : Fin (k + 2)) :
    (trisectionSubBox B c).face i = trisectionSubBox (B.face i) (c ∘ i.succAbove) :=
  BoxIntegral.Box.injective_coe (by ext t; simp only [BoxIntegral.Box.mem_coe,
    BoxIntegral.Box.mem_def, BoxIntegral.Box.face_lower, BoxIntegral.Box.face_upper,
    trisectionSubBox_lower, trisectionSubBox_upper, Function.comp_apply, trisectionStep_apply])
end TrisectionGeometry
/-! ### Partition Additivity and Shift Invariance for Box Riemann Integrals -/
section RiemannPartition

private lemma iUnion_Icc_eq_of_isPartition {d : ℕ} {I : BoxIntegral.Box (Fin d)}
    {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition) :
    BoxIntegral.Box.Icc I = ⋃ J ∈ π.boxes, BoxIntegral.Box.Icc J := by
  have hcl (J : BoxIntegral.Box (Fin d)) :
      closure (J : Set (Fin d → ℝ)) = BoxIntegral.Box.Icc J := by
    rw [J.coe_eq_pi, J.Icc_eq_pi, closure_pi_set]
    exact Set.pi_congr rfl fun i _ ↦ closure_Ioc (J.lower_ne_upper i)
  calc BoxIntegral.Box.Icc I = closure (I : Set (Fin d → ℝ)) := (hcl I).symm
    _ = closure π.iUnion := by rw [hπ.iUnion_eq]
    _ = ⋃ J ∈ π.boxes, closure (J : Set (Fin d → ℝ)) := π.boxes.closure_biUnion _
    _ = ⋃ J ∈ π.boxes, BoxIntegral.Box.Icc J := Set.iUnion₂_congr fun J _ ↦ hcl J

private lemma bddAbove_of_isPartition {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} {π : BoxIntegral.Prepartition I}
    (hπ : π.IsPartition) {f : (Fin d → ℝ) → E}
    (hf : ∀ J ∈ π, BoxIntegral.Integrable J BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    ∃ M > 0, ∀ x ∈ BoxIntegral.Box.Icc I, ‖f x‖ ≤ M := by
  classical
  choose CJ hCJ0 hCJ using fun J (hJ : J ∈ π.boxes) ↦ (hf J hJ).bddAbove_norm_Icc_of_riemann
  let C : BoxIntegral.Box (Fin d) → ℝ := fun J ↦ if h : J ∈ π.boxes then CJ J h else 0
  have hC0 (J : BoxIntegral.Box (Fin d)) : 0 ≤ C J := by
    dsimp only [C]; by_cases hJ : J ∈ π.boxes
    · rw [dite_eq_left hJ]; exact hCJ0 J hJ
    · rw [dite_eq_right hJ]
  have hsum_nn : 0 ≤ ∑ J ∈ π.boxes, C J := Finset.sum_nonneg fun J _ ↦ hC0 J
  refine ⟨(∑ J ∈ π.boxes, C J) + 1, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp ((iUnion_Icc_eq_of_isPartition hπ) ▸ hx)
  calc ‖f x‖ ≤ CJ J hJ := hCJ J hJ x hxJ
    _ = C J := by dsimp only [C]; rw [dite_eq_left hJ]
    _ ≤ (∑ J' ∈ π.boxes, C J') + 1 :=
      (Finset.single_le_sum (fun J' _ ↦ hC0 J') hJ).trans (by linarith)

private lemma exists_le_of_isPartition_of_disjoint {d : ℕ} {I : BoxIntegral.Box (Fin d)}
    {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition) {K : BoxIntegral.Box (Fin d)}
    (hKI : K ≤ I)
    (hdisj : ¬ (BoxIntegral.Box.Icc K ∩ ⋃ J ∈ π.boxes, (BoxIntegral.Box.Icc J \
      BoxIntegral.Box.Ioo J)).Nonempty) : ∃ J₀ ∈ π, K ≤ J₀ := by
  classical
  obtain ⟨J₀, hJ₀, hxJ₀⟩ := hπ K.upper (hKI K.upper_mem)
  have hKup_Ioo : K.upper ∈ BoxIntegral.Box.Ioo J₀ := by
    by_contra hnot
    exact hdisj ⟨K.upper, K.upper_mem_Icc,
      Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, J₀.coe_subset_Icc hxJ₀, hnot⟩⟩
  refine ⟨J₀, hJ₀, BoxIntegral.Box.le_iff_bounds.mpr
    ⟨fun i ↦ ?_, fun i ↦ (hKup_Ioo i trivial).2.le⟩⟩
  by_contra! hlt
  let z : Fin d → ℝ := Function.update K.upper i (J₀.lower i)
  have hzK : z ∈ BoxIntegral.Box.Icc K := ⟨fun m ↦ by
      by_cases hm : m = i <;> [subst hm; skip]
      · simpa [z] using hlt.le
      · simpa [z, hm] using K.lower_le_upper m,
    fun m ↦ by
      by_cases hm : m = i <;> [subst hm; skip]
      · simpa [z] using (hKup_Ioo m trivial).1.le
      · simp [z, hm]⟩
  have hzJ₀ : z ∈ BoxIntegral.Box.Icc J₀ := ⟨fun m ↦ by
      by_cases hm : m = i <;> [subst hm; skip]
      · simp [z]
      · simpa [z, hm] using (hKup_Ioo m trivial).1.le,
    fun m ↦ by
      by_cases hm : m = i <;> [subst hm; skip]
      · simpa [z] using J₀.lower_le_upper m
      · simpa [z, hm] using (hKup_Ioo m trivial).2.le⟩
  exact hdisj ⟨z, hzK, Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, hzJ₀, fun hmem ↦ by
    have hi_lt := (hmem i trivial).1; simp [z] at hi_lt⟩⟩

private def boxMeet {d : ℕ} (J K : BoxIntegral.Box (Fin d)) : WithBot (BoxIntegral.Box (Fin d)) :=
  (J : WithBot (BoxIntegral.Box (Fin d))) ⊓ (K : WithBot (BoxIntegral.Box (Fin d)))

private def onMeet {d : ℕ} {M : Type*} [Zero M] (g : BoxIntegral.Box (Fin d) → M)
    (J K : BoxIntegral.Box (Fin d)) : M := WithBot.recBotCoe 0 g (boxMeet J K)

private lemma disjoint_boxMeet_of_le_unique {d : ℕ} {I : BoxIntegral.Box (Fin d)}
    {π : BoxIntegral.Prepartition I} {K J₀ J : BoxIntegral.Box (Fin d)}
    (hJ₀ : J₀ ∈ π) (hJ : J ∈ π) (hKJ₀ : K ≤ J₀) (hne : J ≠ J₀) : boxMeet J K = ⊥ := by
  by_contra hbot; lift boxMeet J K to BoxIntegral.Box (Fin d) using hbot with L hL
  have hL_le : L ≤ J ∧ L ≤ K :=
    ⟨WithBot.coe_le_coe.mp (le_of_eq_of_le hL inf_le_left),
     WithBot.coe_le_coe.mp (le_of_eq_of_le hL inf_le_right)⟩
  exact hne (π.eq_of_mem_of_mem hJ hJ₀ (hL_le.1 L.upper_mem) (hKJ₀ (hL_le.2 L.upper_mem)))

private lemma sum_restrict_eq_sum_onMeet {d : ℕ} {M : Type*} [AddCommMonoid M]
    {I J : BoxIntegral.Box (Fin d)} (π' : BoxIntegral.Prepartition I)
    (g : BoxIntegral.Box (Fin d) → M) :
    ∑ L ∈ (π'.restrict J).boxes, g L = ∑ K ∈ π'.boxes, onMeet g J K := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not π'.boxes (fun K ↦ boxMeet J K ≠ ⊥)]
  have hvan : (∑ K ∈ π'.boxes.filter (fun K ↦ ¬ boxMeet J K ≠ ⊥), onMeet g J K) = 0 :=
    Finset.sum_eq_zero fun K hK ↦ by
      dsimp only [onMeet]; rw [not_not.mp (Finset.mem_filter.mp hK).2]; rfl
  rw [hvan, add_zero]
  refine Finset.sum_bij'
    (fun L hL ↦ (π'.mem_restrict.mp hL).choose)
    (fun K hK ↦ WithBot.unbot (boxMeet J K) (Finset.mem_filter.mp hK).2) ?_ ?_ ?_ ?_ ?_
  · intro L hL; have hspec := (π'.mem_restrict.mp hL).choose_spec
    exact Finset.mem_filter.mpr ⟨hspec.1, fun hbot ↦ WithBot.coe_ne_bot (hspec.2.trans hbot)⟩
  · intro K hK; exact π'.mem_restrict.mpr ⟨K, (Finset.mem_filter.mp hK).1, WithBot.coe_unbot _ _⟩
  · intro L hL
    have hne : boxMeet J (π'.mem_restrict.mp hL).choose ≠ ⊥ := fun hbot ↦
      WithBot.coe_ne_bot ((π'.mem_restrict.mp hL).choose_spec.2.trans hbot)
    exact WithBot.coe_inj.mp ((WithBot.coe_unbot _ hne).trans
      (π'.mem_restrict.mp hL).choose_spec.2.symm)
  · intro K hK; rw [Finset.mem_filter] at hK
    set L := WithBot.unbot (boxMeet J K) hK.2
    have hL : L ∈ π'.restrict J := π'.mem_restrict.mpr ⟨K, hK.1, WithBot.coe_unbot _ _⟩
    have hspec := (π'.mem_restrict.mp hL).choose_spec
    have hL_le_K : L ≤ K := WithBot.coe_le_coe.mp ((WithBot.coe_unbot _ hK.2) ▸ inf_le_right)
    have hL_le_K' : L ≤ (π'.mem_restrict.mp hL).choose :=
      WithBot.coe_le_coe.mp (le_of_eq_of_le hspec.2 inf_le_right)
    exact π'.eq_of_mem_of_mem hspec.1 hK.1 (hL_le_K' L.upper_mem) (hL_le_K L.upper_mem)
  · intro L hL; dsimp only [onMeet]
    rw [show boxMeet J (π'.mem_restrict.mp hL).choose = L
      from (π'.mem_restrict.mp hL).choose_spec.2.symm]; rfl

private lemma volume_real_restrict_sum {d : ℕ} {I : BoxIntegral.Box (Fin d)}
    {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition) {K : BoxIntegral.Box (Fin d)}
    (hKI : K ≤ I) :
    (∑ J ∈ π.boxes, onMeet
      (fun L ↦ (volume : Measure (Fin d → ℝ)).real (L : Set (Fin d → ℝ))) J K) =
    (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ)) := by
  have hcomm (J : BoxIntegral.Box (Fin d)) :
      onMeet (fun L ↦ (volume : Measure (Fin d → ℝ)).real (L : Set (Fin d → ℝ))) J K =
      onMeet (fun L ↦ (volume : Measure (Fin d → ℝ)).real (L : Set (Fin d → ℝ))) K J := by
    dsimp only [onMeet, boxMeet]; rw [inf_comm]
  simp_rw [hcomm, ← sum_restrict_eq_sum_onMeet, ← (π.restrict K).measure_iUnion_toReal volume,
    (hπ.restrict hKI).iUnion_eq]

/-- **Partition additivity for the Riemann box integral**: if `π` is a finite partition of
`I : BoxIntegral.Box (Fin d)` and `f` is Riemann integrable on each box `J ∈ π`, then `f` has
Riemann box integral on `I` equal to `∑ J ∈ π.boxes, BoxIntegral.integral J ...`. -/
theorem hasIntegral_riemann_of_isPartition {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} (π : BoxIntegral.Prepartition I)
    (hπ : π.IsPartition) {f : (Fin d → ℝ) → E}
    (hf : ∀ J ∈ π, BoxIntegral.Integrable J BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume
      (∑ J ∈ π.boxes, BoxIntegral.integral J BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume) := by
  classical
  obtain ⟨M, hM, hbound⟩ := bddAbove_of_isPartition hπ hf
  let H : Set (Fin d → ℝ) := ⋃ J ∈ π.boxes, (BoxIntegral.Box.Icc J \ BoxIntegral.Box.Ioo J)
  have hH_comp : IsCompact H := π.boxes.isCompact_biUnion fun J _ ↦
    J.isCompact_Icc.diff (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
  have hH_null : (volume : Measure (Fin d → ℝ)) H = 0 :=
    (measure_biUnion_null_iff π.boxes.countable_toSet).mpr fun J _ ↦
      (ae_eq_set.mp J.Ioo_ae_eq_Icc).2
  rw [BoxIntegral.hasIntegral_iff]; intro ε hε
  let η : ℝ := ε / (4 * M); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨U, hHU, hU_open, hU_vol⟩ := H.exists_isOpen_lt_add (μ := (volume : Measure (Fin d → ℝ)))
    (by simp [hH_null]) (ENNReal.ofReal_pos.mpr hη).ne'
  rw [hH_null, zero_add] at hU_vol
  obtain ⟨δH, hδH, hthick⟩ := hH_comp.exists_thickening_subset_open hU_open hHU
  let N : ℕ := π.boxes.card
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hπ.nonempty_boxes)
  let εJ : ℝ := ε / (2 * N); have hεJ : 0 < εJ := div_pos hε (by positivity)
  have hrJ_ex : ∀ J : BoxIntegral.Box (Fin d), ∃ δJ : ℝ, 0 < δJ ∧
      (J ∈ π.boxes → ∀ (σ : BoxIntegral.TaggedPrepartition J) (hδJ_pos : 0 < δJ),
        BoxIntegral.IntegrationParams.Riemann.MemBaseSet J 0
          (fun _ ↦ ⟨δJ, hδJ_pos⟩) σ → σ.IsPartition →
        dist (BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume σ)
          (BoxIntegral.integral J BoxIntegral.IntegrationParams.Riemann f
            BoxIntegral.BoxAdditiveMap.volume) ≤ εJ) := fun J ↦ by
    by_cases hJ : J ∈ π.boxes
    · obtain ⟨r, hrCond, hr⟩ := BoxIntegral.hasIntegral_iff.mp (hf J hJ).hasIntegral εJ hεJ
      refine ⟨(r 0 0 : ℝ), (r 0 0).2, fun _ σ _ hσ hσp ↦ hr 0 σ
        ⟨fun L hL z hz ↦ ?_, hσ.isHenstock,
          fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩ hσp⟩
      have hsub := Metric.mem_closedBall.mp (hσ.isSubordinate L hL hz)
      rwa [Metric.mem_closedBall, hrCond 0 rfl (σ.tag L)]
    · exact ⟨1, zero_lt_one, fun hJ' ↦ absurd hJ' hJ⟩
  choose δJ hδJ_pos hδJ using hrJ_ex
  let δ_min_J : ℝ := π.boxes.inf' hπ.nonempty_boxes δJ
  have hδ_min_J_pos : 0 < δ_min_J := (Finset.lt_inf'_iff hπ.nonempty_boxes).mpr fun J _ ↦ hδJ_pos J
  let δ₀ : ℝ := min (δH / 3) (δ_min_J / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨fun _ _ ↦ ⟨δ₀, hδ₀_pos⟩, fun _ _ _ ↦ rfl, fun c π' hπ' hπ'p ↦ ?_⟩
  have hπ'_hen : π'.IsHenstock := hπ'.isHenstock rfl
  let buildTag (J L : BoxIntegral.Box (Fin d)) : Fin d → ℝ :=
    if h : ∃ K ∈ π', (L : WithBot (BoxIntegral.Box (Fin d))) = boxMeet J K ∧
        π'.tag K ∈ BoxIntegral.Box.Icc L then π'.tag h.choose
    else if L ≤ J then L.upper else J.upper
  have hbuild_mem_L (J L : BoxIntegral.Box (Fin d)) : buildTag J L ∈ BoxIntegral.Box.Icc J ∧
      (L ≤ J → buildTag J L ∈ BoxIntegral.Box.Icc L) := by
    dsimp only [buildTag]; split_ifs with hex hLJ
    · exact ⟨BoxIntegral.Box.le_iff_Icc.mp
          (WithBot.coe_le_coe.mp (le_of_eq_of_le hex.choose_spec.2.1 inf_le_left))
          hex.choose_spec.2.2, fun _ ↦ hex.choose_spec.2.2⟩
    · exact ⟨BoxIntegral.Box.le_iff_Icc.mp hLJ L.upper_mem_Icc, fun _ ↦ L.upper_mem_Icc⟩
    · exact ⟨J.upper_mem_Icc, fun h ↦ absurd h hLJ⟩
  let σ (J : BoxIntegral.Box (Fin d)) : BoxIntegral.TaggedPrepartition J :=
    { toPrepartition := π'.toPrepartition.restrict J, tag := buildTag J
      tag_mem_Icc := fun L ↦ (hbuild_mem_L J L).1 }
  have hσ_memBase (J : BoxIntegral.Box (Fin d)) (hJ : J ∈ π.boxes) :
      BoxIntegral.IntegrationParams.Riemann.MemBaseSet J 0
        (fun _ ↦ ⟨δJ J, hδJ_pos J⟩) (σ J) := by
    refine ⟨fun L hL z hz ↦ ?_,
      fun _ L hL ↦ (hbuild_mem_L J L).2 ((π'.toPrepartition.restrict J).le_of_mem hL),
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
    obtain ⟨K, hK, hLK⟩ := π'.toPrepartition.mem_restrict.mp hL
    have hL_le_K : L ≤ K := WithBot.coe_le_coe.mp (le_of_eq_of_le hLK inf_le_right)
    have hL_le_J : L ≤ J := WithBot.coe_le_coe.mp (le_of_eq_of_le hLK inf_le_left)
    have hsubK : dist z (π'.tag K) ≤ δ₀ :=
      Metric.mem_closedBall.mp (hπ'.isSubordinate K hK (BoxIntegral.Box.le_iff_Icc.mp hL_le_K hz))
    have hδ₀_le : δ₀ ≤ δJ J / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le δJ hJ) (by norm_num))
    rw [Metric.mem_closedBall]
    have htag_K : (σ J).tag L = π'.tag K ∨ (σ J).tag L = L.upper := by
      change buildTag J L = π'.tag K ∨ buildTag J L = L.upper; dsimp only [buildTag]
      by_cases hex : ∃ K' ∈ π', (L : WithBot (BoxIntegral.Box (Fin d))) = boxMeet J K' ∧
          π'.tag K' ∈ BoxIntegral.Box.Icc L
      · left; rw [dite_eq_left hex]
        have hL_le_K' : L ≤ hex.choose :=
          WithBot.coe_le_coe.mp (le_of_eq_of_le hex.choose_spec.2.1 inf_le_right)
        exact congrArg π'.tag (π'.toPrepartition.eq_of_mem_of_mem hex.choose_spec.1 hK
          (hL_le_K' L.upper_mem) (hL_le_K L.upper_mem))
      · right; rw [dite_eq_right hex, ite_eq_left hL_le_J]
    rcases htag_K with h1 | h2
    · rw [h1]; exact hsubK.trans (by linarith [hδJ_pos J])
    · rw [h2]
      have hup_dist : dist L.upper (π'.tag K) ≤ δ₀ :=
        Metric.mem_closedBall.mp (hπ'.isSubordinate K hK
          (BoxIntegral.Box.le_iff_Icc.mp hL_le_K L.upper_mem_Icc))
      linarith [dist_triangle_right z L.upper (π'.tag K)]
  have hsum_σ_dist : dist (∑ J ∈ π.boxes,
        BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume (σ J))
      (∑ J ∈ π.boxes, BoxIntegral.integral J BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume) ≤ ε / 2 :=
    (dist_sum_sum_le_of_le _ fun J hJ ↦
      hδJ J hJ (σ J) (hδJ_pos J) (hσ_memBase J hJ) (hπ'p.restrict (π.le_of_mem hJ))).trans_eq
      (by have : (π.boxes.card : ℝ) ≠ 0 := by exact_mod_cast hπ.nonempty_boxes.card_pos.ne'
          simp [N, εJ]; field_simp)
  let term_σ (J K : BoxIntegral.Box (Fin d)) : E :=
    onMeet (fun L ↦ BoxIntegral.BoxAdditiveMap.volume L (f ((σ J).tag L))) J K
  have hsum_swap :
      (∑ J ∈ π.boxes, BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume (σ J)) =
        ∑ K ∈ π'.boxes, ∑ J ∈ π.boxes, term_σ J K := by
    simp_rw [show ∀ J, BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume (σ J) =
      ∑ K ∈ π'.boxes, term_σ J K from fun _ ↦ sum_restrict_eq_sum_onMeet _ _]
    exact Finset.sum_comm
  let S := π'.boxes.filter fun K ↦ (BoxIntegral.Box.Icc K ∩ H).Nonempty
  have hclean_K (K : BoxIntegral.Box (Fin d)) (hK : K ∈ π'.boxes)
      (hnot : ¬ (BoxIntegral.Box.Icc K ∩ H).Nonempty) :
      (∑ J ∈ π.boxes, term_σ J K) = BoxIntegral.BoxAdditiveMap.volume K (f (π'.tag K)) := by
    obtain ⟨J₀, hJ₀, hKJ₀⟩ := exists_le_of_isPartition_of_disjoint hπ (π'.le_of_mem hK) hnot
    rw [Finset.sum_eq_single J₀]
    · have hinf : boxMeet J₀ K = K := inf_of_le_right (WithBot.coe_le_coe.mpr hKJ₀)
      have htag : (σ J₀).tag K = π'.tag K := by
        change buildTag J₀ K = π'.tag K; dsimp only [buildTag]
        have hex : ∃ K' ∈ π', (K : WithBot (BoxIntegral.Box (Fin d))) = boxMeet J₀ K' ∧
            π'.tag K' ∈ BoxIntegral.Box.Icc K := ⟨K, hK, hinf.symm, hπ'_hen K hK⟩
        rw [dite_eq_left hex]
        have hK'_le : K ≤ hex.choose :=
          WithBot.coe_le_coe.mp (le_of_eq_of_le hex.choose_spec.2.1 inf_le_right)
        rw [π'.toPrepartition.eq_of_mem_of_mem hex.choose_spec.1 hK
          (hK'_le K.upper_mem) K.upper_mem]
      dsimp only [term_σ, onMeet]; rw [hinf]; simp [htag]
    · intro J hJ hne
      dsimp only [term_σ, onMeet]; rw [disjoint_boxMeet_of_le_unique hJ₀ hJ hKJ₀ hne]; rfl
    · exact fun hnotmem ↦ absurd hJ₀ hnotmem
  have hdiff_eq :
      BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume π' -
        (∑ J ∈ π.boxes, BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume (σ J)) =
      ∑ K ∈ S, (BoxIntegral.BoxAdditiveMap.volume K (f (π'.tag K)) -
        ∑ J ∈ π.boxes, term_σ J K) := by
    rw [hsum_swap, BoxIntegral.integralSum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not π'.boxes
        (fun K ↦ (BoxIntegral.Box.Icc K ∩ H).Nonempty)]
    have hvan : (∑ K ∈ π'.boxes.filter (fun K ↦ ¬ (BoxIntegral.Box.Icc K ∩ H).Nonempty),
        (BoxIntegral.BoxAdditiveMap.volume K (f (π'.tag K)) - ∑ J ∈ π.boxes, term_σ J K)) = 0 :=
      Finset.sum_eq_zero fun K hK ↦ by
        rw [Finset.mem_filter] at hK; rw [hclean_K K hK.1 hK.2, sub_self]
    rw [hvan, add_zero]
  have hS_sub_U : (⋃ K ∈ S, (K : Set (Fin d → ℝ))) ⊆ U := fun y hy ↦ by
    obtain ⟨K, hKS, hyK⟩ := Set.mem_iUnion₂.mp hy
    rw [Finset.mem_filter] at hKS; obtain ⟨w, hwK, hwH⟩ := hKS.2
    refine hthick (Metric.mem_thickening_iff.mpr ⟨w, hwH, ?_⟩)
    have h1 := Metric.mem_closedBall.mp
      (hπ'.isSubordinate K hKS.1 (BoxIntegral.Box.coe_subset_Icc hyK))
    have h2 := Metric.mem_closedBall.mp (hπ'.isSubordinate K hKS.1 hwK)
    linarith [min_le_left (δH / 3) (δ_min_J / 2), dist_triangle_right y w (π'.tag K)]
  have hS_vol : (∑ K ∈ S, (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ))) ≤ η := by
    have hdisj : Set.Pairwise (S : Set (BoxIntegral.Box (Fin d)))
        fun K₁ K₂ ↦ Disjoint (K₁ : Set (Fin d → ℝ)) K₂ := fun K₁ h₁ K₂ h₂ hne ↦
      π'.pairwiseDisjoint (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) hne
    have hsum_toReal : (∑ K ∈ S, (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ))) =
        (volume : Measure (Fin d → ℝ)).real (⋃ K ∈ S, (K : Set (Fin d → ℝ))) := by
      simp only [measureReal_def, measure_biUnion_finset hdisj fun K _ ↦ K.measurableSet_coe]
      exact (ENNReal.toReal_sum fun K _ ↦
        ((BoxIntegral.Box.measure_coe_lt_top _ _).trans_le le_top).ne).symm
    rw [hsum_toReal]
    exact (measureReal_mono hS_sub_U (hU_vol.trans ENNReal.ofReal_lt_top).ne).trans
      (by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη.le hU_vol.le)
  have hK_bound (K : BoxIntegral.Box (Fin d)) (hK : K ∈ π'.boxes) :
      ‖BoxIntegral.BoxAdditiveMap.volume K (f (π'.tag K)) - ∑ J ∈ π.boxes, term_σ J K‖ ≤
        2 * M * (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ)) := by
    have h1 : ‖BoxIntegral.BoxAdditiveMap.volume K (f (π'.tag K))‖ ≤
        M * (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ)) := by
      simp only [BoxIntegral.BoxAdditiveMap.volume, BoxIntegral.BoxAdditiveMap.toSMul_apply,
        Measure.toBoxAdditive_apply, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound _ (π'.tag_mem_Icc K)) measureReal_nonneg
    have h2 : ‖∑ J ∈ π.boxes, term_σ J K‖ ≤
        M * (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ)) :=
      calc ‖∑ J ∈ π.boxes, term_σ J K‖
        ≤ ∑ J ∈ π.boxes, M * onMeet
              (fun L ↦ (volume : Measure (Fin d → ℝ)).real (L : Set (Fin d → ℝ))) J K :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun J hJ ↦ by
            dsimp only [term_σ, onMeet]; cases boxMeet J K with
            | bot => simp
            | coe L =>
              simp only [WithBot.recBotCoe_coe, BoxIntegral.BoxAdditiveMap.volume,
                BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
                norm_smul, Real.norm_of_nonneg measureReal_nonneg]
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right
                (hbound _ (BoxIntegral.Box.le_iff_Icc.mp (π.le_of_mem hJ) ((σ J).tag_mem_Icc L)))
                measureReal_nonneg)
        _ = M * (volume : Measure (Fin d → ℝ)).real (K : Set (Fin d → ℝ)) := by
          rw [← Finset.mul_sum, volume_real_restrict_sum hπ (π'.le_of_mem hK)]
    linarith [norm_sub_le (BoxIntegral.BoxAdditiveMap.volume K (f (π'.tag K)))
      (∑ J ∈ π.boxes, term_σ J K)]
  have hdiff_dist : dist (BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume π')
      (∑ J ∈ π.boxes, BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume (σ J)) ≤
      ε / 2 := by
    rw [dist_eq_norm, hdiff_eq]
    exact (norm_sum_le _ _).trans (((Finset.sum_le_sum fun K hK ↦
      hK_bound K (Finset.filter_subset _ _ hK)).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hS_vol (by positivity)).trans_eq
        (by dsimp [η]; field_simp; ring)))
  exact (dist_triangle _ _ _).trans ((add_le_add hdiff_dist hsum_σ_dist).trans_eq (add_halves ε))

/-- Riemann integrability over a box follows from Riemann integrability on every box of a finite
partition `π`. -/
theorem integrable_riemann_of_isPartition {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} (π : BoxIntegral.Prepartition I)
    (hπ : π.IsPartition) {f : (Fin d → ℝ) → E}
    (hf : ∀ J ∈ π, BoxIntegral.Integrable J BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume := (hasIntegral_riemann_of_isPartition π hπ hf).integrable

/-- The Riemann box integral over `I` equals the sum of Riemann box integrals over any finite
partition `π` of `I`. -/
theorem integral_riemann_of_isPartition {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} (π : BoxIntegral.Prepartition I)
    (hπ : π.IsPartition) {f : (Fin d → ℝ) → E}
    (hf : ∀ J ∈ π, BoxIntegral.Integrable J BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume =
      ∑ J ∈ π.boxes, BoxIntegral.integral J BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume :=
  (hasIntegral_riemann_of_isPartition π hπ hf).integral_eq

/-- Coordinatewise shift of a box `I` by vector `a`. -/
def shiftBox {d : ℕ} (a : Fin d → ℝ) (I : BoxIntegral.Box (Fin d)) :
    BoxIntegral.Box (Fin d) :=
  ⟨a + I.lower, a + I.upper, fun i ↦ by simp only [Pi.add_apply]; linarith [I.lower_lt_upper i]⟩

@[simp] theorem shiftBox_lower {d : ℕ} (a : Fin d → ℝ) (I : BoxIntegral.Box (Fin d)) (i : Fin d) :
    (shiftBox a I).lower i = a i + I.lower i := by rfl

@[simp] theorem shiftBox_upper {d : ℕ} (a : Fin d → ℝ) (I : BoxIntegral.Box (Fin d)) (i : Fin d) :
    (shiftBox a I).upper i = a i + I.upper i := by rfl

private lemma shiftBox_neg_add {d : ℕ} (a : Fin d → ℝ) (I : BoxIntegral.Box (Fin d)) :
    shiftBox (-a) (shiftBox a I) = I := by ext x; simp [shiftBox, BoxIntegral.Box.mem_def]

private lemma shiftBox_add_neg {d : ℕ} (a : Fin d → ℝ) (I : BoxIntegral.Box (Fin d)) :
    shiftBox a (shiftBox (-a) I) = I := by ext x; simp [shiftBox, BoxIntegral.Box.mem_def]

private lemma shiftBox_le_shiftBox {d : ℕ} (a : Fin d → ℝ) {J I : BoxIntegral.Box (Fin d)}
    (h : J ≤ I) : shiftBox a J ≤ shiftBox a I := by
  rw [BoxIntegral.Box.le_iff_bounds] at h ⊢
  exact ⟨fun i ↦ add_le_add_right (h.1 i) (a i), fun i ↦ add_le_add_right (h.2 i) (a i)⟩

private lemma disjoint_shiftBox {d : ℕ} (a : Fin d → ℝ) {J₁ J₂ : BoxIntegral.Box (Fin d)}
    (h : Disjoint (J₁ : Set (Fin d → ℝ)) J₂) :
    Disjoint (shiftBox a J₁ : Set (Fin d → ℝ)) (shiftBox a J₂) := by
  rw [Set.disjoint_left] at h ⊢; intro x hx₁ hx₂
  refine h (a := x - a) (fun i ↦ ?_) (fun i ↦ ?_)
  · have h1 := hx₁ i; change a i + J₁.lower i < x i ∧ x i ≤ a i + J₁.upper i at h1
    change J₁.lower i < x i - a i ∧ x i - a i ≤ J₁.upper i; exact ⟨by linarith, by linarith⟩
  · have h2 := hx₂ i; change a i + J₂.lower i < x i ∧ x i ≤ a i + J₂.upper i at h2
    change J₂.lower i < x i - a i ∧ x i - a i ≤ J₂.upper i; exact ⟨by linarith, by linarith⟩

private def shiftBoxEmb {d : ℕ} (a : Fin d → ℝ) :
    BoxIntegral.Box (Fin d) ↪ BoxIntegral.Box (Fin d) :=
  ⟨shiftBox a, fun _ _ h ↦ by simpa only [shiftBox_neg_add] using congrArg (shiftBox (-a)) h⟩

@[simp] private lemma shiftBoxEmb_apply {d : ℕ} (a : Fin d → ℝ) (I : BoxIntegral.Box (Fin d)) :
    shiftBoxEmb a I = shiftBox a I := by rfl

private def unshiftTagged {d : ℕ} (a : Fin d → ℝ) {I : BoxIntegral.Box (Fin d)}
    (π : BoxIntegral.TaggedPrepartition (shiftBox a I)) : BoxIntegral.TaggedPrepartition I where
  boxes := π.boxes.map (shiftBoxEmb (-a))
  le_of_mem' J hJ := by
    obtain ⟨K, hK, rfl⟩ := Finset.mem_map.mp hJ; rw [shiftBoxEmb_apply]
    exact shiftBox_neg_add a I ▸ shiftBox_le_shiftBox (-a) (π.le_of_mem hK)
  pairwiseDisjoint := fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    exact disjoint_shiftBox (-a)
      (π.pairwiseDisjoint hK₁ hK₂ fun h ↦ hne (congrArg (shiftBoxEmb (-a)) h))
  tag J := π.tag (shiftBox a J) - a
  tag_mem_Icc J := by
    have hmem := π.tag_mem_Icc (shiftBox a J)
    exact ⟨fun i ↦ by
        have h1 : a i + I.lower i ≤ π.tag (shiftBox a J) i := hmem.1 i
        change π.tag (shiftBox a J) i - a i ≥ I.lower i; linarith,
      fun i ↦ by
        have h2 : π.tag (shiftBox a J) i ≤ a i + I.upper i := hmem.2 i
        change π.tag (shiftBox a J) i - a i ≤ I.upper i; linarith⟩

private lemma hasIntegral_riemann_shiftBox_mp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} (a : Fin d → ℝ) {f : (Fin d → ℝ) → E}
    {Y : E} (hf : BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ f (a + t)) BoxIntegral.BoxAdditiveMap.volume Y) :
    BoxIntegral.HasIntegral (shiftBox a I) BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume Y := by
  rw [BoxIntegral.hasIntegral_iff] at hf ⊢; intro ε hε; obtain ⟨r, hrCond, hr⟩ := hf ε hε
  refine ⟨r, hrCond, fun c π hπ hπp ↦ ?_⟩; let π₀ := unshiftTagged a π
  have hπ₀p : π₀.IsPartition := fun x hx ↦ by
    have hax : a + x ∈ shiftBox a I := fun i ↦
      ⟨by change a i + I.lower i < a i + x i; linarith [(hx i).1],
       by change a i + x i ≤ a i + I.upper i; linarith [(hx i).2]⟩
    obtain ⟨K, hK, haxK⟩ := hπp (a + x) hax
    refine ⟨shiftBox (-a) K, Finset.mem_map.mpr ⟨K, hK, rfl⟩, fun i ↦ ?_⟩
    have h1 : K.lower i < a i + x i ∧ a i + x i ≤ K.upper i := haxK i
    change -a i + K.lower i < x i ∧ x i ≤ -a i + K.upper i; exact ⟨by linarith, by linarith⟩
  have hπ₀_base : BoxIntegral.IntegrationParams.Riemann.MemBaseSet I c (r c) π₀ := by
    refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_map.mp hJ; rw [shiftBoxEmb_apply]
      have htag : π₀.tag (shiftBox (-a) K) = π.tag K - a := by
        change π.tag (shiftBox a (shiftBox (-a) K)) - a = π.tag K - a; rw [shiftBox_add_neg]
      have hazK : a + z ∈ BoxIntegral.Box.Icc K := ⟨fun i ↦ by
          have h1 : -a i + K.lower i ≤ z i := hz.1 i; change K.lower i ≤ a i + z i; linarith,
        fun i ↦ by
          have h2 : z i ≤ -a i + K.upper i := hz.2 i; change a i + z i ≤ K.upper i; linarith⟩
      have hsub := Metric.mem_closedBall.mp (hπ.isSubordinate K hK hazK)
      rw [Metric.mem_closedBall, htag, hrCond c rfl (π.tag K - a), ← hrCond c rfl (π.tag K)]
      rwa [show dist z (π.tag K - a) = dist (a + z) (π.tag K) by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; ext i
        change z i - (π.tag K i - a i) = (a i + z i) - π.tag K i; ring]
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_map.mp hJ; rw [shiftBoxEmb_apply]
      have htag : π₀.tag (shiftBox (-a) K) = π.tag K - a := by
        change π.tag (shiftBox a (shiftBox (-a) K)) - a = π.tag K - a; rw [shiftBox_add_neg]
      have hhen := hπ.isHenstock rfl K hK; rw [htag]
      exact ⟨fun i ↦ by change -a i + K.lower i ≤ π.tag K i - a i; linarith [hhen.1 i],
        fun i ↦ by change π.tag K i - a i ≤ -a i + K.upper i; linarith [hhen.2 i]⟩
  have hsum : BoxIntegral.integralSum (fun t ↦ f (a + t)) BoxIntegral.BoxAdditiveMap.volume π₀ =
      BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume π := by
    change (∑ J ∈ π.boxes.map (shiftBoxEmb (-a)),
      BoxIntegral.BoxAdditiveMap.volume J (f (a + π₀.tag J))) = _
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [shiftBoxEmb_apply]
    have htag : a + π₀.tag (shiftBox (-a) K) = π.tag K := by
      change a + (π.tag (shiftBox a (shiftBox (-a) K)) - a) = π.tag K
      rw [shiftBox_add_neg, add_sub_cancel]
    have hvol : (BoxIntegral.BoxAdditiveMap.volume : Fin d →ᵇᵃ E →L[ℝ] E) (shiftBox (-a) K) =
        BoxIntegral.BoxAdditiveMap.volume K := by
      ext v; simp only [BoxIntegral.BoxAdditiveMap.volume_apply, shiftBox, Pi.add_apply,
        Pi.neg_apply]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
    rw [htag, hvol]
  rw [← hsum]; exact hr c π₀ hπ₀_base hπ₀p

private lemma hasIntegral_riemann_shiftBox {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} (a : Fin d → ℝ) {f : (Fin d → ℝ) → E}
    {Y : E} : BoxIntegral.HasIntegral (shiftBox a I) BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume Y ↔
      BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ f (a + t)) BoxIntegral.BoxAdditiveMap.volume Y := by
  refine ⟨fun h ↦ ?_, hasIntegral_riemann_shiftBox_mp a⟩
  rw [BoxIntegral.hasIntegral_iff] at h
  have h1 : BoxIntegral.HasIntegral (shiftBox a I) BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ f (a + (-a + t))) BoxIntegral.BoxAdditiveMap.volume Y := by
    rw [BoxIntegral.hasIntegral_iff]; intro ε hε; obtain ⟨r, hrCond, hr⟩ := h ε hε
    refine ⟨r, hrCond, fun c π hπ hπp ↦ ?_⟩
    have hsum : BoxIntegral.integralSum (fun t ↦ f (a + (-a + t)))
          BoxIntegral.BoxAdditiveMap.volume π =
        BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume π :=
      Finset.sum_congr rfl fun J _ ↦ by
        dsimp only; rw [show a + (-a + π.tag J) = π.tag J by
          ext i; change a i + (-a i + π.tag J i) = π.tag J i; ring]
    rw [hsum]; exact hr c π hπ hπp
  have h2 := hasIntegral_riemann_shiftBox_mp (-a) (f := fun s ↦ f (a + s)) h1
  rwa [shiftBox_neg_add] at h2

/-- Translation invariance of the Riemann box integral under `shiftBox`. -/
theorem integral_riemann_shiftBox {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : BoxIntegral.Box (Fin d)} (a : Fin d → ℝ) (f : (Fin d → ℝ) → E) :
    BoxIntegral.integral (shiftBox a I) BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume =
      BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann
        (fun t ↦ f (a + t)) BoxIntegral.BoxAdditiveMap.volume := by
  classical
  have hint_iff : BoxIntegral.Integrable (shiftBox a I) BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume ↔
      BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann (fun t ↦ f (a + t))
        BoxIntegral.BoxAdditiveMap.volume := exists_congr fun _ ↦ hasIntegral_riemann_shiftBox a
  by_cases h : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ f (a + t)) BoxIntegral.BoxAdditiveMap.volume
  · exact ((hasIntegral_riemann_shiftBox a).mpr h.hasIntegral).integral_eq
  · have h' : ¬ BoxIntegral.Integrable (shiftBox a I) BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume := fun h1 ↦ h (hint_iff.mp h1)
    rw [BoxIntegral.integral, dite_eq_right h', BoxIntegral.integral, dite_eq_right h]

end RiemannPartition

end Papers.arxiv_2510_00999

end
