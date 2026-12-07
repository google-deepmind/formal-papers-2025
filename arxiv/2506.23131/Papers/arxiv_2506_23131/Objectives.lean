module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23131.Conductance

/-!
# Continuous Conductance Functionals and Dinkelbach Auxiliary Objective

Continuous vertex functionals `I^+`, `I`, `J_0`, `J`, `N`, `G`, `F`, `r̃`, `r`, and `Q_r` for
Sihong Shao, Chuan Yang, and Xinyang Ye, *Conductance Estimation in Digraphs: Submodular
Transformation, Lovász Extension, and Dinkelbach Iteration* (`arXiv:2506.23131v1`,
`article.tex`), developed in `namespace Papers.arxiv_2506_23131`
on top of `Papers.arxiv_2506_23131.Conductance`.

## Main declarations

- **Nonconstant vectors**: `IsNonconstantVec`, `isNonconstantVec_def`, `isNonconstantVec_iff`,
  `not_isNonconstantVec_iff`, `isNonconstantVec_iff_not_exists_const`,
  `IsNonconstantVec.norm_pos`, `isNonconstantVec_indVec_iff`.
- **Continuous functionals and ratios**: `edgeSumAbs`, `edgeDiffAbs`, `netImbalance`,
  `absNetImbalance`, `weightedMedianDev`, `dirCutLovaszBound`, `dsiNumerator`, `tildeRatio`,
  `dsiRatio`, `dinkelbachQ`, `dirCutLovaszBound_eq_min_lovasz`,
  `dirCutLovaszBound_le_dsiNumerator`, `tildeRatio_le_dsiRatio`.
- **Regularity, median attainment, and Dinkelbach residual**: `exists_eq_weightedMedianDev`,
  `weightedMedianDev_pos_of_isNonconstantVec`, `abs_weightedMedianDev_sub_le`,
  `continuous_weightedMedianDev`, `continuous_dinkelbachQ`, `weightedMedianDev_indVec`,
  `dirCutLovaszBound_indVec`, `tildeRatio_indVec`, `norm_sub_dinkelbachQ_mul_digraphVol`,
  `dinkelbachQ_dsiRatio`.

## Source correspondence

- `article.tex`:
  - Section 1: `edgeSumAbs`, `absNetImbalance`, `weightedMedianDev`, `dsiNumerator`,
    `dsiRatio`.
  - Section 2.3: `edgeDiffAbs`, `dirCutLovaszBound`, `tildeRatio`,
    `dirCutLovaszBound_le_dsiNumerator`.
  - Section 3: `dinkelbachQ`, `norm_sub_dinkelbachQ_mul_digraphVol`,
    `dinkelbachQ_dsiRatio`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Pointwise

namespace Papers.arxiv_2506_23131

section NonconstantVec
variable {V : Type*}

/-- Predicate asserting that a vector `x : V → ℝ` is not constant (`∃ i j, x i ≠ x j`). -/
@[expose] def IsNonconstantVec (x : V → ℝ) : Prop := ∃ i j, x i ≠ x j

theorem isNonconstantVec_def (x : V → ℝ) : IsNonconstantVec x ↔ ∃ i j, x i ≠ x j := Iff.rfl
@[grind =] theorem isNonconstantVec_iff {x : V → ℝ} :
    IsNonconstantVec x ↔ ∃ i j, x i ≠ x j := Iff.rfl
theorem not_isNonconstantVec_iff {x : V → ℝ} : ¬ IsNonconstantVec x ↔ ∀ i j, x i = x j := by
  rw [isNonconstantVec_iff]; push Not; rfl

/-- A vector `x : V → ℝ` is nonconstant if and only if it is not of the form `fun _ ↦ t`. -/
theorem isNonconstantVec_iff_not_exists_const {x : V → ℝ} :
    IsNonconstantVec x ↔ ¬ ∃ t : ℝ, x = fun _ ↦ t := by
  rw [← not_iff_not, not_not, not_isNonconstantVec_iff]
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ i j ↦ by simp [ht]⟩
  rcases isEmpty_or_nonempty V with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact ⟨x i₀, funext fun i ↦ h i i₀⟩
@[simp] theorem not_isNonconstantVec_zero : ¬ IsNonconstantVec (0 : V → ℝ) := by
  simp [not_isNonconstantVec_iff]
@[simp] theorem not_isNonconstantVec_const (c : ℝ) : ¬ IsNonconstantVec (fun _ : V ↦ c) := by
  simp [not_isNonconstantVec_iff]
@[simp, grind =] theorem isNonconstantVec_neg_iff {x : V → ℝ} :
    IsNonconstantVec (-x) ↔ IsNonconstantVec x :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ neg_inj.ne

/-- Nonzero scalar multiplication preserves and reflects `IsNonconstantVec`. -/
theorem isNonconstantVec_smul_iff {t : ℝ} (ht : t ≠ 0) {x : V → ℝ} :
    IsNonconstantVec (t • x) ↔ IsNonconstantVec x :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ mul_right_injective₀ ht |>.ne_iff

/-- Shifting every coordinate by a constant `c` preserves and reflects `IsNonconstantVec`. -/
@[simp] theorem isNonconstantVec_add_const_iff (x : V → ℝ) (c : ℝ) :
    IsNonconstantVec (fun i ↦ x i + c) ↔ IsNonconstantVec x :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ add_left_injective c |>.ne_iff

theorem IsNonconstantVec.norm_pos [Fintype V] {x : V → ℝ} (hx : IsNonconstantVec x) : 0 < ‖x‖ := by
  refine lt_of_le_of_ne (norm_nonneg x) fun h0 ↦ ?_
  obtain ⟨i, j, hij⟩ := hx
  exact hij (by simp [norm_eq_zero.mp h0.symm])

private lemma compl_nonempty_of_ne_univ [Fintype V] [DecidableEq V] {S : Finset V}
    (hSu : S ≠ Finset.univ) : Sᶜ.Nonempty := by
  by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc
  exact hSu <| Finset.eq_univ_iff_forall.mpr fun x ↦ by
    by_contra hx; exact Finset.notMem_empty x (hc ▸ Finset.mem_compl.mpr hx)

/-- An indicator vector `indVec S` is nonconstant if and only if `S ∈ properBipartitions V`. -/
theorem isNonconstantVec_indVec_iff [Fintype V] {S : Finset V} :
    IsNonconstantVec (indVec S) ↔ S ∈ properBipartitions V := by
  classical
  rw [mem_properBipartitions_iff]
  refine ⟨?_, fun ⟨⟨i, hi⟩, hSu⟩ ↦ ?_⟩
  · rintro ⟨i, j, hij⟩
    refine ⟨?_, fun hSu ↦ by simp [hSu] at hij⟩
    by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe; simp [hSe] at hij
  · obtain ⟨j, hj⟩ := compl_nonempty_of_ne_univ hSu
    exact ⟨i, j, by simp [hi, Finset.mem_compl.mp hj]⟩

/-- Positive and negative witnesses for `IsNonconstantVec` on `Fin 2`. -/
theorem isNonconstantVec_fin_two_witness :
    IsNonconstantVec (![(1 : ℝ), 0] : Fin 2 → ℝ) ∧
      ¬ IsNonconstantVec (![(1 : ℝ), 1] : Fin 2 → ℝ) := by
  refine ⟨⟨0, 1, by norm_num⟩, ?_⟩
  rw [not_isNonconstantVec_iff]; intro i j; fin_cases i <;> fin_cases j <;> rfl

end NonconstantVec

section Functionals
variable {V : Type*} [Fintype V]

/-- Edge absolute-sum functional `I^+(x) = ∑_{i, j} W i j * |x i + x j|`. -/
def edgeSumAbs (W : Matrix V V ℝ) (x : V → ℝ) : ℝ := ∑ i, ∑ j, W i j * |x i + x j|

/-- Edge absolute-difference functional `I(x) = ∑_{i, j} W i j * |x i - x j|`. -/
def edgeDiffAbs (W : Matrix V V ℝ) (x : V → ℝ) : ℝ := ∑ i, ∑ j, W i j * |x i - x j|

/-- Signed net imbalance functional `J_0(x) = ∑_i d^δ_i * x_i`. -/
def netImbalance (W : Matrix V V ℝ) (x : V → ℝ) : ℝ := ∑ i, deltaDegree W i * x i

/-- Absolute net imbalance functional `J(x) = |J_0(x)| = |∑_i d^δ_i * x_i|`. -/
def absNetImbalance (W : Matrix V V ℝ) (x : V → ℝ) : ℝ := |netImbalance W x|

/-- Weighted median deviation `N(x) = inf_{c ∈ ℝ} ∑_i d_i * |x_i - c|`. -/
noncomputable def weightedMedianDev (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  sInf ((fun c : ℝ ↦ ∑ i, totalDegree W i * |x i - c|) '' Set.univ)

/-- Lovász-extension upper bound `G(x) = (I(x) - J(x)) / 2` on the minimum directed cut. -/
noncomputable def dirCutLovaszBound (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  (edgeDiffAbs W x - absNetImbalance W x) / 2

/-- Directed Simple Iterative numerator `F(x) = (Vol(V) ‖x‖_∞ - I^+(x) - J(x)) / 2`. -/
noncomputable def dsiNumerator (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x - absNetImbalance W x) / 2

/-- Ratio functional `r̃(x) = G(x) / N(x)`. -/
noncomputable def tildeRatio (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  dirCutLovaszBound W x / weightedMedianDev W x

/-- Directed Simple Iterative objective ratio `r(x) = F(x) / N(x)`. -/
noncomputable def dsiRatio (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  dsiNumerator W x / weightedMedianDev W x

/-- Dinkelbach auxiliary functional `Q_r(x) = (I^+(x) + J(x) + 2 r N(x)) / Vol(V)`. -/
noncomputable def dinkelbachQ (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) : ℝ :=
  (edgeSumAbs W x + absNetImbalance W x + 2 * r * weightedMedianDev W x) /
    digraphVol W Finset.univ

@[grind =] theorem edgeSumAbs_def (W : Matrix V V ℝ) (x : V → ℝ) :
    edgeSumAbs W x = ∑ i, ∑ j, W i j * |x i + x j| := by rfl
@[grind =] theorem edgeDiffAbs_def (W : Matrix V V ℝ) (x : V → ℝ) :
    edgeDiffAbs W x = ∑ i, ∑ j, W i j * |x i - x j| := by rfl
@[grind =] theorem netImbalance_def (W : Matrix V V ℝ) (x : V → ℝ) :
    netImbalance W x = ∑ i, deltaDegree W i * x i := by rfl
@[grind =] theorem absNetImbalance_def (W : Matrix V V ℝ) (x : V → ℝ) :
    absNetImbalance W x = |netImbalance W x| := by rfl
@[grind =] theorem weightedMedianDev_def (W : Matrix V V ℝ) (x : V → ℝ) :
    weightedMedianDev W x =
      sInf ((fun c : ℝ ↦ ∑ i, totalDegree W i * |x i - c|) '' Set.univ) := by rfl
@[grind =] theorem dirCutLovaszBound_def (W : Matrix V V ℝ) (x : V → ℝ) :
    dirCutLovaszBound W x = (edgeDiffAbs W x - absNetImbalance W x) / 2 := by rfl
@[grind =] theorem dsiNumerator_def (W : Matrix V V ℝ) (x : V → ℝ) :
    dsiNumerator W x =
      (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x - absNetImbalance W x) / 2 := by rfl
@[grind =] theorem tildeRatio_def (W : Matrix V V ℝ) (x : V → ℝ) :
    tildeRatio W x = dirCutLovaszBound W x / weightedMedianDev W x := by rfl
@[grind =] theorem dsiRatio_def (W : Matrix V V ℝ) (x : V → ℝ) :
    dsiRatio W x = dsiNumerator W x / weightedMedianDev W x := by rfl
@[grind =] theorem dinkelbachQ_def (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) :
    dinkelbachQ W r x =
      (edgeSumAbs W x + absNetImbalance W x + 2 * r * weightedMedianDev W x) /
        digraphVol W Finset.univ := by rfl

/-- Edge-sum identity `netImbalance W x = ∑ i, ∑ j, W i j * (x i - x j)`. -/
theorem netImbalance_eq_sum_mul_sub (W : Matrix V V ℝ) (x : V → ℝ) :
    netImbalance W x = ∑ i, ∑ j, W i j * (x i - x j) := by
  calc
    netImbalance W x = (∑ i, W.outWeight i * x i) - ∑ j, W.inWeight j * x j := by
      simp_rw [netImbalance_def, deltaDegree_apply, sub_mul, Finset.sum_sub_distrib]
    _ = (∑ i, ∑ j, W i j * x i) - ∑ i, ∑ j, W i j * x j := by
      simp_rw [outWeight_def, inWeight_def, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j i ↦ W i j * x j)]
    _ = ∑ i, ∑ j, W i j * (x i - x j) := by simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem absNetImbalance_le_edgeDiffAbs {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) : absNetImbalance W x ≤ edgeDiffAbs W x := by
  rw [absNetImbalance_def, netImbalance_eq_sum_mul_sub, edgeDiffAbs_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hW.apply_nonneg i j)]

theorem dirCutLovaszBound_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    0 ≤ dirCutLovaszBound W x := by
  rw [dirCutLovaszBound_def]; linarith [absNetImbalance_le_edgeDiffAbs hW x]

/-- Exact Lovász-minimum representation of `dirCutLovaszBound`:
`G(x) = min (∑_{i, j} W i j * max 0 (x i - x j)) (∑_{i, j} W i j * max 0 (x j - x i))`. -/
theorem dirCutLovaszBound_eq_min_lovasz (W : Matrix V V ℝ) (x : V → ℝ) :
    dirCutLovaszBound W x =
      min (∑ i, ∑ j, W i j * max 0 (x i - x j)) (∑ i, ∑ j, W i j * max 0 (x j - x i)) := by
  have hmax : ∀ a : ℝ, max 0 a = (a + |a|) / 2 := fun a ↦ by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_right ha, abs_of_nonneg ha]; ring
    · rw [max_eq_left ha, abs_of_nonpos ha]; ring
  have h1 : (∑ i, ∑ j, W i j * max 0 (x i - x j)) =
      (edgeDiffAbs W x + netImbalance W x) / 2 := by
    rw [edgeDiffAbs_def, netImbalance_eq_sum_mul_sub]
    have hterm1 : ∀ i j, W i j * max 0 (x i - x j) =
        (W i j * |x i - x j| + W i j * (x i - x j)) / 2 := fun i j ↦ by rw [hmax]; ring
    simp_rw [hterm1, ← Finset.sum_div, ← Finset.sum_add_distrib]
  have h2 : (∑ i, ∑ j, W i j * max 0 (x j - x i)) =
      (edgeDiffAbs W x - netImbalance W x) / 2 := by
    rw [edgeDiffAbs_def, netImbalance_eq_sum_mul_sub]
    have hterm : ∀ i j, W i j * max 0 (x j - x i) =
        (W i j * |x i - x j| - W i j * (x i - x j)) / 2 := fun i j ↦ by
      rw [hmax, abs_sub_comm]; ring
    simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [h1, h2, dirCutLovaszBound_def, absNetImbalance_def]
  rcases le_total 0 (netImbalance W x) with hJ | hJ
  · rw [abs_of_nonneg hJ, min_eq_right (by linarith)]
  · rw [abs_of_nonpos hJ, min_eq_left (by linarith)]; ring

@[simp, grind =] theorem edgeSumAbs_zero (W : Matrix V V ℝ) : edgeSumAbs W 0 = 0 := by
  simp [edgeSumAbs_def]
@[simp, grind =] theorem edgeDiffAbs_zero (W : Matrix V V ℝ) : edgeDiffAbs W 0 = 0 := by
  simp [edgeDiffAbs_def]
@[simp, grind =] theorem netImbalance_zero (W : Matrix V V ℝ) : netImbalance W 0 = 0 := by
  simp [netImbalance_def]
@[simp, grind =] theorem absNetImbalance_zero (W : Matrix V V ℝ) : absNetImbalance W 0 = 0 := by
  simp [absNetImbalance_def]

/-- Evaluating `edgeSumAbs` at a constant vector `fun _ ↦ c` gives `|c| * Vol(V)`. -/
theorem edgeSumAbs_const (W : Matrix V V ℝ) (c : ℝ) :
    edgeSumAbs W (fun _ ↦ c) = |c| * digraphVol W Finset.univ := by
  have hc : |c + c| = 2 * |c| := by
    rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [edgeSumAbs_def, digraphVol_univ_eq_two_mul_sum]
  simp_rw [hc, ← mul_assoc, ← Finset.sum_mul]; ring

@[simp] theorem edgeDiffAbs_const (W : Matrix V V ℝ) (c : ℝ) :
    edgeDiffAbs W (fun _ ↦ c) = 0 := by simp [edgeDiffAbs_def]
@[simp] theorem netImbalance_const (W : Matrix V V ℝ) (c : ℝ) :
    netImbalance W (fun _ ↦ c) = 0 := by
  rw [netImbalance_eq_sum_mul_sub]; simp only [sub_self, mul_zero, Finset.sum_const_zero]
@[simp] theorem absNetImbalance_const (W : Matrix V V ℝ) (c : ℝ) :
    absNetImbalance W (fun _ ↦ c) = 0 := by simp [absNetImbalance_def]

@[simp] theorem weightedMedianDev_const (W : Matrix V V ℝ) (c : ℝ) :
    weightedMedianDev W (fun _ ↦ c) = 0 := by
  rw [weightedMedianDev_def]
  have hrew : (fun t : ℝ ↦ ∑ i, totalDegree W i * |c - t|) =
      fun t : ℝ ↦ digraphVol W Finset.univ * |c - t| := by
    ext t; rw [digraphVol_def, Finset.sum_mul]
  rw [hrew]
  rcases le_or_gt 0 (digraphVol W Finset.univ) with hvol | hvol
  · refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨t, _, ht⟩ ↦
      ht ▸ mul_nonneg hvol (abs_nonneg _))
    exact csInf_le ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ mul_nonneg hvol (abs_nonneg _)⟩
      ⟨c, trivial, by simp⟩
  · refine Real.sInf_of_not_bddBelow fun ⟨B, hB⟩ ↦ ?_
    let t : ℝ := c + (|B| + 1) / (-digraphVol W Finset.univ)
    have ht_abs : |c - t| = (|B| + 1) / (-digraphVol W Finset.univ) := by
      have hsub : c - t = -((|B| + 1) / (-digraphVol W Finset.univ)) := by simp [t]
      rw [hsub, abs_neg, abs_of_pos (div_pos (by positivity) (neg_pos.mpr hvol))]
    have hBt : B ≤ digraphVol W Finset.univ * |c - t| := hB ⟨t, trivial, rfl⟩
    have hmul : digraphVol W Finset.univ * ((|B| + 1) / (-digraphVol W Finset.univ)) =
        -(|B| + 1) := by field_simp [hvol.ne]
    rw [ht_abs, hmul] at hBt; linarith [le_abs_self B, neg_abs_le B]

@[simp, grind =] theorem weightedMedianDev_zero (W : Matrix V V ℝ) :
    weightedMedianDev W 0 = 0 := weightedMedianDev_const W 0
@[simp, grind =] theorem dirCutLovaszBound_zero (W : Matrix V V ℝ) :
    dirCutLovaszBound W 0 = 0 := by simp [dirCutLovaszBound_def]
@[simp] theorem dirCutLovaszBound_const (W : Matrix V V ℝ) (c : ℝ) :
    dirCutLovaszBound W (fun _ ↦ c) = 0 := by simp [dirCutLovaszBound_def]
@[simp, grind =] theorem dsiNumerator_zero (W : Matrix V V ℝ) : dsiNumerator W 0 = 0 := by
  simp [dsiNumerator_def]
@[simp] theorem dsiNumerator_const (W : Matrix V V ℝ) (c : ℝ) :
    dsiNumerator W (fun _ ↦ c) = 0 := by
  rw [dsiNumerator_def, edgeSumAbs_const, absNetImbalance_const]
  rcases isEmpty_or_nonempty V with hE | hN
  · simp [digraphVol_def]
  · rw [pi_norm_const, Real.norm_eq_abs]; ring
@[simp, grind =] theorem tildeRatio_zero (W : Matrix V V ℝ) : tildeRatio W 0 = 0 := by
  simp [tildeRatio_def]
@[simp] theorem tildeRatio_const (W : Matrix V V ℝ) (c : ℝ) :
    tildeRatio W (fun _ ↦ c) = 0 := by simp [tildeRatio_def]
@[simp, grind =] theorem dsiRatio_zero (W : Matrix V V ℝ) : dsiRatio W 0 = 0 := by
  simp [dsiRatio_def]
@[simp] theorem dsiRatio_const (W : Matrix V V ℝ) (c : ℝ) :
    dsiRatio W (fun _ ↦ c) = 0 := by simp [dsiRatio_def]
@[simp, grind =] theorem dinkelbachQ_zero (W : Matrix V V ℝ) (r : ℝ) : dinkelbachQ W r 0 = 0 := by
  simp [dinkelbachQ_def]

@[simp, grind =] theorem edgeSumAbs_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    edgeSumAbs W (-x) = edgeSumAbs W x := by
  simp only [edgeSumAbs_def, Pi.neg_apply, ← neg_add, abs_neg]
@[simp, grind =] theorem edgeDiffAbs_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    edgeDiffAbs W (-x) = edgeDiffAbs W x := by
  rw [edgeDiffAbs_def, edgeDiffAbs_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
@[simp, grind =] theorem netImbalance_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    netImbalance W (-x) = -netImbalance W x := by
  simp [netImbalance_def, mul_neg, Finset.sum_neg_distrib]
@[simp, grind =] theorem absNetImbalance_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    absNetImbalance W (-x) = absNetImbalance W x := by
  rw [absNetImbalance_def, netImbalance_neg, abs_neg, absNetImbalance_def]

@[simp, grind =] theorem weightedMedianDev_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    weightedMedianDev W (-x) = weightedMedianDev W x := by
  have hneg : ∀ (u : V → ℝ) (c : ℝ),
      (∑ i, totalDegree W i * |-u i - c|) = ∑ i, totalDegree W i * |u i - -c| := fun u c ↦
    Finset.sum_congr rfl fun i _ ↦ by
      have h : -u i - c = -(u i - -c) := by ring
      rw [h, abs_neg]
  rw [weightedMedianDev_def, weightedMedianDev_def]; congr 1; ext y
  refine ⟨fun ⟨c, _, hy⟩ ↦ ⟨-c, trivial, ?_⟩, fun ⟨c, _, hy⟩ ↦ ⟨-c, trivial, ?_⟩⟩
  · dsimp only [Pi.neg_apply] at hy ⊢; rwa [← hneg x c]
  · dsimp only [Pi.neg_apply] at hy ⊢; rw [hneg x (-c), neg_neg]; exact hy

@[simp] theorem weightedMedianDev_add_const (W : Matrix V V ℝ) (x : V → ℝ) (d : ℝ) :
    weightedMedianDev W (fun i ↦ x i + d) = weightedMedianDev W x := by
  rw [weightedMedianDev_def, weightedMedianDev_def]; congr 1; ext y
  refine ⟨fun ⟨c, _, hy⟩ ↦ ⟨c - d, trivial, ?_⟩, fun ⟨c, _, hy⟩ ↦ ⟨c + d, trivial, ?_⟩⟩
  · simpa only [sub_sub_eq_add_sub] using hy
  · simpa only [add_sub_add_right_eq_sub] using hy

@[simp, grind =] theorem dirCutLovaszBound_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    dirCutLovaszBound W (-x) = dirCutLovaszBound W x := by simp [dirCutLovaszBound_def]
@[simp, grind =] theorem dsiNumerator_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    dsiNumerator W (-x) = dsiNumerator W x := by simp [dsiNumerator_def]
@[simp, grind =] theorem tildeRatio_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    tildeRatio W (-x) = tildeRatio W x := by simp [tildeRatio_def]
@[simp, grind =] theorem dsiRatio_neg (W : Matrix V V ℝ) (x : V → ℝ) :
    dsiRatio W (-x) = dsiRatio W x := by simp [dsiRatio_def]
@[simp, grind =] theorem dinkelbachQ_neg (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) :
    dinkelbachQ W r (-x) = dinkelbachQ W r x := by simp [dinkelbachQ_def]

theorem edgeSumAbs_smul_of_nonneg (W : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    edgeSumAbs W (t • x) = t * edgeSumAbs W x := by
  rw [edgeSumAbs_def, edgeSumAbs_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, abs_mul, abs_of_nonneg ht]; ring

theorem edgeDiffAbs_smul_of_nonneg (W : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    edgeDiffAbs W (t • x) = t * edgeDiffAbs W x := by
  rw [edgeDiffAbs_def, edgeDiffAbs_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg ht]; ring

theorem netImbalance_smul (W : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) :
    netImbalance W (t • x) = t * netImbalance W x := by
  rw [netImbalance_def, netImbalance_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply]; ring

theorem absNetImbalance_smul_of_nonneg (W : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    absNetImbalance W (t • x) = t * absNetImbalance W x := by
  rw [absNetImbalance_def, netImbalance_smul, abs_mul, abs_of_nonneg ht, absNetImbalance_def]

theorem weightedMedianDev_smul_of_nonneg (W : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    weightedMedianDev W (t • x) = t * weightedMedianDev W x := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [weightedMedianDev_def, weightedMedianDev_def, ← smul_eq_mul,
      ← Real.sInf_smul_of_nonneg ht]
    congr 1; ext y
    refine ⟨fun ⟨c, _, hy⟩ ↦ ⟨∑ i, totalDegree W i * |x i - c / t|, ⟨c / t, trivial, rfl⟩, ?_⟩,
      fun ⟨z, ⟨c, _, hz⟩, hy⟩ ↦ ⟨t * c, trivial, ?_⟩⟩
    · dsimp only at hy ⊢; rw [← hy, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : t * (x i - c / t) = (t • x) i - c := by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hpos.ne']
      rw [← hsub, abs_mul, abs_of_nonneg ht]; ring
    · dsimp only at hy hz ⊢; rw [← hy, ← hz, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : t * (x i - c) = (t • x) i - t * c := by simp [Pi.smul_apply]; ring
      rw [← hsub, abs_mul, abs_of_nonneg ht]; ring

theorem dirCutLovaszBound_smul_of_nonneg (W : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    dirCutLovaszBound W (t • x) = t * dirCutLovaszBound W x := by
  rw [dirCutLovaszBound_def, dirCutLovaszBound_def, edgeDiffAbs_smul_of_nonneg W ht,
    absNetImbalance_smul_of_nonneg W ht]; ring
theorem dsiNumerator_smul_of_nonneg (W : Matrix V V ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    dsiNumerator W (t • x) = t * dsiNumerator W x := by
  rw [dsiNumerator_def, dsiNumerator_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    edgeSumAbs_smul_of_nonneg W ht, absNetImbalance_smul_of_nonneg W ht]; ring
theorem dinkelbachQ_smul_of_nonneg (W : Matrix V V ℝ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) :
    dinkelbachQ W r (t • x) = t * dinkelbachQ W r x := by
  rw [dinkelbachQ_def, dinkelbachQ_def, edgeSumAbs_smul_of_nonneg W ht,
    absNetImbalance_smul_of_nonneg W ht, weightedMedianDev_smul_of_nonneg W ht]; ring

omit [Fintype V] in
private lemma even_homog_smul {f : (V → ℝ) → ℝ} (hneg : ∀ x, f (-x) = f x)
    (hhom : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x) (t : ℝ) (x : V → ℝ) :
    f (t • x) = |t| * f x := by
  rcases le_or_gt 0 t with ht | ht
  · rw [hhom ht, abs_of_nonneg ht]
  · have h : t • x = (-t) • (-x) := by ext i; simp
    rw [h, hhom (neg_nonneg.mpr ht.le), hneg, abs_of_neg ht]

/-- Scale invariance of `tildeRatio` under nonzero scalar multiplication. -/
theorem tildeRatio_smul (W : Matrix V V ℝ) {t : ℝ} (ht : t ≠ 0) (x : V → ℝ) :
    tildeRatio W (t • x) = tildeRatio W x := by
  rw [tildeRatio_def, tildeRatio_def,
    even_homog_smul (dirCutLovaszBound_neg W) (fun hs ↦ dirCutLovaszBound_smul_of_nonneg W hs),
    even_homog_smul (weightedMedianDev_neg W) (fun hs ↦ weightedMedianDev_smul_of_nonneg W hs),
    mul_div_mul_left _ _ (abs_ne_zero.mpr ht)]

/-- Scale invariance of `dsiRatio` under nonzero scalar multiplication. -/
theorem dsiRatio_smul (W : Matrix V V ℝ) {t : ℝ} (ht : t ≠ 0) (x : V → ℝ) :
    dsiRatio W (t • x) = dsiRatio W x := by
  rw [dsiRatio_def, dsiRatio_def,
    even_homog_smul (dsiNumerator_neg W) (fun hs ↦ dsiNumerator_smul_of_nonneg W hs),
    even_homog_smul (weightedMedianDev_neg W) (fun hs ↦ weightedMedianDev_smul_of_nonneg W hs),
    mul_div_mul_left _ _ (abs_ne_zero.mpr ht)]

/-- Sum bound `I(x) + I^+(x) ≤ Vol(V) * ‖x‖_∞` for any nonnegative weight matrix `W`. -/
theorem edgeDiffAbs_add_edgeSumAbs_le {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) : edgeDiffAbs W x + edgeSumAbs W x ≤ digraphVol W Finset.univ * ‖x‖ := by
  have hpair : ∀ i j : V, |x i - x j| + |x i + x j| ≤ 2 * ‖x‖ := fun i j ↦ by
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    rcases abs_cases (x i - x j) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (x i + x j) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      linarith [abs_le.mp hi, abs_le.mp hj]
  calc
    edgeDiffAbs W x + edgeSumAbs W x
        = ∑ i, ∑ j, W i j * (|x i - x j| + |x i + x j|) := by
          simp_rw [edgeDiffAbs_def, edgeSumAbs_def, mul_add, Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ j, W i j * (2 * ‖x‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hpair i j) (hW.apply_nonneg i j)
    _ = digraphVol W Finset.univ * ‖x‖ := by
        rw [digraphVol_univ_eq_two_mul_sum W]; simp_rw [← Finset.sum_mul]; ring

/-- Fundamental pointwise dominance `G(x) ≤ F(x)` (`dirCutLovaszBound W x ≤ dsiNumerator W x`) for
every nonnegative weight matrix `W`. -/
theorem dirCutLovaszBound_le_dsiNumerator {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) : dirCutLovaszBound W x ≤ dsiNumerator W x := by
  rw [dirCutLovaszBound_def, dsiNumerator_def]; linarith [edgeDiffAbs_add_edgeSumAbs_le hW x]

theorem dsiNumerator_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    0 ≤ dsiNumerator W x :=
  (dirCutLovaszBound_nonneg hW x).trans (dirCutLovaszBound_le_dsiNumerator hW x)
theorem weightedMedianDev_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    0 ≤ weightedMedianDev W x := by
  rw [weightedMedianDev_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hc⟩ ↦ hc ▸
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (totalDegree_nonneg hW i) (abs_nonneg _)
theorem weightedMedianDev_le {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ)
    (c : ℝ) : weightedMedianDev W x ≤ ∑ i, totalDegree W i * |x i - c| := by
  rw [weightedMedianDev_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, ht⟩ ↦ ht ▸
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (totalDegree_nonneg hW i) (abs_nonneg _)⟩
    ⟨c, trivial, rfl⟩
theorem tildeRatio_le_dsiRatio {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    tildeRatio W x ≤ dsiRatio W x := by
  rw [tildeRatio_def, dsiRatio_def]
  exact div_le_div_of_nonneg_right (dirCutLovaszBound_le_dsiNumerator hW x)
    (weightedMedianDev_nonneg hW x)

/-- Attainment of the weighted median infimum on `[-‖x‖, ‖x‖]` for any nonnegative weight matrix. -/
theorem exists_eq_weightedMedianDev {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) : ∃ c ∈ Set.Icc (-‖x‖) ‖x‖,
      (∑ i, totalDegree W i * |x i - c|) = weightedMedianDev W x := by
  let g : ℝ → ℝ := fun c ↦ ∑ i, totalDegree W i * |x i - c|
  have hg_cont : Continuous g := by fun_prop
  have hne : (Set.Icc (-‖x‖) ‖x‖).Nonempty := Set.nonempty_Icc.mpr (by linarith [norm_nonneg x])
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont.continuousOn
  refine ⟨c₀, hc₀, le_antisymm ?_ (weightedMedianDev_le hW x c₀)⟩
  rw [weightedMedianDev_def]
  refine le_csInf (Set.univ_nonempty.image g) fun y ⟨c, _, hy⟩ ↦ ?_
  dsimp only [g] at hy; rw [← hy]
  let c' : ℝ := max (-‖x‖) (min ‖x‖ c)
  have hc' : c' ∈ Set.Icc (-‖x‖) ‖x‖ :=
    ⟨le_max_left _ _, max_le (by linarith [norm_nonneg x]) (min_le_left _ _)⟩
  refine (hmin hc').trans <| Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left ?_ (totalDegree_nonneg hW i)
  have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  obtain ⟨hlo, hhi⟩ := abs_le.mp hxi
  rcases lt_or_ge c (-‖x‖) with hc1 | hc1
  · have hval : c' = -‖x‖ := max_eq_left ((min_le_right ‖x‖ c).trans hc1.le)
    rw [hval, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rcases lt_or_ge ‖x‖ c with hc2 | hc2
    · have hval : c' = ‖x‖ := by
        dsimp only [c']; rw [min_eq_left hc2.le, max_eq_right (by linarith [norm_nonneg x])]
      rw [hval, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have hval : c' = c := by dsimp only [c']; rw [min_eq_right hc2, max_eq_right hc1]
      rw [hval]

/-- Strict positivity of `weightedMedianDev` on nonconstant vectors under `IsNonnegWeightMatrix`
and `HasPosTotalDegree`. -/
theorem weightedMedianDev_pos_of_isNonconstantVec {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : V → ℝ} (hx : IsNonconstantVec x) :
    0 < weightedMedianDev W x := by
  obtain ⟨c, _, hc⟩ := exists_eq_weightedMedianDev hW x
  rw [← hc]; obtain ⟨i, j, hij⟩ := hx
  obtain ⟨k, hkc⟩ : ∃ k, x k ≠ c :=
    if hic : x i = c then ⟨j, fun hjc ↦ hij (hic.trans hjc.symm)⟩ else ⟨i, hic⟩
  exact lt_of_lt_of_le (mul_pos (hpos k) (abs_pos.mpr (sub_ne_zero.mpr hkc)))
    (Finset.single_le_sum (f := fun m ↦ totalDegree W m * |x m - c|)
      (fun m _ ↦ mul_nonneg (totalDegree_nonneg hW m) (abs_nonneg _)) (Finset.mem_univ k))

/-- Quantitative Lipschitz estimate `|N(x) - N(y)| ≤ Vol(V) * ‖x - y‖_∞` under
`IsNonnegWeightMatrix`. -/
theorem abs_weightedMedianDev_sub_le {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x y : V → ℝ) :
    |weightedMedianDev W x - weightedMedianDev W y| ≤ digraphVol W Finset.univ * ‖x - y‖ := by
  have hstep : ∀ u v : V → ℝ,
      weightedMedianDev W u - weightedMedianDev W v ≤ digraphVol W Finset.univ * ‖u - v‖ :=
    fun u v ↦ by
      have hle : weightedMedianDev W u - digraphVol W Finset.univ * ‖u - v‖ ≤
          weightedMedianDev W v := by
        rw [weightedMedianDev_def (x := v)]
        refine le_csInf (Set.univ_nonempty.image _) fun z ⟨c, _, hc⟩ ↦ ?_
        dsimp only at hc; rw [← hc, sub_le_iff_le_add]
        refine (weightedMedianDev_le hW u c).trans ?_
        calc
          ∑ i, totalDegree W i * |u i - c|
              ≤ ∑ i, totalDegree W i * (|v i - c| + ‖u - v‖) :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
                  have hni : |u i - v i| ≤ ‖u - v‖ := by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
                  linarith [abs_sub_le (u i) (v i) c]) (totalDegree_nonneg hW i)
          _ = (∑ i, totalDegree W i * |v i - c|) + digraphVol W Finset.univ * ‖u - v‖ := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← digraphVol_def]
      linarith
  rw [abs_sub_le_iff]; exact ⟨hstep x y, norm_sub_rev x y ▸ hstep y x⟩

private lemma lipschitzWith_weightedMedianDev {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    LipschitzWith ⟨digraphVol W Finset.univ, digraphVol_nonneg hW Finset.univ⟩
      (weightedMedianDev W) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_weightedMedianDev_sub_le hW x y

theorem continuous_edgeSumAbs (W : Matrix V V ℝ) : Continuous (edgeSumAbs W) := by
  rw [funext (edgeSumAbs_def W)]; fun_prop
theorem continuous_edgeDiffAbs (W : Matrix V V ℝ) : Continuous (edgeDiffAbs W) := by
  rw [funext (edgeDiffAbs_def W)]; fun_prop
theorem continuous_netImbalance (W : Matrix V V ℝ) : Continuous (netImbalance W) := by
  rw [funext (netImbalance_def W)]; fun_prop
theorem continuous_absNetImbalance (W : Matrix V V ℝ) : Continuous (absNetImbalance W) := by
  rw [funext (absNetImbalance_def W)]; exact continuous_abs.comp (continuous_netImbalance W)

/-- Continuity of `weightedMedianDev` under `IsNonnegWeightMatrix`. -/
theorem continuous_weightedMedianDev {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    Continuous (weightedMedianDev W) := (lipschitzWith_weightedMedianDev hW).continuous

theorem continuous_dirCutLovaszBound (W : Matrix V V ℝ) : Continuous (dirCutLovaszBound W) := by
  rw [funext (dirCutLovaszBound_def W)]
  exact ((continuous_edgeDiffAbs W).sub (continuous_absNetImbalance W)).div_const 2
theorem continuous_dsiNumerator (W : Matrix V V ℝ) : Continuous (dsiNumerator W) := by
  rw [funext (dsiNumerator_def W)]
  exact (((continuous_const.mul continuous_norm).sub (continuous_edgeSumAbs W)).sub
    (continuous_absNetImbalance W)).div_const 2

/-- Continuity of `dinkelbachQ W r` under `IsNonnegWeightMatrix`. -/
theorem continuous_dinkelbachQ {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (r : ℝ) :
    Continuous (dinkelbachQ W r) := by
  rw [funext (dinkelbachQ_def W r)]
  exact (((continuous_edgeSumAbs W).add (continuous_absNetImbalance W)).add
    (continuous_const.mul (continuous_weightedMedianDev hW))).div_const _

/-- Evaluation of `weightedMedianDev` at an indicator vector `indVec S`. -/
theorem weightedMedianDev_indVec [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (S : Finset V) :
    weightedMedianDev W (indVec S) = min (digraphVol W S) (digraphVol W Sᶜ) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine (weightedMedianDev_le hW (indVec S) 0).trans_eq ?_
    rw [← sum_totalDegree_mul_indVec W S]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
  · refine (weightedMedianDev_le hW (indVec S) 1).trans_eq ?_
    rw [← sum_totalDegree_mul_one_sub_indVec W S]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
  · rw [weightedMedianDev_def]
    refine le_csInf (Set.univ_nonempty.image _) fun z ⟨c, _, hc⟩ ↦ ?_
    dsimp only at hc; rw [← hc]
    have hsplit : (∑ i, totalDegree W i * |indVec S i - c|) =
        |1 - c| * digraphVol W S + |c| * digraphVol W Sᶜ := by
      rw [← Finset.sum_add_sum_compl S (fun i ↦ totalDegree W i * |indVec S i - c|),
        digraphVol_def, digraphVol_def, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by rw [indVec_apply_of_mem hi, mul_comm]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [indVec_apply_of_notMem (Finset.mem_compl.mp hi), zero_sub, abs_neg, mul_comm]
    rw [hsplit]
    set m := min (digraphVol W S) (digraphVol W Sᶜ)
    have hm : 0 ≤ m := le_min (digraphVol_nonneg hW S) (digraphVol_nonneg hW Sᶜ)
    calc
      m = 1 * m := (one_mul m).symm
      _ ≤ (|1 - c| + |c|) * m := mul_le_mul_of_nonneg_right (by simpa using abs_add_le (1 - c) c) hm
      _ = |1 - c| * m + |c| * m := add_mul _ _ _
      _ ≤ |1 - c| * digraphVol W S + |c| * digraphVol W Sᶜ :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))

/-- Evaluating `dirCutLovaszBound` at `indVec S` recovers `minDirCut W S`. -/
theorem dirCutLovaszBound_indVec (W : Matrix V V ℝ) (S : Finset V) :
    dirCutLovaszBound W (indVec S) = minDirCut W S := by
  rw [dirCutLovaszBound_eq_min_lovasz, min_sum_max_sub_indVec_eq_minDirCut]

/-- Evaluating `tildeRatio` at `indVec S` recovers `dirConductance W S` under
`IsNonnegWeightMatrix`. -/
theorem tildeRatio_indVec {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    tildeRatio W (indVec S) = dirConductance W S := by
  classical
  rw [tildeRatio_def, dirCutLovaszBound_indVec, weightedMedianDev_indVec hW, dirConductance_def]

/-- Algebraic Dinkelbach residual identity:
`(‖x‖_∞ - Q_r(x)) * Vol(V) = 2 * F(x) - 2 * r * N(x)` whenever `Vol(V) ≠ 0`. -/
theorem norm_sub_dinkelbachQ_mul_digraphVol {W : Matrix V V ℝ}
    (hvol : digraphVol W Finset.univ ≠ 0) (r : ℝ) (x : V → ℝ) :
    (‖x‖ - dinkelbachQ W r x) * digraphVol W Finset.univ =
      2 * dsiNumerator W x - 2 * r * weightedMedianDev W x := by
  rw [dinkelbachQ_def, dsiNumerator_def]; field_simp [hvol]; ring

/-- At `r = dsiRatio W x`, `dinkelbachQ W (dsiRatio W x) x = ‖x‖` whenever `Vol(V) ≠ 0` and
`weightedMedianDev W x ≠ 0`. -/
theorem dinkelbachQ_dsiRatio {W : Matrix V V ℝ} (hvol : digraphVol W Finset.univ ≠ 0)
    {x : V → ℝ} (hN : weightedMedianDev W x ≠ 0) :
    dinkelbachQ W (dsiRatio W x) x = ‖x‖ := by
  have h := norm_sub_dinkelbachQ_mul_digraphVol hvol (dsiRatio W x) x
  have hrhs : 2 * dsiNumerator W x - 2 * dsiRatio W x * weightedMedianDev W x = 0 := by
    rw [dsiRatio_def]; field_simp [hN]; ring
  rw [hrhs] at h; linarith [(mul_eq_zero.mp h).resolve_right hvol]

end Functionals

end Papers.arxiv_2506_23131

end
