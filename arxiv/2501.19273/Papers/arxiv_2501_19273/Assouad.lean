module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19273.Defs

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Assouad Hypercube Construction and General Measure-Family Lower Bounds

Formalization of the Assouad hypercube distribution family on `Convexity.StdSimplex ℝ≥0 (Fin k)`
and the general measure-family Assouad lower bounds via Pinsker's inequality (Lemma 7) for
`self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_19273`:

* `AssouadVertex`, `assouadSign`, `assouadFlip`, `assouadFlipEquiv`, `assouadStdSimplex`: Assouad
  binary hypercube vertices $\{+1, -1\}^{\lfloor k/2 \rfloor}$, coordinate sign flips, and perturbed
  simplex distributions $p_v \in \Delta_k$ (supporting both even and odd $k \ge 2$).
* `integrable_l2SqLoss_of_measurable`, `integrable_l1Loss_of_measurable`: integrability of
  $\ell_2^2$ and $\ell_1$ losses for measurable simplex-valued estimators under arbitrary finite
  measures.
* `iSup_integral_l2SqLoss_ge_assouad_kl`, `iSup_integral_l1Loss_ge_assouad_kl`: general
  measure-family Assouad KL lower bounds on arbitrary measurable spaces $(\Omega, m_\Omega)$ for
  $k \ge 2$.

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Appendix A setup (lines 437–448): `AssouadVertex`, `assouadSign`, `assouadFlip`,
  `assouadStdSimplex`.
* Lemma 7 (lines 449–455, 668–701):
  `iSup_integral_l2SqLoss_ge_assouad_kl`, `iSup_integral_l1Loss_ge_assouad_kl`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory

/-! ### 1. Assouad Hypercube Family on `Convexity.StdSimplex ℝ≥0 (Fin k)` -/

/-- Index type for vertices of the Assouad hypercube $\{+1, -1\}^{\lfloor k / 2 \rfloor}$. -/
abbrev AssouadVertex (k : ℕ) : Type := Fin (k / 2) → Bool

/-- Maps a Boolean coordinate `true`/`false` to its Assouad sign `+1`/`-1`. -/
@[expose] def assouadSign (b : Bool) : ℝ := if b then 1 else -1

/-- Explicit definition of `assouadSign`. -/
theorem assouadSign_def (b : Bool) : assouadSign b = if b then 1 else -1 := rfl

@[simp, grind =] theorem assouadSign_true : assouadSign true = 1 := rfl
@[simp, grind =] theorem assouadSign_false : assouadSign false = -1 := rfl
@[simp] theorem sq_assouadSign (b : Bool) : assouadSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem abs_assouadSign (b : Bool) : |assouadSign b| = 1 := by cases b <;> norm_num
@[simp] theorem assouadSign_not (b : Bool) : assouadSign (!b) = -assouadSign b := by
  cases b <;> norm_num

/-- Flips coordinate `j` of an Assouad hypercube vertex `v`. -/
@[expose] def assouadFlip {k : ℕ} (v : AssouadVertex k) (j : Fin (k / 2)) : AssouadVertex k :=
  Function.update v j (!v j)

/-- Explicit definition of `assouadFlip`. -/
theorem assouadFlip_def {k : ℕ} (v : AssouadVertex k) (j : Fin (k / 2)) :
    assouadFlip v j = Function.update v j (!v j) := rfl

@[simp, grind =] theorem assouadFlip_same {k : ℕ} (v : AssouadVertex k) (j : Fin (k / 2)) :
    assouadFlip v j j = !v j := by rw [assouadFlip_def, Function.update_self]

@[simp, grind =] theorem assouadFlip_ne {k : ℕ} (v : AssouadVertex k) {i j : Fin (k / 2)}
    (h : i ≠ j) : assouadFlip v j i = v i := by rw [assouadFlip_def, Function.update_of_ne h]

@[simp] theorem assouadFlip_assouadFlip {k : ℕ} (v : AssouadVertex k) (j : Fin (k / 2)) :
    assouadFlip (assouadFlip v j) j = v := by ext i; by_cases hi : i = j <;> simp [hi]

/-- Bijection between Assouad hypercube vertices with coordinate `j` equal to `true` and those with
coordinate `j` equal to `false`, given by `assouadFlip`. -/
@[expose] def assouadFlipEquiv {k : ℕ} (j : Fin (k / 2)) :
    {v : AssouadVertex k // v j = true} ≃ {v : AssouadVertex k // v j = false} where
  toFun v := ⟨assouadFlip v.1 j, by simp [v.2]⟩
  invFun v := ⟨assouadFlip v.1 j, by simp [v.2]⟩
  left_inv v := Subtype.ext (assouadFlip_assouadFlip v.1 j)
  right_inv v := Subtype.ext (assouadFlip_assouadFlip v.1 j)

@[simp] theorem assouadFlipEquiv_apply {k : ℕ} (j : Fin (k / 2))
    (v : {v : AssouadVertex k // v j = true}) :
    (assouadFlipEquiv j v).1 = assouadFlip v.1 j := rfl

@[simp] theorem assouadFlipEquiv_symm_apply {k : ℕ} (j : Fin (k / 2))
    (v : {v : AssouadVertex k // v j = false}) :
    ((assouadFlipEquiv j).symm v).1 = assouadFlip v.1 j := rfl

/-- Real-valued coordinate weight of the Assouad hypercube distribution `p_v` at index `j'`. -/
@[expose] noncomputable def assouadWeightReal {k : ℕ} (δ : ℝ) (v : AssouadVertex k)
    (j' : Fin k) : ℝ :=
  if h1 : j'.1 < k / 2 then (1 + assouadSign (v ⟨j'.1, h1⟩) * δ) / (k : ℝ)
  else if h2 : j'.1 < 2 * (k / 2) then
    (1 - assouadSign (v ⟨j'.1 - k / 2, by have : j'.1 < 2 * (k / 2) := h2; omega⟩) * δ) / (k : ℝ)
  else 1 / (k : ℝ)

/-- Coordinate evaluation of `assouadWeightReal` on the first `k / 2` indices. -/
theorem assouadWeightReal_first {k : ℕ} (δ : ℝ) (v : AssouadVertex k) (j : Fin (k / 2)) :
    assouadWeightReal δ v ⟨j.1, by omega⟩ = (1 + assouadSign (v j) * δ) / (k : ℝ) := by
  unfold assouadWeightReal; exact dite_eq_left j.isLt

/-- Coordinate evaluation of `assouadWeightReal` on the second `k / 2` indices. -/
theorem assouadWeightReal_second {k : ℕ} (δ : ℝ) (v : AssouadVertex k) (j : Fin (k / 2)) :
    assouadWeightReal δ v ⟨j.1 + k / 2, by omega⟩ = (1 - assouadSign (v j) * δ) / (k : ℝ) := by
  unfold assouadWeightReal
  have h1 : ¬ ((⟨j.1 + k / 2, by omega⟩ : Fin k).1 < k / 2) := by dsimp; omega
  have h2 : (⟨j.1 + k / 2, by omega⟩ : Fin k).1 < 2 * (k / 2) := by dsimp; omega
  rw [dite_eq_right h1, dite_eq_left h2]
  have hidx : (⟨(⟨j.1 + k / 2, by omega⟩ : Fin k).1 - k / 2, by omega⟩ : Fin (k / 2)) = j :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Coordinate evaluation of `assouadWeightReal` on the odd remainder index (if any). -/
theorem assouadWeightReal_last {k : ℕ} (δ : ℝ) (v : AssouadVertex k) (j' : Fin k)
    (hj' : 2 * (k / 2) ≤ j'.1) : assouadWeightReal δ v j' = 1 / (k : ℝ) := by
  unfold assouadWeightReal; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma assouadWeightReal_ge {k : ℕ} [NeZero k] {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (v : AssouadVertex k) (j' : Fin k) :
    (1 - δ) / (k : ℝ) ≤ assouadWeightReal δ v j' := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  unfold assouadWeightReal
  split_ifs with h1 h2
  · exact div_le_div_of_nonneg_right
      (by cases v ⟨j'.1, h1⟩ <;> (simp only [assouadSign_false, assouadSign_true]; linarith [hδ.1]))
      hk_pos.le
  · exact div_le_div_of_nonneg_right
      (by cases v ⟨j'.1 - k / 2, by omega⟩ <;>
        (simp only [assouadSign_false, assouadSign_true]; linarith [hδ.1])) hk_pos.le
  · exact div_le_div_of_nonneg_right (by linarith [hδ.1]) hk_pos.le

private lemma assouad_halves_disjoint (k : ℕ) :
    Disjoint (Finset.univ.image (fun j : Fin (k / 2) ↦ (⟨j.1, by omega⟩ : Fin k)))
      (Finset.univ.image (fun j : Fin (k / 2) ↦ (⟨j.1 + k / 2, by omega⟩ : Fin k))) := by
  rw [Finset.disjoint_left]; rintro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
  have hval := congrArg Fin.val h; dsimp at hval; omega

private lemma assouad_first_half_inj (k : ℕ) :
    Function.Injective (fun j : Fin (k / 2) ↦ (⟨j.1, by omega⟩ : Fin k)) :=
  fun _ _ h ↦ Fin.ext (Fin.mk.inj h)

private lemma assouad_second_half_inj (k : ℕ) :
    Function.Injective (fun j : Fin (k / 2) ↦ (⟨j.1 + k / 2, by omega⟩ : Fin k)) :=
  fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)

private lemma sum_assouadWeightReal {k : ℕ} [NeZero k] (δ : ℝ) (v : AssouadVertex k) :
    ∑ j' : Fin k, assouadWeightReal δ v j' = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let S₁ := (Finset.univ : Finset (Fin (k / 2))).image fun j ↦ (⟨j.1, by omega⟩ : Fin k)
  let S₂ := (Finset.univ : Finset (Fin (k / 2))).image fun j ↦ (⟨j.1 + k / 2, by omega⟩ : Fin k)
  let R := Finset.univ \ (S₁ ∪ S₂)
  have hsum_split : ∑ j' : Fin k, assouadWeightReal δ v j' =
      (∑ j' ∈ S₁, assouadWeightReal δ v j') + (∑ j' ∈ S₂, assouadWeightReal δ v j') +
        ∑ j' ∈ R, assouadWeightReal δ v j' := by
    have hdecomp : Finset.univ = S₁ ∪ S₂ ∪ R := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff, S₁, S₂, R]
      tauto
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union (assouad_halves_disjoint k)]
  have h12 : (∑ j' ∈ S₁, assouadWeightReal δ v j') + (∑ j' ∈ S₂, assouadWeightReal δ v j') =
      (((2 * (k / 2) : ℕ) : ℝ)) / (k : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ assouad_first_half_inj k h),
      Finset.sum_image (fun a _ b _ h ↦ assouad_second_half_inj k h)]
    simp_rw [assouadWeightReal_first, assouadWeightReal_second, ← Finset.sum_add_distrib]
    simp_rw [show ∀ j : Fin (k / 2), (1 + assouadSign (v j) * δ) / (k : ℝ) +
      (1 - assouadSign (v j) * δ) / (k : ℝ) = 2 / (k : ℝ) from fun j ↦ by ring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsumR : ∑ j' ∈ R, assouadWeightReal δ v j' = ∑ _j' ∈ R, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_congr rfl fun j' hj' ↦ by
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
        true_and, not_or, not_exists, S₁, S₂] at hj'
      exact assouadWeightReal_last δ v j' (by
        by_contra hlt; push Not at hlt
        by_cases h1 : j'.1 < k / 2
        · exact hj'.1 ⟨j'.1, h1⟩ (Fin.ext rfl)
        · exact hj'.2 ⟨j'.1 - k / 2, by omega⟩ (Fin.ext (by dsimp; omega)))
  have hcardR : R.card = k - 2 * (k / 2) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (assouad_halves_disjoint k),
      Finset.card_image_of_injective _ (assouad_first_half_inj k),
      Finset.card_image_of_injective _ (assouad_second_half_inj k),
      Finset.card_univ, Fintype.card_fin]; omega
  rw [hsum_split, h12, hsumR, Finset.sum_const, nsmul_eq_mul, hcardR, mul_one_div, ← add_div]
  have hreal : ((2 * (k / 2) : ℕ) : ℝ) + ((k - 2 * (k / 2) : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast (by omega : 2 * (k / 2) + (k - 2 * (k / 2)) = k)
  rw [hreal, div_self hk_pos.ne']

/-- Assouad hypercube simplex distribution $p_v \in \Delta_k$ associated with vertex
`v : AssouadVertex k` and perturbation parameter `δ ∈ [0, 1]`. For $j < \lfloor k/2 \rfloor$,
$p_v[j] = (1 + v_j \delta) / k$ and $p_v[j + \lfloor k/2 \rfloor] = (1 - v_j \delta) / k$; when
$k$ is odd, the remaining coordinate has weight $1 / k$. -/
@[expose] noncomputable def assouadStdSimplex {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) : Convexity.StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun j' ↦ Real.toNNReal (assouadWeightReal δ v j')
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_sum, NNReal.coe_one, ← sum_assouadWeightReal δ v]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    exact Finset.sum_congr rfl fun j' _ ↦ Real.coe_toNNReal _
      ((div_nonneg (sub_nonneg.mpr hδ.2) hk_pos.le).trans (assouadWeightReal_ge hδ v j'))

/-- Explicit weight-vector formula for `assouadStdSimplex`. -/
theorem assouadStdSimplex_def {k : ℕ} [NeZero k] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (v : AssouadVertex k) :
    (assouadStdSimplex δ hδ v).weights =
      Finsupp.equivFunOnFinite.symm fun j' ↦ Real.toNNReal (assouadWeightReal δ v j') := rfl

private theorem coe_weights_assouadStdSimplex_eq {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (j' : Fin k) :
    ((assouadStdSimplex δ hδ v).weights j' : ℝ) = assouadWeightReal δ v j' := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [assouadStdSimplex_def]; simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact Real.coe_toNNReal _
    ((div_nonneg (sub_nonneg.mpr hδ.2) hk_pos.le).trans (assouadWeightReal_ge hδ v j'))

@[simp, grind =] theorem coe_weights_assouadStdSimplex_first {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (j : Fin (k / 2)) :
    ((assouadStdSimplex δ hδ v).weights ⟨j.1, by omega⟩ : ℝ) =
      (1 + assouadSign (v j) * δ) / (k : ℝ) := by
  rw [coe_weights_assouadStdSimplex_eq, assouadWeightReal_first]

@[simp, grind =] theorem coe_weights_assouadStdSimplex_second {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (j : Fin (k / 2)) :
    ((assouadStdSimplex δ hδ v).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) =
      (1 - assouadSign (v j) * δ) / (k : ℝ) := by
  rw [coe_weights_assouadStdSimplex_eq, assouadWeightReal_second]

@[simp, grind =] theorem coe_weights_assouadStdSimplex_last {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (j' : Fin k)
    (hj' : 2 * (k / 2) ≤ j'.1) :
    ((assouadStdSimplex δ hδ v).weights j' : ℝ) = 1 / (k : ℝ) := by
  rw [coe_weights_assouadStdSimplex_eq, assouadWeightReal_last δ v j' hj']

/-- Every coordinate weight of `assouadStdSimplex δ hδ v` is at least `(1 - δ) / k`. -/
theorem one_sub_div_le_coe_weights_assouadStdSimplex {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (j' : Fin k) :
    (1 - δ) / (k : ℝ) ≤ ((assouadStdSimplex δ hδ v).weights j' : ℝ) := by
  rw [coe_weights_assouadStdSimplex_eq]; exact assouadWeightReal_ge hδ v j'

/-- Every coordinate weight of `assouadStdSimplex δ hδ v` is strictly positive whenever `δ < 1`. -/
theorem coe_weights_assouadStdSimplex_pos {k : ℕ} [NeZero k] {δ : ℝ}
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (v : AssouadVertex k) (j' : Fin k) :
    0 < ((assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v).weights j' : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  exact (div_pos (sub_pos.mpr hδ.2) hk_pos).trans_le
    (one_sub_div_le_coe_weights_assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v j')

/-- Coordinatewise difference between adjacent Assouad simplex distributions `p_v` and
`p_{assouadFlip v j}` when `v j = true`: equals `2 * δ / k` at index `j`, `-2 * δ / k` at
index `j + k / 2`, and `0` at every other coordinate. -/
theorem coe_weights_assouadStdSimplex_sub_flip {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (j : Fin (k / 2)) (hv : v j = true)
    (j' : Fin k) :
    ((assouadStdSimplex δ hδ v).weights j' : ℝ) -
        ((assouadStdSimplex δ hδ (assouadFlip v j)).weights j' : ℝ) =
      if j'.1 = j.1 then 2 * δ / (k : ℝ)
      else if j'.1 = j.1 + k / 2 then -(2 * δ / (k : ℝ))
      else 0 := by
  by_cases h1 : j'.1 = j.1
  · rw [show j' = ⟨j.1, by omega⟩ from Fin.ext h1, coe_weights_assouadStdSimplex_first,
      coe_weights_assouadStdSimplex_first, assouadFlip_same, hv,
      ite_eq_left (by rfl : (⟨j.1, by omega⟩ : Fin k).1 = j.1)]
    simp only [assouadSign_true, Bool.not_true, assouadSign_false]; ring
  · by_cases h2 : j'.1 = j.1 + k / 2
    · rw [show j' = ⟨j.1 + k / 2, by omega⟩ from Fin.ext h2, coe_weights_assouadStdSimplex_second,
        coe_weights_assouadStdSimplex_second, assouadFlip_same, hv,
        ite_eq_right (by dsimp; omega : ¬((⟨j.1 + k / 2, by omega⟩ : Fin k).1 = j.1)),
        ite_eq_left (by rfl : (⟨j.1 + k / 2, by omega⟩ : Fin k).1 = j.1 + k / 2)]
      simp only [assouadSign_true, Bool.not_true, assouadSign_false]; ring
    · rw [ite_eq_right h1, ite_eq_right h2]
      by_cases hlt1 : j'.1 < k / 2
      · rw [show j' = ⟨(⟨j'.1, hlt1⟩ : Fin (k / 2)).1, by omega⟩ from rfl,
          coe_weights_assouadStdSimplex_first, coe_weights_assouadStdSimplex_first,
          assouadFlip_ne v (fun heq ↦ h1 (congrArg Fin.val heq)), sub_self]
      · by_cases hlt2 : j'.1 < 2 * (k / 2)
        · rw [show j' = ⟨(⟨j'.1 - k / 2, by omega⟩ : Fin (k / 2)).1 + k / 2, by omega⟩ from
              Fin.ext (by dsimp; omega),
            coe_weights_assouadStdSimplex_second, coe_weights_assouadStdSimplex_second,
            assouadFlip_ne v (fun heq ↦ h2 (by have := congrArg Fin.val heq; dsimp at this; omega)),
            sub_self]
        · rw [coe_weights_assouadStdSimplex_last δ hδ v j' (by omega),
            coe_weights_assouadStdSimplex_last δ hδ (assouadFlip v j) j' (by omega), sub_self]

/-! ### 2. General Measure-Family Assouad Engine and Lemma 7 -/

private lemma continuous_l2SqLoss_left {k : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    Continuous fun q : Convexity.StdSimplex ℝ≥0 (Fin k) ↦ l2SqLoss q p := by
  rw [show (fun q : Convexity.StdSimplex ℝ≥0 (Fin k) ↦ l2SqLoss q p) =
      fun q ↦ ∑ j : Fin k, (((q.weights j : ℝ≥0) : ℝ) - (p.weights j : ℝ)) ^ 2 by
    ext q; exact l2SqLoss_def q p]
  have : ∀ j : Fin k, Continuous fun q : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
      (((q.weights j : ℝ≥0) : ℝ) - (p.weights j : ℝ)) ^ 2 := fun j ↦ by
    have := NNReal.continuous_coe.comp (Convexity.StdSimplex.continuous_weights_apply_nnreal j)
    fun_prop
  fun_prop

private lemma continuous_l1Loss_left {k : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    Continuous fun q : Convexity.StdSimplex ℝ≥0 (Fin k) ↦ l1Loss q p := by
  rw [show (fun q : Convexity.StdSimplex ℝ≥0 (Fin k) ↦ l1Loss q p) =
      fun q ↦ ∑ j : Fin k, |((q.weights j : ℝ≥0) : ℝ) - (p.weights j : ℝ)| by
    ext q; exact l1Loss_def q p]
  have : ∀ j : Fin k, Continuous fun q : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
      |((q.weights j : ℝ≥0) : ℝ) - (p.weights j : ℝ)| := fun j ↦ by
    have := NNReal.continuous_coe.comp (Convexity.StdSimplex.continuous_weights_apply_nnreal j)
    fun_prop
  fun_prop

/-- For any finite measure `μ` on `(Ω, mΩ)` and measurable estimator `est`, `ω ↦ l2SqLoss (est ω) p`
is `μ`-integrable. -/
theorem integrable_l2SqLoss_of_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    MeasureTheory.Integrable (fun ω ↦ l2SqLoss (est ω) p) μ :=
  MeasureTheory.Integrable.of_bound
    (((continuous_l2SqLoss_left p).measurable.comp hest).aestronglyMeasurable) 2
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (l2SqLoss_nonneg (est ω) p)]; exact l2SqLoss_le_two (est ω) p)

/-- For any finite measure `μ` on `(Ω, mΩ)` and measurable estimator `est`, `ω ↦ l1Loss (est ω) p`
is `μ`-integrable. -/
theorem integrable_l1Loss_of_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    MeasureTheory.Integrable (fun ω ↦ l1Loss (est ω) p) μ :=
  MeasureTheory.Integrable.of_bound
    (((continuous_l1Loss_left p).measurable.comp hest).aestronglyMeasurable) 2
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (l1Loss_nonneg (est ω) p)]; exact l1Loss_le_two (est ω) p)

private lemma l2Sq_pair_ge_of_test {a b δ k : ℝ} (hδ : 0 ≤ δ) (hk : 0 < k) (s : Bool) :
    (a - (1 + assouadSign s * δ) / k) ^ 2 + (b - (1 - assouadSign s * δ) / k) ^ 2 ≥
      (if (if b ≤ a then true else false) ≠ s then 2 * δ ^ 2 / k ^ 2 else 0) := by
  cases s <;> by_cases h : b ≤ a <;>
    simp only [h, ↓reduceIte, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
      not_true_eq_false, assouadSign_false, assouadSign_true]
  · have hsq : (2 * δ / k) ^ 2 ≤ ((a - b) + 2 * δ / k) ^ 2 := by
      nlinarith [div_nonneg (mul_nonneg zero_le_two hδ) hk.le]
    have h2 : 2 * δ ^ 2 / k ^ 2 ≤ ((a - b) + 2 * δ / k) ^ 2 / 2 :=
      (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hsq zero_le_two)
    rw [show (a - (1 + -1 * δ) / k) ^ 2 + (b - (1 - -1 * δ) / k) ^ 2 =
        ((a - b) + 2 * δ / k) ^ 2 / 2 + (a + b - 2 / k) ^ 2 / 2 by ring]
    linarith [h2, sq_nonneg (a + b - 2 / k)]
  · positivity
  · positivity
  · have hle : a < b := lt_of_not_ge h
    have hsq : (2 * δ / k) ^ 2 ≤ ((a - b) - 2 * δ / k) ^ 2 := by
      nlinarith [div_nonneg (mul_nonneg zero_le_two hδ) hk.le]
    have h2 : 2 * δ ^ 2 / k ^ 2 ≤ ((a - b) - 2 * δ / k) ^ 2 / 2 :=
      (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hsq zero_le_two)
    rw [show (a - (1 + 1 * δ) / k) ^ 2 + (b - (1 - 1 * δ) / k) ^ 2 =
        ((a - b) - 2 * δ / k) ^ 2 / 2 + (a + b - 2 / k) ^ 2 / 2 by ring]
    linarith [h2, sq_nonneg (a + b - 2 / k)]

private lemma l1_pair_ge_of_test {a b δ k : ℝ} (hδ : 0 ≤ δ) (hk : 0 < k) (s : Bool) :
    |a - (1 + assouadSign s * δ) / k| + |b - (1 - assouadSign s * δ) / k| ≥
      (if (if b ≤ a then true else false) ≠ s then 2 * δ / k else 0) := by
  cases s <;> by_cases h : b ≤ a <;>
    simp only [h, ↓reduceIte, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
      not_true_eq_false, assouadSign_false, assouadSign_true]
  · have htri := abs_add_le (a - (1 + -1 * δ) / k) ((1 - -1 * δ) / k - b)
    rw [abs_sub_comm ((1 - -1 * δ) / k) b,
      show a - (1 + -1 * δ) / k + ((1 - -1 * δ) / k - b) = (a - b) + 2 * δ / k by ring,
      abs_of_nonneg (add_nonneg (sub_nonneg.mpr h)
        (div_nonneg (mul_nonneg zero_le_two hδ) hk.le))] at htri
    linarith
  · positivity
  · positivity
  · have hle : a < b := lt_of_not_ge h
    have htri := abs_add_le (b - (1 - 1 * δ) / k) ((1 + 1 * δ) / k - a)
    rw [abs_sub_comm b ((1 - 1 * δ) / k), abs_sub_comm ((1 + 1 * δ) / k) a,
      show b - (1 - 1 * δ) / k + ((1 + 1 * δ) / k - a) = (b - a) + 2 * δ / k by ring,
      abs_of_nonneg (add_nonneg (sub_nonneg.mpr hle.le)
        (div_nonneg (mul_nonneg zero_le_two hδ) hk.le))] at htri
    linarith [htri, abs_sub_comm a ((1 + 1 * δ) / k), abs_sub_comm b ((1 - 1 * δ) / k)]

private lemma assouad_pointwise_loss_ge {k : ℕ} [NeZero k]
    (term : ℝ → ℝ → ℝ) (hnonneg : ∀ x y, 0 ≤ term x y)
    (δ c : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k)
    (q : Convexity.StdSimplex ℝ≥0 (Fin k))
    (hpair : ∀ j : Fin (k / 2),
      c * (if (if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤ (q.weights ⟨j.1, by omega⟩ : ℝ)
          then true else false) ≠ v j then (1 : ℝ) else 0) ≤
        term (q.weights ⟨j.1, by omega⟩ : ℝ) ((1 + assouadSign (v j) * δ) / (k : ℝ)) +
          term (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ((1 - assouadSign (v j) * δ) / (k : ℝ))) :
    c * ∑ j : Fin (k / 2),
        (if (if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤ (q.weights ⟨j.1, by omega⟩ : ℝ)
            then true else false) ≠ v j then (1 : ℝ) else 0) ≤
      ∑ j' : Fin k, term (q.weights j' : ℝ) ((assouadStdSimplex δ hδ v).weights j' : ℝ) := by
  let e₁ : Fin (k / 2) → Fin k := fun j ↦ ⟨j.1, by omega⟩
  let e₂ : Fin (k / 2) → Fin k := fun j ↦ ⟨j.1 + k / 2, by omega⟩
  have hge_sub :
      ∑ j' ∈ Finset.univ.image e₁ ∪ Finset.univ.image e₂,
          term (q.weights j' : ℝ) ((assouadStdSimplex δ hδ v).weights j' : ℝ) ≤
        ∑ j' : Fin k, term (q.weights j' : ℝ) ((assouadStdSimplex δ hδ v).weights j' : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hnonneg _ _
  rw [Finset.sum_union (assouad_halves_disjoint k),
    Finset.sum_image (fun a _ b _ h ↦ assouad_first_half_inj k h),
    Finset.sum_image (fun a _ b _ h ↦ assouad_second_half_inj k h),
    ← Finset.sum_add_distrib] at hge_sub
  refine le_trans ?_ hge_sub
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp [e₁, e₂]
  rw [coe_weights_assouadStdSimplex_first, coe_weights_assouadStdSimplex_second]
  exact hpair j

private lemma assouad_pointwise_l2SqLoss_ge {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    (2 * δ ^ 2 / (k : ℝ) ^ 2) *
        ∑ j : Fin (k / 2),
          (if ((if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
                (q.weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j)
            then (1 : ℝ) else 0) ≤
      l2SqLoss q (assouadStdSimplex δ hδ v) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [l2SqLoss_def]
  refine assouad_pointwise_loss_ge (fun x y ↦ (x - y) ^ 2) (fun _ _ ↦ sq_nonneg _)
    δ (2 * δ ^ 2 / (k : ℝ) ^ 2) hδ v q fun j ↦ ?_
  have hp := l2Sq_pair_ge_of_test (a := (q.weights ⟨j.1, by omega⟩ : ℝ))
    (b := (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ)) hδ.1 hk_pos (v j)
  by_cases hneq :
      (if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤ (q.weights ⟨j.1, by omega⟩ : ℝ)
        then true else false) ≠ v j
  · rw [ite_eq_left hneq, mul_one]; rw [ite_eq_left hneq] at hp; exact hp.le
  · rw [ite_eq_right hneq, mul_zero]; positivity

private lemma assouad_pointwise_l1Loss_ge {k : ℕ} [NeZero k] (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (v : AssouadVertex k) (q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    (2 * δ / (k : ℝ)) *
        ∑ j : Fin (k / 2),
          (if ((if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
                (q.weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j)
            then (1 : ℝ) else 0) ≤
      l1Loss q (assouadStdSimplex δ hδ v) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [l1Loss_def]
  refine assouad_pointwise_loss_ge (fun x y ↦ |x - y|) (fun _ _ ↦ abs_nonneg _)
    δ (2 * δ / (k : ℝ)) hδ v q fun j ↦ ?_
  have hp := l1_pair_ge_of_test (a := (q.weights ⟨j.1, by omega⟩ : ℝ))
    (b := (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ)) hδ.1 hk_pos (v j)
  by_cases hneq :
      (if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤ (q.weights ⟨j.1, by omega⟩ : ℝ)
        then true else false) ≠ v j
  · rw [ite_eq_left hneq, mul_one]; rw [ite_eq_left hneq] at hp; exact hp.le
  · rw [ite_eq_right hneq, mul_zero]; positivity

private lemma measurableSet_assouadTest {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) (j : Fin (k / 2))
    (b : Bool) : MeasurableSet {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
      ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ b} := by
  have hm₁ : Measurable fun ω ↦ ((est ω).weights ⟨j.1, by omega⟩ : ℝ) :=
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply _).comp
      (Convexity.StdSimplex.measurable_toFun_comp_weights.comp hest))
  have hm₂ : Measurable fun ω ↦ ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) :=
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply _).comp
      (Convexity.StdSimplex.measurable_toFun_comp_weights.comp hest))
  cases b
  · rw [show {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
        ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ false} =
        {ω | ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
          ((est ω).weights ⟨j.1, by omega⟩ : ℝ)} from by ext ω; simp]
    exact measurableSet_le hm₂ hm₁
  · rw [show {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
        ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ true} =
        {ω | ((est ω).weights ⟨j.1, by omega⟩ : ℝ) <
          ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ)} from by ext ω; simp [not_le]]
    exact measurableSet_lt hm₁ hm₂

private lemma assouad_core_kl_lower_bound {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k)
    [NeZero k] (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v)) (μ (assouadStdSimplex δ hδ (assouadFlip v j))) ≠ ⊤)
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    ((k : ℝ) / 8) *
        (1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
          ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
            (InformationTheory.klDiv
              (μ (assouadStdSimplex δ hδ v.1))
              (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal)) ≤
      ⨆ v : AssouadVertex k,
        ∑ j : Fin (k / 2),
          (μ (assouadStdSimplex δ hδ v)).real
            {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
                    ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j} := by
  let test : Ω → Fin (k / 2) → Bool := fun ω j ↦
    if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤ ((est ω).weights ⟨j.1, by omega⟩ : ℝ)
    then true else false
  have htest_meas : ∀ j : Fin (k / 2), MeasurableSet {ω | test ω j = true} := fun j ↦ by
    have hset : {ω | test ω j = true} = {ω | test ω j ≠ false} := by ext ω; simp
    rw [hset]; exact measurableSet_assouadTest hest j false
  let errProb : AssouadVertex k → Fin (k / 2) → ℝ := fun v j ↦
    (μ (assouadStdSimplex δ hδ v)).real {ω | test ω j ≠ v j}
  have hcard_pos : (0 : ℝ) < (Fintype.card (AssouadVertex k) : ℝ) := by positivity
  have hsup_ge_avg : (∑ v : AssouadVertex k, ∑ j : Fin (k / 2), errProb v j) /
      (Fintype.card (AssouadVertex k) : ℝ) ≤
      ⨆ v : AssouadVertex k, ∑ j : Fin (k / 2), errProb v j := by
    rw [div_le_iff₀ hcard_pos]
    calc ∑ v : AssouadVertex k, ∑ j : Fin (k / 2), errProb v j
        ≤ ∑ _v : AssouadVertex k, ⨆ w : AssouadVertex k, ∑ j : Fin (k / 2), errProb w j :=
          Finset.sum_le_sum fun v _ ↦ le_ciSup (Set.Finite.bddAbove (Set.finite_range
            (fun w : AssouadVertex k ↦ ∑ j : Fin (k / 2), errProb w j))) v
      _ = (⨆ w : AssouadVertex k, ∑ j : Fin (k / 2), errProb w j) *
            (Fintype.card (AssouadVertex k) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hcard_half : ∀ j : Fin (k / 2),
      2 * (Fintype.card {v : AssouadVertex k // v j = true} : ℝ) =
        (Fintype.card (AssouadVertex k) : ℝ) := fun j ↦ by
    have hsplit := Fintype.card_subtype_compl (fun v : AssouadVertex k ↦ v j = true)
    have hcomp : Fintype.card {v : AssouadVertex k // ¬(v j = true)} =
        Fintype.card {v : AssouadVertex k // v j = false} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by cases v j <;> simp)
    rw [hcomp, ← Fintype.card_congr (assouadFlipEquiv (k := k) j)] at hsplit
    exact_mod_cast (by omega : 2 * Fintype.card {v : AssouadVertex k // v j = true} =
      Fintype.card (AssouadVertex k))
  let tvSup : Fin (k / 2) → ℝ := fun j ↦
    ⨆ v : {v : AssouadVertex k // v j = true},
      Real.sqrt ((InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal / 2)
  have hpair_bound : ∀ (j : Fin (k / 2)) (v : {v : AssouadVertex k // v j = true}),
      1 - tvSup j ≤ errProb v.1 j + errProb (assouadFlip v.1 j) j := fun j v ↦ by
    let A : Set Ω := {ω | test ω j = true}
    have hP_prob : (μ (assouadStdSimplex δ hδ v.1)).real Aᶜ =
        1 - (μ (assouadStdSimplex δ hδ v.1)).real A := by
      rw [MeasureTheory.measureReal_compl (htest_meas j), MeasureTheory.probReal_univ]
    have hkl_real : 2 * ((μ (assouadStdSimplex δ hδ v.1)).real A -
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j))).real A) ^ 2 ≤
        (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
          (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hfin j v.1 v.2)).mp
        (TauCeti.two_mul_sq_measureReal_sub_le_klDiv
          (μ := μ (assouadStdSimplex δ hδ v.1))
          (ν := μ (assouadStdSimplex δ hδ (assouadFlip v.1 j))) (htest_meas j))
    have hdiff_le : (μ (assouadStdSimplex δ hδ v.1)).real A -
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j))).real A ≤ tvSup j := by
      refine ((le_abs_self _).trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith))).trans
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun w : {v : AssouadVertex k //
          v j = true} ↦ Real.sqrt ((InformationTheory.klDiv (μ (assouadStdSimplex δ hδ w.1))
            (μ (assouadStdSimplex δ hδ (assouadFlip w.1 j)))).toReal / 2)))) v)
    have hP_eq : {ω | test ω j ≠ v.1 j} = Aᶜ := by ext ω; simp [A, v.2]
    have hQ_eq : {ω | test ω j ≠ assouadFlip v.1 j j} = A := by ext ω; simp [A, v.2]
    dsimp [errProb]; rw [hP_eq, hQ_eq, hP_prob]; linarith
  have hsum_j : ∀ j : Fin (k / 2), (1 - tvSup j) / 2 ≤
      (∑ v : AssouadVertex k, errProb v j) / (Fintype.card (AssouadVertex k) : ℝ) := fun j ↦ by
    have hpart : ∑ v : AssouadVertex k, errProb v j =
        (∑ v : {v : AssouadVertex k // v j = true}, errProb v.1 j) +
          ∑ v : {v : AssouadVertex k // v j = false}, errProb v.1 j := by
      have h1 := Fintype.sum_subtype_add_sum_subtype (fun v : AssouadVertex k ↦ v j = true)
        (fun v ↦ errProb v j)
      have h2 : ∑ v : {v : AssouadVertex k // ¬(v j = true)}, errProb v.1 j =
          ∑ v : {v : AssouadVertex k // v j = false}, errProb v.1 j :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by cases v j <;> simp) _ _
          fun _ ↦ rfl
      linarith
    have hflip_sum : ∑ v : {v : AssouadVertex k // v j = false}, errProb v.1 j =
        ∑ v : {v : AssouadVertex k // v j = true}, errProb (assouadFlip v.1 j) j :=
      (Fintype.sum_equiv (assouadFlipEquiv j) _ _ fun _ ↦ rfl).symm
    rw [hpart, hflip_sum, ← Finset.sum_add_distrib]
    have hsum_pair : (Fintype.card {v : AssouadVertex k // v j = true} : ℝ) * (1 - tvSup j) ≤
        ∑ v : {v : AssouadVertex k // v j = true},
          (errProb v.1 j + errProb (assouadFlip v.1 j) j) := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ ↦ hpair_bound j v
    rw [div_le_div_iff₀ zero_lt_two hcard_pos, ← hcard_half j]; linarith
  have havg_sum : ∑ j : Fin (k / 2), (1 - tvSup j) / 2 ≤ (∑ v : AssouadVertex k,
      ∑ j : Fin (k / 2), errProb v j) / (Fintype.card (AssouadVertex k) : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_div]; exact Finset.sum_le_sum fun j _ ↦ hsum_j j
  have htvSup_eq : ∀ j : Fin (k / 2), tvSup j ^ 2 ≤ (⨆ v : {v : AssouadVertex k // v j = true},
      (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal) / 2 := fun j ↦ by
    have : Nonempty {v : AssouadVertex k // v j = true} := ⟨⟨fun _ ↦ true, rfl⟩⟩
    have hnonneg : 0 ≤ tvSup j := (Real.sqrt_nonneg _).trans (le_ciSup (Set.Finite.bddAbove
      (Set.finite_range (fun w : {v : AssouadVertex k // v j = true} ↦
        Real.sqrt ((InformationTheory.klDiv (μ (assouadStdSimplex δ hδ w.1))
          (μ (assouadStdSimplex δ hδ (assouadFlip w.1 j)))).toReal / 2)))) ⟨fun _ ↦ true, rfl⟩)
    have hle : tvSup j ≤ Real.sqrt ((⨆ v : {v : AssouadVertex k // v j = true},
        (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
          (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal) / 2) :=
      ciSup_le fun v ↦ Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun w : {v : AssouadVertex k //
          v j = true} ↦ (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ w.1))
            (μ (assouadStdSimplex δ hδ (assouadFlip w.1 j)))).toReal))) v) zero_le_two)
    exact (pow_le_pow_left₀ hnonneg hle 2).trans_eq
      (Real.sq_sqrt (div_nonneg (Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg) zero_le_two))
  have hhalf_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_tv_le : ∑ j : Fin (k / 2), tvSup j ≤ ((k / 2 : ℕ) : ℝ) * Real.sqrt ((1 / (2 *
      ((k / 2 : ℕ) : ℝ))) * ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
        (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
          (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal) := by
    let S := ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
      (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal
    have hcs : (∑ j : Fin (k / 2), tvSup j) ^ 2 ≤ ((k / 2 : ℕ) : ℝ) * ∑ j : Fin (k / 2),
        tvSup j ^ 2 := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k / 2))) (fun _ ↦ (1 : ℝ)) tvSup
    have hsum_tv_sq : ∑ j : Fin (k / 2), tvSup j ^ 2 ≤ S / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun j _ ↦ htvSup_eq j
    have hsq_eq : ((k / 2 : ℕ) : ℝ) * (S / 2) =
        (((k / 2 : ℕ) : ℝ) ^ 2) * ((1 / (2 * ((k / 2 : ℕ) : ℝ))) * S) := by
      field_simp [hhalf_pos.ne']
    exact (Real.le_sqrt_of_sq_le ((hcs.trans (mul_le_mul_of_nonneg_left hsum_tv_sq
      hhalf_pos.le)).trans_eq hsq_eq)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hhalf_pos.le])
  have hleft_eq : ∑ j : Fin (k / 2), (1 - tvSup j) / 2 =
      (((k / 2 : ℕ) : ℝ) / 2) - (∑ j : Fin (k / 2), tvSup j) / 2 := by
    simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; rw [Finset.sum_div]; ring
  have hk8_le : (k : ℝ) / 8 ≤ ((k / 2 : ℕ) : ℝ) / 2 := by
    have hk_real : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
    linarith
  by_cases hnonneg_fac : 0 ≤ 1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
      ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
        (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
          (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal)
  · have hfactor : (((k / 2 : ℕ) : ℝ) / 2) * (1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
        ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
          (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
            (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal)) ≤
        ∑ j : Fin (k / 2), (1 - tvSup j) / 2 := by rw [hleft_eq]; linarith
    exact (mul_le_mul_of_nonneg_right hk8_le hnonneg_fac).trans
      (hfactor.trans (havg_sum.trans hsup_ge_avg))
  · have hsup_nonneg : 0 ≤ ⨆ v : AssouadVertex k, ∑ j : Fin (k / 2), errProb v j :=
      (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg).trans (le_ciSup
        (Set.Finite.bddAbove (Set.finite_range (fun w : AssouadVertex k ↦ ∑ j : Fin (k / 2),
          errProb w j))) (fun _ ↦ true))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnonneg_fac)).trans
      hsup_nonneg

private lemma assouad_one_sub_sqrt_div_half_le_two {k : ℕ} (hk : 2 ≤ k) (S : ℝ) (hS : 0 ≤ S) :
    1 - Real.sqrt ((2 / (k : ℝ)) * S) ≤ 1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) * S) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4k : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
  refine sub_le_sub_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hS)) 1
  rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith

private lemma integrable_sum_assouadTest {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ν]
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) (v : AssouadVertex k) :
    MeasureTheory.Integrable (fun ω ↦ ∑ j : Fin (k / 2),
        (if ((if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
            ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j)
          then (1 : ℝ) else 0)) ν :=
  MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator
      (measurableSet_assouadTest hest j (v j))).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [Set.indicator_apply])

private lemma sum_errProb_eq_integral_sum {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ν]
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) (v : AssouadVertex k) :
    ∑ j : Fin (k / 2), ν.real {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
        ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j} =
      ∫ ω, (∑ j : Fin (k / 2), (if ((if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
        ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j)
        then (1 : ℝ) else 0)) ∂ν := by
  simp_rw [fun j : Fin (k / 2) ↦ show ν.real {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ :
      ℝ) ≤ ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j} =
      ∫ ω, (if ((if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
        ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j)
        then (1 : ℝ) else 0) ∂ν from by
    simpa [Set.indicator_apply] using
      (MeasureTheory.integral_indicator_one (μ := ν)
        (measurableSet_assouadTest hest j (v j))).symm]
  rw [← MeasureTheory.integral_finsetSum Finset.univ]
  intro j _
  exact ((MeasureTheory.integrable_const (1 : ℝ)).indicator
    (measurableSet_assouadTest hest j (v j))).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp [Set.indicator_apply])

private lemma iSup_integral_assouad_kl_pinsker {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) [NeZero k] (loss : Convexity.StdSimplex ℝ≥0 (Fin k) →
      Convexity.StdSimplex ℝ≥0 (Fin k) → ℝ)
    (hnonneg : ∀ q p, 0 ≤ loss q p) (hle2 : ∀ q p, loss q p ≤ 2)
    (hcont : ∀ p, Continuous fun q ↦ loss q p)
    (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hpt : ∀ (v : AssouadVertex k) (q : Convexity.StdSimplex ℝ≥0 (Fin k)),
      c * ∑ j : Fin (k / 2),
        (if ((if (q.weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
              (q.weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j)
          then (1 : ℝ) else 0) ≤ loss q (assouadStdSimplex δ hδ v))
    (hfin : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v)) (μ (assouadStdSimplex δ hδ (assouadFlip v j))) ≠ ⊤)
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    c * ((k : ℝ) / 8) * (1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
      ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true}, (InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v.1)) (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal))
      ≤ ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, loss (est ω) p ∂(μ p) := by
  have hint_loss : ∀ p, MeasureTheory.Integrable (fun ω ↦ loss (est ω) p) (μ p) := fun p ↦
    MeasureTheory.Integrable.of_bound
      (((hcont p).measurable.comp hest).aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnonneg _ _)]; exact hle2 _ _)
  have hbdd_p : BddAbove (Set.range fun p : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
      ∫ ω, loss (est ω) p ∂(μ p)) := by
    refine ⟨2, ?_⟩; rintro _ ⟨p, rfl⟩
    exact (MeasureTheory.integral_mono (hint_loss p) (MeasureTheory.integrable_const 2)
      fun ω ↦ hle2 _ _).trans_eq
      (by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul])
  let errProb : AssouadVertex k → Fin (k / 2) → ℝ := fun v j ↦
    (μ (assouadStdSimplex δ hδ v)).real {ω | (if ((est ω).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) ≤
      ((est ω).weights ⟨j.1, by omega⟩ : ℝ) then true else false) ≠ v j}
  have hv_le : ∀ v : AssouadVertex k, c * ∑ j : Fin (k / 2), errProb v j ≤
      ∫ ω, loss (est ω) (assouadStdSimplex δ hδ v) ∂(μ (assouadStdSimplex δ hδ v)) := fun v ↦ by
    dsimp [errProb]; rw [sum_errProb_eq_integral_sum (μ (assouadStdSimplex δ hδ v)) hest v,
      ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono
      ((integrable_sum_assouadTest (μ (assouadStdSimplex δ hδ v)) hest v).const_mul _)
      (hint_loss _) (fun ω ↦ hpt v (est ω))
  have hsup_v : c * ⨆ v : AssouadVertex k, ∑ j : Fin (k / 2), errProb v j ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, loss (est ω) p ∂(μ p) := by
    rcases eq_or_lt_of_le hc with hzero | hpos
    · rw [← hzero, zero_mul]
      exact (MeasureTheory.integral_nonneg fun ω ↦ hnonneg _ _).trans
        (le_ciSup hbdd_p (uniformStdSimplex k))
    · rw [mul_comm, ← le_div_iff₀ hpos]; refine ciSup_le fun v ↦ ?_
      rw [le_div_iff₀ hpos, mul_comm]; exact (hv_le v).trans (le_ciSup hbdd_p _)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (assouad_core_kl_lower_bound hk μ δ hδ hfin hest) hc).trans
    hsup_v

/-- Tight `1 / (2 * (k / 2))` Pinsker-Assouad $\ell_2^2$ lower bound before relaxing `2 * (k / 2)`
to `k / 2`. -/
theorem iSup_integral_l2SqLoss_ge_assouad_kl_pinsker {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) [NeZero k] (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v)) (μ (assouadStdSimplex δ hδ (assouadFlip v j))) ≠ ⊤)
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    (δ ^ 2 / (4 * (k : ℝ))) *
        (1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
          ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
            (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
              (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal)) ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l2SqLoss (est ω) p ∂(μ p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmain := iSup_integral_assouad_kl_pinsker hk l2SqLoss l2SqLoss_nonneg l2SqLoss_le_two
    continuous_l2SqLoss_left μ δ hδ (2 * δ ^ 2 / (k : ℝ) ^ 2) (by positivity)
    (assouad_pointwise_l2SqLoss_ge δ hδ) hfin hest
  rwa [show (2 * δ ^ 2 / (k : ℝ) ^ 2) * ((k : ℝ) / 8) = δ ^ 2 / (4 * (k : ℝ)) by
    field_simp [hk_pos.ne']; ring] at hmain

/-- Tight `1 / (2 * (k / 2))` Pinsker-Assouad $\ell_1$ lower bound before relaxing `2 * (k / 2)`
to `k / 2`. -/
theorem iSup_integral_l1Loss_ge_assouad_kl_pinsker {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) [NeZero k] (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v)) (μ (assouadStdSimplex δ hδ (assouadFlip v j))) ≠ ⊤)
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    (δ / 4) *
        (1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
          ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
            (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
              (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal)) ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l1Loss (est ω) p ∂(μ p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmain := iSup_integral_assouad_kl_pinsker hk l1Loss l1Loss_nonneg l1Loss_le_two
    continuous_l1Loss_left μ δ hδ (2 * δ / (k : ℝ))
    (div_nonneg (mul_nonneg zero_le_two hδ.1) hk_pos.le)
    (assouad_pointwise_l1Loss_ge δ hδ) hfin hest
  rwa [show (2 * δ / (k : ℝ)) * ((k : ℝ) / 8) = δ / 4 by field_simp [hk_pos.ne']; ring] at hmain

/-- General measure-family Assouad $\ell_2^2$ minimax lower bound (Lemma 7 in KL form for an
arbitrary measurable space `(Ω, mΩ)` and arbitrary family of probability laws `μ p`, valid for all
`2 ≤ k`). -/
theorem iSup_integral_l2SqLoss_ge_assouad_kl {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k)
    (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv
        (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
        (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≠ ⊤)
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    (δ ^ 2 / (4 * (k : ℝ))) *
        (1 - Real.sqrt ((2 / (k : ℝ)) *
          ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
            (InformationTheory.klDiv
              (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v.1))
              (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v.1 j)))).toReal)) ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l2SqLoss (est ω) p ∂(μ p) := by
  have : NeZero k := ⟨by omega⟩
  have hS : 0 ≤ ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
      (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_left (assouad_one_sub_sqrt_div_half_le_two hk _ hS)
    (by positivity)).trans (iSup_integral_l2SqLoss_ge_assouad_kl_pinsker hk μ δ hδ hfin hest)

/-- General measure-family Assouad $\ell_1$ minimax lower bound (Lemma 7 in KL form for an
arbitrary measurable space `(Ω, mΩ)` and arbitrary family of probability laws `μ p`, valid for all
`2 ≤ k`). -/
theorem iSup_integral_l1Loss_ge_assouad_kl {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k)
    (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv
        (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
        (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≠ ⊤)
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    (δ / 4) *
        (1 - Real.sqrt ((2 / (k : ℝ)) *
          ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
            (InformationTheory.klDiv
              (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v.1))
              (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v.1 j)))).toReal)) ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l1Loss (est ω) p ∂(μ p) := by
  have : NeZero k := ⟨by omega⟩
  have hS : 0 ≤ ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
      (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_left (assouad_one_sub_sqrt_div_half_le_two hk _ hS)
    (div_nonneg hδ.1 (by norm_num))).trans
    (iSup_integral_l1Loss_ge_assouad_kl_pinsker hk μ δ hδ hfin hest)

end Papers.arxiv_2501_19273
