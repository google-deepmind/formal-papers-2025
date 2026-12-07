module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.GaussianDimTwoL2Taylor

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2503_02627.PartitionCombinatorics

/-!
# Vanishing of Higher Cumulants in Dimension 2 with Finite Variance (Section 3.2.1)

Formalizes the vanishing of higher diagonal cumulants (`tendsto_diagCumulant_zero_of_L2`) in
dimension $d = 2$ under $\mathbb{E}[\|\xi_0\|^2] < \infty$ from Section 3.2.1
of Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently
perturbed lattices*, `arXiv:2503.02627v1`, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev UnivPart (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))
private noncomputable abbrev cF {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ := starRingEnd ℂ (fourierPaperReal g y)
private lemma norm_cF {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (y) :
    ‖cF g y‖ = ‖fourierPaperReal g y‖ := RCLike.norm_conj _
private noncomputable def partWt (n : ℕ) : ℂ := (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ)

/-! ### Vanishing of Higher Cumulants (`m ≥ 3`) -/

private noncomputable def prodSub {n : ℕ} {T : Finset (Fin n)} (hT : 1 ≤ T.card)
    (h : Fin n → 𝓢(E2, ℝ)) : 𝓢(E2, ℝ) := prodSchwartz hT fun k ↦ h ((T.equivFin.symm k).1)

private lemma prodSub_apply {n : ℕ} {T : Finset (Fin n)} (hT : 1 ≤ T.card)
    (h : Fin n → 𝓢(E2, ℝ)) (u : E2) : prodSub hT h u = ∏ i ∈ T, h i u := by
  dsimp only [prodSub]; rw [prodSchwartz_apply, ← Finset.prod_coe_sort T (fun i ↦ h i u)]
  exact Equiv.prod_comp T.equivFin.symm fun i : ↥T ↦ h i.1 u

private lemma cont_cF (g : 𝓢(E2, ℝ)) : Continuous (cF g) :=
  continuous_conj_fourierPaperReal_schwartz g

private lemma bounded_cF (g : 𝓢(E2, ℝ)) : ∃ M ≥ 0, ∀ y, ‖cF g y‖ ≤ M := by
  rcases bddAbove_norm_conj_fourierPaperReal_schwartz g with ⟨M, hM⟩
  exact ⟨max M 0, le_max_right _ _, fun y ↦ (hM ⟨y, rfl⟩).trans (le_max_left _ _)⟩

private lemma integrable_mul_cF_neg (g K : 𝓢(E2, ℝ)) :
    Integrable (fun y : E2 ↦ cF g y * cF K (-y)) volume := by
  rcases bounded_cF K with ⟨MK, _, hMK⟩
  exact ((integrable_conj_fourierPaperReal_schwartz g).norm.mul_const MK).mono'
    ((cont_cF g).mul ((cont_cF K).comp continuous_neg)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hMK (-y)) (norm_nonneg _)))

private lemma integrable_triple_cF (g₁ g₂ K : 𝓢(E2, ℝ)) :
    Integrable (fun p : E2 × E2 ↦ cF g₁ p.1 * cF g₂ p.2 * cF K (-(p.1 + p.2)))
      (volume.prod volume) := by
  rcases bounded_cF K with ⟨MK, _, hMK⟩
  exact (((integrable_conj_fourierPaperReal_schwartz g₁).mul_prod
    (integrable_conj_fourierPaperReal_schwartz g₂)).norm.mul_const MK).mono'
    ((((cont_cF g₁).comp continuous_fst).mul ((cont_cF g₂).comp continuous_snd)).mul
      ((cont_cF K).comp (continuous_fst.add continuous_snd).neg)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hMK (-(p.1 + p.2))) (norm_nonneg _)))

private lemma integrable_schwartz_charFun_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P) (g : 𝓢(E2, ℝ)) (r : ℝ) :
    Integrable (fun y ↦ cF g y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)) volume ∧
      BddAbove (range fun y ↦ ‖cF g y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)‖) := by
  rcases bounded_cF g with ⟨Mg, hMg0, hMg⟩
  have hbd2 (y) : ‖perturbationCharFun ξ₀ P (r⁻¹ • y) - 1‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith [norm_perturbationCharFun_le ξ₀ P (r⁻¹ • y), norm_one (α := ℂ)])
  refine ⟨((integrable_conj_fourierPaperReal_schwartz g).norm.const_mul 2).mono'
    ((cont_cF g).mul (cont_pertChar_sub_one hξ₀_m r)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [norm_mul, norm_cF, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (hbd2 y) (norm_nonneg _)),
    ⟨Mg * 2, fun _ ⟨y, hy⟩ ↦ hy ▸ (norm_mul _ _).trans_le
      (mul_le_mul (hMg y) (hbd2 y) (norm_nonneg _) hMg0)⟩⟩

private lemma integral_cF_mul_neg (K₁ K₂ : 𝓢(E2, ℝ)) :
    ∫ y : E2, cF K₁ y * cF K₂ (-y) = ((∫ x : E2, K₁ x * K₂ x : ℝ) : ℂ) := by
  have hc := iteratedConv_schwartz_zero (by decide : 1 ≤ 2) ![K₂, K₁]
  rw [iteratedConv_two, MeasureTheory.convolution_mul] at hc
  simpa [Fin.prod_univ_two, mul_comm] using hc

private lemma integral_triple_cF (g₁ g₂ K : 𝓢(E2, ℝ)) :
    ∫ p : E2 × E2, cF g₁ p.1 * cF g₂ p.2 * cF K (-(p.1 + p.2)) ∂(volume.prod volume) =
      ((∫ x : E2, g₁ x * g₂ x * K x : ℝ) : ℂ) := by
  rw [MeasureTheory.integral_prod _ (integrable_triple_cF g₁ g₂ K)]
  let h3 : Fin 3 → 𝓢(E2, ℝ) := ![K, g₂, g₁]
  have hcoll := iteratedConv_pair_schwartz_zero_of_three_le (d := 2) (n := 3) (by decide : 3 ≤ 3)
    (by decide : (2 : Fin 3) ≠ 1) h3 (G₁ := cF g₁) (G₂ := cF g₂)
    (integrable_conj_fourierPaperReal_schwartz g₁) (bddAbove_norm_conj_fourierPaperReal_schwartz g₁)
    (integrable_conj_fourierPaperReal_schwartz g₂) (bddAbove_norm_conj_fourierPaperReal_schwartz g₂)
  rw [show (fun i y ↦ if i = (2 : Fin 3) then cF g₁ y else if i = (1 : Fin 3) then cF g₂ y else
        cF (h3 i) y) = fun i y ↦ cF (h3 i) y from funext fun i ↦ by fin_cases i <;> rfl,
    show (fun u ↦ ∏ i ∈ (Finset.univ.erase (2 : Fin 3)).erase 1, h3 i u) = ⇑K from funext fun u ↦ by
      rw [show ((Finset.univ : Finset (Fin 3)).erase 2).erase 1 = {0} by decide]; simp [h3],
    iteratedConv_schwartz_zero (by decide : 1 ≤ 3) h3] at hcoll
  simpa [h3, Fin.prod_univ_three, mul_assoc, mul_comm, mul_left_comm] using hcoll.symm

private lemma integral_pairSum_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : Fin 2 → Fin 2 → ℂ) (K : Fin 2 → Fin 2 → α → ℂ) (hK : ∀ a b, Integrable (K a b) μ) :
    ∫ z, (∑ a : Fin 2, ∑ b : Fin 2, c a b * K a b z) ∂μ =
      pairSum c (fun a b ↦ ∫ z, K a b z ∂μ) := by
  rw [pairSum_def,
    integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ (hK _ _).const_mul _]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_finsetSum _ fun _ _ ↦ (hK a _).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma tendsto_iteratedConv_subset_three_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L1 : Integrable (fun ω ↦ ‖ξ₀ ω‖) P)
    (h : Fin n → 𝓢(E2, ℝ)) {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * iteratedConv n (fun i y ↦ cF (h i) y *
        if i ∈ S then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0) atTop (𝓝 0) := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let C₁ : ℝ := 2 * Real.pi * ∫ ω, ‖ξ₀ ω‖ ∂P
  choose M₀ _ hM₀ using exists_pow_mul_norm_fourierPaperReal_schwartz_le (h j₀) 1
  let K_prod : ℝ := ∏ i ∈ Finset.univ.erase j₀, if i ∈ S then
    C₁ * ∫ y, ‖y‖ ^ 1 * ‖fourierPaperReal (h i) y‖ else ∫ y, ‖fourierPaperReal (h i) y‖
  refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
    (by simpa using tendsto_inv_atTop_zero.const_mul (C₁ * M₀ * K_prod))
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let F : Fin n → E2 → ℂ := fun i y ↦
    cF (h i) y * if i ∈ S then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1
  have hle (i : Fin n) (y : E2) (hi : i ∈ S) :
      ‖F i y‖ ≤ (C₁ / r) * (‖y‖ ^ 1 * ‖fourierPaperReal (h i) y‖) := by
    dsimp only [F]; simp only [hi, ↓reduceIte, norm_mul, norm_cF, pow_one]
    exact (mul_le_mul_of_nonneg_left (perturbationCharFun_sub_one_norm_le hξ₀_m hξ₀_L1 hr y)
      (norm_nonneg _)).trans_eq (by ring)
  have hF_int (i : Fin n) : Integrable (F i) volume := by
    by_cases hi : i ∈ S
    · exact ((integrable_pow_mul_norm_fourierPaperReal_schwartz (h i) 1).const_mul (C₁ / r)).mono'
        (((cont_cF (h i)).mul (cont_pertChar_sub_one hξ₀_m r)).aestronglyMeasurable.congr
          (Eventually.of_forall fun y ↦ by dsimp only [F]; simp only [hi, ↓reduceIte]; rfl))
        (Eventually.of_forall fun y ↦ hle i y hi)
    · exact (integrable_conj_fourierPaperReal_schwartz (h i)).congr
        (Eventually.of_forall fun y ↦ by dsimp only [F]; simp only [hi, ↓reduceIte, mul_one])
  have hyoung := norm_iteratedConv_le_sup_mul_prod_integral (by omega : 1 ≤ n) j₀ hF_int
    (by positivity : 0 ≤ C₁ * M₀ / r) (fun y ↦ (hle j₀ y hj₀).trans
      ((mul_le_mul_of_nonneg_left (hM₀ y) (by positivity)).trans_eq (by ring))) 0
  have hprod_le : (∏ i ∈ Finset.univ.erase j₀, ∫ y, ‖F i y‖) ≤ (r⁻¹) ^ (S.card - 1) * K_prod := by
    rw [show (r⁻¹) ^ (S.card - 1) * K_prod = ∏ i ∈ Finset.univ.erase j₀,
        (if i ∈ S then r⁻¹ else 1) * (if i ∈ S then
          C₁ * ∫ y, ‖y‖ ^ 1 * ‖fourierPaperReal (h i) y‖
          else ∫ y, ‖fourierPaperReal (h i) y‖) from by
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, show (Finset.univ.erase j₀).filter (· ∈ S) = S.erase j₀ by
          ext i; simp [Finset.mem_erase, and_comm], Finset.card_erase_of_mem hj₀]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · have hm := integral_mono (hF_int i).norm
        ((integrable_pow_mul_norm_fourierPaperReal_schwartz (h i) 1).const_mul (r⁻¹ * C₁))
        fun y ↦ (hle i y hi).trans_eq (by ring)
      rw [integral_const_mul] at hm; simp only [hi, ↓reduceIte]; exact hm.trans_eq (by ring)
    · simp only [hi, ↓reduceIte, one_mul, F, mul_one, norm_cF, le_rfl]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hpow : (r⁻¹) ^ (S.card - 2) ≤ r⁻¹ := (pow_le_pow_of_le_one (inv_nonneg.mpr hr.le)
    (inv_le_one_of_one_le₀ hr1) (by omega : 1 ≤ S.card - 2)).trans_eq (pow_one _)
  have hexp : r ^ 2 * (C₁ * M₀ / r * ((r⁻¹) ^ (S.card - 1) * K_prod)) =
      (C₁ * M₀ * K_prod) * (r⁻¹) ^ (S.card - 2) := by
    rw [show S.card - 1 = (S.card - 2) + 1 by omega, pow_succ' (r⁻¹) (S.card - 2),
      show r ^ 2 * (C₁ * M₀ / r * (r⁻¹ * (r⁻¹) ^ (S.card - 2) * K_prod)) =
        C₁ * M₀ * K_prod * (r⁻¹) ^ (S.card - 2) * (r * r⁻¹) ^ 2 by ring,
      mul_inv_cancel₀ hr.ne', one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_left (hyoung.trans (mul_le_mul_of_nonneg_left hprod_le
    (by positivity))) (sq_nonneg r)).trans
    (hexp.le.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))

private lemma tendsto_iteratedConv_singleton {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P)
    (h : Fin n → 𝓢(E2, ℝ)) (hlin_zero : ∀ a : Fin 2, ∫ x : E2, dfCoord (h j) a x *
      ∏ i ∈ Finset.univ.erase j, h i x = 0) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * iteratedConv n (fun i y ↦
        cF (h i) y * if i = j then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0) atTop
      (𝓝 (pairSum (fun a b ↦ quadC P ξ₀ a b / (2 * Real.pi * Complex.I) ^ 2)
        (fun a b ↦ ((∫ x : E2, dfCoord (dfCoord (h j) b) a x *
          ∏ i ∈ Finset.univ.erase j, h i x : ℝ) : ℂ)))) := by
  have hKj : 1 ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  let K := prodSub hKj h
  have hK_eq : (fun u ↦ ∏ i ∈ Finset.univ.erase j, h i u) = (K : E2 → ℝ) :=
    funext fun u ↦ (prodSub_apply hKj h u).symm
  rcases bounded_cF K with ⟨MK, _, hMK⟩
  have hK_cont := (cont_cF K).comp continuous_neg
  have hlin0_int : Integrable (fun y : E2 ↦ linT P ξ₀ y * cF (h j) y * cF K (-y)) volume ∧
      ∫ y : E2, linT P ξ₀ y * cF (h j) y * cF K (-y) = 0 := by
    have hya (a : Fin 2) : Integrable (fun y ↦ (y a : ℂ) * cF (h j) y * cF K (-y)) volume := by
      simp_rw [coord_mul_cF_eq (h j) a, mul_assoc]; exact (integrable_mul_cF_neg _ K).const_mul _
    rw [show (fun y : E2 ↦ linT P ξ₀ y * cF (h j) y * cF K (-y)) = fun y ↦
        ∑ a : Fin 2, linC P ξ₀ a * ((y a : ℂ) * cF (h j) y * cF K (-y)) from funext fun y ↦ by
      rw [linT_def, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine ⟨integrable_finsetSum _ fun a _ ↦ (hya a).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun a _ ↦ (hya a).const_mul _]
    exact Finset.sum_eq_zero fun a _ ↦ by
      simp_rw [integral_const_mul, coord_mul_cF_eq (h j) a, mul_assoc, integral_const_mul,
        integral_cF_mul_neg, ← hK_eq, hlin_zero a, Complex.ofReal_zero, mul_zero]
  let F_r : ℝ → E2 → ℂ := fun r y ↦ ((r : ℂ) ^ 2 * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1) -
      (r : ℂ) * linT P ξ₀ y) * cF (h j) y * cF K (-y)
  have heq_r (r : ℝ) : (r : ℂ) ^ 2 * iteratedConv n (fun i y ↦
        cF (h i) y * if i = j then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0 =
      ∫ y : E2, F_r r y := by
    let G := fun y ↦ cF (h j) y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)
    rcases integrable_schwartz_charFun_sub_one hξ₀_m (h j) r with ⟨hG_int, hG_bdd⟩
    rw [show (fun i y ↦ cF (h i) y * if i = j then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) =
        fun i y ↦ if i = j then G y else cF (h i) y from funext fun i ↦ funext fun y ↦ by
          split_ifs <;> simp_all [G],
      iteratedConv_singleton_schwartz_zero hn j h hG_int hG_bdd, hK_eq]
    have hGK_int : Integrable (fun y ↦ G y * cF K (-y)) volume := (hG_int.norm.mul_const MK).mono'
      (hG_int.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable) (Eventually.of_forall fun y ↦
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hMK (-y)) (norm_nonneg _)))
    rw [← integral_const_mul, ← sub_zero (∫ y, (r : ℂ) ^ 2 * (G y * _))]
    conv_lhs => rhs; rw [← mul_zero (r : ℂ), ← hlin0_int.2, ← integral_const_mul]
    rw [← integral_sub (hGK_int.const_mul _) (hlin0_int.1.const_mul (r : ℂ))]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [F_r, G]; ring)
  have hlim_int : ∫ y : E2, quadT P ξ₀ y * cF (h j) y * cF K (-y) =
      pairSum (fun a b ↦ quadC P ξ₀ a b / (2 * Real.pi * Complex.I) ^ 2)
        (fun a b ↦ ((∫ x : E2, dfCoord (dfCoord (h j) b) a x *
          ∏ i ∈ Finset.univ.erase j, h i x : ℝ) : ℂ)) := by
    rw [show (fun y : E2 ↦ quadT P ξ₀ y * cF (h j) y * cF K (-y)) = fun y ↦ ∑ a : Fin 2,
        ∑ b : Fin 2, (quadC P ξ₀ a b / (2 * Real.pi * Complex.I) ^ 2) *
          (cF (dfCoord (dfCoord (h j) b) a) y * cF K (-y)) from funext fun y ↦ by
      rw [quadT_def]; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by
          rw [mul_assoc (quadC P ξ₀ a b * (y a : ℂ)) (y b : ℂ) (cF (h j) y),
            coord_mul_cF_eq (h j) b y, mul_assoc (quadC P ξ₀ a b), mul_left_comm (y a : ℂ),
            coord_mul_cF_eq _ a y, div_eq_mul_inv]; ring,
      integral_pairSum_kernel _ _ fun _ _ ↦ integrable_mul_cF_neg _ K]
    simp_rw [integral_cF_mul_neg, ← hK_eq]
  have hlin_cont : Continuous (linT P ξ₀) := by
    rw [show linT P ξ₀ = fun y : E2 ↦ ∑ a : Fin 2, linC P ξ₀ a * (y a : ℂ) from
      funext (linT_def P ξ₀)]
    fun_prop
  rw [← hlim_int]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ (2 * Real.pi ^ 2 * ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * MK * (‖y‖ ^ 2 * ‖fourierPaperReal (h j) y‖))
    (Eventually.of_forall fun r ↦ ((((continuous_const.mul
      (cont_pertChar_sub_one hξ₀_m r)).sub (continuous_const.mul hlin_cont)).mul
      (cont_cF (h j))).mul hK_cont).aestronglyMeasurable)
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall fun y ↦ by
      change ‖F_r r y‖ ≤ _; dsimp only [F_r]; rw [norm_mul, norm_mul, norm_cF]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right
        (perturbationCharFun_taylor1_norm_le hξ₀_m hξ₀_L2 hr y) (norm_nonneg _)) (hMK (-y))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    ((integrable_pow_mul_norm_fourierPaperReal_schwartz (h j) 2).const_mul _)
    (Eventually.of_forall fun y ↦ ((perturbationCharFun_taylor2_tendsto hξ₀_m hξ₀_L2 y).mul_const
      _).mul_const _)).congr fun r ↦ (heq_r r).symm

private lemma sum_equivFin_parts {m : ℕ} (Q : UnivPart m) {M : Type*} [AddCommMonoid M]
    (g : Finset (Fin m) → M) : (∑ i : Fin Q.parts.card, g (Q.parts.equivFin.symm i).1) =
      ∑ B ∈ Q.parts, g B := by
  rw [Equiv.sum_comp Q.parts.equivFin.symm fun b : ↥Q.parts ↦ g b.1, Finset.sum_coe_sort]

private lemma tendsto_iteratedConv_pair {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P)
    (h : Fin n → 𝓢(E2, ℝ)) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * iteratedConv n (fun i y ↦
        cF (h i) y * if i = j₁ ∨ i = j₂ then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0)
      atTop (𝓝 (pairSum (fun a b ↦ linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2)
        (fun a b ↦ ((∫ x : E2, dfCoord (h j₁) a x * dfCoord (h j₂) b x *
          ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i x : ℝ) : ℂ)))) := by
  have hξ₀_L1 := integrable_norm_of_integrable_sq hξ₀_m hξ₀_L2
  let C₁ : ℝ := 2 * Real.pi * ∫ ω, ‖ξ₀ ω‖ ∂P; let C₂ : ℝ := 2 * Real.pi ^ 2 * ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P
  let L_r : ℝ → E2 → ℂ := fun r y ↦ (r : ℂ) * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)
  have hL_bd {r : ℝ} (hr : 0 < r) (y : E2) : ‖L_r r y‖ ≤ C₁ * ‖y‖ := by
    dsimp only [L_r]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (perturbationCharFun_sub_one_norm_le hξ₀_m hξ₀_L1 hr y)
      hr.le).trans_eq (by dsimp only [C₁]; field_simp [hr.ne'])
  have hL_lim (y : E2) : Tendsto (fun r : ℝ ↦ L_r r y) atTop (𝓝 (linT P ξ₀ y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' (a := fun r : ℝ ↦ C₂ * ‖y‖ ^ 2 / r)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
        rw [norm_norm, show L_r r y - linT P ξ₀ y = (r : ℂ)⁻¹ * ((r : ℂ) ^ 2 *
            (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1) - (r : ℂ) * linT P ξ₀ y) from by
            dsimp only [L_r]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne'],
          norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right
          (perturbationCharFun_taylor1_norm_le hξ₀_m hξ₀_L2 hr y) hr.le)
      (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (C₂ * ‖y‖ ^ 2)))
  have hlin_mul_eq (y₁ y₂ : E2) : (linT P ξ₀ y₁ * cF (h j₁) y₁) * (linT P ξ₀ y₂ * cF (h j₂) y₂) =
      ∑ a : Fin 2, ∑ b : Fin 2, (linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2) *
        (cF (dfCoord (h j₁) a) y₁ * cF (dfCoord (h j₂) b) y₂) := by
    have hf (k : Fin n) (y : E2) : linT P ξ₀ y * cF (h k) y = ∑ a : Fin 2,
        (linC P ξ₀ a / (2 * Real.pi * Complex.I)) * cF (dfCoord (h k) a) y := by
      rw [linT_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [mul_assoc, coord_mul_cF_eq (h k) a y, div_eq_mul_inv]; ring
    rw [hf j₁ y₁, hf j₂ y₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let dom : Fin n → E2 → ℝ := fun j y ↦ C₁ * (‖y‖ ^ 1 * ‖fourierPaperReal (h j) y‖)
  have hb {r : ℝ} (hr : 0 < r) (j : Fin n) (y : E2) : ‖L_r r y * cF (h j) y‖ ≤ dom j y := by
    rw [norm_mul, norm_cF]; dsimp only [dom]; rw [pow_one]
    exact (mul_le_mul_of_nonneg_right (hL_bd hr y) (norm_nonneg _)).trans_eq (by ring)
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rcases bounded_cF (h j₂) with ⟨M₂, _, hM₂⟩
    have heq_r (r : ℝ) : (r : ℂ) ^ 2 * iteratedConv 2 (fun i y ↦
          cF (h i) y * if i = j₁ ∨ i = j₂ then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0 =
        ∫ y : E2, (L_r r y * cF (h j₁) y) * (L_r r (-y) * cF (h j₂) (-y)) := by
      let G₁ := fun y ↦ cF (h j₁) y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)
      let G₂ := fun y ↦ cF (h j₂) y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)
      rw [show (fun i y ↦ cF (h i) y * if i = j₁ ∨ i = j₂ then
          perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) =
          fun i y ↦ if i = j₁ then G₁ y else if i = j₂ then G₂ y else 0 from funext fun i ↦
          funext fun y ↦ by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [G₁, G₂],
        iteratedConv_pair_two_zero hj (fun _ _ ↦ 0), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [G₁, G₂, L_r]; ring)
    have hlim_eq : ∫ y : E2, (linT P ξ₀ y * cF (h j₁) y) * (linT P ξ₀ (-y) * cF (h j₂) (-y)) =
        pairSum (fun a b ↦ linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2)
          (fun a b ↦ ((∫ x : E2, dfCoord (h j₁) a x * dfCoord (h j₂) b x *
            ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i x : ℝ) : ℂ)) := by
      have her : (Finset.univ.erase j₁).erase j₂ = ∅ := by
        ext i; fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      simp_rw [hlin_mul_eq _ (-_), integral_pairSum_kernel _ _ fun _ _ ↦ integrable_mul_cF_neg _ _,
        integral_cF_mul_neg, her, Finset.prod_empty, mul_one]
    rw [← hlim_eq]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (C₁ ^ 2 * M₂) * (‖y‖ ^ 2 * ‖fourierPaperReal (h j₁) y‖))
      (Eventually.of_forall fun r ↦ (((continuous_const.mul (cont_pertChar_sub_one hξ₀_m r)).mul
        (cont_cF (h j₁))).mul (((continuous_const.mul (cont_pertChar_sub_one hξ₀_m r)).comp
        continuous_neg).mul ((cont_cF (h j₂)).comp continuous_neg))).aestronglyMeasurable)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall fun y ↦ by
        have h2 : ‖L_r r (-y) * cF (h j₂) (-y)‖ ≤ C₁ * M₂ * ‖y‖ := by
          rw [norm_mul]; exact (mul_le_mul ((hL_bd hr (-y)).trans_eq (by rw [norm_neg])) (hM₂ (-y))
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact ((norm_mul _ _).trans_le (mul_le_mul (hb hr j₁ y) h2 (norm_nonneg _)
          (by dsimp only [dom]; positivity))).trans_eq (by dsimp only [dom]; ring))
      ((integrable_pow_mul_norm_fourierPaperReal_schwartz (h j₁) 2).const_mul _)
      (Eventually.of_forall fun y ↦ ((hL_lim y).mul_const _).mul ((hL_lim (-y)).mul_const _))
      ).congr fun r ↦ (heq_r r).symm
  · let T : Finset (Fin n) := (Finset.univ.erase j₁).erase j₂
    have hT_card : 1 ≤ T.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]; omega
    let K_prod : 𝓢(E2, ℝ) := prodSub hT_card h
    have hK_eq : (fun u ↦ ∏ i ∈ T, h i u) = (K_prod : E2 → ℝ) :=
      funext fun u ↦ (prodSub_apply hT_card h u).symm
    rcases bounded_cF K_prod with ⟨MK, _, hMK⟩
    have hdom_prod : Integrable (fun p : E2 × E2 ↦ MK * (dom j₁ p.1 * dom j₂ p.2))
        (volume.prod volume) :=
      (((integrable_pow_mul_norm_fourierPaperReal_schwartz (h j₁) 1).const_mul C₁).mul_prod
        ((integrable_pow_mul_norm_fourierPaperReal_schwartz (h j₂) 1).const_mul C₁)).const_mul MK
    let F_r : ℝ → E2 × E2 → ℂ := fun r p ↦
      (L_r r p.1 * cF (h j₁) p.1) * (L_r r p.2 * cF (h j₂) p.2) * cF K_prod (-(p.1 + p.2))
    have hF_meas (r : ℝ) : AEStronglyMeasurable (F_r r) (volume.prod volume) :=
      (((((continuous_const.mul (cont_pertChar_sub_one hξ₀_m r)).comp continuous_fst).mul
        ((cont_cF (h j₁)).comp continuous_fst)).mul (((continuous_const.mul
        (cont_pertChar_sub_one hξ₀_m r)).comp continuous_snd).mul ((cont_cF (h j₂)).comp
        continuous_snd))).mul ((cont_cF K_prod).comp (continuous_fst.add
        continuous_snd).neg)).aestronglyMeasurable
    have hF_bd {r : ℝ} (hr : 0 < r) (p : E2 × E2) : ‖F_r r p‖ ≤ MK * (dom j₁ p.1 * dom j₂ p.2) := by
      dsimp only [F_r]; rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul (hb hr j₁ p.1) (hb hr j₂ p.2) (by positivity)
          (by dsimp only [dom]; positivity)) (hMK (-(p.1 + p.2))) (norm_nonneg _)
        (by dsimp only [dom]; positivity)).trans_eq (mul_comm _ MK)
    have heq_r {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ 2 * iteratedConv n (fun i y ↦
          cF (h i) y * if i = j₁ ∨ i = j₂ then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0 =
        ∫ p, F_r r p ∂(volume.prod volume) := by
      let G₁ := fun y ↦ cF (h j₁) y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)
      let G₂ := fun y ↦ cF (h j₂) y * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1)
      rcases integrable_schwartz_charFun_sub_one hξ₀_m (h j₁) r with ⟨hG1_i, hG1_b⟩
      rcases integrable_schwartz_charFun_sub_one hξ₀_m (h j₂) r with ⟨hG2_i, hG2_b⟩
      rw [show (fun i y ↦ cF (h i) y * if i = j₁ ∨ i = j₂ then
          perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) =
          fun i y ↦ if i = j₁ then G₁ y else if i = j₂ then G₂ y else cF (h i) y from funext fun i ↦
          funext fun y ↦ by split_ifs <;> simp_all [G₁, G₂],
        iteratedConv_pair_schwartz_zero_of_three_le hn3 hj h hG1_i hG1_b hG2_i hG2_b, hK_eq,
        MeasureTheory.integral_prod (F_r r)
          (hdom_prod.mono' (hF_meas r) (Eventually.of_forall (hF_bd hr))), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y₁ ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y₂ ↦ by dsimp only [F_r, G₁, G₂, L_r]; ring)
    have hlim_eq : ∫ p : E2 × E2, (linT P ξ₀ p.1 * cF (h j₁) p.1) *
          (linT P ξ₀ p.2 * cF (h j₂) p.2) * cF K_prod (-(p.1 + p.2)) ∂(volume.prod volume) =
        pairSum (fun a b ↦ linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2)
          (fun a b ↦ ((∫ x : E2, dfCoord (h j₁) a x * dfCoord (h j₂) b x *
            ∏ i ∈ T, h i x : ℝ) : ℂ)) := by
      simp_rw [show ∀ p : E2 × E2, (linT P ξ₀ p.1 * cF (h j₁) p.1) *
          (linT P ξ₀ p.2 * cF (h j₂) p.2) * cF K_prod (-(p.1 + p.2)) = ∑ a : Fin 2, ∑ b : Fin 2,
          (linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2) * (cF (dfCoord (h j₁) a)
          p.1 * cF (dfCoord (h j₂) b) p.2 * cF K_prod (-(p.1 + p.2))) from fun p ↦ by
        rw [hlin_mul_eq p.1 p.2, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_pairSum_kernel _ _ fun _ _ ↦ integrable_triple_cF _ _ K_prod, integral_triple_cF,
        ← hK_eq]
    rw [← hlim_eq]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun p : E2 × E2 ↦ MK * (dom j₁ p.1 * dom j₂ p.2)) (Eventually.of_forall hF_meas)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall (hF_bd hr)) hdom_prod
      (Eventually.of_forall fun p ↦ (((hL_lim p.1).mul_const _).mul
        ((hL_lim p.2).mul_const _)).mul_const _)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ (heq_r hr).symm)

private lemma two_mul_sum_powersetCard_two {α : Type*} (s : Finset α) (w : α → ℂ) :
    2 * ∑ S ∈ s.powersetCard 2, ∏ j ∈ S, w j = (∑ a ∈ s, w a) ^ 2 - ∑ a ∈ s, w a ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | insert a s ha ih =>
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) :=
      Finset.disjoint_left.mpr fun _ hS hI ↦ let ⟨_, _, hEq⟩ := Finset.mem_image.mp hI
        ha ((Finset.mem_powersetCard.mp hS).1 (hEq ▸ Finset.mem_insert_self a _))
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset α)) := fun t₁ h₁ t₂ h₂ h ↦ by
      have ha₁ : a ∉ t₁ := fun ht ↦ ha ((Finset.mem_powersetCard.mp h₁).1 ht)
      have ha₂ : a ∉ t₂ := fun ht ↦ ha ((Finset.mem_powersetCard.mp h₂).1 ht)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (Finset.erase · a) h
    have hprod : ∑ T ∈ (s.powersetCard 1).image (insert a), ∏ j ∈ T, w j = w a * ∑ x ∈ s, w x := by
      rw [Finset.sum_image hinj, Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp [Finset.notMem_singleton.mpr (ne_of_mem_of_not_mem hx ha).symm]
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, hprod, mul_add, ih,
      Finset.sum_insert ha, Finset.sum_insert ha]; ring

private lemma sum_erase_mul_eq {α : Type*} [DecidableEq α] (s : Finset α) (u : α → ℂ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, u a * u b = (∑ a ∈ s, u a) ^ 2 - ∑ a ∈ s, u a ^ 2 := by
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [← Finset.mul_sum, Finset.sum_erase_eq_sub ha]]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma sum_Icc_mul_const (m : ℕ) (w : ℕ → ℂ) (c : ℂ) :
    ∑ n ∈ Finset.Icc 1 m, partWt n * (w n * c) = c * ∑ n ∈ Finset.Icc 1 m, partWt n * w n := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_pow_mul_schwartz (f g : 𝓢(E2, ℝ)) (k : ℕ) :
    Integrable (fun x ↦ f x ^ k * g x) volume := by
  rcases k with _ | k
  · simpa using g.integrable
  · exact (mulSchwartz (powSchwartz f (k + 1) (by omega)) g).integrable.congr
      (Eventually.of_forall fun _ ↦ by simp [mulSchwartz_apply, powSchwartz_apply])

private noncomputable def partPowSchwartzLocal {d m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : UnivPart m) (i : Fin Q.parts.card) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  powSchwartz f (Q.parts.equivFin.symm i).1.card
    (Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm i).2))

private lemma finpartition_card_one_univ {m : ℕ} (hm : 1 ≤ m) :
    (⊤ : UnivPart m).parts = {Finset.univ} ∧
      (Finset.univ : Finset (UnivPart m)).filter (fun Q ↦ Q.parts.card = 1) = {⊤} := by
  have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have htop : (⊤ : UnivPart m).parts = {Finset.univ} :=
    (Finset.subset_singleton_iff.mp (Finpartition.parts_top_subset _)).resolve_left
      fun h ↦ absurd ((⊤ : UnivPart m).parts_nonempty hne) (by simp [h])
  refine ⟨htop, Finset.ext fun Q ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h1 ↦ ?_, fun hQ ↦ hQ ▸ by rw [htop, Finset.card_singleton]⟩
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
  have hsum := Q.sum_card_parts; rw [hB, Finset.sum_singleton] at hsum
  ext S; rw [hB, Finset.eq_univ_of_card B (by simpa using hsum), htop]

private lemma integral_dfCoord_sq_pow_mul_eq (f : 𝓢(E2, ℝ)) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hm : 3 ≤ m) (a b : Fin 2) :
    ∫ x : E2, dfCoord (dfCoord (powSchwartz f k hk) b) a x * f x ^ (m - k) =
      (k : ℝ) * ((∫ x, f x ^ (m - 1) * dfCoord (dfCoord f b) a x) -
          (∫ x, f x ^ (m - 2) * dfCoord f a x * dfCoord f b x)) +
        (k : ℝ) ^ 2 * ∫ x, f x ^ (m - 2) * dfCoord f a x * dfCoord f b x := by
  have h2 : Integrable (fun x ↦ f x ^ (m - 2) * dfCoord f a x * dfCoord f b x) volume :=
    (integrable_pow_mul_schwartz f (mulSchwartz (dfCoord f a) (dfCoord f b)) (m - 2)).congr
      (Eventually.of_forall fun _ ↦ by simp [mulSchwartz_apply, mul_assoc])
  rw [show (fun x ↦ dfCoord (dfCoord (powSchwartz f k hk) b) a x * f x ^ (m - k)) =
      fun x ↦ (k : ℝ) * (f x ^ (m - 1) * dfCoord (dfCoord f b) a x) +
        ((k : ℝ) ^ 2 - (k : ℝ)) * (f x ^ (m - 2) * dfCoord f a x * dfCoord f b x) from
      funext (dfCoord_sq_pow_mul f hk hkm hm a b),
    integral_add ((integrable_pow_mul_schwartz f (dfCoord (dfCoord f b) a) (m - 1)).const_mul _)
      (h2.const_mul _), integral_const_mul, integral_const_mul]; ring

private noncomputable def qPartLocal {m : ℕ} (f : 𝓢(E2, ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (ξ₀ : Ω → E2) (P : Measure Ω) (Q : UnivPart m) (r : ℝ) : ℂ :=
  iteratedConv Q.parts.card (fun i y ↦
    starRingEnd ℂ (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
    perturbationCharFun ξ₀ P y) 0

private noncomputable def limValLocal {m : ℕ} (f : 𝓢(E2, ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (ξ₀ : Ω → E2) (P : Measure Ω) (Q : UnivPart m) : ℂ :=
  let q₁ := fun a b ↦ ((∫ x : E2, f x ^ (m - 1) * dfCoord (dfCoord f b) a x : ℝ) : ℂ)
  let q₂ := fun a b ↦ ((∫ x : E2, f x ^ (m - 2) * dfCoord f a x * dfCoord f b x : ℝ) : ℂ)
  let c₁ := fun a b ↦ quadC P ξ₀ a b / (2 * Real.pi * Complex.I) ^ 2
  let c₂ := fun a b ↦ linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2
  ((m : ℂ) * pairSum c₁ (fun a b ↦ q₁ a b - q₂ a b) +
      (∑ B ∈ Q.parts, (B.card : ℂ) ^ 2) * pairSum c₁ q₂) +
    ((∑ B₁ ∈ Q.parts, ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℂ) * (B₂.card : ℂ)) / 2) *
      pairSum c₂ q₂

private lemma tendsto_qPartLocal_sub_of_L2 (f : 𝓢(E2, ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P)
    (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P) {m : ℕ} (hm : 3 ≤ m) {Q : UnivPart m}
    (hQ2 : 2 ≤ Q.parts.card) :
    Tendsto (fun r : ℝ ↦ qPartLocal f ξ₀ P Q r - (r : ℂ) ^ 2 * ((∫ x : E2, f x ^ m : ℝ) : ℂ))
      atTop (𝓝 (limValLocal f ξ₀ P Q)) := by
  have hξ₀_L1 := integrable_norm_of_integrable_sq hξ₀_m hξ₀_L2
  let h := partPowSchwartzLocal f Q; let pow_fm : 𝓢(E2, ℝ) := powSchwartz f m (by omega)
  have hsum_all : ∑ i : Fin Q.parts.card, (Q.parts.equivFin.symm i).1.card = m := by
    rw [sum_equivFin_parts Q Finset.card, Q.sum_card_parts]; simp
  let U := (Finset.univ : Finset (Fin Q.parts.card)).powerset.filter Finset.Nonempty
  let subTerm (S : Finset (Fin Q.parts.card)) (r : ℝ) : ℂ := (r : ℂ) ^ 2 *
    iteratedConv Q.parts.card
      (fun i y ↦ cF (h i) y * if i ∈ S then perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 else 1) 0
  have heq_Q {r : ℝ} (hr : 0 < r) :
      qPartLocal f ξ₀ P Q r - (r : ℂ) ^ 2 * ((∫ x, f x ^ m : ℝ) : ℂ) = ∑ S ∈ U, subTerm S r := by
    have hq : qPartLocal f ξ₀ P Q r = iteratedConv Q.parts.card
        (fun i y ↦ cF (dilateSchwartz (h i) hr.ne') y * perturbationCharFun ξ₀ P y) 0 := by
      dsimp only [qPartLocal]; congr 1; ext i y; congr 2; congr 1; ext z
      dsimp only [h]; rw [dilateSchwartz_apply, partPowSchwartzLocal, powSchwartz_apply]
    rw [hq, iteratedConv_schwartz_mul_sub_one_expand (by omega : 1 ≤ Q.parts.card) hr h
      (continuous_perturbationCharFun P hξ₀_m).aestronglyMeasurable
      ⟨1, by rintro _ ⟨y, rfl⟩; exact norm_perturbationCharFun_le ξ₀ P y⟩,
      show (fun x ↦ ∏ i : Fin Q.parts.card, h i x) = fun x ↦ f x ^ m from funext fun x ↦ by
        simp_rw [h, partPowSchwartzLocal, powSchwartz_apply, Finset.prod_pow_eq_pow_sum, hsum_all],
      mul_add, add_sub_cancel_left, Finset.mul_sum]
  let w : Fin Q.parts.card → ℂ := fun j ↦ ((Q.parts.equivFin.symm j).1.card : ℂ)
  have hw_sum := sum_equivFin_parts Q (fun B ↦ (B.card : ℂ))
  have hw_sq_sum := sum_equivFin_parts Q (fun B ↦ (B.card : ℂ) ^ 2)
  let q₁ := fun a b ↦ ((∫ x : E2, f x ^ (m - 1) * dfCoord (dfCoord f b) a x : ℝ) : ℂ)
  let q₂ := fun a b ↦ ((∫ x : E2, f x ^ (m - 2) * dfCoord f a x * dfCoord f b x : ℝ) : ℂ)
  let c₁ := fun a b ↦ quadC P ξ₀ a b / (2 * Real.pi * Complex.I) ^ 2
  let c₂ := fun a b ↦ linC P ξ₀ a * linC P ξ₀ b / (2 * Real.pi * Complex.I) ^ 2
  let L_sing := pairSum c₁ (fun a b ↦ q₁ a b - q₂ a b)
  let L_sq := pairSum c₁ q₂; let L_pair := pairSum c₂ q₂
  have h1_lim : Tendsto (fun r : ℝ ↦ ∑ S ∈ U.filter (·.card = 1), subTerm S r) atTop
      (𝓝 ((m : ℂ) * L_sing + (∑ B ∈ Q.parts, (B.card : ℂ) ^ 2) * L_sq)) := by
    rw [show U.filter (·.card = 1) = Finset.univ.powersetCard 1 from by
        ext S; simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨(·.2), fun h1 ↦ ⟨Finset.card_pos.mp (by omega), h1⟩⟩,
      ← show (∑ S ∈ Finset.univ.powersetCard 1,
            ((∑ j ∈ S, w j) * L_sing + (∑ j ∈ S, w j ^ 2) * L_sq)) =
          (m : ℂ) * L_sing + (∑ B ∈ Q.parts, (B.card : ℂ) ^ 2) * L_sq from by
        dsimp only [w]
        simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
          Finset.sum_singleton, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hw_sq_sum, show (∑ i, ((Q.parts.equivFin.symm i).1.card : ℂ)) = (m : ℂ) from
          hw_sum.trans (by rw [← Nat.cast_sum, Q.sum_card_parts]; simp)]]
    refine tendsto_finsetSum _ fun S hS ↦ ?_
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    let k := (Q.parts.equivFin.symm j).1.card
    have hk1 : 1 ≤ k := Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm j).2)
    have hkm : k ≤ m := by simpa using Finset.card_le_card (Q.le (Q.parts.equivFin.symm j).2)
    have her1 (x : E2) : (∏ i ∈ Finset.univ.erase j, h i x) = f x ^ (m - k) := by
      simp_rw [h, partPowSchwartzLocal, powSchwartz_apply, Finset.prod_pow_eq_pow_sum]; congr 1
      have h' := hsum_all; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h'
      dsimp only [k]; omega
    have hlin0 (a : Fin 2) :
        ∫ x : E2, dfCoord (h j) a x * ∏ i ∈ Finset.univ.erase j, h i x = 0 := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [show (fun x ↦ dfCoord (h j) a x * ∏ i ∈ Finset.univ.erase j, h i x) = fun x ↦
          ((k : ℝ) / (m : ℝ)) * dfCoord pow_fm a x from funext fun x ↦ by
        have hpow : f x ^ (k - 1) * f x ^ (m - k) = f x ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        calc dfCoord (h j) a x * ∏ i ∈ Finset.univ.erase j, h i x
            = (k : ℝ) * f x ^ (k - 1) * dfCoord f a x * f x ^ (m - k) := by
              rw [her1 x, show h j = powSchwartz f k hk1 from rfl, dfCoord_pow f hk1 a x]
          _ = (k : ℝ) * (f x ^ (k - 1) * f x ^ (m - k)) * dfCoord f a x := by ring
          _ = (k : ℝ) / (m : ℝ) * ((m : ℝ) * f x ^ (m - 1) * dfCoord f a x) := by
              rw [hpow]; field_simp [hm0]
          _ = ((k : ℝ) / (m : ℝ)) * dfCoord pow_fm a x := by rw [dfCoord_pow f (by omega) a x],
        integral_const_mul, integral_dfCoord_eq_zero, mul_zero]
    have heq_lim : pairSum c₁ (fun a b ↦ ((∫ x, dfCoord (dfCoord (h j) b) a x *
          ∏ i ∈ Finset.univ.erase j, h i x : ℝ) : ℂ)) =
        (∑ i ∈ ({j} : Finset _), w i) * L_sing + (∑ i ∈ ({j} : Finset _), w i ^ 2) * L_sq := by
      simp_rw [show ∀ a b, ((∫ x, dfCoord (dfCoord (h j) b) a x *
            ∏ i ∈ Finset.univ.erase j, h i x : ℝ) : ℂ) =
          (k : ℂ) * (q₁ a b - q₂ a b) + (k : ℂ) ^ 2 * q₂ a b from fun a b ↦ by
          rw [show (fun x ↦ dfCoord (dfCoord (h j) b) a x * ∏ i ∈ Finset.univ.erase j, h i x) =
              fun x ↦ dfCoord (dfCoord (powSchwartz f k hk1) b) a x * f x ^ (m - k) from
                funext fun x ↦ by rw [her1 x]; rfl, integral_dfCoord_sq_pow_mul_eq f hk1 hkm hm]
          dsimp only [q₁, q₂]; push_cast; rfl,
        Finset.sum_singleton, pairSum_add_right, pairSum_mul_right]
      rfl
    exact (heq_lim ▸ tendsto_iteratedConv_singleton hQ2 j hξ₀_m hξ₀_L2 h hlin0).congr fun r ↦ by
      dsimp only [subTerm]; congr 2; ext i y; simp [Finset.mem_singleton]
  have h2_lim : Tendsto (fun r : ℝ ↦ ∑ S ∈ (U.filter (·.card ≠ 1)).filter (·.card = 2),
      subTerm S r) atTop (𝓝 (((∑ B₁ ∈ Q.parts,
        ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℂ) * (B₂.card : ℂ)) / 2) * L_pair)) := by
    rw [show (U.filter (·.card ≠ 1)).filter (·.card = 2) = Finset.univ.powersetCard 2 from by
        ext S; simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]; exact ⟨(·.2), fun h2 ↦ ⟨⟨Finset.card_pos.mp (by omega),
            by omega⟩, h2⟩⟩,
      ← show (∑ S ∈ Finset.univ.powersetCard 2, (∏ j ∈ S, w j) * L_pair) = ((∑ B₁ ∈ Q.parts,
          ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℂ) * (B₂.card : ℂ)) / 2) * L_pair from by
        rw [← Finset.sum_mul]; congr 1
        have h2 := sum_erase_mul_eq Q.parts (fun B ↦ (B.card : ℂ))
        rw [← hw_sum, ← hw_sq_sum, ← two_mul_sum_powersetCard_two] at h2
        rw [h2, mul_div_cancel_left₀ _ two_ne_zero]]
    refine tendsto_finsetSum _ fun S hS ↦ ?_
    obtain ⟨j₁, j₂, hj, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    let k₁ := (Q.parts.equivFin.symm j₁).1.card; let k₂ := (Q.parts.equivFin.symm j₂).1.card
    have hk₁ : 1 ≤ k₁ :=
      Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm j₁).2)
    have hk₂ : 1 ≤ k₂ :=
      Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm j₂).2)
    have hsum_er2 : ∑ i ∈ (Finset.univ.erase j₁).erase j₂,
        (Q.parts.equivFin.symm i).1.card = m - k₁ - k₂ ∧ k₁ + k₂ ≤ m := by
      have h' := hsum_all
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁), ← Finset.add_sum_erase
        (Finset.univ.erase j₁) _ (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)] at h'
      exact ⟨by omega, by omega⟩
    have heq_rhs : pairSum c₂ (fun a b ↦ ((∫ x, dfCoord (h j₁) a x * dfCoord (h j₂) b x *
          ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i x : ℝ) : ℂ)) =
        (∏ j ∈ ({j₁, j₂} : Finset _), w j) * L_pair := by
      simp_rw [show ∀ a b, ((∫ x, dfCoord (h j₁) a x * dfCoord (h j₂) b x *
            ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i x : ℝ) : ℂ) = (k₁ : ℂ) * (k₂ : ℂ) * q₂ a b
          from fun a b ↦ by
        rw [show (fun x ↦ dfCoord (h j₁) a x * dfCoord (h j₂) b x *
              ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i x) = fun x ↦ ((k₁ : ℝ) * (k₂ : ℝ)) *
              (f x ^ (m - 2) * dfCoord f a x * dfCoord f b x) from funext fun x ↦ by
            dsimp only [h, partPowSchwartzLocal]; simp_rw [powSchwartz_apply]
            rw [Finset.prod_pow_eq_pow_sum, hsum_er2.1, dfCoord_pow f hk₁ a x,
              dfCoord_pow f hk₂ b x]
            have hpow : f x ^ (k₁ - 1) * f x ^ (k₂ - 1) * f x ^ (m - k₁ - k₂) = f x ^ (m - 2) := by
              rw [← pow_add, ← pow_add]; congr 1; have := hsum_er2.2; omega
            rw [← hpow]; ring, integral_const_mul]; dsimp only [q₂]; push_cast; rfl,
        Finset.prod_pair hj, pairSum_mul_right]; rfl
    exact (heq_rhs ▸ tendsto_iteratedConv_pair hQ2 hj hξ₀_m hξ₀_L2 h).congr fun r ↦ by
      dsimp only [subTerm]; congr 2; ext i y; simp [Finset.mem_insert, Finset.mem_singleton]
  have h3_lim : Tendsto (fun r : ℝ ↦ ∑ S ∈ (U.filter (·.card ≠ 1)).filter (·.card ≠ 2),
      subTerm S r) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _S ∈ (U.filter (·.card ≠ 1)).filter (·.card ≠ 2), (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun S hS ↦ ?_
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSU, hS1'⟩ := Finset.mem_filter.mp hS1
    have hS3 : 3 ≤ S.card := by have := (Finset.mem_filter.mp hSU).2.card_pos; omega
    exact tendsto_iteratedConv_subset_three_le hQ2 hξ₀_m hξ₀_L1 h hS3
  have htot := (h1_lim.add h2_lim).add h3_lim; rw [add_zero] at htot
  refine htot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only; rw [heq_Q hr, add_assoc, Finset.sum_filter_add_sum_filter_not (U.filter (·.card ≠ 1))
    (·.card = 2), Finset.sum_filter_add_sum_filter_not U (·.card = 1)]

/-- Vanishing of higher diagonal cumulants $\kappa_m(T_r^0) \to 0$ ($m \ge 3$) in dimension $d = 2$
when $\mathbb{E}[\|\xi_0\|^2] < \infty$. -/
theorem tendsto_diagCumulant_zero_of_L2 (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P) {m : ℕ} (hm : 3 ≤ m) :
    Tendsto (fun r : ℝ ↦ diagCumulant m (nonStatLinearStat f ξ r) P) atTop (𝓝 0) := by
  classical
  have hξ₀_m := (hξ_id 0).aemeasurable_snd
  let partF : ℕ → Finset (UnivPart m) := fun n ↦ Finset.univ.filter fun Q ↦ Q.parts.card = n
  obtain ⟨htop_parts, hcard1_filter⟩ := finpartition_card_one_univ (m := m) (by omega)
  have hn1_eq {r : ℝ} (hr : 0 < r) : (partWt 1 * ∑ Q ∈ partF 1, qPartLocal f (ξ 0) P Q r) =
      (r : ℂ) ^ 2 * ((∫ x : E2, f x ^ m : ℝ) : ℂ) := by
    rw [show partF 1 = {⊤} from hcard1_filter, Finset.sum_singleton]
    simp only [partWt, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hcard_top : (⊤ : UnivPart m).parts.card = 1 := by rw [htop_parts, Finset.card_singleton]
    have hB_card : ((⊤ : UnivPart m).parts.equivFin.symm ⟨0, by omega⟩).1.card = m := by
      have h := ((⊤ : UnivPart m).parts.equivFin.symm ⟨0, by omega⟩).2
      simp only [htop_parts, Finset.mem_singleton] at h; rw [h, Finset.card_univ, Fintype.card_fin]
    have hit1 : ∀ {k : ℕ} (hk : k = 1) (g : Fin k → E2 → ℂ),
        iteratedConv k g 0 = g ⟨0, hk ▸ Nat.zero_lt_one⟩ 0 := fun hk g ↦ by
      subst hk; rw [iteratedConv_one]; rfl
    dsimp only [qPartLocal]; rw [hit1 hcard_top, hB_card, perturbationCharFun_zero, mul_one,
      fourierPaperReal_zero, integral_complex_ofReal, Complex.conj_ofReal]
    have hcov := Measure.integral_comp_smul (fun x : E2 ↦ f x ^ m) r⁻¹ (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr 2),
      smul_eq_mul] at hcov
    rw [hcov, Complex.ofReal_mul, Complex.ofReal_pow]
  have hn1_lim : limValLocal f (ξ 0) P (⊤ : UnivPart m) = 0 := by
    have hm_zero (a b : Fin 2) : (m : ℂ) * (((∫ x : E2, f x ^ (m - 1) * dfCoord (dfCoord f b) a x :
        ℝ) : ℂ) - ((∫ x : E2, f x ^ (m - 2) * dfCoord f a x * dfCoord f b x : ℝ) : ℂ)) +
        (m : ℂ) ^ 2 * ((∫ x : E2, f x ^ (m - 2) * dfCoord f a x * dfCoord f b x : ℝ) : ℂ) = 0 := by
      have h0 := integral_dfCoord_eq_zero (dfCoord (powSchwartz f m (by omega)) b) a
      have heq := integral_dfCoord_sq_pow_mul_eq f (by omega : 1 ≤ m) le_rfl hm a b
      simp only [Nat.sub_self, pow_zero, mul_one] at heq; rw [heq] at h0; exact_mod_cast h0
    dsimp only [limValLocal]; simp only [htop_parts, Finset.sum_singleton, Finset.card_univ,
      Fintype.card_fin, Finset.erase_singleton, Finset.sum_empty, zero_div, zero_mul, add_zero]
    rw [← pairSum_mul_right, ← pairSum_mul_right, ← pairSum_add_right]
    simp_rw [hm_zero]; rw [pairSum_def]; simp
  have hIcc_split : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by ext n; simp; omega
  have hlim0 : (∑ n ∈ Finset.Icc 2 m, partWt n * ∑ Q ∈ partF n, limValLocal f (ξ 0) P Q) = 0 := by
    let term : ℕ → ℂ := fun n ↦ partWt n * ∑ Q ∈ partF n, limValLocal f (ξ 0) P Q
    rw [show (∑ n ∈ Finset.Icc 2 m, term n) = ∑ n ∈ Finset.Icc 1 m, term n from by
      rw [hIcc_split, Finset.sum_insert (by simp)]; dsimp only [term]
      rw [show partF 1 = {⊤} from hcard1_filter, Finset.sum_singleton, hn1_lim, mul_zero, zero_add]]
    dsimp only [term]
    have h1 := congrArg (fun x : ℝ ↦ (x : ℂ)) (lemma_cmb_one hm)
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (lemma_cmb_two hm)
    have h3 := congrArg (fun x : ℝ ↦ (x : ℂ)) (lemma_cmb_three hm)
    push_cast at h1 h2 h3
    simp_rw [limValLocal, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul]
    rw [sum_Icc_mul_const, show (∑ n ∈ Finset.Icc 1 m, partWt n * ((partF n).card : ℂ)) = 0 by
        simpa [partWt, partF] using h1, mul_zero, zero_add, sum_Icc_mul_const,
      show (∑ n ∈ Finset.Icc 1 m, partWt n * ∑ Q ∈ partF n, ∑ B ∈ Q.parts,
        (B.card : ℂ) ^ 2) = 0 by simpa [partWt, partF] using h2, mul_zero, zero_add]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc (∑ Q ∈ partF _, _)]
    rw [sum_Icc_mul_const, show (∑ n ∈ Finset.Icc 1 m, partWt n * ∑ Q ∈ partF n, ∑ B₁ ∈ Q.parts,
        ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℂ) * (B₂.card : ℂ)) = 0 by
          simpa [partWt, partF] using h3, mul_zero]
  have hsum_all_lim : Tendsto (fun r : ℝ ↦
      ∑ n ∈ Finset.Icc 1 m, partWt n * ∑ Q ∈ partF n, qPartLocal f (ξ 0) P Q r) atTop (𝓝 0) :=
    (hlim0 ▸ tendsto_finsetSum (Finset.Icc 2 m) fun n hn ↦ Tendsto.const_mul (partWt n)
      (tendsto_finsetSum (partF n) fun Q hQ ↦ tendsto_qPartLocal_sub_of_L2 f hξ₀_m hξ_L2 hm
        (by rw [(Finset.mem_filter.mp hQ).2]; exact (Finset.mem_Icc.mp hn).1))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
        dsimp only; rw [hIcc_split, Finset.sum_insert (by simp), hn1_eq hr]
        have hconst : ∑ n ∈ Finset.Icc 2 m, partWt n *
            ∑ Q ∈ partF n, ((r : ℂ) ^ 2 * ((∫ x : E2, f x ^ m : ℝ) : ℂ)) =
            -((r : ℂ) ^ 2 * ((∫ x : E2, f x ^ m : ℝ) : ℂ)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
          have hc := congrArg (fun x : ℝ ↦ (x : ℂ))
            (sum_Icc_two_finpartition_eq_neg_one (by omega : 2 ≤ m))
          dsimp only [partWt]; push_cast at hc ⊢; rw [hc]; ring
        simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, hconst]; ring)
  rcases prop_kappa (d := 2) (by omega : 1 ≤ m) f hξ_indep hξ_id zero_lt_one with ⟨Ck, _, hCk⟩
  have hdiff0 : Tendsto (fun r : ℝ ↦ (diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) -
      ∑ n ∈ Finset.Icc 1 m, partWt n * ∑ Q ∈ partF n, qPartLocal f (ξ 0) P Q r) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun r : ℝ ↦ Ck * r⁻¹) ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      dsimp only [partF, qPartLocal, partWt]; simpa only [Real.rpow_neg_one] using hCk hr)
      (by simpa using tendsto_inv_atTop_zero.const_mul Ck)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    ((hdiff0.add hsum_all_lim).congr fun r ↦ by rw [sub_add_cancel])
  rw [add_zero, Complex.zero_re] at hre; exact hre.congr fun r ↦ by simp

end Papers.arxiv_2503_02627
