module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.GaussianInnerProd
public import Papers.arxiv_2507_19290.WishartBlockReduction
public import Papers.arxiv_2507_19290.WishartQueryLemma

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Rank-1 Butterfly / Complementary Rank-1 Query Lower Bound

Formalizes Corollary 5 (`\label{cor:butterfly}`, `main.tex`
L954–962) on top of `WishartBlockReduction` and `QueryModel`:

1. **`cor_butterfly`**: For every `k > 0` (`n = 2 ^ k`) and `γ ≥ 1.1`, there is a probability
   distribution `μ` supported almost surely on `F = {B | IsComplementaryRankOne k B}` such that
   any measurable two-sided `AdaptiveMatvecAlg` issuing fewer than `c √n / √(log γ)` queries
   (`c = 1 / 200_000_000`) fails to achieve a `γ`-approximation with probability strictly greater
   than `9 / 10` (and succeeds with probability `< 1 / 10`).
2. **`cor_butterfly_query_lb`**: Contrapositive query-complexity lower bound (`c √n / √(log γ) ≤ m`
   for success probability `≥ 1 / 10`).
3. **`cor_butterfly_not_i_j_lt_k`**: Erratum witness showing why `\label{cor:butterfly}` requires
   complementary dimensions `i + j = k` rather than all `i, j < log₂ n` (`main.tex` L957).

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{cor:butterfly}` (L954–962): `cor_butterfly`, `cor_butterfly_query_lb`,
    `cor_butterfly_not_i_j_lt_k`.

## Formalization Notes

- `\label{cor:butterfly}` prose (L957) defines complementary rank-1 over all `i, j < log₂ n`
  rather than complementary dimensions `i + j = k` (`QueryModel.IsComplementaryRankOne`);
  `cor_butterfly_not_i_j_lt_k` exhibits an `F'` matrix at `k = 4` whose `(3, 3)` block has rank `2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_19290

private lemma frobenius_norm_sub_eq_sqrt_bf {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A - B‖) =
      Real.sqrt (∑ i : Fin a, ∑ j : Fin b, (A i j - B i j) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply]

private lemma one_eleventh_le_log_bf {γ : ℝ} (hγ : 11 / 10 ≤ γ) : (1 / 11 : ℝ) ≤ Real.log γ := by
  have hlog_inv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (11 / 10 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hlog_inv
  exact (show (1 / 11 : ℝ) ≤ Real.log (11 / 10) by linarith).trans
    (Real.log_le_log (by norm_num) hγ)

private lemma butterfly_block_bound {k : ℕ} :
    ∀ a : Fin (2 ^ (k / 2)), a.1 * 2 ^ (k / 2) < 2 ^ k := fun a ↦ by
  have h1 : a.1 * 2 ^ (k / 2) < 2 ^ (k / 2) * 2 ^ (k / 2) :=
    Nat.mul_lt_mul_of_pos_right a.isLt (Nat.pow_pos two_pos)
  have h2 : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  omega

private lemma butterfly_col_bound {k : ℕ} :
    ∀ b : Fin (2 ^ (k / 2)), b.1 * 2 ^ ((k + 1) / 2) < 2 ^ k := fun b ↦ by
  have h1 : b.1 * 2 ^ ((k + 1) / 2) < 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) :=
    Nat.mul_lt_mul_of_pos_right b.isLt (Nat.pow_pos two_pos)
  have h2 : 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) = 2 ^ k := by
    rw [← pow_add, show k / 2 + (k + 1) / 2 = k by omega]
  omega

/-- **Corollary 5 (`\label{cor:butterfly}`, `main.tex` L954–962)** — rank-1 butterfly /
complementary rank-1 lower bound: for any `k > 0` (`n = 2 ^ k`) and `γ ≥ 1.1`, there is a
probability distribution `μ` supported almost surely on `F = {B | IsComplementaryRankOne k B}`
such that any measurable two-sided algorithm making fewer than `c √n / √(log γ)` queries
(`c = 1 / 200_000_000`) achieves error `≤ γ * optFrobSet A F` with probability strictly less than
`1 / 10` (and strictly fails with probability `> 9 / 10`). -/
theorem cor_butterfly :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, 0 < k → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        let n := 2 ^ k
        let F : Set (Matrix (Fin n) (Fin n) ℝ) := {B | IsComplementaryRankOne k B}
        ∃ μ : Measure (Matrix (Fin n) (Fin n) ℝ),
          IsProbabilityMeasure μ ∧ (∀ᵐ A ∂μ, A ∈ F) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsMeasurable →
            (m : ℝ) < c * Real.sqrt (n : ℝ) / Real.sqrt (Real.log γ) →
            (9 / 10 : ℝ) < (P.prod μ).real {p | γ * optFrobSet p.2 F <
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} ∧
            (P.prod μ).real {p |
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
                γ * optFrobSet p.2 F} < 1 / 10 := by
  refine ⟨1 / 200_000_000, by norm_num, fun {k} hk {γ} hγ ↦ ?_⟩
  intro n F
  let z : ℕ := 2 ^ (k / 2)
  let suppSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {B | ∀ x y : Fin n, B x y ≠ 0 → x.1 % 2 ^ (k / 2) = 0 ∧ y.1 % 2 ^ ((k + 1) / 2) = 0}
  let cell : Fin n → Fin n → Set (Matrix (Fin n) (Fin n) ℝ) := fun x y ↦
    if x.1 % 2 ^ (k / 2) = 0 ∧ y.1 % 2 ^ ((k + 1) / 2) = 0 then Set.univ else {B | B x y = 0}
  have hsupp_eq : suppSet = ⋂ x : Fin n, ⋂ y : Fin n, cell x y := by
    ext B
    simp only [suppSet, cell, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x y
      split_ifs with hxy
      · trivial
      · by_contra hne; exact hxy (h x y hne)
    · intro h x y hne
      have hy := h x y
      by_contra hbad
      simp only [hbad, ↓reduceIte, Set.mem_ofPred_eq] at hy
      exact hne hy
  have hsupp_meas : MeasurableSet suppSet := by
    rw [hsupp_eq]
    refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_
    dsimp [cell]; split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_singleton 0).preimage Matrix.measurable_apply
  have hsupp_sub : suppSet ⊆ F := fun B hB ↦ isComplementaryRankOne_of_gridSparse k B hB
  have hlogγ_lb : (1 / 4 : ℝ) < Real.sqrt (Real.log γ) := by
    have h11 : (1 / 16 : ℝ) < Real.log γ :=
      (show (1 / 16 : ℝ) < 1 / 11 by norm_num).trans_le (one_eleventh_le_log_bf hγ)
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) h11
  have hn_le_2z2 : (n : ℝ) ≤ 2 * (z : ℝ) ^ 2 := by
    have hnat : 2 ^ k ≤ 2 * (2 ^ (k / 2)) ^ 2 := by
      rw [sq, ← pow_add, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast hnat
  have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ 2 * (z : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * (z : ℝ) by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  by_cases hz_big : 20_000_002 ≤ z
  · let rEmb : Fin z ↪ Fin n :=
      ⟨fun a ↦ ⟨a.1 * 2 ^ (k / 2), butterfly_block_bound a⟩, fun a₁ a₂ h ↦ by
        have hv := congrArg Fin.val h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos two_pos) hv)⟩
    let cEmb : Fin z ↪ Fin n :=
      ⟨fun b ↦ ⟨b.1 * 2 ^ ((k + 1) / 2), butterfly_col_bound b⟩, fun b₁ b₂ h ↦ by
        have hv := congrArg Fin.val h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos two_pos) hv)⟩
    let μ : Measure (Matrix (Fin n) (Fin n) ℝ) :=
      (TauCeti.Probability.stdGaussianMatrix z z).map (fun G ↦ embedGridMat rEmb cEmb (G * Gᵀ))
    have hG_meas : Measurable (fun G : Matrix (Fin z) (Fin z) ℝ ↦
        embedGridMat rEmb cEmb (G * Gᵀ)) := by
      have hGT : Measurable
          (Matrix.transpose : Matrix (Fin z) (Fin z) ℝ → Matrix (Fin z) (Fin z) ℝ) := by
        rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply
      exact (measurable_embedGridMat rEmb cEmb).comp
        (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hGT))
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hG_meas.aemeasurable).mpr inferInstance
    have hμ_suppSet : μ suppSetᶜ = 0 := by
      rw [Measure.map_apply hG_meas hsupp_meas.compl]
      have hpre : (fun G : Matrix (Fin z) (Fin z) ℝ ↦
          embedGridMat rEmb cEmb (G * Gᵀ)) ⁻¹' suppSetᶜ = ∅ := by
        ext G
        simp only [Set.mem_preimage, Set.mem_compl_iff, suppSet, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_not]
        intro x y hne
        by_contra hbad
        have hnot : (∀ a : Fin z, rEmb a ≠ x) ∨ (∀ b : Fin z, cEmb b ≠ y) := by
          by_cases hx : x.1 % 2 ^ (k / 2) = 0
          · right; intro b hb
            apply hbad; refine ⟨hx, ?_⟩
            rw [← hb]; exact Nat.mul_mod_left _ _
          · left; intro a ha
            apply hx; rw [← ha]; exact Nat.mul_mod_left _ _
        exact hne (embedGridMat_apply_eq_zero rEmb cEmb (G * Gᵀ) hnot)
      simp [hpre]
    have hμ_supp : ∀ᵐ A ∂μ, A ∈ F := by
      rw [ae_iff]
      exact measure_mono_null (Set.compl_subset_compl.mpr hsupp_sub) hμ_suppSet
    refine ⟨μ, hμ_prob, hμ_supp, fun {Ω} _ {P} _ {m} alg halg hm_lt ↦ ?_⟩
    have hm_half : 2 * m ≤ z := by
      have hm_real : (m : ℝ) < (1 / 200_000_000 : ℝ) * (2 * (z : ℝ)) / (1 / 4 : ℝ) := by
        calc (m : ℝ) < (1 / 200_000_000 : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log γ) := hm_lt
          _ ≤ (1 / 200_000_000 : ℝ) * (2 * (z : ℝ)) / (1 / 4 : ℝ) := by
              exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogγ_lb.le |>.trans'
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_n_le (by norm_num))
                  (Real.sqrt_pos.mpr (Real.log_pos (by linarith))).le)
      have hm2_real : (2 * m : ℝ) ≤ (z : ℝ) := by linarith
      exact_mod_cast hm2_real
    have hblock := prob_two_sided_wishart_block_ge (P_Ω := P) hz_big hm_half rEmb cEmb alg halg
    let Efail : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
      {p | p.2 ∈ suppSet ∧ 0 < (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)}
    have hnorm_meas : Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)) := by
      simp_rw [frobenius_norm_sub_eq_sqrt_bf]
      exact continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((Matrix.measurable_apply.comp measurable_snd).sub
            (Matrix.measurable_apply.comp halg.measurable_run)).pow_const 2)
    have hEfail_meas : MeasurableSet Efail :=
      (hsupp_meas.preimage measurable_snd).inter (measurableSet_lt measurable_const hnorm_meas)
    have hEfail_prob : (24 / 25 : ℝ) ≤ (P.prod μ).real Efail := by
      let Salg : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
        {p | (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)}
      have hz_pos_r : 0 < (z : ℝ) * Real.sqrt (z : ℝ) / 200 := by
        have : (0 : ℝ) < (z : ℝ) := by positivity
        positivity
      have hSalg_sub : (Prod.snd ⁻¹' suppSet ∩ Salg) ⊆ Efail := fun p ⟨hp1, hp2⟩ ↦
        ⟨hp1, hz_pos_r.trans_le hp2⟩
      have hsnd_null : (P.prod μ) (Prod.snd ⁻¹' suppSet)ᶜ = 0 := by
        rw [← Set.preimage_compl,
          show Prod.snd ⁻¹' suppSetᶜ = (Set.univ : Set Ω) ×ˢ suppSetᶜ by ext ⟨_, _⟩; simp,
          Measure.prod_prod, measure_univ, one_mul]
        exact hμ_suppSet
      have hSalg_ae : (P.prod μ).real Salg ≤ (P.prod μ).real (Prod.snd ⁻¹' suppSet ∩ Salg) := by
        rw [measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [ae_iff.mpr hsnd_null] with p hp hS
        exact ⟨by simpa using hp, hS⟩
      exact hblock.trans (hSalg_ae.trans (measureReal_mono hSalg_sub))
    have hEfail_sub : Efail ⊆ {p | γ * optFrobSet p.2 F <
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
      intro p ⟨hpsupp, hpos⟩
      have hopt : optFrobSet p.2 F = 0 := by
        open scoped Matrix.Norms.Frobenius in
        refine le_antisymm ?_ (optFrobSet_nonneg _ _)
        simpa [norm_zero] using optFrobSet_le_norm_sub p.2 (hsupp_sub hpsupp)
      simpa [hopt] using hpos
    have hsucc_sub : {p : Ω × Matrix (Fin n) (Fin n) ℝ |
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
          γ * optFrobSet p.2 F} ⊆ Efailᶜ := fun p hp he ↦
      not_le_of_gt (hEfail_sub he) (Set.mem_ofPred_eq.mp hp)
    have hfail_gt : (9 / 10 : ℝ) < (P.prod μ).real {p | γ * optFrobSet p.2 F <
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} :=
      lt_of_lt_of_le (by norm_num) (hEfail_prob.trans (measureReal_mono hEfail_sub))
    have hsucc_lt : (P.prod μ).real {p |
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
          γ * optFrobSet p.2 F} < 1 / 10 := by
      refine (measureReal_mono hsucc_sub).trans_lt ?_
      rw [measureReal_compl hEfail_meas, probReal_univ]
      linarith
    exact ⟨hfail_gt, hsucc_lt⟩
  · push Not at hz_big
    have hn_pos : 0 < n := Nat.pow_pos two_pos
    let e00 : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r c ↦ if r.1 = 0 ∧ c.1 = 0 then 1 else 0
    let Amat : Fin 11 → Matrix (Fin n) (Fin n) ℝ := fun i ↦ (i : ℝ) • e00
    have hAmat_supp (i : Fin 11) : Amat i ∈ suppSet := by
      intro x y hne
      simp only [Amat, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply] at hne
      have hxy : x.1 = 0 ∧ y.1 = 0 := by
        by_contra hbad
        simp only [hbad, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at hne
      simp [hxy.1, hxy.2]
    let uPMF : PMF (Fin 11) :=
      PMF.ofFintype (fun _ : Fin 11 ↦ (11 : ℝ≥0∞)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by simp))
    let μ : Measure (Matrix (Fin n) (Fin n) ℝ) := uPMF.toMeasure.map Amat
    have hAmat_meas : Measurable Amat := fun _ _ ↦ .of_discrete
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hAmat_meas.aemeasurable).mpr inferInstance
    have hμ_supp : ∀ᵐ A ∂μ, A ∈ F := by
      rw [ae_iff]
      refine measure_mono_null (Set.compl_subset_compl.mpr hsupp_sub) ?_
      rw [Measure.map_apply hAmat_meas hsupp_meas.compl]
      have hpre : Amat ⁻¹' suppSetᶜ = ∅ := by
        ext i; simp [hAmat_supp i]
      simp [hpre]
    refine ⟨μ, hμ_prob, hμ_supp, fun {Ω} _ {P} _ {m} alg halg hm_lt ↦ ?_⟩
    have hm0 : m = 0 := by
      have hz_real : (z : ℝ) < 20_000_002 := by exact_mod_cast hz_big
      have hm_lt1 : (m : ℝ) < 1 := by
        calc (m : ℝ) < (1 / 200_000_000 : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log γ) := hm_lt
          _ ≤ (1 / 200_000_000 : ℝ) * (2 * (z : ℝ)) / (1 / 4 : ℝ) := by
              exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogγ_lb.le |>.trans'
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_n_le (by norm_num))
                  (Real.sqrt_pos.mpr (Real.log_pos (by linarith))).le)
          _ < 1 := by linarith
      have : m < 1 := by exact_mod_cast hm_lt1
      omega
    subst hm0
    let Efail : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
      {p | p.2 ∈ suppSet ∧ 0 < (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)}
    have hnorm_meas : Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)) := by
      simp_rw [frobenius_norm_sub_eq_sqrt_bf]
      exact continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((Matrix.measurable_apply.comp measurable_snd).sub
            (Matrix.measurable_apply.comp halg.measurable_run)).pow_const 2)
    have hEfail_meas : MeasurableSet Efail :=
      (hsupp_meas.preimage measurable_snd).inter (measurableSet_lt measurable_const hnorm_meas)
    have hslice (ω : Ω) : ((10 : ℝ≥0∞) / 11) ≤ μ (Prod.mk ω ⁻¹' Efail) := by
      let Btilde : Matrix (Fin n) (Fin n) ℝ := alg.output ω Fin.elim0
      have hrun_const : ∀ A : Matrix (Fin n) (Fin n) ℝ, alg.run ω A = Btilde := fun A ↦ by
        rw [AdaptiveMatvecAlg.run_def]
        exact congrArg (alg.output ω) (funext fun j ↦ Fin.elim0 j)
      let bad : Finset (Fin 11) := Finset.univ.filter fun i ↦ Amat i = Btilde
      have hbad_le : bad.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have hij := hi.trans hj.symm
        have h00 := congrFun (congrFun hij ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
        simp only [Amat, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply, and_self, ↓reduceIte,
          mul_one] at h00
        exact Fin.ext (Nat.cast_injective h00)
      let good : Finset (Fin 11) := Finset.univ \ bad
      have hgood_card : 10 ≤ good.card := by
        have hs : (Finset.univ \ bad).card + (Finset.univ ∩ bad).card = 11 := by
          rw [Finset.card_sdiff_add_card_inter, Finset.card_univ, Fintype.card_fin]
        rw [Finset.univ_inter] at hs
        change good.card + bad.card = 11 at hs
        omega
      have hgood_sub : (good : Set (Fin 11)) ⊆ Amat ⁻¹' (Prod.mk ω ⁻¹' Efail) := by
        intro i hi
        simp only [good, bad, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
          true_and] at hi
        simp only [Set.mem_preimage, Efail, Set.mem_ofPred_eq]
        rw [hrun_const (Amat i)]
        open scoped Matrix.Norms.Frobenius in
        exact ⟨hAmat_supp i, norm_sub_pos_iff.mpr hi⟩
      rw [Measure.map_apply hAmat_meas (hEfail_meas.preimage measurable_prodMk_left)]
      have hgood_meas : uPMF.toMeasure (good : Set (Fin 11)) =
          (good.card : ℝ≥0∞) * (11 : ℝ≥0∞)⁻¹ := by
        rw [PMF.toMeasure_ofFintype_apply _ _ MeasurableSet.of_discrete, tsum_fintype]
        simp [Set.indicator_apply, Finset.sum_ite_mem]
      refine le_trans ?_ (measure_mono hgood_sub)
      rw [hgood_meas, ← div_eq_mul_inv]
      exact ENNReal.div_le_div_right (by exact_mod_cast hgood_card) 11
    have hEfail_prob : (10 / 11 : ℝ) ≤ (P.prod μ).real Efail := by
      have hprod : ((10 : ℝ≥0∞) / 11) ≤ (P.prod μ) Efail := by
        rw [Measure.prod_apply hEfail_meas]
        calc ((10 : ℝ≥0∞) / 11)
            = ∫⁻ _ω, ((10 : ℝ≥0∞) / 11) ∂P := by simp
          _ ≤ ∫⁻ ω, μ (Prod.mk ω ⁻¹' Efail) ∂P := lintegral_mono hslice
      rw [measureReal_def]
      simpa [ENNReal.toReal_div] using ENNReal.toReal_mono (measure_ne_top _ _) hprod
    have hEfail_sub : Efail ⊆ {p | γ * optFrobSet p.2 F <
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
      intro p ⟨hpsupp, hpos⟩
      have hopt : optFrobSet p.2 F = 0 := by
        refine le_antisymm ?_ (optFrobSet_nonneg _ _)
        open scoped Matrix.Norms.Frobenius in
        have hle := optFrobSet_le_norm_sub p.2 (hsupp_sub hpsupp)
        rwa [sub_self, norm_zero] at hle
      simpa [hopt] using hpos
    have hsucc_sub : {p : Ω × Matrix (Fin n) (Fin n) ℝ |
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
          γ * optFrobSet p.2 F} ⊆ Efailᶜ := fun p hp he ↦
      not_le_of_gt (hEfail_sub he) (Set.mem_ofPred_eq.mp hp)
    have hfail_gt : (9 / 10 : ℝ) < (P.prod μ).real {p | γ * optFrobSet p.2 F <
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} :=
      lt_of_lt_of_le (by norm_num) (hEfail_prob.trans (measureReal_mono hEfail_sub))
    have hsucc_lt : (P.prod μ).real {p |
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
          γ * optFrobSet p.2 F} < 1 / 10 := by
      refine (measureReal_mono hsucc_sub).trans_lt ?_
      rw [measureReal_compl hEfail_meas, probReal_univ]
      linarith
    exact ⟨hfail_gt, hsucc_lt⟩

/-- **Corollary 5 (`\label{cor:butterfly}`, query complexity form)**: any measurable two-sided
algorithm achieving `‖A - \tilde B‖_F ≤ γ * optFrobSet A {B | IsComplementaryRankOne k B}` with
probability at least `1 / 10` under the hard butterfly distribution must make at least
`c √(2 ^ k) / √(log γ)` matvec queries. -/
theorem cor_butterfly_query_lb :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, 0 < k → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        let n := 2 ^ k
        let F : Set (Matrix (Fin n) (Fin n) ℝ) := {B | IsComplementaryRankOne k B}
        ∃ μ : Measure (Matrix (Fin n) (Fin n) ℝ),
          IsProbabilityMeasure μ ∧ (∀ᵐ A ∂μ, A ∈ F) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsMeasurable →
            (1 / 10 : ℝ) ≤ (P.prod μ).real {p |
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖) ≤
                γ * optFrobSet p.2 F} →
            c * Real.sqrt (n : ℝ) / Real.sqrt (Real.log γ) ≤ (m : ℝ) := by
  obtain ⟨c, hc, hbf⟩ := cor_butterfly
  refine ⟨c, hc, fun {k} hk {γ} hγ ↦ ?_⟩
  obtain ⟨μ, hμ_prob, hμ_supp, hrun⟩ := hbf hk hγ
  refine ⟨μ, hμ_prob, hμ_supp, fun {Ω} _ {P} _ {m} alg halg hsucc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt2 := (hrun (P := P) alg halg hlt).2
  linarith

/-- Erratum witness for `\label{cor:butterfly}` (`main.tex` L957): the paper's informal prose
characterizes complementary rank-1 using all `i, j < log₂ n` (`2 ^ i × 2 ^ j` blocks) rather than
complementary dimensions `i + j = k`. At `k = 4` (`n = 16`), an `F'` matrix supported on
`(4 * a, 4 * b)` satisfies `IsComplementaryRankOne 4 B` (`i + j = 4`), yet its top-left
`2 ^ 3 × 2 ^ 3` block (`i = 3 < 4, j = 3 < 4`) has matrix rank at least `2`. -/
theorem cor_butterfly_not_i_j_lt_k :
    ∃ B : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℝ,
      (∀ x y : Fin (2 ^ 4), B x y ≠ 0 → x.1 % 2 ^ (4 / 2) = 0 ∧ y.1 % 2 ^ ((4 + 1) / 2) = 0) ∧
      IsComplementaryRankOne 4 B ∧
      ¬ (Matrix.of fun (a b : Fin (2 ^ 3)) ↦
          B ⟨a.1, by omega⟩ ⟨b.1, by omega⟩).rank ≤ 1 := by
  let B : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℝ :=
    Matrix.of fun r c ↦ if (r.1 = 0 ∧ c.1 = 0) ∨ (r.1 = 4 ∧ c.1 = 4) then 1 else 0
  have hsupp : ∀ x y : Fin (2 ^ 4), B x y ≠ 0 →
      x.1 % 2 ^ (4 / 2) = 0 ∧ y.1 % 2 ^ ((4 + 1) / 2) = 0 := by
    intro x y hne
    by_cases h : (x.1 = 0 ∧ y.1 = 0) ∨ (x.1 = 4 ∧ y.1 = 4)
    · rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
    · exfalso; apply hne
      simp only [B, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]
      exact h
  have hcomp : IsComplementaryRankOne 4 B := isComplementaryRankOne_of_gridSparse 4 B hsupp
  let M : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℝ :=
    Matrix.of fun a b ↦ B ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
  let idx : Fin 2 → Fin (2 ^ 3) := ![⟨0, by decide⟩, ⟨4, by decide⟩]
  have hsub : M.submatrix idx idx = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [M, B, idx]
  have hrank : 2 ≤ M.rank := by
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp [Matrix.rank_one]
      _ = (M.submatrix idx idx).rank := by rw [hsub]
      _ ≤ M.rank := Matrix.rank_submatrix_le M idx idx
  exact ⟨B, hsupp, hcomp, by change ¬ M.rank ≤ 1; omega⟩

end Papers.arxiv_2507_19290

end
