module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16171.GeneralER

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General Erdős–Rényi Sample Complexity of `CBNE-Var` (Theorem 15)

Continuation of Section 5.2 of `arXiv:2509.16171v1` (`main.tex:670-688`):

- `two_rpow_four_thirds_gt_five_halves`, `cbneVar_clique_not_O_two_point_five_pow`:
  Refutation showing `5 / 2 < 2^{4/3}` so Algorithm 2's Stage-1 simplex count for clique
  complexes (`C = 2`, Theorem 9) is not `O_ℓ((1/(η ε^2)) (5/2)^ℓ)`.
- `generalER_almostAlways_secondMoment_le`: Theorem 15, Repair 1 (`main.tex:683-687`), proving
  `\mathbb{E}[|f_{k_n}|^2] \le (1 + \delta)^{2\ell}` (and hence `\le (5/2)^\ell`) almost always.
- `generalER_almostAlways_cbneVar_sampleComplexity`: Theorem 15, Repair 2 (`main.tex:670-688`),
  proving Algorithm 2 achieves expected total sample complexity
  `\le \frac{4}{\eta \epsilon^2} 2^{4\ell/3} + 2` almost always, strictly beating `CBNE`'s `4^\ell`.
- `witness_generalER_theorem15`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics

/-! ### Theorem 15 (`main.tex:670-688`): Refutation & Sharp Repairs -/

/-- Exact numerical inequality showing `(5 / 2) < 2^{4 / 3}` (`(5 / 2)^3 = 125 / 8 < 16 =
(2^{4/3})^3`), which invalidates the literal `O((1/(η ε^2)) 2.5^ℓ)` sample-complexity claim in
Theorem 15 (`main.tex:671`) for Algorithm 2 (`C = 2`, whose Stage-1 sample count scales as
`2^{4ℓ/3}`). See `README.md` (`## Formalization Notes`). -/
theorem two_rpow_four_thirds_gt_five_halves :
    (5 / 2 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 3) := by
  have h1 : ((5 / 2 : ℝ) ^ (3 : ℕ)) < ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hle
  push Not at hle
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hle 3
  linarith

/-- Refutation of the literal `O((1/(η ε^2)) 2.5^ℓ)` sample-complexity claim in Theorem 15
(`main.tex:671`): even Algorithm 2's Stage-1 simplex sample count `N_s` for clique complexes
(`C = 2`, Theorem 9) grows as `2^{4ℓ/3}` and is therefore NOT `O_ℓ((1/(η ε^2)) (5/2)^ℓ)` for any
`ε, η > 0`. See `README.md` (`## Formalization Notes`). -/
theorem cbneVar_clique_not_O_two_point_five_pow {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ¬ (fun ℓ : ℕ ↦ (cbneVarSimplexSamples 2 ε η ℓ : ℝ)) =O[atTop]
        (fun ℓ : ℕ ↦ (η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨M, hM⟩ := hO
  let r : ℝ := (2 : ℝ) ^ ((4 : ℝ) / 3) / (5 / 2 : ℝ)
  have hr_gt1 : 1 < r := (one_lt_div (by norm_num : (0 : ℝ) < 5 / 2)).mpr
    two_rpow_four_thirds_gt_five_halves
  let K : ℝ := ε ^ (-(4 : ℝ) / 3) * η ^ (-(2 : ℝ) / 3)
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hη _)
  let B : ℝ := (|M| + 1) * (η * ε ^ 2)⁻¹ / K
  have hr_atTop : Tendsto (fun ℓ : ℕ ↦ r ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr_gt1
  have hev := (hM.and (hr_atTop.eventually (eventually_gt_atTop B))).exists
  obtain ⟨ℓ, hbound, hgt⟩ := hev
  have hNs_ge : (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) * K ≤ (cbneVarSimplexSamples 2 ε η ℓ : ℝ) := by
    have h := le_cbneVarSimplexSamples 2 ε η ℓ
    dsimp only [K]
    linarith
  have hrpow : (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) = ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 3)) ℓ,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hnorm1 : ‖(cbneVarSimplexSamples 2 ε η ℓ : ℝ)‖ = (cbneVarSimplexSamples 2 ε η ℓ : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hnorm2 : ‖(η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ‖ = (η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm1, hnorm2] at hbound
  have hM_le : M * ((η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ) ≤
      (|M| + 1) * ((η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (by positivity)
  have hle_tot : ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ * K ≤
      (|M| + 1) * ((η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ) := by
    rw [← hrpow]; exact hNs_ge.trans (hbound.trans hM_le)
  have hdiv_gt : (|M| + 1) * (η * ε ^ 2)⁻¹ < r ^ ℓ * K := by
    have := mul_lt_mul_of_pos_right hgt hK_pos
    rwa [div_mul_cancel₀ _ hK_pos.ne'] at this
  have hmul_gt : (|M| + 1) * ((η * ε ^ 2)⁻¹ * (5 / 2 : ℝ) ^ ℓ) <
      ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ * K := by
    have hpos52 : (0 : ℝ) < (5 / 2 : ℝ) ^ ℓ := by positivity
    have h1 := mul_lt_mul_of_pos_right hdiv_gt hpos52
    have hreq : r ^ ℓ * K * (5 / 2 : ℝ) ^ ℓ = ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ * K := by
      have hmul : r ^ ℓ * (5 / 2 : ℝ) ^ ℓ = ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ := by
        rw [← mul_pow, div_mul_cancel₀ _ (by norm_num : (5 / 2 : ℝ) ≠ 0)]
      calc
        r ^ ℓ * K * (5 / 2 : ℝ) ^ ℓ = (r ^ ℓ * (5 / 2 : ℝ) ^ ℓ) * K := by ring
        _ = ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ * K := by rw [hmul]
    linarith
  linarith

/-- Key asymptotic lemma from `main.tex:687`: if `0 < k_n` eventually and
`p_n \in o(k_n^{-1 / k_n})`, then `(k_n + 1) p_n^{k_n} \to 0`. -/
private lemma tendsto_succ_mul_pow_zero_of_isLittleO
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hp_o : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ)))) :
    Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) * (p n : ℝ) ^ (k n)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro γ hγ
  let δ : ℝ := min (1 / 2) (γ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  filter_upwards [hk_pos, hp_o.bound hδ_pos] with n hk_n hbound
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_n
  have hp_le : (p n : ℝ) ≤ δ * (k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ)) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (p n).2.1,
      abs_of_nonneg (Real.rpow_nonneg hk_real.le _)] at hbound
    exact hbound
  have hpow_le : (p n : ℝ) ^ (k n) ≤ δ ^ (k n) * (k n : ℝ)⁻¹ := by
    calc
      (p n : ℝ) ^ (k n)
        ≤ (δ * (k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ))) ^ (k n) :=
          pow_le_pow_left₀ (p n).2.1 hp_le (k n)
      _ = δ ^ (k n) * ((k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ))) ^ (k n) := mul_pow _ _ _
      _ = δ ^ (k n) * (k n : ℝ)⁻¹ := by
          congr 1
          rw [← Real.rpow_natCast ((k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ))) (k n),
            ← Real.rpow_mul hk_real.le,
            show -(1 : ℝ) / (k n : ℝ) * (k n : ℝ) = -1 by field_simp [hk_real.ne'],
            Real.rpow_neg_one]
  have hδpow_le : δ ^ (k n) ≤ δ := by
    simpa [pow_one] using pow_le_pow_of_le_one hδ_pos.le hδ_le1 (show 1 ≤ k n by omega)
  have hratio_le : ((k n : ℝ) + 1) * (k n : ℝ)⁻¹ ≤ 2 := by
    have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk_n
    have hinv : (k n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    have hrew : ((k n : ℝ) + 1) * (k n : ℝ)⁻¹ = 1 + (k n : ℝ)⁻¹ := by
      field_simp [hk_real.ne']
    linarith
  have hprod_le : ((k n : ℝ) + 1) * (p n : ℝ) ^ (k n) ≤ 2 * δ := by
    calc
      ((k n : ℝ) + 1) * (p n : ℝ) ^ (k n)
        ≤ ((k n : ℝ) + 1) * (δ ^ (k n) * (k n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = δ ^ (k n) * (((k n : ℝ) + 1) * (k n : ℝ)⁻¹) := by ring
      _ ≤ δ * 2 := mul_le_mul hδpow_le hratio_le (by positivity) hδ_pos.le
      _ = 2 * δ := by ring
  have h2δ_lt : 2 * δ < γ := by
    have : δ ≤ γ / 4 := min_le_right _ _
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (p n).2.1 _))]
  exact lt_of_le_of_lt hprod_le h2δ_lt

/-- Theorem 15, Repair 1 (second-moment and `varianceBoundMean` bound, `main.tex:683-687`):
if `0 < k_n` eventually, `k_n \in o(n / (\log n)^2)`, and `p_n \in o(k_n^{-1 / k_n})`, then for
every `\delta > 0`, `G_{n, p_n}` almost always satisfies `\|H\ket{\sigma}\|_1 \le 1 + \delta` for
every `k_n`-simplex `\sigma`, and hence (whenever `S_{k_n}` is nonempty) for every
`\ell : \mathbb{N}`, both `varianceBoundMean Γ (k n) ℓ ≤ (1 + δ)^{2ℓ}` and
`\mathbb{E}[|f_{k_n}|^2] \le (1 + \delta)^{2\ell}` (in particular `≤ (5 / 2)^ℓ` when
`δ = 1 / 2`). -/
theorem generalER_almostAlways_secondMoment_le
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    (hp_o : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (erdosRenyiMeasure n (p n)).real
      {G : SimpleGraph (Fin n) |
        (∀ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
          colOneNormH (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ ≤ 1 + δ) ∧
        (∀ (_ : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n))) (ℓ : ℕ),
          varianceBoundMean (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ ≤
            (1 + δ) ^ (2 * ℓ) ∧
          ∫ ω, (pathEstimator (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ ω) ^ 2
            ∂(pathMeasure (cliqueComplex G).toPreAbstractSimplicialComplex (k n) ℓ) ≤
            (1 + δ) ^ (2 * ℓ))})
      atTop (nhds 1) := by
  have hlem14 := generalER_almostAlways_deg_sub_upDegree_near_mean k p hk_o
  have hkp0 := tendsto_succ_mul_pow_zero_of_isLittleO k p hk_pos hp_o
  have hsqrt0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹) atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦ by
        have hb : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans hb⟩).comp hlog
    exact tendsto_inv_atTop_zero.comp hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlem14 tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦ by
      calc
        (erdosRenyiMeasure n (p n)).real _ ≤ (erdosRenyiMeasure n (p n)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ)
  filter_upwards [eventually_ge_atTop 3, hk_pos,
    hkp0.eventually (Iic_mem_nhds (half_pos hδ)),
    hsqrt0.eventually (Iic_mem_nhds (half_pos hδ))]
    with n hn hk_n hkp_small hsqrt_small
  refine measureReal_mono fun G hG ↦ ?_
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcol : ∀ σ : KSimplex Γ (k n), colOneNormH Γ (k n) σ ≤ 1 + δ := by
    intro σ
    rw [colOneNormH_eq Γ hk_n σ]
    have hdev := (abs_le.mp (hG σ)).2
    have hμ_le : ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) *
          ((k n + 1 : ℝ) - (k n + 2 : ℝ) * (p n : ℝ)) ≤
        (n : ℝ) * (((k n : ℝ) + 1) * (p n : ℝ) ^ (k n)) := by
      have hsub_le : ((n - k n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : n - k n - 1 ≤ n)
      have hfac_le : (k n + 1 : ℝ) - (k n + 2 : ℝ) * (p n : ℝ) ≤ (k n : ℝ) + 1 := by
        have : 0 ≤ (k n + 2 : ℝ) * (p n : ℝ) := mul_nonneg (by positivity) (p n).2.1
        linarith
      have h1 : ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) *
            ((k n + 1 : ℝ) - (k n + 2 : ℝ) * (p n : ℝ)) ≤
          ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) * ((k n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hfac_le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p n).2.1 _))
      have h2 : ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) * ((k n : ℝ) + 1) ≤
          (n : ℝ) * (p n : ℝ) ^ (k n) * ((k n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsub_le (pow_nonneg (p n).2.1 _)) (by positivity)
      linarith
    have hdiff_le : (simplexDeg Γ (k n) σ : ℝ) - (upDegree Γ σ.val : ℝ) - (k n : ℝ) - 1 ≤
        (n : ℝ) * (((k n : ℝ) + 1) * (p n : ℝ) ^ (k n)) +
          (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      have hk_nn : (0 : ℝ) ≤ (k n : ℝ) + 1 := by positivity
      linarith
    have hmul_le := mul_le_mul_of_nonneg_left hdiff_le (inv_pos.mpr hn_pos).le
    have hrhs_eq : (n : ℝ)⁻¹ * ((n : ℝ) * (((k n : ℝ) + 1) * (p n : ℝ) ^ (k n)) +
        (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) =
        ((k n : ℝ) + 1) * (p n : ℝ) ^ (k n) + (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
      field_simp [hn_pos.ne']
    linarith
  refine ⟨hcol, fun hne ℓ ↦ ?_⟩
  have hV_le : varianceBoundMean Γ (k n) ℓ ≤ (1 + δ) ^ (2 * ℓ) := by
    rw [varianceBoundMean_eq]
    have hterm : ∀ σ : KSimplex Γ (k n), (colOneNormH Γ (k n) σ) ^ (2 * ℓ) ≤ (1 + δ) ^ (2 * ℓ) :=
      fun σ ↦ pow_le_pow_left₀ (colOneNormH_nonneg Γ σ) (hcol σ) (2 * ℓ)
    have hsum : ∑ σ : KSimplex Γ (k n), (colOneNormH Γ (k n) σ) ^ (2 * ℓ) ≤
        (Fintype.card (KSimplex Γ (k n)) : ℝ) * (1 + δ) ^ (2 * ℓ) := by
      calc
        ∑ σ : KSimplex Γ (k n), (colOneNormH Γ (k n) σ) ^ (2 * ℓ)
          ≤ ∑ _σ : KSimplex Γ (k n), (1 + δ) ^ (2 * ℓ) := Finset.sum_le_sum fun σ _ ↦ hterm σ
        _ = (Fintype.card (KSimplex Γ (k n)) : ℝ) * (1 + δ) ^ (2 * ℓ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card (KSimplex Γ (k n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    calc
      (Fintype.card (KSimplex Γ (k n)) : ℝ)⁻¹ *
          ∑ σ : KSimplex Γ (k n), (colOneNormH Γ (k n) σ) ^ (2 * ℓ)
        ≤ (Fintype.card (KSimplex Γ (k n)) : ℝ)⁻¹ *
            ((Fintype.card (KSimplex Γ (k n)) : ℝ) * (1 + δ) ^ (2 * ℓ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hcard_pos).le
      _ = (1 + δ) ^ (2 * ℓ) := by field_simp [hcard_pos.ne']
  have h2nd_le :
      ∫ ω, (pathEstimator Γ (k n) ℓ ω) ^ 2 ∂(pathMeasure Γ (k n) ℓ) ≤ (1 + δ) ^ (2 * ℓ) := by
    have hup := secondMoment_le_upper_bound Γ (k := k n) (ℓ := ℓ)
    rw [← varianceBoundMean_eq] at hup
    exact hup.trans hV_le
  exact ⟨hV_le, h2nd_le⟩

/-- Theorem 15, Repair 2 (Algorithm 2 sample complexity on `G_{n, p_n}`, `main.tex:670-688`):
if `0 < k_n` eventually, `k_n \in o(n / (\log n)^2)`, and `p_n \in o(k_n^{-1 / k_n})`, then
`G_{n, p_n}` almost always satisfies: whenever `S_{k_n}` is nonempty, for every `\epsilon, \eta \in
(0, 1]` and every `\ell : \mathbb{N}`,
1. the second moment satisfies `\mathbb{E}[|f_{k_n}|^2] \le (5 / 2)^\ell`,
2. Algorithm 2 (`CBNE-Var` with `C = 2`) produces an `(\epsilon, \eta)`-estimate of
   `\frac{1}{|S_{k_n}|}\mathrm{tr}(H^\ell)`, and
3. Algorithm 2's expected total sample complexity is at most
   `\frac{4}{\eta \epsilon^2} 2^{4\ell/3} + 2` (i.e. `O((1/(\eta\epsilon^2)) 2^{4\ell/3})`,
   strictly improving upon `CBNE`'s `4^\ell`). -/
theorem generalER_almostAlways_cbneVar_sampleComplexity
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    (hp_o : (fun n : ℕ ↦ (p n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ)))) :
    Tendsto (fun n ↦ (erdosRenyiMeasure n (p n)).real
      {G : SimpleGraph (Fin n) |
        ∀ (_ : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n)))
          (ℓ : ℕ) {ε η : ℝ}, 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
          let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
          (∫ ω, (pathEstimator Γ (k n) ℓ ω) ^ 2 ∂(pathMeasure Γ (k n) ℓ) ≤ (5 / 2 : ℝ) ^ ℓ) ∧
          IsEpsEtaEstimate (cbneVarOutputMeasure Γ (k n) ℓ (cbneVarSimplexSamples 2 ε η ℓ) 2 ε η)
            id ((Fintype.card (KSimplex Γ (k n)) : ℝ)⁻¹ * (matrixH Γ (k n) ^ ℓ).trace) ε η ∧
          ∫ s, ((cbneVarSimplexSamples 2 ε η ℓ : ℝ) +
                (cbneVarPathSamples 2 ε η ℓ (cbneVarSimplexSamples 2 ε η ℓ)
                  (varianceBoundEstimator Γ (k n) ℓ (cbneVarSimplexSamples 2 ε η ℓ) s) : ℝ))
              ∂(Measure.pi fun _ : Fin (cbneVarSimplexSamples 2 ε η ℓ) ↦
                uniformSimplexMeasure Γ (k n)) ≤
            4 * (η * ε ^ 2)⁻¹ * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) + 2})
      atTop (nhds 1) := by
  have hmain := generalER_almostAlways_secondMoment_le k p hk_pos hk_o hp_o (δ := 1 / 2)
    (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦ by
      calc
        (erdosRenyiMeasure n (p n)).real _ ≤ (erdosRenyiMeasure n (p n)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ)
  filter_upwards [hk_pos] with n hk_n
  refine measureReal_mono fun G ⟨_, hmom⟩ hne ℓ ε η hε hε1 hη hη1 ↦ ?_
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  obtain ⟨hV, h2nd⟩ := hmom hne ℓ
  have hpow94 : (1 + (1 / 2 : ℝ)) ^ (2 * ℓ) ≤ (5 / 2 : ℝ) ^ ℓ := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
  have hV52 : varianceBoundMean Γ (k n) ℓ ≤ (5 / 2 : ℝ) ^ ℓ := hV.trans hpow94
  have h2nd52 : ∫ ω, (pathEstimator Γ (k n) ℓ ω) ^ 2 ∂(pathMeasure Γ (k n) ℓ) ≤ (5 / 2 : ℝ) ^ ℓ :=
    h2nd.trans hpow94
  obtain ⟨hest, hsc⟩ := cbneVar_sampleComplexity_clique G hk_n hε hη (ℓ := ℓ)
  refine ⟨h2nd52, hest, ?_⟩
  have hη_rpow : η ≤ η ^ ((2 : ℝ) / 3) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hε_rpow : ε ^ 2 ≤ ε ^ ((4 : ℝ) / 3) := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (4 : ℝ) / 3 ≤ (2 : ℕ))
  have hden_le : η * ε ^ 2 ≤ η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3) :=
    mul_le_mul hη_rpow hε_rpow (sq_nonneg ε) (Real.rpow_nonneg hη.le _)
  have hterm1_le :
      3 * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3)) ≤
        3 * (η * ε ^ 2)⁻¹ * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) := by
    have hnum_nn : 0 ≤ 3 * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    have h1 := div_le_div_of_nonneg_left hnum_nn (mul_pos hη (sq_pos_of_pos hε)) hden_le
    calc
      3 * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) / (η ^ ((2 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3))
        ≤ 3 * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) / (η * ε ^ 2) := h1
      _ = 3 * (η * ε ^ 2)⁻¹ * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) := by ring
  have h52_le : (5 / 2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) := by
    have hrpow : (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) = ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ℓ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 3)) ℓ,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hrpow]
    exact pow_le_pow_left₀ (by norm_num) two_rpow_four_thirds_gt_five_halves.le ℓ
  have hterm2_le : (η * ε ^ 2)⁻¹ * varianceBoundMean Γ (k n) ℓ ≤
      (η * ε ^ 2)⁻¹ * (2 : ℝ) ^ ((4 * (ℓ : ℝ)) / 3) :=
    mul_le_mul_of_nonneg_left (hV52.trans h52_le) (inv_nonneg.mpr (by positivity))
  linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness for Lemma 14 & Theorem 15 -/

/-- Unconditional non-degenerate joint-hypothesis witness certifying non-vacuity of Lemma 14 and
Theorem 15: taking `k_n = 1` and `p_n = n^{-1/2}` (for `n ≥ 2`) jointly satisfies `0 < k_n`,
`k_n \in o(n / (\log n)^2)`, `p_n \in o(k_n^{-1/k_n})`, AND guarantees that the `1`-simplex set
`S_1` of `G_{n, p_n}` is nonempty almost surely (`\Pr[S_1 \neq \emptyset] \to 1`). -/
theorem witness_generalER_theorem15 :
    let k : ℕ → ℕ := fun _ ↦ 1
    let p : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
      if h : 2 ≤ n then
        ⟨(Real.sqrt (n : ℝ))⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _),
          inv_le_one_of_one_le₀ (by
            have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1)⟩
      else ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ᶠ n in atTop, 0 < k n) ∧
    ((fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)) ∧
    ((fun n : ℕ ↦ (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 : ℝ) / (k n : ℝ)))) ∧
    Tendsto (fun n ↦ (erdosRenyiMeasure n (p n)).real
      {G : SimpleGraph (Fin n) |
        Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n))})
      atTop (nhds 1) := by
  intro k p
  refine ⟨Filter.Eventually.of_forall fun _ ↦ one_pos, ?_, ?_, ?_⟩
  · -- `1 =o (n / (log n)^2)`
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop 3] with n hn h0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact absurd h0 (div_pos hn_pos (sq_pos_of_pos hlog_pos)).ne')]
    have hlog2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
    refine hlog2.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [k, div_div_eq_mul_div]
  · -- `n^{-1/2} =o 1`
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦ by
        have hb : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans hb⟩).comp tendsto_natCast_atTop_atTop
    have hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (nhds 0) := by
      refine (tendsto_inv_atTop_zero.comp hsqrt_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      simp [p, hn]
    rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun _ h0 ↦ by
      simp [k] at h0)]
    refine hp0.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [k]
  · -- Bound `Pr[S_1 = ∅] = (1 - p)^{n.choose 2} ≤ (1 - p)^n ≤ exp(-√n) → 0` for `n ≥ 3`.
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-Real.sqrt (n : ℝ))) atTop (nhds 0) := by
      have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦ by
          have hb : max b 0 ≤ Real.sqrt x := by
            rw [← Real.sqrt_sq (le_max_right b 0)]
            exact Real.sqrt_le_sqrt hx
          exact (le_max_left b 0).trans hb⟩).comp tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hexp0) tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n ↦ by
        calc
          (erdosRenyiMeasure n (p n)).real _ ≤ (erdosRenyiMeasure n (p n)).real Set.univ :=
            measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ)
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hemp_le :
        (erdosRenyiMeasure n (p n)).real
            {G : SimpleGraph (Fin n) |
              IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)} ≤
          Real.exp (-Real.sqrt (n : ℝ)) := by
      classical
      have hsub_all_false :
          edgeBoolToGraph ⁻¹'
              {G : SimpleGraph (Fin n) |
                IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)} ⊆
            {(fun _ : EdgeIdx n ↦ false)} := by
        intro ω hω
        rw [Set.mem_singleton_iff]
        funext ⟨e, hnd⟩
        by_contra hne
        have htrue : ω ⟨e, hnd⟩ = true := Bool.eq_true_of_not_eq_false hne
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := not_isDiag_mk_iff.mp hnd
          have hadj : (edgeBoolToGraph ω).Adj u v :=
            (edgeBoolToGraph_adj_iff ω u v).mpr ⟨huv, htrue⟩
          have hcl : (edgeBoolToGraph ω).IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
            intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact hadj
            · exact hadj.symm
            · exact absurd rfl hab
          have hmem : ({u, v} : Finset (Fin n)) ∈
              (cliqueComplex (edgeBoolToGraph ω)).toPreAbstractSimplicialComplex :=
            (mem_cliqueComplex_toPre_iff _ _).mpr ⟨Finset.insert_nonempty _ _, hcl⟩
          have hσ : KSimplex (cliqueComplex (edgeBoolToGraph ω)).toPreAbstractSimplicialComplex 1 :=
            ⟨{u, v}, hmem, Finset.card_pair huv⟩
          exact (Set.mem_ofPred_eq.mp (Set.mem_preimage.mp hω)).false hσ
      have hprob_empty : (erdosRenyiMeasure n (p n)).real
            {G : SimpleGraph (Fin n) |
              IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)} ≤
          (1 - (p n : ℝ)) ^ (Fintype.card (EdgeIdx n)) := by
        rw [erdosRenyiMeasure_eq, indepEdgeGraphMeasure_real_apply]
        calc
          (indepEdgePiMeasure (fun _ ↦ p n)).real
              (edgeBoolToGraph ⁻¹'
                {G | IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)})
            ≤ (indepEdgePiMeasure (fun _ ↦ p n)).real {(fun _ : EdgeIdx n ↦ false)} :=
              measureReal_mono hsub_all_false
          _ = edgeWeight (fun _ ↦ p n) (fun _ ↦ false) := indepEdgePiMeasure_real_singleton _ _
          _ = (1 - (p n : ℝ)) ^ (Fintype.card (EdgeIdx n)) := by
              rw [edgeWeight_eq]
              simp only [singleEdgeWeight_false, Finset.prod_const, Finset.card_univ]
      have hcard_edges : n ≤ Fintype.card (EdgeIdx n) := by
        have hEq : (cliqueEdges (Finset.univ : Finset (Fin n))).card =
          Fintype.card (EdgeIdx n) := by
          have : cliqueEdges (Finset.univ : Finset (Fin n)) = Finset.univ := by
            ext e; simp [mem_cliqueEdges_iff]
          rw [this, Finset.card_univ]
        rw [← hEq, card_cliqueEdges, Finset.card_univ, Fintype.card_fin]
        have hch : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
        rw [hch]
        have h2 : 2 * n ≤ n * (n - 1) := by
          have : 2 ≤ n - 1 := by omega
          calc
            2 * n = n * 2 := by ring
            _ ≤ n * (n - 1) := Nat.mul_le_mul_left n this
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
      have hp_eq : (p n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
        have h2 : 2 ≤ n := by omega
        simp [p, h2]
      have h1m_nn : 0 ≤ 1 - (p n : ℝ) := by linarith [(p n).2.2]
      have h1m_le1 : 1 - (p n : ℝ) ≤ 1 := by linarith [(p n).2.1]
      calc
        (erdosRenyiMeasure n (p n)).real
            {G | IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)}
          ≤ (1 - (p n : ℝ)) ^ (Fintype.card (EdgeIdx n)) := hprob_empty
        _ ≤ (1 - (p n : ℝ)) ^ n := pow_le_pow_of_le_one h1m_nn h1m_le1 hcard_edges
        _ ≤ (Real.exp (-(p n : ℝ))) ^ n :=
            pow_le_pow_left₀ h1m_nn (by linarith [Real.add_one_le_exp (-(p n : ℝ))]) n
        _ = Real.exp (-((n : ℝ) * (p n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp (-Real.sqrt (n : ℝ)) := by
            congr 2
            rw [hp_eq]
            have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            field_simp [hs_ne]
            linarith
    have hdisj : Disjoint
        {G : SimpleGraph (Fin n) |
          Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)}
        {G : SimpleGraph (Fin n) |
          IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)} :=
      Set.disjoint_left.mpr fun G h1 h2 ↦
        (Set.mem_ofPred_eq.mp h2).false (Classical.choice (Set.mem_ofPred_eq.mp h1))
    have hunion :
        {G : SimpleGraph (Fin n) |
          Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)} ∪
        {G : SimpleGraph (Fin n) |
          IsEmpty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)} = Set.univ := by
      ext G
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex 1)
      · exact Or.inl h
      · exact Or.inr (not_nonempty_iff.mp h)
    have hsum := measureReal_union (μ := erdosRenyiMeasure n (p n)) hdisj
      (measurableSet_simpleGraph_fin _)
    rw [hunion, probReal_univ] at hsum
    linarith

end Papers.arxiv_2509_16171
