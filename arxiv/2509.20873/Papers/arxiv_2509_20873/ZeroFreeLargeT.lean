module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20873.AuxBoundsEven
public import Papers.arxiv_2509_20873.AuxBoundsOdd

/-!
# Zero-Free Region for Automorphic $L$-Functions in the Range $|t| \ge 1$

This module formalizes Section 4's optimal quartic parameters and Section 6 (`sec: ZFR for t large`)
of Creech, Hamieh, Khunger, Sinha, Streipel, and Tsang (*Explicit zero-free regions for
automorphic $L$-functions*, `arXiv:2509.20873v1`), establishing the shared ramified prime-sum bound
and proving the explicit zero-free region
$\beta \le 1 - \frac{1}{16.7053 \log(k N |t|)}$ for any zero $\beta + i t$ of $L(s, f)$ with
$\beta > 1/2$ and $|t| \ge 1$.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex Real PaperLib.LSeries

/-! ### 1. Optimal Quartic Trigonometric Parameters (Section 4 & Section 6) -/

/-- Optimal first parameter `a = 1.5315` for the quartic trigonometric polynomial. -/
noncomputable def quarticParamA : ℝ := 1.5315

/-- Definitional expansion of `quarticParamA`. -/
theorem quarticParamA_def : quarticParamA = 1.5315 := by rfl

/-- Optimal second parameter `b = 0.374949` for the quartic trigonometric polynomial. -/
noncomputable def quarticParamB : ℝ := 0.374949

/-- Definitional expansion of `quarticParamB`. -/
theorem quarticParamB_def : quarticParamB = 0.374949 := by rfl

/-- First cosine coefficient $a_1$ of `8 (a + cos θ)^2 (b + cos θ)^2`. -/
noncomputable def quarticCoeff1 : ℝ := quarticTrigCoeff 8 quarticParamA quarticParamB 1

/-- Definitional expansion of `quarticCoeff1`. -/
theorem quarticCoeff1_def :
    quarticCoeff1 = quarticTrigCoeff 8 quarticParamA quarticParamB 1 := by rfl

/-- Exact rational evaluation of `quarticCoeff1`. -/
theorem quarticCoeff1_eq :
    quarticCoeff1 = 4 * (1.5315 + 0.374949) * (3 + 4 * 1.5315 * 0.374949) := by
  rw [quarticCoeff1_def, quarticParamA_def, quarticParamB_def, quarticTrigCoeff_one]
  norm_num

/-- Second cosine coefficient $a_2$ of `8 (a + cos θ)^2 (b + cos θ)^2`. -/
noncomputable def quarticCoeff2 : ℝ := quarticTrigCoeff 8 quarticParamA quarticParamB 2

/-- Definitional expansion of `quarticCoeff2`. -/
theorem quarticCoeff2_def :
    quarticCoeff2 = quarticTrigCoeff 8 quarticParamA quarticParamB 2 := by rfl

/-- Exact rational evaluation of `quarticCoeff2`. -/
theorem quarticCoeff2_eq :
    quarticCoeff2 = 4 * (1 + 1.5315 ^ 2 + 4 * 1.5315 * 0.374949 + 0.374949 ^ 2) := by
  rw [quarticCoeff2_def, quarticParamA_def, quarticParamB_def, quarticTrigCoeff_two]
  norm_num

/-- Third cosine coefficient $a_3$ of `8 (a + cos θ)^2 (b + cos θ)^2`. -/
noncomputable def quarticCoeff3 : ℝ := quarticTrigCoeff 8 quarticParamA quarticParamB 3

/-- Definitional expansion of `quarticCoeff3`. -/
theorem quarticCoeff3_def :
    quarticCoeff3 = quarticTrigCoeff 8 quarticParamA quarticParamB 3 := by rfl

/-- Exact rational evaluation of `quarticCoeff3`. -/
theorem quarticCoeff3_eq : quarticCoeff3 = 4 * (1.5315 + 0.374949) := by
  rw [quarticCoeff3_def, quarticParamA_def, quarticParamB_def, quarticTrigCoeff_three]
  norm_num

/-- Pole isolation coefficient $A = a_1 + 3 a_3$. -/
noncomputable def zeroFreeA : ℝ := quarticCoeff1 + 3 * quarticCoeff3

/-- Definitional expansion of `zeroFreeA`. -/
theorem zeroFreeA_def : zeroFreeA = quarticCoeff1 + 3 * quarticCoeff3 := by rfl

/-- Exact rational evaluation of `zeroFreeA`. -/
theorem zeroFreeA_eq :
    zeroFreeA =
      4 * (1.5315 + 0.374949) * (3 + 4 * 1.5315 * 0.374949) + 3 * (4 * (1.5315 + 0.374949)) := by
  rw [zeroFreeA_def, quarticCoeff1_eq, quarticCoeff3_eq]

/-- Polar coefficient $B = 8 a^2 b^2 + a_2 + 2$. -/
noncomputable def zeroFreeB : ℝ := 8 * quarticParamA ^ 2 * quarticParamB ^ 2 + quarticCoeff2 + 2

/-- Definitional expansion of `zeroFreeB`. -/
theorem zeroFreeB_def :
    zeroFreeB = 8 * quarticParamA ^ 2 * quarticParamB ^ 2 + quarticCoeff2 + 2 := by rfl

/-- Exact rational evaluation of `zeroFreeB`. -/
theorem zeroFreeB_eq :
    zeroFreeB =
      8 * 1.5315 ^ 2 * 0.374949 ^ 2 +
        4 * (1 + 1.5315 ^ 2 + 4 * 1.5315 * 0.374949 + 0.374949 ^ 2) + 2 := by
  rw [zeroFreeB_def, quarticParamA_def, quarticParamB_def, quarticCoeff2_eq]

/-- Growth-term coefficient $C = a_1 + 2 a_2 + 13 a_3 + 32$. -/
noncomputable def zeroFreeC : ℝ := quarticCoeff1 + 2 * quarticCoeff2 + 13 * quarticCoeff3 + 32

/-- Definitional expansion of `zeroFreeC`. -/
theorem zeroFreeC_def :
    zeroFreeC = quarticCoeff1 + 2 * quarticCoeff2 + 13 * quarticCoeff3 + 32 := by rfl

/-- Exact rational evaluation of `zeroFreeC`. -/
theorem zeroFreeC_eq :
    zeroFreeC =
      4 * (1.5315 + 0.374949) * (3 + 4 * 1.5315 * 0.374949) +
        2 * (4 * (1 + 1.5315 ^ 2 + 4 * 1.5315 * 0.374949 + 0.374949 ^ 2)) +
        13 * (4 * (1.5315 + 0.374949)) + 32 := by
  rw [zeroFreeC_def, quarticCoeff1_eq, quarticCoeff2_eq, quarticCoeff3_eq]

/-! ### 2. Shared Ramified Prime-Sum Bound (Sections 6 & 7) -/

/-- Combined ramified prime sum and excess `log N` contribution appearing identically in both the
`|t| ≥ 1` and `γ / log(kN) < |t| < 1` quartic zero-free arguments. -/
noncomputable def ramifiedCombined (N : ℕ) (σ : ℝ) : ℝ :=
  -(quarticCoeff2 + 2) * ramifiedSumS N σ - 3 * ramifiedSumS1 N σ +
    4 * quarticCoeff3 * ramifiedSumR N σ + (quarticCoeff2 + 6) * ramifiedSumT1 N σ +
    5 * ramifiedSumR1 N σ - ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * Real.stechkinKappa *
      Real.log N

/-- Definitional expansion of `ramifiedCombined`. -/
theorem ramifiedCombined_def (N : ℕ) (σ : ℝ) :
    ramifiedCombined N σ =
      -(quarticCoeff2 + 2) * ramifiedSumS N σ - 3 * ramifiedSumS1 N σ +
        4 * quarticCoeff3 * ramifiedSumR N σ + (quarticCoeff2 + 6) * ramifiedSumT1 N σ +
        5 * ramifiedSumR1 N σ - ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * Real.stechkinKappa *
          Real.log N := by rfl

private lemma log_eq_sum_primeFactors_of_squarefree {N : ℕ} [NeZero N] (hN : Squarefree N) :
    Real.log N = ∑ p ∈ N.primeFactors, Real.log p := by
  have hprod_nat : ∏ p ∈ N.primeFactors, p = N := by
    have hfac := Nat.prod_factorization_pow_eq_self (NeZero.ne N)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc ∏ p ∈ N.primeFactors, p
        = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hne0 : N.factorization p ≠ 0 :=
            (Nat.Prime.factorization_pos_of_dvd hpp (NeZero.ne N)
              (Nat.dvd_of_mem_primeFactors hp)).ne'
          have hlt2 : N.factorization p < 2 := by
            by_contra hge
            have hle : 2 ≤ N.factorization p := le_of_not_gt hge
            have hdvd : p * p ∣ N :=
              (show p * p ∣ p ^ N.factorization p from by
                rw [← sq]; exact pow_dvd_pow p hle).trans
                (Nat.ordProj_dvd N p)
            exact hpp.ne_one (Nat.isUnit_iff.mp (hN p hdvd))
          have h1 : N.factorization p = 1 := by omega
          rw [h1, pow_one]
      _ = N := hfac
  have hprod_real : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast; rfl
  rw [hprod_real]
  exact Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

private noncomputable def primeUpperBound (p : ℕ) : ℝ :=
  -((quarticCoeff1 + 9 * quarticCoeff3) / 2) * 0.55278640 +
    (4 * quarticCoeff3 * 1.4142136 + 23 / 2) / ((p : ℝ) - 1) +
    (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
      (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1))

private lemma prime_rpow_half_inv_le {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 1 < u) :
    2 / ((p : ℝ) ^ (u + 1 / 2) - 1) ≤ Real.sqrt 2 / ((p : ℝ) ^ u - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpu : 0 < (p : ℝ) ^ u - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 (by linarith))
  have hs2_le_half : Real.sqrt 2 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hden : Real.sqrt 2 * ((p : ℝ) ^ u - 1) ≤ (p : ℝ) ^ (u + 1 / 2) - 1 := by
    have hmul : Real.sqrt 2 * ((p : ℝ) ^ u - 1) ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ u - 1 := by
      have h1 := mul_le_mul_of_nonneg_right hs2_le_half
        (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ)) u).le
      linarith
    have hadd : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ u = (p : ℝ) ^ (u + 1 / 2) := by
      rw [mul_comm, Real.rpow_add (by linarith)]
    linarith
  calc 2 / ((p : ℝ) ^ (u + 1 / 2) - 1)
      ≤ 2 / (Real.sqrt 2 * ((p : ℝ) ^ u - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) hpu) hden
    _ = (2 / Real.sqrt 2) / ((p : ℝ) ^ u - 1) := by rw [← div_div]
    _ = Real.sqrt 2 / ((p : ℝ) ^ u - 1) := by
        rw [show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 from by
          rw [div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]]

private lemma prime_rpow_add_one_inv_le {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 1 < u) :
    3 / ((p : ℝ) ^ (u + 1) - 1) ≤ (3 / 2) / ((p : ℝ) ^ u - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpu : 0 < (p : ℝ) ^ u - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 (by linarith))
  have hden : 2 * ((p : ℝ) ^ u - 1) ≤ (p : ℝ) ^ (u + 1) - 1 := by
    have hmul : 2 * (p : ℝ) ^ u ≤ (p : ℝ) * (p : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg (by linarith) u)
    have hadd : (p : ℝ) ^ (u + 1) = (p : ℝ) ^ u * (p : ℝ) := Real.rpow_add_one (by linarith) u
    linarith
  calc 3 / ((p : ℝ) ^ (u + 1) - 1)
      ≤ 3 / (2 * ((p : ℝ) ^ u - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos two_pos hpu) hden
    _ = (3 / 2) / ((p : ℝ) ^ u - 1) := by rw [← div_div]

private lemma prime_term_le_upper {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    -(quarticCoeff2 + 2) *
        (1 / ((p : ℝ) ^ σ - 1) - 1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) -
      3 * (3 * (1 / ((p : ℝ) ^ (σ + 1) - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)))) +
      4 * quarticCoeff3 * (2 * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)))) +
      (quarticCoeff2 + 6) *
        (1 / ((p : ℝ) ^ σ - 1) + 1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) +
      5 * (3 * (1 / ((p : ℝ) ^ (σ + 1) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)))) -
      ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * Real.stechkinKappa ≤
      primeUpperBound p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hσ₁ : 1 < Real.stechkinSigma₁ σ := hσ.trans (Real.lt_stechkinSigma₁ σ)
  have hφ_σ₁ : (8 / 5 : ℝ) < Real.stechkinSigma₁ σ := by
    have hgr : (1.6180339 : ℝ) < Real.goldenRatio := goldenRatio_bounds.1
    linarith [Real.goldenRatio_lt_stechkinSigma₁ hσ]
  have hs5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have hs1_nn : 0 ≤ 1 / ((p : ℝ) ^ (σ + 1) - 1) -
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)) := by
    have hp_lo : 1 < (p : ℝ) ^ (σ + 1) := Real.one_lt_rpow hp1 (by linarith)
    have hp_lt : (p : ℝ) ^ (σ + 1) ≤ (p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith [Real.lt_stechkinSigma₁ σ])
    have hs5_gt : 1 < Real.sqrt 5 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (sub_pos.mpr hp_lo) (by nlinarith))
  have hR_a := prime_rpow_half_inv_le hp hσ
  have hR_b : 2 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)) ≤
      Real.sqrt 2 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) := by
    have h := div_le_div_of_nonneg_right (prime_rpow_half_inv_le hp hσ₁) hs5.le
    simpa only [div_div, mul_comm _ (Real.sqrt 5)] using h
  have hR1_a := prime_rpow_add_one_inv_le hp hσ
  have hR1_b : 3 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)) ≤
      (3 / 2) / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) := by
    calc 3 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))
        = (3 / ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)) / Real.sqrt 5 := by
          rw [← div_div, div_right_comm]
      _ ≤ ((3 / 2) / ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) / Real.sqrt 5 :=
          div_le_div_of_nonneg_right (prime_rpow_add_one_inv_le hp hσ₁) hs5.le
      _ = (3 / 2) / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) := by
          rw [div_right_comm, div_div]
  have hq3_pos : 0 < quarticCoeff3 := by rw [quarticCoeff3_eq]; norm_num
  have hq2_pos : 0 < quarticCoeff2 := by rw [quarticCoeff2_eq]; norm_num
  have hq1_pos : 0 < quarticCoeff1 := by rw [quarticCoeff1_eq]; norm_num
  have h1 : 1 / ((p : ℝ) ^ σ - 1) ≤ 1 / ((p : ℝ) - 1) := by
    refine one_div_le_one_div_of_le (by linarith) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hp1.le hσ.le
  have h2 : 1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) ≤
      1 / (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1)) := by
    have hpow85 : (1 : ℝ) < (p : ℝ) ^ (8 / 5 : ℝ) := Real.one_lt_rpow hp1 (by norm_num)
    have hpow_le : (p : ℝ) ^ (8 / 5 : ℝ) ≤ (p : ℝ) ^ Real.stechkinSigma₁ σ :=
      Real.rpow_le_rpow_of_exponent_le hp1.le hφ_σ₁.le
    refine one_div_le_one_div_of_le (mul_pos (by norm_num) (sub_pos.mpr hpow85)) ?_
    exact mul_le_mul sqrt_five_bounds.1.le (by linarith) (sub_pos.mpr hpow85).le hs5.le
  have hkap : (0.55278640 : ℝ) ≤ Real.stechkinKappa := stechkinKappa_bounds.1.le
  have hs2_hi : Real.sqrt 2 ≤ 1.4142136 := sqrt_two_bounds.2.le
  have hR_bound : 2 * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1))) ≤
      Real.sqrt 2 * (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by
    linarith [show 2 * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1)) = 2 / ((p : ℝ) ^ (σ + 1 / 2) - 1) by ring,
      show 2 * (1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1))) =
        2 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)) by ring,
      show Real.sqrt 2 * (1 / ((p : ℝ) ^ σ - 1)) = Real.sqrt 2 / ((p : ℝ) ^ σ - 1) by ring,
      show Real.sqrt 2 * (1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) =
        Real.sqrt 2 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) by ring]
  have hR1_bound : 3 * (1 / ((p : ℝ) ^ (σ + 1) - 1) +
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) ≤
      (3 / 2) * (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by
    linarith [show 3 * (1 / ((p : ℝ) ^ (σ + 1) - 1)) = 3 / ((p : ℝ) ^ (σ + 1) - 1) by ring,
      show 3 * (1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) =
        3 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)) by ring,
      show (3 / 2 : ℝ) * (1 / ((p : ℝ) ^ σ - 1)) = (3 / 2) / ((p : ℝ) ^ σ - 1) by ring,
      show (3 / 2 : ℝ) * (1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) =
        (3 / 2) / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)) by ring]
  have hc1_pos : 0 ≤ 4 * quarticCoeff3 * Real.sqrt 2 + 23 / 2 := by positivity
  have hc2_pos : 0 ≤ 4 * quarticCoeff3 * Real.sqrt 2 + 2 * quarticCoeff2 + 31 / 2 := by positivity
  have hc1_le :
      4 * quarticCoeff3 * Real.sqrt 2 + 23 / 2 ≤ 4 * quarticCoeff3 * 1.4142136 + 23 / 2 := by
    nlinarith
  have hc2_le : 4 * quarticCoeff3 * Real.sqrt 2 + 2 * quarticCoeff2 + 31 / 2 ≤
      4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2 := by
    nlinarith
  have hm1 := mul_le_mul_of_nonneg_left h1 hc1_pos
  have hm2 := mul_le_mul_of_nonneg_left h2 hc2_pos
  have hp_inv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
  have hp85_inv_nn : (0 : ℝ) ≤ 1 / (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1)) := by
    have : 1 < (p : ℝ) ^ (8 / 5 : ℝ) := Real.one_lt_rpow hp1 (by norm_num)
    positivity
  have hn1 := mul_le_mul_of_nonneg_right hc1_le hp_inv_nn
  have hn2 := mul_le_mul_of_nonneg_right hc2_le hp85_inv_nn
  have hk_mul : ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * 0.55278640 ≤
      ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * Real.stechkinKappa := by
    nlinarith
  have hR_mul : 4 * quarticCoeff3 * (2 * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)))) ≤
      4 * quarticCoeff3 * (Real.sqrt 2 * (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)))) :=
    mul_le_mul_of_nonneg_left hR_bound (by positivity)
  dsimp only [primeUpperBound]
  linarith [show (4 * quarticCoeff3 * Real.sqrt 2 + 23 / 2) * (1 / ((p : ℝ) - 1)) =
      (4 * quarticCoeff3 * Real.sqrt 2 + 23 / 2) / ((p : ℝ) - 1) by ring,
    show (4 * quarticCoeff3 * 1.4142136 + 23 / 2) * (1 / ((p : ℝ) - 1)) =
      (4 * quarticCoeff3 * 1.4142136 + 23 / 2) / ((p : ℝ) - 1) by ring,
    show (4 * quarticCoeff3 * Real.sqrt 2 + 2 * quarticCoeff2 + 31 / 2) *
        (1 / (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1))) =
      (4 * quarticCoeff3 * Real.sqrt 2 + 2 * quarticCoeff2 + 31 / 2) /
        (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1)) by ring,
    show (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) *
        (1 / (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1))) =
      (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
        (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1)) by ring]

private lemma rat_le_prime_rpow_eight_fifths {p : ℕ} {c : ℝ} (_hp : 1 ≤ p) (hc : 0 ≤ c)
    (hpow : c ^ (5 : ℕ) ≤ (p : ℝ) ^ (8 : ℕ)) : c ≤ (p : ℝ) ^ (8 / 5 : ℝ) := by
  rw [← Real.rpow_le_rpow_iff hc (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (by norm_num : (0 : ℝ) < 5),
    ← Real.rpow_mul (Nat.cast_nonneg p), show (8 / 5 : ℝ) * 5 = (8 : ℕ) by norm_num]
  change (c ^ ((5 : ℕ) : ℝ)) ≤ (p : ℝ) ^ ((8 : ℕ) : ℝ)
  rw [Real.rpow_natCast, Real.rpow_natCast]
  exact hpow

private lemma primeUpperBound_two_le : primeUpperBound 2 ≤ 47.599 := by
  have hp : (3.0314 : ℝ) ≤ (2 : ℝ) ^ (8 / 5 : ℝ) :=
    rat_le_prime_rpow_eight_fifths (by norm_num) (by norm_num) (by norm_num)
  have hdiv : (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
      (2.2360679 * ((2 : ℝ) ^ (8 / 5 : ℝ) - 1)) ≤
      (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
        (2.2360679 * (3.0314 - 1)) := by
    refine div_le_div_of_nonneg_left ?_ (by norm_num) (by linarith)
    rw [quarticCoeff2_eq, quarticCoeff3_eq]; norm_num
  rw [quarticCoeff2_eq, quarticCoeff3_eq] at hdiv
  dsimp only [primeUpperBound]
  rw [quarticCoeff1_eq, quarticCoeff2_eq, quarticCoeff3_eq]
  norm_num at hdiv ⊢
  linarith

private lemma primeUpperBound_three_le : primeUpperBound 3 ≤ 6.960 := by
  have hp : (5.7995 : ℝ) ≤ (3 : ℝ) ^ (8 / 5 : ℝ) :=
    rat_le_prime_rpow_eight_fifths (by norm_num) (by norm_num) (by norm_num)
  have hdiv : (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
      (2.2360679 * ((3 : ℝ) ^ (8 / 5 : ℝ) - 1)) ≤
      (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
        (2.2360679 * (5.7995 - 1)) := by
    refine div_le_div_of_nonneg_left ?_ (by norm_num) (by linarith)
    rw [quarticCoeff2_eq, quarticCoeff3_eq]; norm_num
  rw [quarticCoeff2_eq, quarticCoeff3_eq] at hdiv
  dsimp only [primeUpperBound]
  rw [quarticCoeff1_eq, quarticCoeff2_eq, quarticCoeff3_eq]
  norm_num at hdiv ⊢
  linarith

private lemma primeUpperBound_of_five_le {p : ℕ} (hp5 : 5 ≤ p) : primeUpperBound p ≤ 0 := by
  have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have h5_rpow : (13.1326 : ℝ) ≤ (5 : ℝ) ^ (8 / 5 : ℝ) :=
    rat_le_prime_rpow_eight_fifths (by norm_num) (by norm_num) (by norm_num)
  have hp_rpow : (13.1326 : ℝ) ≤ (p : ℝ) ^ (8 / 5 : ℝ) :=
    h5_rpow.trans (Real.rpow_le_rpow (by norm_num) hp5r (by norm_num))
  have hc1 : 0 ≤ 4 * quarticCoeff3 * 1.4142136 + 23 / 2 := by rw [quarticCoeff3_eq]; norm_num
  have hc2 : 0 ≤ 4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2 := by
    rw [quarticCoeff2_eq, quarticCoeff3_eq]; norm_num
  have hd1 : (4 * quarticCoeff3 * 1.4142136 + 23 / 2) / ((p : ℝ) - 1) ≤
      (4 * quarticCoeff3 * 1.4142136 + 23 / 2) / ((5 : ℝ) - 1) :=
    div_le_div_of_nonneg_left hc1 (by norm_num) (by linarith)
  have hd2 : (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
      (2.2360679 * ((p : ℝ) ^ (8 / 5 : ℝ) - 1)) ≤
      (4 * quarticCoeff3 * 1.4142136 + 2 * quarticCoeff2 + 31 / 2) /
        (2.2360679 * (13.1326 - 1)) :=
    div_le_div_of_nonneg_left hc2 (by norm_num) (by linarith)
  rw [quarticCoeff3_eq] at hd1
  rw [quarticCoeff2_eq, quarticCoeff3_eq] at hd2
  dsimp only [primeUpperBound]
  rw [quarticCoeff1_eq, quarticCoeff2_eq, quarticCoeff3_eq]
  norm_num at hd1 hd2 ⊢
  linarith

/-- Uniform upper bound on `ramifiedCombined N σ` for every squarefree `N ≥ 1` and `1 < σ`. -/
theorem ramifiedCombined_le {N : ℕ} [NeZero N] (hN : Squarefree N) {σ : ℝ} (hσ : 1 < σ) :
    ramifiedCombined N σ ≤ 40.64 := by
  have hlogN := log_eq_sum_primeFactors_of_squarefree hN
  rw [ramifiedCombined_def, ramifiedSumS_apply, ramifiedSumS1_apply, ramifiedSumR_apply,
    ramifiedSumT1_apply, ramifiedSumR1_apply, hlogN, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hrew : ∀ p ∈ N.primeFactors,
      -(quarticCoeff2 + 2) * (Real.log p * (1 / ((p : ℝ) ^ σ - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)))) -
      3 * (3 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1) - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)))) +
      4 * quarticCoeff3 * (2 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)))) +
      (quarticCoeff2 + 6) * (Real.log p * (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)))) +
      5 * (3 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)))) -
      ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * Real.stechkinKappa * Real.log p ≤
      Real.log p * primeUpperBound p := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlog_nn : 0 ≤ Real.log p := (Real.log_pos (by exact_mod_cast hpp.one_lt)).le
    have hpt := mul_le_mul_of_nonneg_left (prime_term_le_upper hpp hσ) hlog_nn
    linarith
  have hsum_le :
      (∑ p ∈ N.primeFactors, -(quarticCoeff2 + 2) * (Real.log p * (1 / ((p : ℝ) ^ σ - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))))) -
      (∑ p ∈ N.primeFactors, 3 * (3 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1) - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))))) +
      (∑ p ∈ N.primeFactors, 4 * quarticCoeff3 *
        (2 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
          1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1))))) +
      (∑ p ∈ N.primeFactors, (quarticCoeff2 + 6) * (Real.log p * (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))))) +
      (∑ p ∈ N.primeFactors, 5 * (3 * Real.log p * (1 / ((p : ℝ) ^ (σ + 1) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))))) -
      (∑ p ∈ N.primeFactors, ((quarticCoeff1 + 9 * quarticCoeff3) / 2) * Real.stechkinKappa *
        Real.log p) ≤
      ∑ p ∈ N.primeFactors, Real.log p * primeUpperBound p := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hrew
  have hsplit : ∑ p ∈ N.primeFactors, Real.log p * primeUpperBound p ≤
      47.599 * 0.69314719 + 6.960 * 1.0986123 := by
    have hsub : ∑ p ∈ N.primeFactors, Real.log p * primeUpperBound p ≤
        ∑ p ∈ ({2, 3} : Finset ℕ),
          (if p ∈ N.primeFactors then Real.log (p : ℕ) * primeUpperBound p else 0) := by
      have hite : ∀ p ∈ N.primeFactors, p ∉ ({2, 3} : Finset ℕ) →
          Real.log p * primeUpperBound p ≤ 0 := fun p hp hnot ↦ by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp2 := hpp.two_le
        have hne2 : p ≠ 2 := fun h ↦ hnot (by simp [h])
        have hne3 : p ≠ 3 := fun h ↦ hnot (by simp [h])
        have hne4 : p ≠ 4 := fun h ↦ by rw [h] at hpp; norm_num at hpp
        have hp5 : 5 ≤ p := by omega
        exact mul_nonpos_of_nonneg_of_nonpos
          (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (primeUpperBound_of_five_le hp5)
      calc ∑ p ∈ N.primeFactors, Real.log p * primeUpperBound p
          ≤ ∑ p ∈ N.primeFactors ∩ ({2, 3} : Finset ℕ), Real.log p * primeUpperBound p := by
            have hsdiff_sum := Finset.sum_sdiff
              (f := fun p : ℕ ↦ Real.log (p : ℕ) * primeUpperBound p)
              (Finset.inter_subset_left : N.primeFactors ∩ ({2, 3} : Finset ℕ) ⊆ N.primeFactors)
            have hsdiff_nonpos : ∑ p ∈ N.primeFactors \ (N.primeFactors ∩ ({2, 3} : Finset ℕ)),
                Real.log p * primeUpperBound p ≤ 0 := Finset.sum_nonpos fun p hp ↦ by
              have hmem := Finset.mem_sdiff.mp hp
              exact hite p hmem.1 (fun h23 ↦ hmem.2 (Finset.mem_inter.mpr ⟨hmem.1, h23⟩))
            linarith
        _ = ∑ p ∈ ({2, 3} : Finset ℕ),
              (if p ∈ N.primeFactors then Real.log (p : ℕ) * primeUpperBound p else 0) := by
            rw [Finset.sum_ite_mem, Finset.inter_comm]
    rw [Finset.sum_pair (by norm_num)] at hsub
    have h2 : (if 2 ∈ N.primeFactors then Real.log (2 : ℕ) * primeUpperBound 2 else 0) ≤
        47.599 * 0.69314719 := by
      split_ifs
      · have hlog2 : Real.log (2 : ℕ) ≤ 0.69314719 := by simpa using log_two_bounds.2.le
        calc Real.log (2 : ℕ) * primeUpperBound 2
            ≤ Real.log (2 : ℕ) * 47.599 :=
              mul_le_mul_of_nonneg_left primeUpperBound_two_le (Real.log_nonneg (by norm_num))
          _ ≤ 0.69314719 * 47.599 := mul_le_mul_of_nonneg_right hlog2 (by norm_num)
          _ = 47.599 * 0.69314719 := by ring
      · norm_num
    have h3 : (if 3 ∈ N.primeFactors then Real.log (3 : ℕ) * primeUpperBound 3 else 0) ≤
        6.960 * 1.0986123 := by
      split_ifs
      · have hlog3 : Real.log (3 : ℕ) ≤ 1.0986123 := by simpa using log_three_bounds.2.le
        calc Real.log (3 : ℕ) * primeUpperBound 3
            ≤ Real.log (3 : ℕ) * 6.960 :=
              mul_le_mul_of_nonneg_left primeUpperBound_three_le (Real.log_nonneg (by norm_num))
          _ ≤ 1.0986123 * 6.960 := mul_le_mul_of_nonneg_right hlog3 (by norm_num)
          _ = 6.960 * 1.0986123 := by ring
      · norm_num
    exact hsub.trans (add_le_add h2 h3)
  linarith [show (47.599 : ℝ) * 0.69314719 + 6.960 * 1.0986123 ≤ 40.64 by norm_num]

/-! ### 3. Section 6 Main Theorem: Zero-Free Region for $|t| \ge 1$ -/

/-- Strict Section 6 zero-free region for `|t| ≥ 1`: if `lFunction (f.symmPowerLData 1)
(β + i t) = 0` with `1 / 2 < β` and `1 ≤ |t|`, then
`β < 1 - 1 / (16.7053 * Real.log (k * N * |t|))`. -/
theorem zero_free_large_t_lt {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (ht : 1 ≤ |t|) :
    β < 1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ) * |t|)) := by
  have hkN4 : (4 : ℝ) ≤ (k : ℝ) * (N : ℝ) := four_le_weight_mul_level hk hkeven f
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ht_pos : 0 < |t| := by linarith
  have hkNt4 : (4 : ℝ) ≤ (k : ℝ) * (N : ℝ) * |t| := by nlinarith
  set L : ℝ := Real.log ((k : ℝ) * (N : ℝ) * |t|)
  have hL_ge : 1.38629436 ≤ L := by
    have hl4 : Real.log (4 : ℝ) ≤ L := Real.log_le_log (by norm_num) hkNt4
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [log_two_bounds.1]
  have hL_pos : 0 < L := by linarith
  set r : ℝ := 0.1175
  set σ : ℝ := 1 + r / L
  have hr_pos : 0 < r := by norm_num [r]
  have hσ₁ : 1 < σ := lt_add_of_pos_right 1 (div_pos hr_pos hL_pos)
  have hσ115 : σ < 1.15 := by
    have hrL : r / L ≤ 0.1175 / 1.38629436 :=
      div_le_div_of_nonneg_left hr_pos.le (by norm_num) hL_ge
    dsimp [σ, r]; linarith
  have hσφ : σ < Real.goldenRatio := by linarith [goldenRatio_bounds.1]
  by_contra hnot
  have hβ_ge : 1 - 1 / (16.7053 * L) ≤ β := not_lt.mp hnot
  have hcomp : (f.symmPowerLData 1).completed ((β : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    have hγ := f.symmPowerLData_gammaFactor_ne_zero_of_re_pos hk 1
      (s := (β : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
    rw [HasMeromorphicContinuation.completed_eq_mul_lFunction
        (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ) (by simp) hγ, hz, mul_zero]
  have hβ_le1 : β ≤ 1 := by
    simpa using (f.symmPowerLData_one_zero_strip hk hχ _ hcomp).2
  set c : ℝ := (1 - β) * L
  have hc_nn : 0 ≤ c := mul_nonneg (by linarith) hL_pos.le
  have hc_le : c ≤ 1 / 16.7053 := by
    have h1 : 1 - β ≤ 1 / (16.7053 * L) := by linarith
    calc c = (1 - β) * L := rfl
      _ ≤ (1 / (16.7053 * L)) * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
      _ = 1 / 16.7053 := by field_simp [hL_pos.ne']
  have hpos_comb := quartic_positivity hN hk hkeven f hχ hσ₁ t quarticParamA quarticParamB
  dsimp only at hpos_comb
  rw [← quarticCoeff1_def, ← quarticCoeff2_def, ← quarticCoeff3_def] at hpos_comb
  have hb0 := stechkinDiff_zero_bound f hσ₁ hσφ
  have hb20 := stechkinDiff_two_zero_bound hN hk hkeven f hχ hσ₁ hσ115
  have hb40 := stechkinDiff_four_zero_bound hN hk hkeven f hχ hσ₁ hσ115
  have hb1 := stechkinDiff_one_ge_bound hk hkeven f hχ hz hβ hσ₁ hσφ ht
  have hb3 := stechkinDiff_three_ge_bound hN hk hkeven f hχ hz hβ hσ₁ hσφ ht
  have hb22 := stechkinDiff_two_two_ge_bound hN hk hkeven f hχ hσ₁ hσ115 ht
  have hb42 := stechkinDiff_four_two_ge_bound hN hk hkeven f hχ hσ₁ hσ115 ht
  have hb33 := stechkinDiff_three_three_mul_ge_bound hN hk hkeven f hχ hz hβ hσ₁ hσφ ht
  have hb44 := stechkinDiff_four_four_ge_bound hN hk hkeven f hχ hσ₁ hσ115 ht
  have ha2_sub : 0 ≤ quarticCoeff2 - 4 := by rw [quarticCoeff2_eq]; norm_num
  have ha1_sub : 0 ≤ quarticCoeff1 - 3 * quarticCoeff3 := by
    rw [quarticCoeff1_eq, quarticCoeff3_eq]; norm_num
  have ha3_nn : 0 ≤ quarticCoeff3 := by rw [quarticCoeff3_eq]; norm_num
  have h8ab_nn : 0 ≤ 8 * quarticParamA ^ 2 * quarticParamB ^ 2 := by positivity
  have hm0 := mul_le_mul_of_nonneg_left hb0 h8ab_nn
  have hm20 := mul_le_mul_of_nonneg_left hb20 ha2_sub
  have hm40 : 3 * stechkinDiff f 4 σ 0 ≤
      3 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ) :=
    mul_le_mul_of_nonneg_left hb40 (by norm_num)
  have hm1 := mul_le_mul_of_nonneg_left hb1 ha1_sub
  have hm3 := mul_le_mul_of_nonneg_left hb3 (by linarith : 0 ≤ 3 * quarticCoeff3)
  have hm22 := mul_le_mul_of_nonneg_left hb22 ha2_sub
  have hm42 : 4 * stechkinDiff f 4 σ (2 * t) ≤
      4 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        8 * Real.stechkinKappa * Real.log |t| - 1.63101 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ) :=
    mul_le_mul_of_nonneg_left hb42 (by norm_num)
  have hm33 := mul_le_mul_of_nonneg_left hb33 ha3_nn
  have hsum_all := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add hm0 hm20) hm40) hm1) hm3) hm22) hm42) hm33) hb44
  have hnonneg_sum : 0 ≤
      8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (1 / (σ - 1) - 0.601655) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          1 / (σ - 1) - 1.66308 - ramifiedSumS N σ) +
        3 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ) +
        (quarticCoeff1 - 3 * quarticCoeff3) * (Real.stechkinKappa / 2 * Real.log N +
          Real.stechkinKappa * Real.log |t| + Real.stechkinKappa * Real.log k -
          1 / (σ - β) - 0.48973) +
        3 * quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log |t| + 4 * Real.stechkinKappa * Real.log k -
          2 / (σ - β) - 1.9409 + ramifiedSumR N σ) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          2 * Real.stechkinKappa * Real.log |t| - 0.292925 + ramifiedSumT1 N σ) +
        4 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          8 * Real.stechkinKappa * Real.log |t| - 1.63101 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) +
        quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log |t| + 4 * Real.stechkinKappa * Real.log k + 1.20626 +
          ramifiedSumR N σ) +
        (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          8 * Real.stechkinKappa * Real.log |t| - 0.410404 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) :=
    hpos_comb.trans hsum_all
  have hlog_eq : L = Real.log k + Real.log N + Real.log |t| := by
    dsimp [L]
    rw [Real.log_mul (mul_pos hk_pos hN_pos).ne' ht_pos.ne',
      Real.log_mul hk_pos.ne' hN_pos.ne']
  have hram := ramifiedCombined_le hN hσ₁
  have hC_err :
      8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (-0.601655) +
        (quarticCoeff2 - 4) * (-1.66308) + 3 * (-5.42237) +
        (quarticCoeff1 - 3 * quarticCoeff3) * (-0.48973) +
        3 * quarticCoeff3 * (-1.9409) + (quarticCoeff2 - 4) * (-0.292925) +
        4 * (-1.63101) + quarticCoeff3 * 1.20626 + (-0.410404) ≤ -105.993 := by
    rw [quarticParamA_def, quarticParamB_def, quarticCoeff1_eq, quarticCoeff2_eq, quarticCoeff3_eq]
    norm_num
  have h_id :
      8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (1 / (σ - 1) - 0.601655) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          1 / (σ - 1) - 1.66308 - ramifiedSumS N σ) +
        3 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ) +
        (quarticCoeff1 - 3 * quarticCoeff3) * (Real.stechkinKappa / 2 * Real.log N +
          Real.stechkinKappa * Real.log |t| + Real.stechkinKappa * Real.log k -
          1 / (σ - β) - 0.48973) +
        3 * quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log |t| + 4 * Real.stechkinKappa * Real.log k -
          2 / (σ - β) - 1.9409 + ramifiedSumR N σ) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          2 * Real.stechkinKappa * Real.log |t| - 0.292925 + ramifiedSumT1 N σ) +
        4 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          8 * Real.stechkinKappa * Real.log |t| - 1.63101 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) +
        quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log |t| + 4 * Real.stechkinKappa * Real.log k + 1.20626 +
          ramifiedSumR N σ) +
        (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          8 * Real.stechkinKappa * Real.log |t| - 0.410404 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) =
      zeroFreeB / (σ - 1) - zeroFreeA / (σ - β) + zeroFreeC * Real.stechkinKappa * L +
        ramifiedCombined N σ +
        (8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (-0.601655) +
          (quarticCoeff2 - 4) * (-1.66308) + 3 * (-5.42237) +
          (quarticCoeff1 - 3 * quarticCoeff3) * (-0.48973) +
          3 * quarticCoeff3 * (-1.9409) + (quarticCoeff2 - 4) * (-0.292925) +
          4 * (-1.63101) + quarticCoeff3 * 1.20626 + (-0.410404)) := by
    rw [zeroFreeA_def, zeroFreeB_def, zeroFreeC_def, ramifiedCombined_def, hlog_eq]
    ring
  have hcomb : zeroFreeA / (σ - β) ≤
      zeroFreeB / (σ - 1) + zeroFreeC * Real.stechkinKappa * L := by
    linarith [hnonneg_sum, h_id, hram, hC_err]
  have hσ_sub_β : σ - β = (r + c) / L := by
    dsimp [σ, c]; field_simp [hL_pos.ne']; ring
  have hσ_sub_1 : σ - 1 = r / L := by dsimp [σ]; ring
  rw [hσ_sub_β, hσ_sub_1, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm zeroFreeA L,
    mul_comm zeroFreeB L] at hcomb
  have hmul : (zeroFreeA / (r + c)) * L ≤ (zeroFreeB / r + zeroFreeC * Real.stechkinKappa) * L := by
    have h1 : zeroFreeA / (r + c) * L = L * zeroFreeA / (r + c) := by ring
    have h2 : (zeroFreeB / r + zeroFreeC * Real.stechkinKappa) * L =
        L * zeroFreeB / r + zeroFreeC * Real.stechkinKappa * L := by ring
    linarith [hcomb, h1, h2]
  have hdiv : zeroFreeA / (r + c) ≤ zeroFreeB / r + zeroFreeC * Real.stechkinKappa :=
    le_of_mul_le_mul_right hmul hL_pos
  have hmono : zeroFreeA / (r + 1 / 16.7053) ≤ zeroFreeA / (r + c) := by
    have hA_nn : 0 ≤ zeroFreeA := by rw [zeroFreeA_eq]; norm_num
    exact div_le_div_of_nonneg_left hA_nn (by positivity) (by linarith)
  have hC_nn : 0 ≤ zeroFreeC := by rw [zeroFreeC_eq]; norm_num
  have hkap_le : zeroFreeC * Real.stechkinKappa ≤ zeroFreeC * 0.55278641 :=
    mul_le_mul_of_nonneg_left stechkinKappa_bounds.2.le hC_nn
  have hnum : zeroFreeB / r + zeroFreeC * 0.55278641 < zeroFreeA / (r + 1 / 16.7053) := by
    rw [zeroFreeA_eq, zeroFreeB_eq, zeroFreeC_eq]; dsimp [r]; norm_num
  linarith

/-- Section 6 zero-free region for `|t| ≥ 1`: if `lFunction (f.symmPowerLData 1) (β + i t) = 0`
with `1 / 2 < β` and `1 ≤ |t|`, then `β ≤ 1 - 1 / (16.7053 * Real.log (k * N * |t|))`. -/
theorem zero_free_large_t {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (ht : 1 ≤ |t|) :
    β ≤ 1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ) * |t|)) :=
  (zero_free_large_t_lt hN hk hkeven f hχ hz hβ ht).le

end Papers.arxiv_2509_20873
