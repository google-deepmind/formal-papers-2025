module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticConcentration
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2509_12356.GenUStatDefs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Reciprocal Binomial Bounds and Zero-Count Centering Transfer

Finite-sample reciprocal binomial moment and Chernoff tail bounds together with zero-count
centering transfer (`Supp_VarEst_incompl.tex`, lines 638--655, `lem:reciprocal_binomial_good_count`,
`lem:incompl_zero_count_centering_transfer`) under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Asymptotics Topology

namespace Papers.arxiv_2509_12356

private lemma hasLaw_natCast_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℕ} {n : ℕ} {p : unitInterval} (hB : HasLaw B Bin(n, p) P) :
    HasLaw (fun ω ↦ (B ω : ℝ)) Bin(ℝ, n, p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hB

private lemma memLp_comp_hasLaw {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] {P : Measure Ω} {ν : Measure α} {X : Ω → α} {q : ℝ≥0∞}
    (hX : HasLaw X ν P) (f : α → E) (hf : MemLp f q ν) : MemLp (fun ω ↦ f (X ω)) q P :=
  (memLp_map_measure_iff (hX.map_eq.symm ▸ hf.aestronglyMeasurable) hX.aemeasurable).mp
    (hX.map_eq.symm ▸ hf)

private lemma memLp_natCast_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℕ} {n : ℕ} {p : unitInterval} (hB : HasLaw (fun ω ↦ (B ω : ℝ)) Bin(ℝ, n, p) P) :
    MemLp (fun ω ↦ (B ω : ℝ)) 2 P :=
  memLp_comp_hasLaw hB id
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_map_cast_binomial _))

private lemma memLp_one_add_pow_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(n, p) P) (k : ℕ) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ ((1 + B ω : ℕ) : ℝ) ^ k) q P := by
  refine memLp_comp_hasLaw hB (fun j : ℕ ↦ ((1 + j : ℕ) : ℝ) ^ k) (memLp_of_bounded (a := 0)
    (b := (1 + n : ℝ) ^ k) ?_ Measurable.of_discrete.aestronglyMeasurable q)
  filter_upwards [ae_le_of_hasLaw_binomial HasLaw.id] with j hj
  exact ⟨by positivity, pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_left hj 1) k⟩

private lemma nullMeasurableSet_preimage_discrete {Ω δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace δ] [DiscreteMeasurableSpace δ] {P : Measure Ω} {f : Ω → δ}
    (hf : AEMeasurable f P) (S : Set δ) : NullMeasurableSet (f ⁻¹' S) P :=
  (hf.measurable_mk (MeasurableSet.of_discrete (s := S))).nullMeasurableSet.congr
    (hf.ae_eq_mk.mono fun _ h ↦ iff_of_eq (congrArg (· ∈ S) h.symm))

private lemma integrable_comp_discrete_bounded {Ω δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace δ] [DiscreteMeasurableSpace δ] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → δ} (hf : AEMeasurable f P) (g : δ → ℝ) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun ω ↦ g (f ω)) P :=
  (integrable_const C).mono' (Measurable.of_discrete.comp_aemeasurable hf).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC (f ω))

private lemma integral_indicator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : NullMeasurableSet S P) :
    ∫ ω, S.indicator (1 : Ω → ℝ) ω ∂P = P.real S := by
  rw [show S.indicator (1 : Ω → ℝ) = S.indicator (fun _ ↦ 1) from rfl,
    integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_mul_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {S : Set Ω} (hf : MemLp f 2 P)
    (hS : NullMeasurableSet S P) :
    ∫ ω, f ω * S.indicator 1 ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (P.real S) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf
    ((memLp_const (1 : ℝ)).indicator hS : MemLp (S.indicator 1) 2 P)
  have h1 : (fun ω ↦ S.indicator (1 : Ω → ℝ) ω ^ 2) = S.indicator 1 := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  have hint1 : ∫ x, S.indicator (1 : Ω → ℝ) x ^ 2 ∂P = P.real S := by
    rw [show (fun x ↦ S.indicator (1 : Ω → ℝ) x ^ 2) = S.indicator 1 from h1,
      integral_indicator_one hS]
  rw [hint1] at hcs
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma integral_le_sq_mul_exp_of_le_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {S : Set Ω} {M R : ℝ} (hf : Integrable f P)
    (hS : NullMeasurableSet S P) (hpt : ∀ ω, f ω ≤ S.indicator (fun _ ↦ M ^ 2) ω)
    (hP : P.real S ≤ Real.exp (-R)) : ∫ ω, f ω ∂P ≤ M ^ 2 * Real.exp (-R) :=
  (integral_mono hf ((integrable_const _).indicator₀ hS) hpt).trans <| by
    rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hP (sq_nonneg M)

private lemma exp_neg_div_le_pow {μ c : ℝ} (hc : 0 < c) (hμ : 0 < μ) (k : ℕ) :
    Real.exp (-μ / c) ≤ (Nat.factorial k : ℝ) * c ^ k * μ ^ (-(k : ℤ)) := by
  have he := Real.pow_div_factorial_le_exp (μ / c) (div_pos hμ hc).le k
  rw [neg_div, Real.exp_neg, zpow_neg, zpow_natCast,
    inv_le_comm₀ (Real.exp_pos _) (by positivity),
    show ((Nat.factorial k : ℝ) * c ^ k * (μ ^ k)⁻¹)⁻¹ = (μ / c) ^ k / (Nat.factorial k : ℝ)
      from by rw [div_pow]; field_simp [(pow_pos hc k).ne', (pow_pos hμ k).ne']]
  exact he

private lemma pow_pred_mul_exp_neg_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k * Real.exp (-x) ≤ (Nat.factorial (k + 1) : ℝ) / x := by
  have he := Real.pow_div_factorial_le_exp x hx.le (k + 1)
  rw [div_le_iff₀ (by positivity), pow_succ'] at he; rw [Real.exp_neg, le_div_iff₀ hx]
  calc x ^ k * (Real.exp x)⁻¹ * x = (x * x ^ k) * (Real.exp x)⁻¹ := by ring
    _ ≤ (Real.exp x * (Nat.factorial (k + 1) : ℝ)) * (Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_right he (by positivity)
    _ = (Nat.factorial (k + 1) : ℝ) := by field_simp [(Real.exp_pos x).ne']

/-! ### 1. Chao--Strawderman Reciprocal Binomial Expectation -/

section ReciprocalBinomial

/-- Exact Chao--Strawderman reciprocal binomial identity. -/
theorem integral_inv_one_add_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    {p : unitInterval} (hp : 0 < (p : ℝ)) (hB : HasLaw B Bin(m - 1, p) P) :
    ∫ ω, ((1 + B ω : ℕ) : ℝ)⁻¹ ∂P = (1 - (1 - (p : ℝ)) ^ m) / ((m : ℝ) * (p : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [Nat.add_sub_cancel] at hB
  rw [← integral_map (f := fun k : ℕ ↦ ((1 + k : ℕ) : ℝ)⁻¹) hB.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hB.map_eq, integral_binomial,
    ← n.range_succ_eq_Iic, eq_div_iff (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * (p : ℝ)).ne']
  calc (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (p : ℝ) ^ k *
        (1 - (p : ℝ)) ^ (n - k)) • ((1 + k : ℕ) : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ) * (p : ℝ))
      = ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
          (1 - (p : ℝ)) ^ ((n + 1) - (k + 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (1 + (k : ℝ)) ≠ 0 := by positivity
        rw [show n + 1 - (k + 1) = n - k from by omega, smul_eq_mul,
          show ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * ((1 + k : ℕ) : ℝ)⁻¹ *
            (((n + 1 : ℕ) : ℝ) * (p : ℝ)) = (((n + 1) * n.choose k : ℕ) : ℝ) *
              ((1 + (k : ℝ))⁻¹ * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k))
            from by push_cast; rw [pow_succ]; ring, Nat.add_one_mul_choose_eq n k]
        push_cast; field_simp [hk]; ring
    _ = ((p : ℝ) + (1 - (p : ℝ))) ^ (n + 1) - (1 - (p : ℝ)) ^ (n + 1) := by
        rw [add_pow, eq_sub_iff_add_eq]; conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, tsub_zero, one_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 - (1 - (p : ℝ)) ^ (n + 1) := by ring

/-- Chao--Strawderman upper bound $\mathbb{E}[(1 + B)^{-1}] \le (mp)^{-1}$. -/
theorem integral_inv_one_add_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    {p : unitInterval} (hp : 0 < (p : ℝ)) (hB : HasLaw B Bin(m - 1, p) P) :
    ∫ ω, ((1 + B ω : ℕ) : ℝ)⁻¹ ∂P ≤ ((m : ℝ) * (p : ℝ))⁻¹ := by
  rw [integral_inv_one_add_of_hasLaw_binomial hm hp hB, ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) m))
    (mul_nonneg (Nat.cast_nonneg m) hp.le)

/-- Mean-deviation ratio bound $\mathbb{E}[(mp - (1 + B))^2 / (1 + B)] \le 1 - p$. -/
theorem integral_sub_sq_div_one_add_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    {p : unitInterval} (hp : 0 < (p : ℝ)) (hB : HasLaw B Bin(m - 1, p) P) :
    ∫ ω, ((m : ℝ) * (p : ℝ) - ((1 + B ω : ℕ) : ℝ)) ^ 2 / ((1 + B ω : ℕ) : ℝ) ∂P ≤
      1 - (p : ℝ) := by
  let μ : ℝ := (m : ℝ) * (p : ℝ); have hμ_pos : 0 < μ := by positivity
  have hB_real := hasLaw_natCast_binomial hB
  have hB_int : Integrable (fun ω ↦ (B ω : ℝ)) P :=
    (memLp_natCast_binomial hB_real).integrable one_le_two
  have hinv_int : Integrable (fun ω ↦ ((1 + B ω : ℕ) : ℝ)⁻¹) P :=
    integrable_comp_discrete_bounded hB.aemeasurable (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ)⁻¹) 1
      fun k ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by norm_cast; omega)
  have hB1 : Integrable (fun ω ↦ (B ω : ℝ) + (1 - 2 * μ)) P := hB_int.add (integrable_const _)
  calc ∫ ω, (μ - ((1 + B ω : ℕ) : ℝ)) ^ 2 / ((1 + B ω : ℕ) : ℝ) ∂P
      = ∫ ω, ((B ω : ℝ) + (1 - 2 * μ) + μ ^ 2 * ((1 + B ω : ℕ) : ℝ)⁻¹) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          have : ((1 + B ω : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [this]; push_cast; ring)
    _ = ∫ ω, (B ω : ℝ) ∂P + (1 - 2 * μ) + μ ^ 2 * ∫ ω, ((1 + B ω : ℕ) : ℝ)⁻¹ ∂P := by
        rw [integral_add hB1 (hinv_int.const_mul _), integral_add hB_int (integrable_const _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    _ ≤ (p : ℝ) * ((m - 1 : ℕ) : ℝ) + (1 - 2 * μ) + μ ^ 2 * μ⁻¹ := by
        rw [integral_of_hasLaw_binomial hB_real]
        have := integral_inv_one_add_le_of_hasLaw_binomial hm hp hB; gcongr
    _ = 1 - (p : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one]; dsimp only [μ]; field_simp [hμ_pos.ne']; ring

end ReciprocalBinomial

/-! ### 2. Binomial Fourth Moment and `lem:reciprocal_binomial_good_count` -/

section GoodCountBounds

/-- Non-asymptotic fourth-moment bound $\mathbb{E}[B^4] \le 24 e^2 (pn)^4$ for $pn \ge 1$. -/
theorem integral_pow_four_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(n, p) P) (hμ : 1 ≤ (p : ℝ) * (n : ℝ)) :
    ∫ ω, (B ω : ℝ) ^ 4 ∂P ≤ 24 * Real.exp 2 * ((p : ℝ) * (n : ℝ)) ^ 4 := by
  let μ : ℝ := (p : ℝ) * (n : ℝ); let t : ℝ := μ⁻¹
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hY := hasLaw_natCast_binomial hB
  have hexp_int := integrable_exp_mul_of_hasLaw_map_cast_binomial hY t
  have hpt : ∀ ω, (B ω : ℝ) ^ 4 ≤ 24 * μ ^ 4 * Real.exp (t * (B ω : ℝ)) := fun ω ↦ by
    have hp4 := Real.pow_div_factorial_le_exp (t * (B ω : ℝ)) (by positivity) 4
    rw [show (Nat.factorial 4 : ℝ) = 24 from by norm_num, mul_pow,
      div_le_iff₀ (by positivity)] at hp4
    have ht4 : t ^ 4 * μ ^ 4 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hμ_pos.ne', one_pow]
    calc (B ω : ℝ) ^ 4 = (t ^ 4 * (B ω : ℝ) ^ 4) * μ ^ 4 := by
          rw [mul_assoc, mul_comm ((B ω : ℝ) ^ 4), ← mul_assoc, ht4, one_mul]
      _ ≤ (Real.exp (t * (B ω : ℝ)) * 24) * μ ^ 4 := mul_le_mul_of_nonneg_right hp4 (by positivity)
      _ = 24 * μ ^ 4 * Real.exp (t * (B ω : ℝ)) := by ring
  have hB4_int : Integrable (fun ω ↦ (B ω : ℝ) ^ 4) P :=
    (hexp_int.const_mul _).mono' (hY.aemeasurable.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpt ω)
  have hexp_t : Real.exp t - 1 ≤ 2 * t := by
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hμ)) (inv_nonneg.mpr hμ_pos.le) (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    dsimp only [t, μ] at hconv ⊢; nlinarith [inv_nonneg.mpr hμ_pos.le]
  have hmgf_le : mgf (fun ω ↦ (B ω : ℝ)) P t ≤ Real.exp 2 :=
    (mgf_le_exp_of_hasLaw_map_cast_binomial hY t).trans <| Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_left hexp_t hμ_pos.le).trans_eq
        (by dsimp only [t]; field_simp [hμ_pos.ne'])
  calc ∫ ω, (B ω : ℝ) ^ 4 ∂P ≤ ∫ ω, 24 * μ ^ 4 * Real.exp (t * (B ω : ℝ)) ∂P :=
        integral_mono hB4_int (hexp_int.const_mul _) hpt
    _ = 24 * μ ^ 4 * mgf (fun ω ↦ (B ω : ℝ)) P t := by rw [integral_const_mul]; rfl
    _ ≤ 24 * Real.exp 2 * μ ^ 4 := by
        have := mul_le_mul_of_nonneg_left hmgf_le (by positivity : 0 ≤ 24 * μ ^ 4); linarith

/-- Good-count event $G = \{\mu / 2 \le K \le 2\mu\}$. -/
def goodCountEvent {Ω : Type*} (μ : ℝ) (K : Ω → ℝ) : Set Ω := {ω | μ / 2 ≤ K ω ∧ K ω ≤ 2 * μ}

/-- Unfolding lemma for `goodCountEvent`. -/
lemma goodCountEvent_def {Ω : Type*} (μ : ℝ) (K : Ω → ℝ) :
    goodCountEvent μ K = {ω | μ / 2 ≤ K ω ∧ K ω ≤ 2 * μ} := (rfl)

/-- Membership equivalence for `goodCountEvent`. -/
@[grind =]
lemma mem_goodCountEvent_iff {Ω : Type*} {μ : ℝ} {K : Ω → ℝ} {ω : Ω} :
    ω ∈ goodCountEvent μ K ↔ μ / 2 ≤ K ω ∧ K ω ≤ 2 * μ := Iff.rfl

private lemma one_le_sub_mul_of_four_le {m : ℕ} {p : unitInterval} (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    1 ≤ m ∧ 0 < (p : ℝ) ∧ (3 / 4 : ℝ) * ((m : ℝ) * (p : ℝ)) ≤ (p : ℝ) * ((m - 1 : ℕ) : ℝ) ∧
      1 ≤ (p : ℝ) * ((m - 1 : ℕ) : ℝ) := by
  have hm : 1 ≤ m := by by_contra h; rw [show m = 0 from by omega] at hμ; norm_num at hμ
  have hp : 0 < (p : ℝ) := by
    by_contra h; rw [le_antisymm (not_lt.mp h) p.2.1, mul_zero] at hμ; linarith
  have hmp : (p : ℝ) * ((m - 1 : ℕ) : ℝ) = (m : ℝ) * (p : ℝ) - (p : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  exact ⟨hm, hp, by nlinarith [p.2.2], by nlinarith [p.2.2]⟩

private lemma nullMeasurableSet_compl_goodCountEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℕ} {n : ℕ} {p : unitInterval} (hB : HasLaw B Bin(n, p) P) (μ : ℝ) :
    NullMeasurableSet (goodCountEvent μ (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ P :=
  nullMeasurableSet_preimage_discrete hB.aemeasurable
    (goodCountEvent μ (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ)))ᶜ

private lemma inv_pow_le_of_mem_goodCount {μ x : ℝ} (hμ : 0 < μ) (hx : μ / 2 ≤ x) (k : ℕ) :
    x⁻¹ ^ k ≤ (2 : ℝ) ^ k * μ ^ (-(k : ℤ)) := by
  have hx_pos : 0 < x := by linarith
  have hinv : x⁻¹ ≤ 2 * μ⁻¹ := (inv_le_comm₀ hx_pos (by positivity)).mpr <|
    (by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm] : (2 * μ⁻¹)⁻¹ = μ / 2).trans_le hx
  calc x⁻¹ ^ k ≤ (2 * μ⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    _ = (2 : ℝ) ^ k * μ ^ (-(k : ℤ)) := by rw [mul_pow, zpow_neg, zpow_natCast, inv_pow]

/-- Chernoff tail bound $\mathbb{P}(G^c) \le 2\exp(-\mu / 16)$ for $\mu = mp \ge 4$. -/
theorem measureReal_compl_goodCountEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(m - 1, p) P) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    P.real (goodCountEvent ((m : ℝ) * (p : ℝ)) (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ ≤
      2 * Real.exp (-((m : ℝ) * (p : ℝ)) / 16) := by
  obtain ⟨hm, _, hμB_lo, _⟩ := one_le_sub_mul_of_four_le hμ
  let μ : ℝ := (m : ℝ) * (p : ℝ); let μB : ℝ := (p : ℝ) * ((m - 1 : ℕ) : ℝ)
  have hμB_hi : μB ≤ μ :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m 1) p.2.1).trans_eq (mul_comm _ _)
  have hsub : (goodCountEvent μ (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ ⊆
      {ω | (B ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μB} ∪
        {ω | (1 + (3 / 4 : ℝ)) * μB ≤ (B ω : ℝ)} := fun ω hω ↦ by
    simp only [mem_compl_iff, mem_goodCountEvent_iff, not_and, not_le] at hω
    have hK_eq : ((1 + B ω : ℕ) : ℝ) = 1 + (B ω : ℝ) := by push_cast; ring
    have hμB_eq : μB = μ - (p : ℝ) := by
      dsimp only [μB, μ]; rw [Nat.cast_sub hm, Nat.cast_one]; ring
    by_cases hlo : ((1 + B ω : ℕ) : ℝ) < μ / 2
    · left; change (B ω : ℝ) ≤ (1 - 1 / 2) * μB; linarith [p.2.2]
    · right; change (1 + 3 / 4) * μB ≤ (B ω : ℝ); have := hω (not_lt.mp hlo); linarith [p.2.2]
  have hlow :=
    measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hhigh := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hB
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
  calc P.real (goodCountEvent μ (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ
      ≤ P.real {ω | (B ω : ℝ) ≤ (1 - 1 / 2) * μB} + P.real {ω | (1 + 3 / 4) * μB ≤ (B ω : ℝ)} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-μ / 16) + Real.exp (-μ / 16) := add_le_add
        (hlow.trans (Real.exp_le_exp.mpr (by linarith)))
        (hhigh.trans (Real.exp_le_exp.mpr (by linarith)))
    _ = 2 * Real.exp (-μ / 16) := by ring

private lemma sqrt_measureReal_compl_goodCountEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(m - 1, p) P) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    Real.sqrt (P.real (goodCountEvent ((m : ℝ) * (p : ℝ))
      (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ) ≤ 2 * Real.exp (-((m : ℝ) * (p : ℝ)) / 32) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (measureReal_compl_goodCountEvent_le hB hμ).trans ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul,
    show (2 : ℕ) * (-((m : ℝ) * (p : ℝ)) / 32) = -((m : ℝ) * (p : ℝ)) / 16 from by ring]
  nlinarith [Real.exp_pos (-((m : ℝ) * (p : ℝ)) / 16)]

/-- Tail-weighted first moment $\mathbb{E}[K \mathbf{1}_{G^c}] \le 4\mu\exp(-\mu / 32)$. -/
theorem integral_mul_indicator_compl_goodCountEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(m - 1, p) P) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    ∫ ω, ((1 + B ω : ℕ) : ℝ) *
      (goodCountEvent ((m : ℝ) * (p : ℝ)) (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ.indicator 1 ω ∂P ≤
        4 * ((m : ℝ) * (p : ℝ)) * Real.exp (-((m : ℝ) * (p : ℝ)) / 32) := by
  let μ : ℝ := (m : ℝ) * (p : ℝ); let K : Ω → ℝ := fun ω ↦ ((1 + B ω : ℕ) : ℝ)
  have hB_real := hasLaw_natCast_binomial hB; have hB_mem := memLp_natCast_binomial hB_real
  have hB2 : ∫ ω, (B ω : ℝ) ^ 2 ∂P =
      (p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ) + ((p : ℝ) * ((m - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hB_real.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable, hB_real.map_eq,
      TauCeti.Probability.integral_sq_id_map_cast_binomial]
  have hK_mem : MemLp K 2 P := by simpa only [pow_one] using memLp_one_add_pow_of_hasLaw hB 1 2
  have hK2_le : ∫ ω, K ω ^ 2 ∂P ≤ 4 * μ ^ 2 := by
    have hμB_le : (p : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ μ :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m 1) p.2.1).trans_eq (mul_comm _ _)
    have h1 : (p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ) ≤ μ := by
      nlinarith [p.2.1, sub_nonneg.mpr p.2.2]
    calc ∫ ω, K ω ^ 2 ∂P ≤ ∫ ω, (2 + 2 * (B ω : ℝ) ^ 2) ∂P :=
          integral_mono hK_mem.integrable_sq
            ((integrable_const 2).add (hB_mem.integrable_sq.const_mul 2)) fun ω ↦ by
              rw [show K ω = 1 + (B ω : ℝ) from by dsimp only [K]; push_cast; ring]
              nlinarith [sq_nonneg (1 - (B ω : ℝ))]
      _ = 2 + 2 * ∫ ω, (B ω : ℝ) ^ 2 ∂P := by
          rw [integral_add (integrable_const 2) (hB_mem.integrable_sq.const_mul 2),
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
      _ ≤ 4 * μ ^ 2 := by
          rw [hB2]; nlinarith [hμ, pow_le_pow_left₀ (mul_nonneg p.2.1 (Nat.cast_nonneg _)) hμB_le 2]
  calc ∫ ω, K ω * (goodCountEvent μ K)ᶜ.indicator 1 ω ∂P
      ≤ Real.sqrt (∫ ω, K ω ^ 2 ∂P) * Real.sqrt (P.real (goodCountEvent μ K)ᶜ) :=
        integral_mul_indicator_le hK_mem (nullMeasurableSet_compl_goodCountEvent hB μ)
    _ ≤ (2 * μ) * (2 * Real.exp (-μ / 32)) :=
        mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity, hK2_le.trans_eq (by ring)⟩)
          (sqrt_measureReal_compl_goodCountEvent_le hB hμ) (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * μ * Real.exp (-μ / 32) := by ring

/-- Tail-weighted second moment
$\mathbb{E}[K^2 \mathbf{1}_{G^c}] \le 32 e \mu^2 \exp(-\mu / 32)$. -/
theorem integral_sq_mul_indicator_compl_goodCountEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(m - 1, p) P) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    ∫ ω, ((1 + B ω : ℕ) : ℝ) ^ 2 *
      (goodCountEvent ((m : ℝ) * (p : ℝ)) (fun ω ↦ ((1 + B ω : ℕ) : ℝ)))ᶜ.indicator 1 ω ∂P ≤
        32 * Real.exp 1 * ((m : ℝ) * (p : ℝ)) ^ 2 * Real.exp (-((m : ℝ) * (p : ℝ)) / 32) := by
  let μ : ℝ := (m : ℝ) * (p : ℝ); let K : Ω → ℝ := fun ω ↦ ((1 + B ω : ℕ) : ℝ)
  obtain ⟨_, _, _, hμB_ge⟩ := one_le_sub_mul_of_four_le hμ
  have hB4 := integral_pow_four_le_of_hasLaw_binomial hB hμB_ge
  have hμB_le : (p : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ μ :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m 1) p.2.1).trans_eq (mul_comm _ _)
  have hB_real := hasLaw_natCast_binomial hB
  have hB4_int : Integrable (fun ω ↦ (B ω : ℝ) ^ 4) P :=
    (integrable_map_measure (Measurable.pow_const measurable_id 4).aestronglyMeasurable
      hB_real.aemeasurable).mp (hB_real.map_eq.symm ▸ integrable_map_cast_binomial _)
  have hK4_le : ∫ ω, (K ω ^ 2) ^ 2 ∂P ≤ (16 * Real.exp 1 * μ ^ 2) ^ 2 := by
    have he1 : 1 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hμ4 : 256 ≤ μ ^ 4 :=
      (by norm_num : (256 : ℝ) = 4 ^ 4) ▸ pow_le_pow_left₀ (by norm_num) hμ 4
    have hpow4 : ((p : ℝ) * ((m - 1 : ℕ) : ℝ)) ^ 4 ≤ μ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hμB_le 4
    rw [show (fun ω ↦ (K ω ^ 2) ^ 2) = fun ω ↦ K ω ^ 4 by ext; ring,
      show (16 * Real.exp 1 * μ ^ 2) ^ 2 = 256 * Real.exp 2 * μ ^ 4 from by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; norm_num; ring]
    calc ∫ ω, K ω ^ 4 ∂P ≤ ∫ ω, (8 + 8 * (B ω : ℝ) ^ 4) ∂P :=
          integral_mono (memLp_one_iff_integrable.mp (memLp_one_add_pow_of_hasLaw hB 4 1))
            ((integrable_const 8).add (hB4_int.const_mul 8)) fun ω ↦ by
              rw [show K ω = 1 + (B ω : ℝ) from by dsimp only [K]; push_cast; ring]
              have : (1 + (B ω : ℝ)) ^ 2 ≤ 2 + 2 * (B ω : ℝ) ^ 2 := by
                nlinarith [sq_nonneg (1 - (B ω : ℝ))]
              nlinarith [sq_nonneg ((B ω : ℝ) ^ 2 - 1), sq_nonneg (1 + (B ω : ℝ))]
      _ = 8 + 8 * ∫ ω, (B ω : ℝ) ^ 4 ∂P := by
          rw [integral_add (integrable_const 8) (hB4_int.const_mul 8), integral_const, smul_eq_mul,
            probReal_univ, one_mul, integral_const_mul]
      _ ≤ 256 * Real.exp 2 * μ ^ 4 := by nlinarith
  calc ∫ ω, K ω ^ 2 * (goodCountEvent μ K)ᶜ.indicator 1 ω ∂P
      ≤ Real.sqrt (∫ ω, (K ω ^ 2) ^ 2 ∂P) * Real.sqrt (P.real (goodCountEvent μ K)ᶜ) :=
        integral_mul_indicator_le (memLp_one_add_pow_of_hasLaw hB 2 2 : MemLp (fun ω ↦ K ω ^ 2) 2 P)
          (nullMeasurableSet_compl_goodCountEvent hB μ)
    _ ≤ (16 * Real.exp 1 * μ ^ 2) * (2 * Real.exp (-μ / 32)) :=
        mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity, hK4_le⟩)
          (sqrt_measureReal_compl_goodCountEvent_le hB hμ) (Real.sqrt_nonneg _) (by positivity)
    _ = 32 * Real.exp 1 * μ ^ 2 * Real.exp (-μ / 32) := by ring

/-- Inverse cubic moment bound $\mathbb{E}[(1 + B)^{-3}] \le 49160\,\mu^{-3}$ for $\mu \ge 4$. -/
theorem integral_inv_cube_one_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(m - 1, p) P) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    ∫ ω, (((1 + B ω : ℕ) : ℝ)⁻¹) ^ 3 ∂P ≤ 49160 * ((m : ℝ) * (p : ℝ)) ^ (-3 : ℤ) := by
  let μ : ℝ := (m : ℝ) * (p : ℝ); let K : Ω → ℝ := fun ω ↦ ((1 + B ω : ℕ) : ℝ)
  let G : Set Ω := goodCountEvent μ K; have hμ_pos : 0 < μ := by linarith
  have hG_null : NullMeasurableSet Gᶜ P := nullMeasurableSet_compl_goodCountEvent hB μ
  have hinv_int : Integrable (fun ω ↦ (K ω)⁻¹ ^ 3) P :=
    integrable_comp_discrete_bounded hB.aemeasurable (fun k : ℕ ↦ (((1 + k : ℕ) : ℝ)⁻¹) ^ 3) 1
      fun k ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by norm_cast; omega))
  have hind_int : Integrable (Gᶜ.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ hG_null
  have hexp_le : Real.exp (-μ / 16) ≤ 24576 * μ ^ (-3 : ℤ) := by
    simpa [Nat.factorial, show (6 : ℝ) * 16 ^ 3 = 24576 from by norm_num] using
      exp_neg_div_le_pow (by norm_num : (0 : ℝ) < 16) hμ_pos 3
  have htail := measureReal_compl_goodCountEvent_le hB hμ
  calc ∫ ω, (K ω)⁻¹ ^ 3 ∂P ≤ ∫ ω, (8 * μ ^ (-3 : ℤ) + Gᶜ.indicator 1 ω) ∂P :=
        integral_mono hinv_int ((integrable_const _).add hind_int) fun ω ↦ by
          by_cases hω : ω ∈ G
          · rw [indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
            simpa only [show (2 : ℝ) ^ 3 = 8 from by norm_num, show (-(3 : ℕ) : ℤ) = -3 from rfl]
              using inv_pow_le_of_mem_goodCount hμ_pos (mem_goodCountEvent_iff.mp hω).1 3
          · rw [indicator_of_mem (mem_compl hω)]; dsimp only [Pi.one_apply]
            have hK1 : 1 ≤ K ω := by dsimp only [K]; norm_cast; omega
            linarith [pow_le_one₀ (n := 3) (by positivity) (inv_le_one_of_one_le₀ hK1),
              show (0 : ℝ) ≤ 8 * μ ^ (-3 : ℤ) by positivity]
    _ = 8 * μ ^ (-3 : ℤ) + P.real Gᶜ := by
        rw [integral_add (integrable_const _) hind_int, integral_const, smul_eq_mul,
          probReal_univ, one_mul, integral_indicator_one hG_null]
    _ ≤ 49160 * μ ^ (-3 : ℤ) := by linarith

/-- Inverse fifth-moment deviation bound
$\mathbb{E}[(K - \mu)^2 K^{-5}] \le 152000000000000\,\mu^{-4}$ for $\mu \ge 4$. -/
theorem integral_sub_sq_mul_inv_pow_five_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℕ} {m : ℕ} {p : unitInterval}
    (hB : HasLaw B Bin(m - 1, p) P) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    ∫ ω, (((1 + B ω : ℕ) : ℝ) - (m : ℝ) * (p : ℝ)) ^ 2 *
      (((1 + B ω : ℕ) : ℝ)⁻¹) ^ 5 ∂P ≤
        152000000000000 * ((m : ℝ) * (p : ℝ)) ^ (-4 : ℤ) := by
  let μ : ℝ := (m : ℝ) * (p : ℝ); let K : Ω → ℝ := fun ω ↦ ((1 + B ω : ℕ) : ℝ)
  let G : Set Ω := goodCountEvent μ K; have hμ_pos : 0 < μ := by linarith
  have hG_null : NullMeasurableSet Gᶜ P := nullMeasurableSet_compl_goodCountEvent hB μ
  obtain ⟨hm, _, _, _⟩ := one_le_sub_mul_of_four_le hμ
  have hK_mem : MemLp K 2 P := by simpa only [pow_one] using memLp_one_add_pow_of_hasLaw hB 1 2
  have hK_sub_int : Integrable (fun ω ↦ (K ω - μ) ^ 2) P :=
    (hK_mem.sub (memLp_const μ)).integrable_sq
  have hind_mem : MemLp (Gᶜ.indicator (1 : Ω → ℝ)) 2 P := (memLp_const (1 : ℝ)).indicator hG_null
  have hL_int : Integrable (fun ω ↦ (K ω - μ) ^ 2 * (K ω)⁻¹ ^ 5) P :=
    hK_sub_int.mono' ((Measurable.of_discrete (f := fun k : ℕ ↦
      (((1 + k : ℕ) : ℝ) - μ) ^ 2 * (((1 + k : ℕ) : ℝ)⁻¹) ^ 5)).comp_aemeasurable
        hB.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      have hK1 : 1 ≤ K ω := by dsimp only [K]; norm_cast; omega
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hK1)))
  have hK_sub_le : ∫ ω, (K ω - μ) ^ 2 ∂P ≤ 3 * μ := by
    have hB_real := hasLaw_natCast_binomial hB
    have hB_sub : Integrable (fun ω ↦ ((B ω : ℝ) - (p : ℝ) * ((m - 1 : ℕ) : ℝ)) ^ 2) P :=
      ((memLp_natCast_binomial hB_real).sub (memLp_const _)).integrable_sq
    have hVarB : ∫ ω, ((B ω : ℝ) - (p : ℝ) * ((m - 1 : ℕ) : ℝ)) ^ 2 ∂P =
        (p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ) := by
      rw [← integral_of_hasLaw_binomial hB_real, ← variance_eq_integral hB_real.aemeasurable,
        TauCeti.Probability.variance_of_hasLaw_binomial hB_real]
    calc ∫ ω, (K ω - μ) ^ 2 ∂P
        ≤ ∫ ω, (2 * ((B ω : ℝ) - (p : ℝ) * ((m - 1 : ℕ) : ℝ)) ^ 2 + 2 * (1 - (p : ℝ)) ^ 2) ∂P :=
          integral_mono hK_sub_int ((hB_sub.const_mul 2).add (integrable_const _)) fun ω ↦ by
            have heq : K ω - μ = ((B ω : ℝ) - (p : ℝ) * ((m - 1 : ℕ) : ℝ)) + (1 - (p : ℝ)) := by
              dsimp only [K, μ]
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm, Nat.cast_one]; ring
            rw [heq]
            nlinarith [sq_nonneg (((B ω : ℝ) - (p : ℝ) * ((m - 1 : ℕ) : ℝ)) - (1 - (p : ℝ)))]
      _ = 2 * ((p : ℝ) * (1 - (p : ℝ)) * ((m - 1 : ℕ) : ℝ)) + 2 * (1 - (p : ℝ)) ^ 2 := by
          rw [integral_add (hB_sub.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, probReal_univ, one_mul, hVarB]
      _ ≤ 3 * μ := by
          have := p.2.1; have := p.2.2
          have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
          nlinarith
  have h1i : Integrable (fun ω ↦ 32 * μ ^ (-5 : ℤ) * (K ω - μ) ^ 2) P := hK_sub_int.const_mul _
  have h2i : Integrable (fun ω ↦ 2 * (K ω ^ 2 * Gᶜ.indicator 1 ω)) P :=
    ((memLp_one_add_pow_of_hasLaw hB 2 2 : MemLp (fun ω ↦ K ω ^ 2) 2 P).integrable_mul
      hind_mem).const_mul 2
  have h3i : Integrable (fun ω ↦ 2 * μ ^ 2 * Gᶜ.indicator 1 ω) P :=
    (hind_mem.integrable one_le_two).const_mul _
  have h23i :
      Integrable (fun ω ↦ 2 * (K ω ^ 2 * Gᶜ.indicator 1 ω) + 2 * μ ^ 2 * Gᶜ.indicator 1 ω) P :=
    h2i.add h3i
  calc ∫ ω, (K ω - μ) ^ 2 * (K ω)⁻¹ ^ 5 ∂P
      ≤ ∫ ω, (32 * μ ^ (-5 : ℤ) * (K ω - μ) ^ 2 +
          (2 * (K ω ^ 2 * Gᶜ.indicator 1 ω) + 2 * μ ^ 2 * Gᶜ.indicator 1 ω)) ∂P :=
        integral_mono hL_int (h1i.add h23i) fun ω ↦ by
          by_cases hω : ω ∈ G
          · rw [indicator_of_notMem (Set.notMem_compl_iff.mpr hω), mul_zero, mul_zero, mul_zero,
              add_zero, add_zero]
            have hinv5 : (K ω)⁻¹ ^ 5 ≤ 32 * μ ^ (-5 : ℤ) := by
              simpa only [show (2 : ℝ) ^ 5 = 32 from by norm_num, show (-(5 : ℕ) : ℤ) = -5 from rfl]
                using inv_pow_le_of_mem_goodCount hμ_pos (mem_goodCountEvent_iff.mp hω).1 5
            exact (mul_le_mul_of_nonneg_left hinv5 (sq_nonneg _)).trans_eq (by ring)
          · rw [indicator_of_mem (mem_compl hω)]; dsimp only [Pi.one_apply]; rw [mul_one, mul_one]
            have hK1 : 1 ≤ K ω := by dsimp only [K]; norm_cast; omega
            have hinv : (K ω)⁻¹ ^ 5 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hK1)
            have hsq_le : (K ω - μ) ^ 2 ≤ 2 * K ω ^ 2 + 2 * μ ^ 2 := by
              nlinarith [sq_nonneg (K ω + μ)]
            have hnn : 0 ≤ 32 * μ ^ (-5 : ℤ) * (K ω - μ) ^ 2 := by positivity
            linarith [mul_le_of_le_one_right (sq_nonneg (K ω - μ)) hinv]
    _ = 32 * μ ^ (-5 : ℤ) * ∫ ω, (K ω - μ) ^ 2 ∂P +
          (2 * ∫ ω, K ω ^ 2 * Gᶜ.indicator 1 ω ∂P + 2 * μ ^ 2 * P.real Gᶜ) := by
        rw [integral_add h1i h23i, integral_add h2i h3i, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_indicator_one hG_null]
    _ ≤ 96 * μ ^ (-4 : ℤ) + 196 * (μ ^ 2 * Real.exp (-μ / 32)) := by
        have h51 : μ ^ (-5 : ℤ) * μ = μ ^ (-4 : ℤ) := by
          rw [show (-4 : ℤ) = -5 + 1 from by norm_num, zpow_add₀ hμ_pos.ne', zpow_one]
        have hpos : 0 ≤ μ ^ 2 * Real.exp (-μ / 32) := by positivity
        have hK2_tail := integral_sq_mul_indicator_compl_goodCountEvent_le hB hμ
        have hG_tail := measureReal_compl_goodCountEvent_le hB hμ
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h16_32 : Real.exp (-μ / 16) ≤ Real.exp (-μ / 32) := Real.exp_le_exp.mpr (by linarith)
        have h1 : 32 * μ ^ (-5 : ℤ) * ∫ ω, (K ω - μ) ^ 2 ∂P ≤ 96 * μ ^ (-4 : ℤ) := by
          have : 32 * μ ^ (-5 : ℤ) * (3 * μ) = 96 * μ ^ (-4 : ℤ) := by rw [← h51]; ring
          nlinarith [mul_le_mul_of_nonneg_left hK_sub_le (by positivity : 0 ≤ 32 * μ ^ (-5 : ℤ))]
        nlinarith
    _ ≤ 152000000000000 * μ ^ (-4 : ℤ) := by
        have hexp : Real.exp (-μ / 32) ≤ 720 * 32 ^ 6 * μ ^ (-6 : ℤ) := by
          simpa [Nat.factorial] using exp_neg_div_le_pow (by norm_num : (0 : ℝ) < 32) hμ_pos 6
        have h26 : μ ^ 2 * μ ^ (-6 : ℤ) = μ ^ (-4 : ℤ) := by
          rw [← zpow_natCast μ 2, ← zpow_add₀ hμ_pos.ne']; norm_num
        have hle : μ ^ 2 * Real.exp (-μ / 32) ≤ 720 * 32 ^ 6 * μ ^ (-4 : ℤ) :=
          (mul_le_mul_of_nonneg_left hexp (sq_nonneg μ)).trans_eq (by rw [← h26]; ring)
        have hnn : 0 ≤ μ ^ (-4 : ℤ) := by positivity
        nlinarith

/-- Unified good-count reciprocal binomial bounds (Lemma 4). -/
theorem lem_reciprocal_binomial_good_count :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {B : Ω → ℕ} {m : ℕ} {p : unitInterval},
        HasLaw B Bin(m - 1, p) P → 4 ≤ (m : ℝ) * (p : ℝ) →
          let μ : ℝ := (m : ℝ) * (p : ℝ)
          let K : Ω → ℝ := fun ω ↦ ((1 + B ω : ℕ) : ℝ)
          let G : Set Ω := goodCountEvent μ K
          P.real Gᶜ ≤ C * Real.exp (-c * μ) ∧
          ∫ ω, K ω * Gᶜ.indicator 1 ω ∂P ≤ C * μ * Real.exp (-c * μ) ∧
          ∫ ω, K ω ^ 2 * Gᶜ.indicator 1 ω ∂P ≤ C * μ ^ 2 * Real.exp (-c * μ) ∧
          ∫ ω, (K ω)⁻¹ ^ 3 ∂P ≤ C * μ ^ (-3 : ℤ) ∧
          ∫ ω, (K ω - μ) ^ 2 * (K ω)⁻¹ ^ 5 ∂P ≤ C * μ ^ (-4 : ℤ) := by
  refine ⟨152000000000000, 1 / 32, by norm_num, by norm_num, fun {Ω} _ {P} _ {B} {m} {p} hB hμ ↦ ?_⟩
  dsimp only
  have h16 : Real.exp (-((m : ℝ) * (p : ℝ)) / 16) ≤
      Real.exp (-(1 / 32 : ℝ) * ((m : ℝ) * (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h32 : -(1 / 32 : ℝ) * ((m : ℝ) * (p : ℝ)) = -((m : ℝ) * (p : ℝ)) / 32 := by ring
  refine ⟨(measureReal_compl_goodCountEvent_le hB hμ).trans <|
      (mul_le_mul_of_nonneg_left h16 (by norm_num)).trans (by gcongr; norm_num),
    h32 ▸ (integral_mul_indicator_compl_goodCountEvent_le hB hμ).trans (by gcongr; norm_num),
    h32 ▸ (integral_sq_mul_indicator_compl_goodCountEvent_le hB hμ).trans (by gcongr; linarith),
    (integral_inv_cube_one_add_le hB hμ).trans (by gcongr; norm_num),
    integral_sub_sq_mul_inv_pow_five_le hB hμ⟩

end GoodCountBounds

/-! ### 3. Variance Perturbation, Convergence in Probability, and Centering Transfer -/

section CenteringTransfer

/-- Variance perturbation inequality: $|\mathrm{Var}(X + Y) - \mathrm{Var}(X)| \le
2\sqrt{\mathrm{Var}(X)\mathrm{Var}(Y)} + \mathrm{Var}(Y)$. -/
theorem abs_variance_add_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |Var[X + Y; P] - Var[X; P]| ≤ 2 * Real.sqrt (Var[X; P] * Var[Y; P]) + Var[Y; P] := by
  rw [variance_add hX hY, show Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P] - Var[X; P] =
    2 * cov[X, Y; P] + Var[Y; P] from by ring]
  have hcov := abs_covariance_le_sqrt_variance_mul hX hY; have hvy := variance_nonneg Y P
  calc |2 * cov[X, Y; P] + Var[Y; P]|
      ≤ 2 * |cov[X, Y; P]| + Var[Y; P] := by
        simpa [abs_mul, abs_of_nonneg hvy] using abs_add_le (2 * cov[X, Y; P]) Var[Y; P]
    _ ≤ 2 * (Real.sqrt Var[X; P] * Real.sqrt Var[Y; P]) + Var[Y; P] := by gcongr
    _ = 2 * Real.sqrt (Var[X; P] * Var[Y; P]) + Var[Y; P] := by
        rw [← Real.sqrt_mul (variance_nonneg X P)]

/-- Markov's inequality yields convergence in probability to $0$ from $L^1$ convergence. -/
theorem tendsto_measureReal_ge_zero_of_tendsto_integral_abs {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → ℝ} (hInt : ∀ᶠ i in l, Integrable (X i) (P i))
    (hTend : Tendsto (fun i ↦ ∫ ω, |X i ω| ∂(P i)) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω|}) l (𝓝 0) := fun ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hTend.div_const ε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hInt.mono fun i hi ↦ (le_div_iff₀' hε).mpr <|
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg (X i ω)) hi.abs ε)

/-- Markov's inequality yields convergence in probability to $0$ from $L^2$ convergence. -/
theorem tendsto_measureReal_ge_zero_of_tendsto_integral_sq {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → ℝ}
    (hInt : ∀ᶠ i in l, Integrable (fun ω ↦ (X i ω) ^ 2) (P i))
    (hTend : Tendsto (fun i ↦ ∫ ω, (X i ω) ^ 2 ∂(P i)) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω|}) l (𝓝 0) := fun ε hε ↦ by
  simpa only [abs_sq, sq_le_sq, abs_of_pos hε] using
    tendsto_measureReal_ge_zero_of_tendsto_integral_abs (X := fun i ω ↦ (X i ω) ^ 2)
      hInt (by simpa [abs_sq] using hTend) (ε ^ 2) (sq_pos_of_pos hε)

/-- Product of $O_{\mathbb{P}}(1)$ with $o_{\mathbb{P}}(1)$ converges to $0$ in probability. -/
theorem tendsto_measureReal_mul_ge_zero_of_isBigOInProbabilityAt {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {X Y : ∀ i, Ω i → ℝ}
    (hX : IsBigOInProbabilityAt l P X (fun _ ↦ 1))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Y i ω|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω * Y i ω|}) l (𝓝 0) := by
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM, hX_tail⟩ := hX (η / 2) (half_pos hη)
  have hY_tail := (Metric.tendsto_nhds.mp (hY (ε / M) (div_pos hε hM))) (η / 2) (half_pos hη)
  filter_upwards [hX_tail, hY_tail] with i hXi hYi
  have hsub : {ω | ε ≤ |X i ω * Y i ω|} ⊆
      {ω | M * |(1 : ℝ)| < |X i ω|} ∪ {ω | ε / M ≤ |Y i ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, abs_one, mul_one] at hmem
    have hlt : |X i ω * Y i ω| < ε := by
      rw [abs_mul, ← mul_div_cancel₀ ε hM.ne']
      exact (mul_le_mul_of_nonneg_right hmem.1 (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hmem.2 hM)
    exact not_le_of_gt hlt hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hYi ⊢
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt
    (add_halves η ▸ add_lt_add_of_le_of_lt hXi hYi)

/-- Square root preserves convergence in probability to $0$. -/
theorem tendsto_measureReal_sqrt_ge_zero {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {X : ∀ i, Ω i → ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Real.sqrt (X i ω)|}) l (𝓝 0) :=
  fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX (ε ^ 2) (sq_pos_of_pos hε)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun i ↦ measureReal_mono fun ω hω ↦ by
      change ε ≤ |Real.sqrt (X i ω)| at hω; rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hω
      have hpos : 0 < X i ω := by
        by_contra hle; rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hω; linarith
      exact (Real.sq_sqrt hpos.le ▸ pow_le_pow_left₀ hε.le hω 2).trans (le_abs_self _))

/-- Sum of two sequences converging in probability to $0$ converges in probability to $0$. -/
theorem tendsto_measureReal_add_ge_zero {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {X Y : ∀ i, Ω i → ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω|}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Y i ω|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω + Y i ω|}) l (𝓝 0) :=
  fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun i ↦
      (measureReal_mono fun ω hω ↦ by
        by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
        linarith [abs_add_le (X i ω) (Y i ω), show ε ≤ |X i ω + Y i ω| from hω]).trans
        (measureReal_union_le _ _))

/-- Domination transfer for convergence in probability to $0$. -/
theorem tendsto_measureReal_of_eventually_abs_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {X Y : ∀ i, Ω i → ℝ}
    (hXY : ∀ᶠ i in l, ∀ ω, |X i ω| ≤ |Y i ω|)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Y i ω|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω|}) l (𝓝 0) := fun ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hXY.mono fun _ hi ↦ measureReal_mono fun _ hω ↦ hω.trans (hi _))

/-- Fixed-space `MeasureTheory.TendstoInMeasure` to $0$ from $L^1$ convergence. -/
theorem tendstoInMeasure_zero_of_tendsto_integral_abs {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hInt : ∀ᶠ i in l, Integrable (X i) P)
    (hTend : Tendsto (fun i ↦ ∫ ω, |X i ω| ∂P) l (𝓝 0)) : TendstoInMeasure P X l 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
    tendsto_measureReal_ge_zero_of_tendsto_integral_abs hInt hTend

/-- Fixed-space `MeasureTheory.TendstoInMeasure` to $0$ from $L^2$ convergence. -/
theorem tendstoInMeasure_zero_of_tendsto_integral_sq {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hInt : ∀ᶠ i in l, Integrable (fun ω ↦ (X i ω) ^ 2) P)
    (hTend : Tendsto (fun i ↦ ∫ ω, (X i ω) ^ 2 ∂P) l (𝓝 0)) : TendstoInMeasure P X l 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
    tendsto_measureReal_ge_zero_of_tendsto_integral_sq hInt hTend

/-- Incomplete generalized $U$-statistic with $L^2$ kernel lies in $L^2(P)$. -/
theorem memLp_two_genUStat_of_memLp_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} {h : (Fin s → α) → β → ℝ}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hh : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    MemLp (fun ω ↦ genUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω)) 2 P := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  have hterm : ∀ e : Fin s ↪o Fin n, MemLp (fun ω ↦ h (fun i ↦ Z (e i) ω) (W e ω)) 2 P := fun e ↦
    memLp_comp_hasLaw (((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
      e.toEmbedding).prod (measurePreserving_eval (fun _ ↦ ν) e)).hasLaw.comp hD.hasLaw_joint)
      (Function.uncurry h) hh
  have haes : AEStronglyMeasurable
      (fun ω ↦ genUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω)) P := by
    refine (((Measurable.of_discrete (f := fun r : (Fin s ↪o Fin n) → Bool ↦
      if realizedCount r = 0 then (0 : ℝ) else (realizedCount r : ℝ)⁻¹)).comp_aemeasurable
        (AEMeasurable.of_eval fun e ↦ (hD.hasLaw_ρ e).aemeasurable)).aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun e _ ↦ ((Measurable.of_discrete
        (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp_aemeasurable
        (hD.hasLaw_ρ e).aemeasurable).aestronglyMeasurable.mul
        (hterm e).aestronglyMeasurable)).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_apply]; rw [genUStat_def]
    by_cases h0 : realizedCount (fun e ↦ ρ e ω) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact congrArg ((realizedCount (fun e ↦ ρ e ω) : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun e _ ↦ by cases ρ e ω <;> simp; rfl)
  refine (memLp_finsetSum Finset.univ fun e _ ↦ (hterm e).abs).mono' haes
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, genUStat_def]
  by_cases h0 : realizedCount (fun e ↦ ρ e ω) = 0
  · simp [h0, Finset.sum_nonneg]
  · rw [ite_eq_right_iff.mpr fun he ↦ absurd he h0, abs_mul, abs_inv, Nat.abs_cast]
    have hinv : ((realizedCount (fun e ↦ ρ e ω) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
    calc ((realizedCount (fun e ↦ ρ e ω) : ℝ))⁻¹ *
          |∑ e : Fin s ↪o Fin n, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0|
        ≤ 1 * ∑ e : Fin s ↪o Fin n, |if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0| :=
          mul_le_mul hinv (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ ≤ ∑ e : Fin s ↪o Fin n, |h (fun i ↦ Z (e i) ω) (W e ω)| := by
          rw [one_mul]; exact Finset.sum_le_sum fun e _ ↦ by cases ρ e ω <;> simp

private lemma inv_card_mul_sum_ite {ι : Type*} (S : Finset ι) (ρ : ι → Bool) (f : ι → ℝ) (θ : ℝ) :
    let k := (S.filter fun e ↦ ρ e = true).card
    (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ e ∈ S, if ρ e then f e else 0) =
    (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ e ∈ S, if ρ e then f e - θ else 0) +
    if k = 0 then 0 else θ := by
  intro k; by_cases h0 : k = 0
  · simp [h0]
  · have hsum : ∑ e ∈ S, (if ρ e then f e else 0) =
        (∑ e ∈ S, if ρ e then f e - θ else 0) + (k : ℝ) * θ := by
      dsimp only [k]
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by cases ρ e <;> simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      ite_eq_right_iff.mpr fun h ↦ absurd h h0, hsum, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0), one_mul]

private lemma genUStat_add_const_eq {α β : Type*} {s n : ℕ} (h : (Fin s → α) → β → ℝ)
    (θ : ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    genUStat s n h Z W ρ = genUStat s n (fun y w ↦ h y w - θ) Z W ρ +
      (if realizedCount ρ = 0 then 0 else θ) := by
  simpa only [genUStat_def, realizedCount_def] using
    inv_card_mul_sum_ite Finset.univ ρ (fun e ↦ h (Z ∘ e) (W e)) θ

private lemma genUStatDel_add_const_eq {α β : Type*} {s d n : ℕ} (h : (Fin s → α) → β → ℝ)
    (θ : ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    genUStatDel s d n h Z W ρ ℓ = genUStatDel s d n (fun y w ↦ h y w - θ) Z W ρ ℓ +
      (if realizedAvoidCount ρ ℓ = 0 then 0 else θ) := by
  simpa only [genUStatDel_def, realizedAvoidCount_def] using
    inv_card_mul_sum_ite (avoidingTuples s d n ℓ) ρ (fun e ↦ h (Z ∘ e) (W e)) θ

private lemma jkdVarEst_sub_le_cs {α β : Type*} {s d n : ℕ} (h : (Fin s → α) → β → ℝ)
    (θ w : ℝ) (hw : 0 ≤ w) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ρ : (Fin s ↪o Fin n) → Bool) :
    let h₀ := fun y w' ↦ h y w' - θ
    let C : (Fin d ↪o Fin n) → ℝ := fun ℓ ↦
      if realizedCount ρ ≠ 0 ∧ realizedAvoidCount ρ ℓ = 0 then θ else 0
    let Bn : ℝ := w * (((n - d : ℕ) : ℝ) / (d : ℝ) * (n.choose d : ℝ)⁻¹ *
      ∑ ℓ : Fin d ↪o Fin n, (C ℓ) ^ 2)
    w * |jkdVarEst s d n h Z W ρ - jkdVarEst s d n h₀ Z W ρ| ≤
      2 * (Real.sqrt (w * jkdVarEst s d n h₀ Z W ρ) * Real.sqrt Bn) + Bn := by
  intro h₀ C Bn
  let c : ℝ := ((n - d : ℕ) : ℝ) / (d : ℝ) * (n.choose d : ℝ)⁻¹
  let Δ₀ := genUStatDeleteDiff s d n h₀ Z W ρ; have hc : 0 ≤ c := by positivity
  have hΔ : ∀ ℓ, genUStatDeleteDiff s d n h Z W ρ ℓ = Δ₀ ℓ + C ℓ := fun ℓ ↦ by
    dsimp only [Δ₀]; rw [genUStatDeleteDiff_def, genUStatDeleteDiff_def,
      genUStat_add_const_eq (θ := θ), genUStatDel_add_const_eq (θ := θ)]
    have := realizedCount_eq_avoid_add_hit ρ ℓ
    by_cases hA : realizedCount ρ = 0
    · simp [C, hA, show realizedAvoidCount ρ ℓ = 0 from by omega, h₀]
    · by_cases hB : realizedAvoidCount ρ ℓ = 0 <;> simp [C, hA, hB, h₀]; ring
  have hdiff : jkdVarEst s d n h Z W ρ - jkdVarEst s d n h₀ Z W ρ =
      c * ∑ ℓ, (2 * Δ₀ ℓ * C ℓ + (C ℓ) ^ 2) := by
    rw [jkdVarEst_def, jkdVarEst_def, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun ℓ _ ↦ by rw [hΔ ℓ]; ring)
  have hcs_fin : ∑ ℓ, |Δ₀ ℓ * C ℓ| ≤ Real.sqrt (∑ ℓ, (Δ₀ ℓ) ^ 2) * Real.sqrt (∑ ℓ, (C ℓ) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ℓ ↦ |Δ₀ ℓ|) (fun ℓ ↦ |C ℓ|)
    simp_rw [← abs_mul, sq_abs] at hsq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact Real.le_sqrt_of_sq_le hsq
  have habs_sum : |∑ ℓ, (2 * Δ₀ ℓ * C ℓ + (C ℓ) ^ 2)| ≤
      2 * Real.sqrt (∑ ℓ, (Δ₀ ℓ) ^ 2) * Real.sqrt (∑ ℓ, (C ℓ) ^ 2) + ∑ ℓ, (C ℓ) ^ 2 := by
    calc |∑ ℓ, (2 * Δ₀ ℓ * C ℓ + (C ℓ) ^ 2)|
        ≤ ∑ ℓ, (2 * |Δ₀ ℓ * C ℓ| + (C ℓ) ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun ℓ _ ↦ (abs_add_le _ _).trans_eq <| by
            rw [mul_assoc 2, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (C ℓ))]
      _ = 2 * ∑ ℓ, |Δ₀ ℓ * C ℓ| + ∑ ℓ, (C ℓ) ^ 2 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by rw [mul_assoc (2 : ℝ)]; gcongr
  have hwc : Real.sqrt (w * c) * Real.sqrt (w * c) = w * c := Real.mul_self_sqrt (by positivity)
  have hmul : w * |jkdVarEst s d n h Z W ρ - jkdVarEst s d n h₀ Z W ρ| ≤
      2 * ((Real.sqrt (w * c) * Real.sqrt (∑ ℓ, (Δ₀ ℓ) ^ 2)) *
        (Real.sqrt (w * c) * Real.sqrt (∑ ℓ, (C ℓ) ^ 2))) + w * c * ∑ ℓ, (C ℓ) ^ 2 := by
    rw [hdiff, abs_mul, abs_of_nonneg hc, ← mul_assoc]
    calc (w * c) * |∑ ℓ, (2 * Δ₀ ℓ * C ℓ + (C ℓ) ^ 2)|
        ≤ (w * c) * (2 * Real.sqrt (∑ ℓ, (Δ₀ ℓ) ^ 2) * Real.sqrt (∑ ℓ, (C ℓ) ^ 2) +
            ∑ ℓ, (C ℓ) ^ 2) := mul_le_mul_of_nonneg_left habs_sum (by positivity)
      _ = 2 * (Real.sqrt (w * c) * Real.sqrt (w * c)) * Real.sqrt (∑ ℓ, (Δ₀ ℓ) ^ 2) *
            Real.sqrt (∑ ℓ, (C ℓ) ^ 2) + w * c * ∑ ℓ, (C ℓ) ^ 2 := by rw [hwc]; ring
      _ = _ := by ring
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)] at hmul
  simpa [Bn, c, Δ₀, jkdVarEst_def, mul_assoc] using hmul

/-- Zero-count centering transfer for the variance target: replacing $h_n$ by
$h_n^0 = h_n - \theta_n$ changes the rescaled variance target by $o(1)$. -/
theorem incomplZeroCountVarCenteringTransfer
    {Ω α β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n)) (s : ℕ → ℕ) (p : ℕ → unitInterval)
    (Z : ∀ n, Fin n → Ω n → α n) (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool) (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (θ ζ₁ : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 1 ≤ s n)
    (hD : ∀ᶠ n in atTop, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hζ₁ : ∀ᶠ n in atTop, 0 < ζ₁ n)
    (hN_div_n : Tendsto (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |θ n| ≤ M)
    (hζ₁_littleO : (fun n ↦ (ζ₁ n)⁻¹) =o[atTop]
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) / (n : ℝ)))
    (hVar_bigO : (fun n : ℕ ↦ (n : ℝ) * Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] /
      ((s n : ℝ) ^ 2 * ζ₁ n)) =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hU₀_mem : ∀ᶠ n in atTop, MemLp (fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) 2 (P n)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
      |Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] -
        Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n]|) atTop (𝓝 0) := by
  let N : ℕ → ℝ := fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)
  let h₀ : ∀ n, (Fin (s n) → α n) → β n → ℝ := fun n y w' ↦ h n y w' - θ n
  let Zω : ∀ n, Ω n → Fin n → α n := fun n ω i ↦ Z n i ω
  let Wω : ∀ n, Ω n → (Fin (s n) ↪o Fin n) → β n := fun n ω e ↦ W n e ω
  let ρω : ∀ n, Ω n → (Fin (s n) ↪o Fin n) → Bool := fun n ω e ↦ ρ n e ω
  obtain ⟨M₀, hM₀⟩ := hθ_bdd; let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hθ_M : ∀ᶠ n in atTop, |θ n| ≤ M := hM₀.mono fun _ hn ↦ hn.trans (le_max_left _ _)
  have hN_ge_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ N n := by
    filter_upwards [eventually_ge_atTop 1, hN_div_n.eventually_ge_atTop 1] with n hn hdiv
    simpa only [one_mul] using (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hdiv
  have hN_atTop : Tendsto N atTop atTop :=
    tendsto_atTop_mono' atTop hN_ge_n tendsto_natCast_atTop_atTop
  have hw_nonneg : ∀ᶠ n in atTop, 0 ≤ w n := hζ₁.mono fun _ hn ↦ by dsimp only [w]; positivity
  have hw_le_N2 : ∀ᶠ n in atTop, w n ≤ (N n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hs, hζ₁, hN_ge_n,
      hζ₁_littleO.bound one_pos] with n hn1 hsn hζn hNn hbn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_le : s n ≤ n := by
      by_contra hlt; simp [N, Nat.choose_eq_zero_of_lt (not_le.mp hlt)] at hNn; linarith
    have hinv : ((s n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hsn))
    have hN_nn : 0 ≤ N n := hn_pos.le.trans hNn
    have h_nn : 0 ≤ N n * (s n : ℝ) / (n : ℝ) := by dsimp only [N]; positivity [(p n).2.1]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hζn.le),
      abs_of_nonneg h_nn] at hbn
    have hζle : (ζ₁ n)⁻¹ ≤ N n := hbn.trans <| by
      have : N n * (s n : ℝ) / (n : ℝ) ≤ N n * (n : ℝ) / (n : ℝ) := by gcongr
      rwa [mul_div_cancel_right₀ _ hn_pos.ne'] at this
    dsimp only [w]; rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    calc (n : ℝ) * ((s n : ℝ) ^ 2)⁻¹ * (ζ₁ n)⁻¹ ≤ (n : ℝ) * 1 * N n := by gcongr
      _ ≤ (N n) ^ 2 := by nlinarith
  obtain ⟨C_var₀, hC_var⟩ := hVar_bigO.bound; let C_var : ℝ := max C_var₀ 0
  have hVar_le_C : ∀ᶠ n in atTop,
      w n * Var[fun ω ↦ genUStat (s n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω); P n] ≤ C_var := by
    filter_upwards [hw_nonneg, hC_var] with n hwn hc
    have hnn : 0 ≤ w n * Var[fun ω ↦ genUStat (s n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω); P n] :=
      mul_nonneg hwn (variance_nonneg _ _)
    have hnorm : ‖w n * Var[fun ω ↦ genUStat (s n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω); P n]‖ ≤
        C_var₀ := by simpa [w, mul_div_right_comm] using hc
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm; exact hnorm.trans (le_max_left _ _)
  have hVar_diff_le : ∀ᶠ n in atTop,
      w n * |Var[fun ω ↦ genUStat (s n) n (h n) (Zω n ω) (Wω n ω) (ρω n ω); P n] -
        Var[fun ω ↦ genUStat (s n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω); P n]| ≤
      2 * Real.sqrt (C_var * (6 * M ^ 2 / N n)) + 6 * M ^ 2 / N n := by
    filter_upwards [eventually_ge_atTop 1, hw_nonneg, hN_ge_n, hw_le_N2, hD, hθ_M, hU₀_mem,
      hVar_le_C] with n hn1 hwn hNn hwN2 hDn hθn hU0n hVn
    let Xn : Ω n → ℝ := fun ω ↦ genUStat (s n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω)
    let Yn : Ω n → ℝ := fun ω ↦ if realizedCount (ρω n ω) = 0 then 0 else θ n
    have hXY : (fun ω ↦ genUStat (s n) n (h n) (Zω n ω) (Wω n ω) (ρω n ω)) = Xn + Yn :=
      funext fun ω ↦ genUStat_add_const_eq (h n) (θ n) _ _ _
    have hρ_aem := AEMeasurable.of_eval fun e ↦ (hDn.hasLaw_ρ e).aemeasurable
    have hY_aes : AEStronglyMeasurable Yn (P n) := ((Measurable.of_discrete (f := fun r ↦
      if realizedCount r = 0 then 0 else θ n)).comp_aemeasurable hρ_aem).aestronglyMeasurable
    have hY_mem : MemLp Yn 2 (P n) := memLp_of_bounded (a := -M) (b := M) (Eventually.of_forall
      fun ω ↦ by
        dsimp only [Yn]; split_ifs
        · exact ⟨by linarith, hM.le⟩
        · exact abs_le.mp hθn) hY_aes 2
    have := hDn.prob_P
    have hVar_Y : Var[Yn; P n] ≤ M ^ 2 * Real.exp (-N n) := by
      calc Var[Yn; P n] = Var[fun ω ↦ Yn ω - θ n; P n] := (variance_sub_const hY_aes (θ n)).symm
        _ ≤ ∫ ω, (Yn ω - θ n) ^ 2 ∂(P n) :=
            variance_le_expectation_sq (hY_aes.sub aestronglyMeasurable_const)
        _ ≤ M ^ 2 * Real.exp (-N n) := by
            refine integral_le_sq_mul_exp_of_le_indicator (hY_mem.sub (memLp_const _)).integrable_sq
              (nullMeasurableSet_preimage_discrete hρ_aem {r | realizedCount r = 0})
              (fun ω ↦ ?_) hDn.measureReal_realizedCount_eq_zero_le_exp.2
            dsimp only [Yn]; by_cases h0 : realizedCount (ρω n ω) = 0
            · rw [indicator_of_mem h0]; simp only [h0, ↓reduceIte, zero_sub, neg_sq]
              exact sq_le_sq.mpr (by rw [abs_of_nonneg hM.le]; exact hθn)
            · rw [indicator_of_notMem h0]; simp [h0]
    have hN_pos : 0 < N n := lt_of_lt_of_le (Nat.cast_pos.mpr hn1) hNn
    have hN2_exp : (N n) ^ 2 * Real.exp (-N n) ≤ 6 / N n := by
      simpa [Nat.factorial] using pow_pred_mul_exp_neg_le hN_pos 2
    have hwVarY : w n * Var[Yn; P n] ≤ 6 * M ^ 2 / N n := calc
      w n * Var[Yn; P n] ≤ (N n) ^ 2 * (M ^ 2 * Real.exp (-N n)) :=
          mul_le_mul hwN2 hVar_Y (variance_nonneg _ _) (by positivity)
      _ = M ^ 2 * ((N n) ^ 2 * Real.exp (-N n)) := by ring
      _ ≤ M ^ 2 * (6 / N n) := by gcongr
      _ = 6 * M ^ 2 / N n := by ring
    have habs := abs_variance_add_sub_le hU0n hY_mem; rw [← hXY] at habs
    have hsqrt_w : w n * Real.sqrt (Var[Xn; P n] * Var[Yn; P n]) =
        Real.sqrt ((w n * Var[Xn; P n]) * (w n * Var[Yn; P n])) := by
      conv_lhs => rw [← Real.sqrt_sq hwn]
      rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring
    have hwy_nn : 0 ≤ w n * Var[Yn; P n] := mul_nonneg hwn (variance_nonneg _ _)
    calc w n * |Var[fun ω ↦ genUStat (s n) n (h n) (Zω n ω) (Wω n ω) (ρω n ω); P n] -
          Var[Xn; P n]|
        ≤ w n * (2 * Real.sqrt (Var[Xn; P n] * Var[Yn; P n]) + Var[Yn; P n]) :=
          mul_le_mul_of_nonneg_left habs hwn
      _ = 2 * Real.sqrt ((w n * Var[Xn; P n]) * (w n * Var[Yn; P n])) + w n * Var[Yn; P n] := by
          rw [mul_add, ← mul_assoc, mul_comm (w n) 2, mul_assoc, hsqrt_w]
      _ ≤ 2 * Real.sqrt (C_var * (6 * M ^ 2 / N n)) + 6 * M ^ 2 / N n := by gcongr
  have hrhs_tend : Tendsto (fun n ↦ 2 * Real.sqrt (C_var * (6 * M ^ 2 / N n)) + 6 * M ^ 2 / N n)
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ 6 * M ^ 2 / N n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN_atTop
    rw [show (0 : ℝ) = 2 * Real.sqrt (C_var * 0) + 0 by simp]
    exact ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (((tendsto_const_nhds (x := C_var)).mul hdiv).sqrt)).add hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (hw_nonneg.mono fun _ hwn ↦ mul_nonneg hwn (abs_nonneg _)) hVar_diff_le

/-- Zero-count centering transfer (Lemma 5):
replacing $h_n$ by $h_n^0 = h_n - \theta_n$ changes the rescaled delete-$d$ jackknife
variance estimator by $o_{\mathbb{P}}(1)$ and the variance target by $o(1)$. -/
theorem incomplZeroCountCenteringTransfer
    {Ω α β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n)) (s d : ℕ → ℕ) (p : ℕ → unitInterval)
    (Z : ∀ n, Fin n → Ω n → α n) (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool) (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (θ ζ₁ : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 1 ≤ s n) (hd : ∀ᶠ n in atTop, 1 ≤ d n)
    (hD : ∀ᶠ n in atTop, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hζ₁ : ∀ᶠ n in atTop, 0 < ζ₁ n)
    (hNd_ratio : Tendsto (fun n ↦ (p n : ℝ) * ((n - d n).choose (s n) : ℝ) /
      ((p n : ℝ) * (n.choose (s n) : ℝ))) atTop (𝓝 1))
    (hN_div_n : Tendsto (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |θ n| ≤ M)
    (hζ₁_littleO : (fun n ↦ (ζ₁ n)⁻¹) =o[atTop]
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) / (n : ℝ)))
    (hVar_bigO : (fun n : ℕ ↦ (n : ℝ) * Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] /
      ((s n : ℝ) ^ 2 * ζ₁ n)) =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hJkd_bigOP : IsBigOInProbabilityAt atTop P
      (fun n ω ↦ (n : ℝ) * jkdVarEst (s n) (d n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) / ((s n : ℝ) ^ 2 * ζ₁ n))
      (fun _ ↦ (1 : ℝ)))
    (hU₀_mem : ∀ᶠ n in atTop, MemLp (fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) 2 (P n)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
      |jkdVarEst (s n) (d n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) -
        jkdVarEst (s n) (d n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)|}) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
      |Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] -
        Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n]|) atTop (𝓝 0) := by
  let N : ℕ → ℝ := fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)
  let Nd : ℕ → ℝ := fun n ↦ (p n : ℝ) * ((n - d n).choose (s n) : ℝ)
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)
  let h₀ : ∀ n, (Fin (s n) → α n) → β n → ℝ := fun n y w' ↦ h n y w' - θ n
  let Zω : ∀ n, Ω n → Fin n → α n := fun n ω i ↦ Z n i ω
  let Wω : ∀ n, Ω n → (Fin (s n) ↪o Fin n) → β n := fun n ω e ↦ W n e ω
  let ρω : ∀ n, Ω n → (Fin (s n) ↪o Fin n) → Bool := fun n ω e ↦ ρ n e ω
  obtain ⟨M₀, hM₀⟩ := hθ_bdd; let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hθ_M : ∀ᶠ n in atTop, |θ n| ≤ M := hM₀.mono fun _ hn ↦ hn.trans (le_max_left _ _)
  have hN_ge_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ N n := by
    filter_upwards [eventually_ge_atTop 1, hN_div_n.eventually_ge_atTop 1] with n hn hdiv
    simpa only [one_mul] using (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hdiv
  have hNd_half : ∀ᶠ n in atTop, (1 / 2 : ℝ) * N n ≤ Nd n := by
    filter_upwards [eventually_ge_atTop 1, hN_ge_n,
      Metric.tendsto_nhds.mp hNd_ratio (1 / 2) (by norm_num)] with n hn hNn hrat
    rw [Real.dist_eq] at hrat
    exact (le_div_iff₀ (lt_of_lt_of_le (Nat.cast_pos.mpr hn) hNn)).mp
      (by linarith [(abs_lt.mp hrat).1])
  have hN_atTop : Tendsto N atTop atTop :=
    tendsto_atTop_mono' atTop hN_ge_n tendsto_natCast_atTop_atTop
  have hNd_atTop : Tendsto Nd atTop atTop :=
    tendsto_atTop_mono' atTop hNd_half (hN_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hw_nonneg : ∀ᶠ n in atTop, 0 ≤ w n := hζ₁.mono fun _ hn ↦ by dsimp only [w]; positivity
  have hw_le_N2 : ∀ᶠ n in atTop, w n ≤ (N n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hs, hζ₁, hN_ge_n,
      hζ₁_littleO.bound one_pos] with n hn1 hsn hζn hNn hbn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_le : s n ≤ n := by
      by_contra hlt; simp [N, Nat.choose_eq_zero_of_lt (not_le.mp hlt)] at hNn; linarith
    have hinv : ((s n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hsn))
    have hN_nn : 0 ≤ N n := hn_pos.le.trans hNn
    have h_nn : 0 ≤ N n * (s n : ℝ) / (n : ℝ) := by dsimp only [N]; positivity [(p n).2.1]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hζn.le),
      abs_of_nonneg h_nn] at hbn
    have hζle : (ζ₁ n)⁻¹ ≤ N n := hbn.trans <| by
      have : N n * (s n : ℝ) / (n : ℝ) ≤ N n * (n : ℝ) / (n : ℝ) := by gcongr
      rwa [mul_div_cancel_right₀ _ hn_pos.ne'] at this
    dsimp only [w]; rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    calc (n : ℝ) * ((s n : ℝ) ^ 2)⁻¹ * (ζ₁ n)⁻¹ ≤ (n : ℝ) * 1 * N n := by gcongr
      _ ≤ (N n) ^ 2 := by nlinarith
  let C_fn : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ := fun n ℓ ω ↦
    if realizedCount (ρω n ω) ≠ 0 ∧ realizedAvoidCount (ρω n ω) ℓ = 0 then θ n else 0
  let Bn : ∀ n, Ω n → ℝ := fun n ω ↦ w n * (((n - d n : ℕ) : ℝ) / (d n : ℝ) *
    (n.choose (d n) : ℝ)⁻¹ * ∑ ℓ : Fin (d n) ↪o Fin n, (C_fn n ℓ ω) ^ 2)
  have hC_int_of : ∀ n, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n) →
      ∀ ℓ : Fin (d n) ↪o Fin n, Integrable (fun ω ↦ (C_fn n ℓ ω) ^ 2) (P n) := fun n hDn ℓ ↦
    integrable_comp_discrete_bounded (AEMeasurable.of_eval fun e ↦ (hDn.hasLaw_ρ e).aemeasurable)
      (fun r ↦ (if realizedCount r ≠ 0 ∧ realizedAvoidCount r ℓ = 0 then θ n else 0) ^ 2)
      ((θ n) ^ 2) fun r ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; split_ifs
        · exact le_rfl
        · simpa using sq_nonneg (θ n)
  have hBn_int : ∀ᶠ n in atTop, Integrable (Bn n) (P n) :=
    hD.mono fun n hDn ↦ ((integrable_finsetSum Finset.univ
      fun ℓ _ ↦ hC_int_of n hDn ℓ).const_mul _).const_mul _
  have hBn_exp_le : ∀ᶠ n in atTop, ∫ ω, Bn n ω ∂(P n) ≤ 192 * M ^ 2 / Nd n := by
    filter_upwards [eventually_ge_atTop 1, hs, hd, hD, hN_ge_n, hNd_half, hθ_M, hw_nonneg,
      hw_le_N2] with n hn1 hsn hdn hDn hNn hNdn hθn hwn hwN2
    have hNd_pos : 0 < Nd n := by linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn1]
    have hdn_le : d n ≤ n := by
      by_contra hlt; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hsn
      have hch0 : (n - d n).choose (s n) = 0 := by rw [show n - d n = 0 from by omega, hk]; simp
      simp [Nd, hch0] at hNd_pos
    have hN_nn : 0 ≤ N n := mul_nonneg (p n).2.1 (Nat.cast_nonneg _)
    have hC_exp : ∀ ℓ, ∫ ω, (C_fn n ℓ ω) ^ 2 ∂(P n) ≤ M ^ 2 * Real.exp (-Nd n) := fun ℓ ↦ by
      refine integral_le_sq_mul_exp_of_le_indicator (hC_int_of n hDn ℓ)
        (nullMeasurableSet_preimage_discrete (AEMeasurable.of_eval fun e ↦
          (hDn.hasLaw_ρ e).aemeasurable) {r | realizedAvoidCount r ℓ = 0})
        (fun ω ↦ ?_) (hDn.measureReal_realizedAvoidCount_eq_zero_le_exp ℓ).2
      dsimp only [C_fn]; split_ifs with hc
      · rw [indicator_of_mem hc.2]; exact sq_le_sq.mpr (by rw [abs_of_nonneg hM.le]; exact hθn)
      · rw [zero_pow (by norm_num)]; exact indicator_nonneg (fun _ _ ↦ sq_nonneg M) ω
    have hch_ne : (n.choose (d n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn_le).ne'
    have hnd_le : ((n - d n : ℕ) : ℝ) / (d n : ℝ) ≤ N n :=
      ((div_le_self (by positivity) (by exact_mod_cast hdn : (1 : ℝ) ≤ d n)).trans
        (by exact_mod_cast Nat.sub_le n (d n))).trans hNn
    have hsum_bound : (n.choose (d n) : ℝ)⁻¹ *
        ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (C_fn n ℓ ω) ^ 2 ∂(P n) ≤ M ^ 2 * Real.exp (-Nd n) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hC_exp ℓ) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul])
    have hpoly : w n * ((n - d n : ℕ) : ℝ) / (d n : ℝ) ≤ 8 * (Nd n) ^ 3 := calc
      w n * ((n - d n : ℕ) : ℝ) / (d n : ℝ) = w n * (((n - d n : ℕ) : ℝ) / (d n : ℝ)) := by ring
      _ ≤ (N n) ^ 2 * N n := mul_le_mul hwN2 hnd_le (by positivity) (by positivity)
      _ ≤ (2 * Nd n) ^ 3 := by rw [← pow_succ]; exact pow_le_pow_left₀ hN_nn (by linarith) 3
      _ = 8 * (Nd n) ^ 3 := by ring
    have hNd_exp : (Nd n) ^ 3 * Real.exp (-Nd n) ≤ 24 / Nd n := by
      simpa [Nat.factorial] using pow_pred_mul_exp_neg_le hNd_pos 3
    calc ∫ ω, Bn n ω ∂(P n)
        = (w n * ((n - d n : ℕ) : ℝ) / (d n : ℝ)) *
            ((n.choose (d n) : ℝ)⁻¹ * ∑ ℓ, ∫ ω, (C_fn n ℓ ω) ^ 2 ∂(P n)) := by
            dsimp only [Bn]; rw [integral_const_mul, integral_const_mul,
              integral_finsetSum Finset.univ fun ℓ _ ↦ hC_int_of n hDn ℓ]; ring
      _ ≤ (8 * (Nd n) ^ 3) * (M ^ 2 * Real.exp (-Nd n)) :=
            mul_le_mul hpoly hsum_bound (by positivity) (by positivity)
      _ = 8 * M ^ 2 * ((Nd n) ^ 3 * Real.exp (-Nd n)) := by ring
      _ ≤ 8 * M ^ 2 * (24 / Nd n) := by gcongr
      _ = 192 * M ^ 2 / Nd n := by ring
  have hBn_P := tendsto_measureReal_ge_zero_of_tendsto_integral_abs hBn_int <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hNd_atTop)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (by filter_upwards [hw_nonneg, hBn_exp_le] with n hwn hle
          have hnn : ∀ ω, |Bn n ω| = Bn n ω := fun ω ↦ abs_of_nonneg <|
            mul_nonneg hwn (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          simpa [hnn] using hle)
  let An : ∀ n, Ω n → ℝ := fun n ω ↦
    w n * jkdVarEst (s n) (d n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω)
  have hsqrtA_bigOP :
      IsBigOInProbabilityAt atTop P (fun n ω ↦ Real.sqrt (An n ω)) (fun _ ↦ 1) := by
    intro ε hε; obtain ⟨K, hK, htail⟩ := hJkd_bigOP ε hε
    refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK,
      htail.mono fun n hn ↦ (measureReal_mono fun ω hω ↦ ?_).trans hn⟩
    change Real.sqrt K * |(1 : ℝ)| < |Real.sqrt (An n ω)| at hω
    rw [abs_one, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    have hAn_pos : 0 < An n ω := by
      by_contra hle; rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hω
      linarith [Real.sqrt_nonneg K]
    have hsq := pow_lt_pow_left₀ hω (Real.sqrt_nonneg K) (by norm_num : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt hK.le, Real.sq_sqrt hAn_pos.le] at hsq
    have heq : An n ω = (n : ℝ) * jkdVarEst (s n) (d n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * ζ₁ n) := by dsimp only [An, w, h₀, Zω, Wω, ρω]; ring
    change K * |(1 : ℝ)| < |_|; rw [abs_one, mul_one]; dsimp only; rw [← heq]
    exact hsq.trans_le (le_abs_self _)
  have h2prod_P : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      |2 * (Real.sqrt (An n ω) * Real.sqrt (Bn n ω))|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine (tendsto_measureReal_mul_ge_zero_of_isBigOInProbabilityAt hsqrtA_bigOP
      (tendsto_measureReal_sqrt_ge_zero hBn_P) (ε / 2) (half_pos hε)).congr fun n ↦
      congrArg (P n).real (Set.ext fun ω ↦ ?_)
    simp only [mem_ofPred_eq, abs_mul, abs_two, ← div_le_iff₀' (two_pos : (0 : ℝ) < 2)]
  have hjkd_P : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      w n * |jkdVarEst (s n) (d n) n (h n) (Zω n ω) (Wω n ω) (ρω n ω) -
        jkdVarEst (s n) (d n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω)|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine (tendsto_measureReal_of_eventually_abs_le
      (X := fun n ω ↦ w n * |jkdVarEst (s n) (d n) n (h n) (Zω n ω) (Wω n ω) (ρω n ω) -
        jkdVarEst (s n) (d n) n (h₀ n) (Zω n ω) (Wω n ω) (ρω n ω)|)
      ?_ (tendsto_measureReal_add_ge_zero h2prod_P hBn_P) ε hε).congr' ?_
    · filter_upwards [hw_nonneg] with n hwn ω
      have hcs := jkdVarEst_sub_le_cs (d := d n) (h n) (θ n) (w n) hwn (Zω n ω) (Wω n ω) (ρω n ω)
      have hBn_nn : 0 ≤ Bn n ω := mul_nonneg hwn (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hrhs_nn : 0 ≤ 2 * (Real.sqrt (An n ω) * Real.sqrt (Bn n ω)) + Bn n ω := by positivity
      rwa [abs_of_nonneg (mul_nonneg hwn (abs_nonneg _)), abs_of_nonneg hrhs_nn]
    · filter_upwards [hw_nonneg] with n hwn
      congr 1; ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, abs_mul, abs_abs, abs_of_nonneg hwn]
  exact ⟨hjkd_P, incomplZeroCountVarCenteringTransfer P μ ν s p Z W ρ h θ ζ₁
    hs hD hζ₁ hN_div_n ⟨M₀, hM₀⟩ hζ₁_littleO hVar_bigO hU₀_mem⟩

/-- Fixed-space `MeasureTheory.TendstoInMeasure` specialization of
`incomplZeroCountCenteringTransfer`. -/
theorem incomplZeroCountCenteringTransfer_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n)) (s d : ℕ → ℕ) (p : ℕ → unitInterval)
    (Z : ∀ n, Fin n → Ω → α n) (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω → Bool) (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (θ ζ₁ : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 1 ≤ s n) (hd : ∀ᶠ n in atTop, 1 ≤ d n)
    (hD : ∀ᶠ n in atTop, IsGenUStatDesign P (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hζ₁ : ∀ᶠ n in atTop, 0 < ζ₁ n)
    (hNd_ratio : Tendsto (fun n ↦ (p n : ℝ) * ((n - d n).choose (s n) : ℝ) /
      ((p n : ℝ) * (n.choose (s n) : ℝ))) atTop (𝓝 1))
    (hN_div_n : Tendsto (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |θ n| ≤ M)
    (hζ₁_littleO : (fun n ↦ (ζ₁ n)⁻¹) =o[atTop]
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) / (n : ℝ)))
    (hVar_bigO : (fun n : ℕ ↦ (n : ℝ) * Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P] /
      ((s n : ℝ) ^ 2 * ζ₁ n)) =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hJkd_bigOP : IsBigOInProbabilityAt atTop (fun _ ↦ P)
      (fun (n : ℕ) (ω : Ω) ↦ (n : ℝ) * jkdVarEst (s n) (d n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) / ((s n : ℝ) ^ 2 * ζ₁ n))
      (fun _ ↦ (1 : ℝ)))
    (hU₀_mem : ∀ᶠ n in atTop, MemLp (fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) 2 P) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
        |jkdVarEst (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) -
        jkdVarEst (s n) (d n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)|) atTop 0 ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
      |Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P] -
        Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P]|) atTop (𝓝 0) := by
  have hmain := incomplZeroCountCenteringTransfer (fun _ ↦ P) μ ν s d p Z W ρ h θ ζ₁
    hs hd hD hζ₁ hNd_ratio hN_div_n hθ_bdd hζ₁_littleO hVar_bigO hJkd_bigOP hU₀_mem
  refine ⟨?_, hmain.2⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  refine fun ε hε ↦ (hmain.1 ε hε).congr' (hζ₁.mono fun n hζn ↦ ?_)
  congr 1; ext ω
  simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n))]

end CenteringTransfer

end Papers.arxiv_2509_12356
