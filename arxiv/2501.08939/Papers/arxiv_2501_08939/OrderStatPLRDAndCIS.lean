module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique de Amo, José Juan Quesada-Molina,
   Manuel Úbeda-Flores, "Total positivity and dependence of order statistics", arXiv:2501.08939,
   https://arxiv.org/abs/2501.08939, DOI: https://doi.org/10.3934/math.20231570. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.OrderStatisticMarginals
public import PaperLib.Statistics.Dependence.TotalPositivity
public import PaperLib.Statistics.Survival.MonotoneHazard

import Mathlib.Probability.Distributions.Exponential
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Order Statistics: PLRD and Conditional Increasingness in Sequence (Section 4)

Formalization of Section 4 (first half) of de Amo, Quesada-Molina, and Úbeda-Flores (2023),
*Total positivity and dependence of order statistics* (`arXiv:2501.08939v1`, Section 4,
Equations (4.1)–(4.2), Definitions 3–5, and Propositions 12–13):

1. **Joint Order-Statistic Densities (Eqs. (4.1)–(4.2))**:
   - `Papers.arxiv_2501_08939.orderStatPairDensity_eq_paper_formula`: explicit piecewise
     expression for the bivariate joint density $h_{i,j}$ of $(X_{(i)}, X_{(j)})$ (Eq. (4.1)).
   - `Papers.arxiv_2501_08939.orderStatInitDensity_eq_paper_formula`: explicit piecewise
     expression for the joint density $h_{0,\dots,r-1}$ of $(X_{(0)}, \dots, X_{(r-1)})$
     (Eq. (4.2)).
2. **Aging and Conditional Dependence Definitions (Definitions 3–5)**:
   - Definition 3 (DFR): `ProbabilityTheory.IsDFR`
     (`PaperLib.Statistics.Survival.MonotoneHazard`).
   - Definition 4 ($\mathrm{PRD}(Y \mid X)$): `ProbabilityTheory.IsPosRegressionDep`
     (`PaperLib.Statistics.Dependence.OrderStatistics`).
   - Definition 5 ($\mathrm{CIS}$): `ProbabilityTheory.IsCondIncInSeq`
     (`PaperLib.Statistics.Dependence.OrderStatistics`).
3. **PLRD of Pairs of Order Statistics (Proposition 12)**:
   - `Papers.arxiv_2501_08939.IsPLRD`: positive likelihood ratio dependence via a Borel-measurable
     bivariate $\mathrm{TP}_2$ joint Lebesgue density.
   - `Papers.arxiv_2501_08939.orderStatPairDensity_isTotallyPositiveTwo`: $\mathrm{TP}_2$ property
     of the bivariate order-statistic density $h_{i,j}$.
   - `Papers.arxiv_2501_08939.orderStat_isPLRD`: for any distinct $i, j \in \mathrm{Fin}\,d$,
     $(X_{(i)}, X_{(j)})$ is $\mathrm{PLRD}$ (Proposition 12).
4. **CIS of Order Statistics (Proposition 13)**:
   - `Papers.arxiv_2501_08939.setLIntegral_Ici_survivalFun_pow_mul_density`: exact upper-tail
     integral identity $\int_{[c,\infty)} (m+1) S_\mu(t)^m f(t)\,dt = S_\mu(c)^{m+1}$.
   - `Papers.arxiv_2501_08939.orderStatVec_isCondIncInSeq`: the order statistics
     $X_{(0)}, \dots, X_{(d-1)}$ of an i.i.d. sample with density $f$ are always $\mathrm{CIS}$
     (Proposition 13).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2501_08939

/-! ### Equations (4.1) and (4.2): Explicit order-statistic density formulas -/

section DensityEquations

/-- **Equation (4.1) (`arXiv:2501.08939v1`, Section 4)**: for $0 \le i < j < d$, the joint
Lebesgue density $h_{i,j}(x, y)$ of $(X_{(i)}, X_{(j)})$ equals
$\frac{d!}{i!\,(j - i - 1)!\,(d - j - 1)!} F(x)^i (F(y) - F(x))^{j - i - 1} (1 - F(y))^{d - j - 1}
f(x) f(y)$ when $x \le y$, and $0$ otherwise. -/
theorem orderStatPairDensity_eq_paper_formula {d i j : ℕ} (hij : i < j) (hjd : j < d)
    (μ : Measure ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    orderStatPairDensity d i j μ f x y =
      if x ≤ y then
        ((d.factorial / (i.factorial * (j - i - 1).factorial * (d - j - 1).factorial) : ℕ) : ℝ) *
          cdf μ x ^ i * (cdf μ y - cdf μ x) ^ (j - i - 1) * (1 - cdf μ y) ^ (d - j - 1) *
          f x * f y
      else 0 := by
  rw [orderStatPairDensity_def, ite_eq_left ⟨hij, hjd⟩]
  simp only [survivalFun_def]

/-- **Equation (4.2) (`arXiv:2501.08939v1`, Section 4)**: for $0 < r \le d$, the joint Lebesgue
density $h_{0,1,\dots,r-1}(x_0, \dots, x_{r-1})$ of $(X_{(0)}, \dots, X_{(r-1)})$ equals
$\frac{d!}{(d - r)!} (1 - F(x_{r-1}))^{d - r} \prod_{k=0}^{r-1} f(x_k)$ when
$x_0 \le x_1 \le \dots \le x_{r-1}$, and $0$ otherwise. -/
theorem orderStatInitDensity_eq_paper_formula {d r : ℕ} (hr0 : 0 < r) (hrd : r ≤ d)
    (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin r → ℝ) :
    orderStatInitDensity d r μ f x =
      if Monotone x then
        ((d.factorial / (d - r).factorial : ℕ) : ℝ) *
          (1 - cdf μ (x ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩)) ^ (d - r) *
          ∏ k : Fin r, f (x k)
      else 0 := by
  rw [orderStatInitDensity_def, dite_eq_left ⟨hr0, hrd⟩]
  simp only [survivalFun_def]

end DensityEquations

/-! ### Proposition 12: PLRD of pairs of order statistics -/

section OrderStatPLRD

/-- **Positive likelihood ratio dependence (`PLRD`)**: two real random variables $X, Y$ under $P$
are $\mathrm{PLRD}(X, Y)$ if $(X, Y)$ is $P$-a.e. measurable and its joint law $P \circ (X, Y)^{-1}$
admits a nonnegative Borel-measurable Lebesgue density
$h : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ that is totally positive of order two
(`IsTotallyPositiveTwo h`). -/
@[expose] def IsPLRD {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable (fun ω ↦ (X ω, Y ω)) P ∧
  ∃ h : ℝ → ℝ → ℝ,
    Measurable (Function.uncurry h) ∧
    (∀ u v : ℝ, 0 ≤ h u v) ∧
    IsTotallyPositiveTwo h ∧
    P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (h p.1 p.2)

/-- Symmetry of $\mathrm{PLRD}$: $\mathrm{PLRD}(X, Y) \implies \mathrm{PLRD}(Y, X)$. -/
theorem IsPLRD.symm {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (h : IsPLRD X Y P) : IsPLRD Y X P := by
  obtain ⟨hmeas, k, hk_meas, hk_nn, hk_tp2, hk_law⟩ := h
  refine ⟨measurable_swap.aemeasurable.comp_aemeasurable hmeas,
    fun u v ↦ k v u, hk_meas.comp measurable_swap, fun u v ↦ hk_nn v u,
    fun x x' hx y y' hy ↦ by simpa only [mul_comm] using hk_tp2 hy hx, ?_⟩
  have hswap : (fun ω ↦ (Y ω, X ω)) = Prod.swap ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hswap, ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hmeas, hk_law]
  have hk_enn : Measurable fun a : ℝ × ℝ ↦ ENNReal.ofReal (k a.1 a.2) :=
    ENNReal.measurable_ofReal.comp hk_meas
  ext S hS
  rw [Measure.map_apply measurable_swap hS, withDensity_apply _ (measurable_swap hS),
    withDensity_apply _ hS]
  conv_lhs => rw [← Measure.measurePreserving_swap.map_eq]
  rw [setLIntegral_map (measurable_swap hS) hk_enn measurable_swap]
  have hpre : Prod.swap ⁻¹' (Prod.swap ⁻¹' S) = S := by ext p; simp
  rw [hpre]
  rfl

/-- **$\mathrm{TP}_2$ kernel property of the bivariate order-statistic density $h_{i,j}$**:
for any $i < j < d$, any measure $\mu$ on $\mathbb{R}$, and any nonnegative function
$f : \mathbb{R} \to \mathbb{R}$, `orderStatPairDensity d i j μ f` is $\mathrm{TP}_2$. -/
theorem orderStatPairDensity_isTotallyPositiveTwo {d i j : ℕ} (hij : i < j) (hjd : j < d)
    (μ : Measure ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    IsTotallyPositiveTwo (orderStatPairDensity d i j μ f) := by
  intro x x' hx y y' hy
  by_cases hxy : x ≤ y
  · by_cases hx'y' : x' ≤ y'
    · by_cases hxy' : x ≤ y'
      · by_cases hx'y : x' ≤ y
        · rw [orderStatPairDensity_of_le hij hjd hxy,
            orderStatPairDensity_of_le hij hjd hx'y',
            orderStatPairDensity_of_le hij hjd hxy',
            orderStatPairDensity_of_le hij hjd hx'y]
          set C : ℝ :=
            ((d.factorial /
              (i.factorial * (j - i - 1).factorial * (d - j - 1).factorial) : ℕ) : ℝ)
          have hC : 0 ≤ C := Nat.cast_nonneg _
          have hpow_le :
              ((cdf μ y' - cdf μ x) * (cdf μ y - cdf μ x')) ^ (j - i - 1) ≤
                ((cdf μ y - cdf μ x) * (cdf μ y' - cdf μ x')) ^ (j - i - 1) := by
            refine pow_le_pow_left₀
              (mul_nonneg (sub_nonneg.mpr (monotone_cdf μ hxy'))
                (sub_nonneg.mpr (monotone_cdf μ hx'y))) ?_ (j - i - 1)
            have hdiff :
                (cdf μ y - cdf μ x) * (cdf μ y' - cdf μ x') -
                  (cdf μ y' - cdf μ x) * (cdf μ y - cdf μ x') =
                  (cdf μ x' - cdf μ x) * (cdf μ y' - cdf μ y) := by ring
            have hnonneg : 0 ≤ (cdf μ x' - cdf μ x) * (cdf μ y' - cdf μ y) :=
              mul_nonneg (sub_nonneg.mpr (monotone_cdf μ hx))
                (sub_nonneg.mpr (monotone_cdf μ hy))
            linarith
          have hcommon : 0 ≤ C ^ 2 * (cdf μ x ^ i * cdf μ x' ^ i) *
              (survivalFun μ y ^ (d - j - 1) * survivalFun μ y' ^ (d - j - 1)) *
              (f x * f x' * f y * f y') := by
            refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C)
              (mul_nonneg (pow_nonneg (cdf_nonneg μ x) _) (pow_nonneg (cdf_nonneg μ x') _)))
              (mul_nonneg (pow_nonneg (survivalFun_nonneg μ y) _)
                (pow_nonneg (survivalFun_nonneg μ y') _)))
              (mul_nonneg (mul_nonneg (mul_nonneg (hf x) (hf x')) (hf y)) (hf y'))
          have hmul := mul_le_mul_of_nonneg_left hpow_le hcommon
          have hlhs :
              C ^ 2 * (cdf μ x ^ i * cdf μ x' ^ i) *
                (survivalFun μ y ^ (d - j - 1) * survivalFun μ y' ^ (d - j - 1)) *
                (f x * f x' * f y * f y') *
                ((cdf μ y' - cdf μ x) * (cdf μ y - cdf μ x')) ^ (j - i - 1) =
              (C * cdf μ x ^ i * (cdf μ y' - cdf μ x) ^ (j - i - 1) *
                  survivalFun μ y' ^ (d - j - 1) * f x * f y') *
                (C * cdf μ x' ^ i * (cdf μ y - cdf μ x') ^ (j - i - 1) *
                  survivalFun μ y ^ (d - j - 1) * f x' * f y) := by
            rw [mul_pow]; ring
          have hrhs :
              C ^ 2 * (cdf μ x ^ i * cdf μ x' ^ i) *
                (survivalFun μ y ^ (d - j - 1) * survivalFun μ y' ^ (d - j - 1)) *
                (f x * f x' * f y * f y') *
                ((cdf μ y - cdf μ x) * (cdf μ y' - cdf μ x')) ^ (j - i - 1) =
              (C * cdf μ x ^ i * (cdf μ y - cdf μ x) ^ (j - i - 1) *
                  survivalFun μ y ^ (d - j - 1) * f x * f y) *
                (C * cdf μ x' ^ i * (cdf μ y' - cdf μ x') ^ (j - i - 1) *
                  survivalFun μ y' ^ (d - j - 1) * f x' * f y') := by
            rw [mul_pow]; ring
          linarith
        · rw [orderStatPairDensity_of_gt (not_le.mp hx'y), zero_mul]
          exact mul_nonneg (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x' y')
            (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x y)
      · rw [orderStatPairDensity_of_gt (not_le.mp hxy'), mul_zero]
        exact mul_nonneg (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x' y')
          (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x y)
    · have hx'y : y < x' := lt_of_le_of_lt hy (not_le.mp hx'y')
      rw [orderStatPairDensity_of_gt hx'y, zero_mul]
      exact mul_nonneg (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x' y')
        (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x y)
  · have hx'y : y < x' := lt_of_lt_of_le (not_le.mp hxy) hx
    rw [orderStatPairDensity_of_gt hx'y, zero_mul]
    exact mul_nonneg (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x' y')
      (orderStatPairDensity_nonneg (d := d) (i := i) (j := j) μ hf x y)

/-- **Proposition 12 (`arXiv:2501.08939v1`, Section 4)**: for any distinct
$i, j \in \mathrm{Fin}\,d$, the order statistics $(X_{(i)}, X_{(j)})$ of an i.i.d. sample of
size $d$ with Lebesgue density $f$ are positively likelihood ratio dependent
($\mathrm{PLRD}(X_{(i)}, X_{(j)})$). -/
theorem orderStat_isPLRD {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {i j : Fin d} (hij : i ≠ j) :
    IsPLRD (fun ω ↦ TauCeti.orderStatistic i (fun k ↦ X k ω))
      (fun ω ↦ TauCeti.orderStatistic j (fun k ↦ X k ω)) P := by
  have h_lt : ∀ {a b : Fin d}, a < b →
      IsPLRD (fun ω ↦ TauCeti.orderStatistic a (fun k ↦ X k ω))
        (fun ω ↦ TauCeti.orderStatistic b (fun k ↦ X k ω)) P := by
    intro a b hab
    have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
      aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
    refine ⟨((TauCeti.measurable_orderStatistic a).prodMk
        (TauCeti.measurable_orderStatistic b)).comp_aemeasurable hX_meas,
      orderStatPairDensity d a b μ f,
      measurable_orderStatPairDensity μ hfm,
      orderStatPairDensity_nonneg μ hf_nn,
      orderStatPairDensity_isTotallyPositiveTwo hab b.isLt μ hf_nn,
      map_orderStatVec_pair_eq_withDensity hab b.isLt hfm hf_nn hμ hindep hlaw⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h_lt hlt
  · exact (h_lt hgt).symm

end OrderStatPLRD

/-! ### Upper-tail survival integral identity and Proposition 13 (CIS of order statistics) -/

section OrderStatCIS

/-- **Exact upper-tail integral of $S_\mu(t)^m f(t)$**: for a probability law $\mu$ with
nonnegative measurable Lebesgue density $f$, any $m \in \mathbb{N}$, and any $c \in \mathbb{R}$,
$\int_{[c, \infty)} (m + 1) S_\mu(t)^m f(t)\,dt = S_\mu(c)^{m + 1}$. -/
theorem setLIntegral_Ici_survivalFun_pow_mul_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (m : ℕ) (c : ℝ) :
    ∫⁻ t in Set.Ici c, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ t ^ m * f t) ∂volume =
      ENNReal.ofReal (survivalFun μ c ^ (m + 1)) := by
  let volPiM1 : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ volume
  let volPiM : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ volume
  let S₁ : Set (Fin (m + 1) → ℝ) :=
    {y : Fin (m + 1) → ℝ | (∀ k, y k ∈ Set.Ici c) ∧ Monotone y}
  let S₀ : ℝ → Set (Fin m → ℝ) := fun t ↦
    {y' : Fin m → ℝ | (∀ j, y' j ∈ Set.Ici t) ∧ Monotone y'}
  have hS₁m : MeasurableSet S₁ := by
    have heq : S₁ = (Set.univ.pi fun _ ↦ Set.Ici c) ∩ {y : Fin (m + 1) → ℝ | Monotone y} := by
      ext y; simp [S₁, Pi.le_def]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).inter
      (measurableSet_monotone_fin (m + 1))
  have hS₀_pair : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1} := by
    have heq : {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1} =
        {p : ℝ × (Fin m → ℝ) | c ≤ p.1} ∩
          ((⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | p.1 ≤ p.2 j}) ∩
            {p : ℝ × (Fin m → ℝ) | Monotone p.2}) := by
      ext ⟨t, y'⟩
      simp only [S₀, Set.mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
    rw [heq]
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_fst ((measurable_pi_apply j).comp measurable_snd)).inter
        ((measurableSet_monotone_fin m).preimage measurable_snd))
  have h_simplex1 :
      ENNReal.ofReal ((m + 1).factorial : ℝ) *
        ∫⁻ y in S₁, ∏ k : Fin (m + 1), ENNReal.ofReal (f (y k)) ∂volPiM1 =
        ENNReal.ofReal (survivalFun μ c ^ (m + 1)) := by
    dsimp only [S₁, volPiM1]
    rw [ENNReal.ofReal_natCast, lintegral_monotone_simplex measurableSet_Ici hfm.ennreal_ofReal,
      ← ofReal_survivalFun_eq_setLIntegral_Ici hμ c,
      ENNReal.ofReal_pow (survivalFun_nonneg μ c)]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volPiM1 (volume.prod volPiM) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ volume) 0
  have hpre : e.symm ⁻¹' S₁ = {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1} := by
    ext ⟨t, y'⟩
    simp only [mem_preimage, S₁, S₀, Set.mem_ofPred_eq, mem_Ici]
    have hsymm : e.symm (t, y') = Fin.cons t y' := by
      ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
    rw [hsymm]
    refine ⟨fun ⟨hc, hm⟩ ↦ ⟨hc 0, fun j ↦ hm (Fin.zero_le j.succ), fun a b hab ↦
        hm (Fin.succ_le_succ_iff.mpr hab)⟩,
      fun ⟨ht, hyc, hym⟩ ↦ ⟨fun k ↦ Fin.cases ht (fun j ↦ ht.trans (hyc j)) k, fun a b hab ↦ ?_⟩⟩
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa using hyc j
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_le.mpr (Fin.succ_pos i))
      | succ j => simpa using hym (Fin.succ_le_succ_iff.mp hab)
  have hf_prod : Measurable fun p : ℝ × (Fin m → ℝ) ↦
      ENNReal.ofReal (f p.1) * ∏ j : Fin m, ENNReal.ofReal (f (p.2 j)) :=
    (hfm.comp measurable_fst).ennreal_ofReal.mul
      (Finset.measurable_prod _ fun j _ ↦
        (hfm.comp ((measurable_pi_apply j).comp measurable_snd)).ennreal_ofReal)
  have h_fubini :
      ∫⁻ y in S₁, ∏ k : Fin (m + 1), ENNReal.ofReal (f (y k)) ∂volPiM1 =
        ∫⁻ t in Set.Ici c, ENNReal.ofReal (f t) *
          (∫⁻ y' in S₀ t, ∏ j : Fin m, ENNReal.ofReal (f (y' j)) ∂volPiM) ∂volume := by
    have hprod_meas : Measurable fun y : Fin (m + 1) → ℝ ↦
        ∏ k : Fin (m + 1), ENNReal.ofReal (f (y k)) :=
      Finset.measurable_prod _ fun k _ ↦ hfm.ennreal_ofReal.comp (measurable_pi_apply k)
    have hprod_eq : (fun x : ℝ × (Fin m → ℝ) ↦
        ∏ k : Fin (m + 1), ENNReal.ofReal (f (e.symm x k))) =
        fun p : ℝ × (Fin m → ℝ) ↦
          ENNReal.ofReal (f p.1) * ∏ j : Fin m, ENNReal.ofReal (f (p.2 j)) := by
      ext ⟨t, y'⟩
      have hsymm : e.symm (t, y') = Fin.cons t y' := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
      rw [hsymm, Fin.prod_univ_succ]
      simp
    rw [← hmp.symm.map_eq, setLIntegral_map hS₁m hprod_meas hmp.symm.measurable, hpre,
      hprod_eq, ← lintegral_indicator hS₀_pair,
      lintegral_prod _ (hf_prod.indicator hS₀_pair).aemeasurable,
      ← lintegral_indicator measurableSet_Ici]
    have hS₀_meas : ∀ t : ℝ, MeasurableSet (S₀ t) := by
      intro t
      have heq : S₀ t = (Set.univ.pi fun _ ↦ Set.Ici t) ∩ {y' : Fin m → ℝ | Monotone y'} := by
        ext y'; simp [S₀, Pi.le_def]
      rw [heq]
      exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).inter (measurableSet_monotone_fin m)
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ici c
    · have hprodM_meas : Measurable fun y' : Fin m → ℝ ↦
          ∏ j : Fin m, ENNReal.ofReal (f (y' j)) :=
        Finset.measurable_prod _ fun j _ ↦ hfm.ennreal_ofReal.comp (measurable_pi_apply j)
      rw [Set.indicator_of_mem ht, ← lintegral_const_mul _ hprodM_meas,
        ← lintegral_indicator (hS₀_meas t)]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy' : y' ∈ S₀ t
      · have hmem : (t, y') ∈ {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1} := ⟨ht, hy'⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy']
      · have hnmem : (t, y') ∉ {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1} :=
          fun h ↦ hy' h.2
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hy']
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ y' : Fin m → ℝ,
          {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1}.indicator
            (fun p ↦ ENNReal.ofReal (f p.1) * ∏ j : Fin m, ENNReal.ofReal (f (p.2 j)))
            (t, y') = 0 := by
        intro y'
        have hnmem : (t, y') ∉ {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ici c ∧ p.2 ∈ S₀ p.1} :=
          fun h ↦ ht h.1
        rw [Set.indicator_of_notMem hnmem]
      simp_rw [hzero, lintegral_zero]
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hS₀_meas : ∀ t : ℝ, MeasurableSet (S₀ t) := by
    intro t
    have heq : S₀ t = (Set.univ.pi fun _ ↦ Set.Ici t) ∩ {y' : Fin m → ℝ | Monotone y'} := by
      ext y'; simp [S₀, Pi.le_def]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).inter (measurableSet_monotone_fin m)
  have hS₀_ind_meas : Measurable fun p : ℝ × (Fin m → ℝ) ↦
      (S₀ p.1).indicator (fun y' ↦ ∏ j : Fin m, ENNReal.ofReal (f (y' j))) p.2 := by
    have hset : MeasurableSet
        ((⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | p.1 ≤ p.2 j}) ∩
          {p : ℝ × (Fin m → ℝ) | Monotone p.2}) :=
      (MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_fst ((measurable_pi_apply j).comp measurable_snd)).inter
        ((measurableSet_monotone_fin m).preimage measurable_snd)
    have hfn : Measurable fun p : ℝ × (Fin m → ℝ) ↦
        ∏ j : Fin m, ENNReal.ofReal (f (p.2 j)) :=
      Finset.measurable_prod _ fun j _ ↦
        hfm.ennreal_ofReal.comp ((measurable_pi_apply j).comp measurable_snd)
    convert hfn.indicator hset using 1
    ext ⟨t, y'⟩
    by_cases hy' : y' ∈ S₀ t
    · have hmem : (t, y') ∈ (⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | p.1 ≤ p.2 j}) ∩
          {p : ℝ × (Fin m → ℝ) | Monotone p.2} := by
        simpa [S₀] using hy'
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hmem]
    · have hnmem : (t, y') ∉ (⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | p.1 ≤ p.2 j}) ∩
          {p : ℝ × (Fin m → ℝ) | Monotone p.2} := by
        simpa [S₀] using hy'
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hnmem]
  have hS₀_lint_meas : Measurable fun t : ℝ ↦
      ∫⁻ y' in S₀ t, ∏ j : Fin m, ENNReal.ofReal (f (y' j)) ∂volPiM := by
    convert hS₀_ind_meas.lintegral_prod_right' (ν := volPiM) using 1
    ext t
    rw [lintegral_indicator (hS₀_meas t)]
  have h1_meas : Measurable fun t : ℝ ↦
      ENNReal.ofReal (f t) * ∫⁻ y' in S₀ t, ∏ j : Fin m, ENNReal.ofReal (f (y' j)) ∂volPiM :=
    hfm.ennreal_ofReal.mul hS₀_lint_meas
  have h2_meas : Measurable fun t : ℝ ↦
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ t ^ m * f t) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_survivalFun μ).pow_const m)).mul hfm)
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [← h_simplex1, h_fubini, ← lintegral_const_mul _ h2_meas, ← lintegral_const_mul _ h1_meas,
    ← lintegral_const_mul _ (h1_meas.const_mul _)]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  have hinner :
      ENNReal.ofReal (m.factorial : ℝ) *
        ∫⁻ y' in S₀ t, ∏ j : Fin m, ENNReal.ofReal (f (y' j)) ∂volPiM =
        ENNReal.ofReal (survivalFun μ t ^ m) := by
    dsimp only [S₀, volPiM]
    rw [ENNReal.ofReal_natCast, lintegral_monotone_simplex measurableSet_Ici hfm.ennreal_ofReal,
      ← ofReal_survivalFun_eq_setLIntegral_Ici hμ t,
      ENNReal.ofReal_pow (survivalFun_nonneg μ t)]
  have hfact : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hrhs :
      ENNReal.ofReal (m.factorial : ℝ) *
        (ENNReal.ofReal ((m + 1).factorial : ℝ) *
          (ENNReal.ofReal (f t) * ∫⁻ y' in S₀ t, ∏ j : Fin m, ENNReal.ofReal (f (y' j)) ∂volPiM)) =
      ENNReal.ofReal (m.factorial : ℝ) *
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ t ^ m * f t) := by
    rw [hfact, ENNReal.ofReal_mul hm_pos.le]
    calc _ = ENNReal.ofReal (m.factorial : ℝ) * (ENNReal.ofReal ((m + 1 : ℕ) : ℝ) *
              (ENNReal.ofReal (f t) * (ENNReal.ofReal (m.factorial : ℝ) *
                ∫⁻ y' in S₀ t, ∏ j : Fin m, ENNReal.ofReal (f (y' j)) ∂volPiM))) := by ring
      _ = ENNReal.ofReal (m.factorial : ℝ) * (ENNReal.ofReal ((m + 1 : ℕ) : ℝ) *
            (ENNReal.ofReal (f t) * ENNReal.ofReal (survivalFun μ t ^ m))) := by rw [hinner]
      _ = ENNReal.ofReal (m.factorial : ℝ) *
            ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ t ^ m * f t) := by
          rw [← ENNReal.ofReal_mul (hf_nn t), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 2; ring
  exact hrhs.symm

/-- **Proposition 13 (`arXiv:2501.08939v1`, Section 4)**: the order statistics
$X_{(0)}, X_{(1)}, \dots, X_{(d-1)}$ of an i.i.d. sample of size $d$ from a distribution $\mu$
with Lebesgue density $f$ are always conditionally increasing in sequence ($\mathrm{CIS}$). -/
theorem orderStatVec_isCondIncInSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P) :
    IsCondIncInSeq (fun k ω ↦ orderStatVec X ω k) P := by
  intro i hi
  let r : ℕ := i
  have hr0 : 0 < r := hi
  have hrd : r < d := i.isLt
  let m : ℕ := d - r - 1
  have hdm : d - r = m + 1 := by dsimp [m]; omega
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩
  let condDens : (Fin r → ℝ) → ℝ → ℝ := fun z t ↦
    if z lastIdx ≤ t then
      ((m + 1 : ℕ) : ℝ) * (survivalFun μ t / survivalFun μ (z lastIdx)) ^ m *
        (f t / survivalFun μ (z lastIdx))
    else 0
  have hcondDens_nn : ∀ z t, 0 ≤ condDens z t := by
    intro z t; dsimp [condDens]; split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (div_nonneg (survivalFun_nonneg μ t) (survivalFun_nonneg μ _)) _))
        (div_nonneg (hf_nn t) (survivalFun_nonneg μ _))
    · exact le_rfl
  have hcondDens_meas : Measurable fun p : (Fin r → ℝ) × ℝ ↦ condDens p.1 p.2 := by
    unfold condDens
    refine Measurable.ite
      (measurableSet_le ((measurable_pi_apply lastIdx).comp measurable_fst) measurable_snd)
      ?_ measurable_const
    exact ((measurable_const.mul
      ((((measurable_survivalFun μ).comp measurable_snd).div
        ((measurable_survivalFun μ).comp
          ((measurable_pi_apply lastIdx).comp measurable_fst))).pow_const m)).mul
      ((hfm.comp measurable_snd).div
        ((measurable_survivalFun μ).comp
          ((measurable_pi_apply lastIdx).comp measurable_fst))))
  let κFun : (Fin r → ℝ) → Measure ℝ := fun z ↦
    if 0 < survivalFun μ (z lastIdx) then
      volume.withDensity fun t ↦ ENNReal.ofReal (condDens z t)
    else
      Measure.dirac (z lastIdx)
  have hκ_meas : Measurable κFun := by
    refine Measurable.ite
      ((measurableSet_Ioi).preimage ((measurable_survivalFun μ).comp (measurable_pi_apply lastIdx)))
      ?_ (Measure.measurable_dirac.comp (measurable_pi_apply lastIdx))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun z : Fin r → ℝ ↦
        (volume.withDensity fun t ↦ ENNReal.ofReal (condDens z t)) S) =
        fun z : Fin r → ℝ ↦
          ∫⁻ t, S.indicator (fun t ↦ ENNReal.ofReal (condDens z t)) t ∂volume := by
      ext z; rw [withDensity_apply _ hS, lintegral_indicator hS]
    rw [heq]
    exact ((ENNReal.measurable_ofReal.comp hcondDens_meas).indicator
      (hS.preimage measurable_snd)).lintegral_prod_right'
  let κ : Kernel (Fin r → ℝ) ℝ := ⟨κFun, hκ_meas⟩
  have h_tail_lintegral : ∀ (z : Fin r → ℝ) (t : ℝ),
      0 < survivalFun μ (z lastIdx) →
      ∫⁻ s in Set.Ici (max (z lastIdx) t), ENNReal.ofReal (condDens z s) ∂volume =
        ENNReal.ofReal
          ((survivalFun μ (max (z lastIdx) t) / survivalFun μ (z lastIdx)) ^ (m + 1)) := by
    intro z t hc
    let c := z lastIdx
    let u := max c t
    have hcu : c ≤ u := le_max_left c t
    have hpow_pos : 0 < survivalFun μ c ^ (m + 1) := pow_pos hc (m + 1)
    have hrewrite : ∀ s ∈ Set.Ici u,
        ENNReal.ofReal (condDens z s) =
          (ENNReal.ofReal (survivalFun μ c ^ (m + 1)))⁻¹ *
            ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ s ^ m * f s) := by
      intro s hs
      have hcs : c ≤ s := hcu.trans hs
      dsimp [condDens, c] at hcs ⊢
      rw [ite_eq_left hcs]
      have hdiv_eq :
          ((m + 1 : ℕ) : ℝ) * (survivalFun μ s / survivalFun μ (z lastIdx)) ^ m *
            (f s / survivalFun μ (z lastIdx)) =
          (((m + 1 : ℕ) : ℝ) * survivalFun μ s ^ m * f s) /
            survivalFun μ (z lastIdx) ^ (m + 1) := by
        rw [div_pow, pow_succ]; field_simp [hc.ne']
      rw [hdiv_eq, ENNReal.ofReal_div_of_pos hpow_pos, div_eq_mul_inv, mul_comm]
    have htail_meas : Measurable fun s : ℝ ↦
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ s ^ m * f s) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((measurable_survivalFun μ).pow_const m)).mul hfm)
    rw [setLIntegral_congr_fun measurableSet_Ici hrewrite,
      lintegral_const_mul _ htail_meas,
      setLIntegral_Ici_survivalFun_pow_mul_density hfm hf_nn hμ m u,
      mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpow_pos, div_pow]
  have hmarkov : IsMarkovKernel κ := by
    refine ⟨fun z ↦ ?_⟩
    dsimp [κ, κFun]
    split_ifs with hc
    · refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hsupp : ∫⁻ s, ENNReal.ofReal (condDens z s) ∂volume =
          ∫⁻ s in Set.Ici (z lastIdx), ENNReal.ofReal (condDens z s) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Set.Ici (z lastIdx)
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs]
          simp only [Set.mem_Ici] at hs
          simp [condDens, hs]
      have hmax : max (z lastIdx) (z lastIdx) = z lastIdx := max_self _
      rw [hsupp, ← hmax, h_tail_lintegral z (z lastIdx) hc, hmax, div_self hc.ne', one_pow,
        ENNReal.ofReal_one]
    · infer_instance
  let prefixX : Ω → Fin r → ℝ := fun ω (j : Fin r) ↦
    orderStatVec X ω ⟨j, lt_trans j.isLt i.isLt⟩
  have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hprefix_meas : AEMeasurable prefixX P :=
    aemeasurable_pi_iff.mpr fun j ↦
      (TauCeti.measurable_orderStatistic _).comp_aemeasurable hX_meas
  have hXi_meas : AEMeasurable (fun ω ↦ orderStatVec X ω i) P :=
    (TauCeti.measurable_orderStatistic i).comp_aemeasurable hX_meas
  have hcond : HasCondDistrib (fun ω ↦ orderStatVec X ω i) prefixX κ P := by
    refine ⟨hprefix_meas.prodMk hXi_meas, ?_⟩
    let volPiR : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ volume
    let volPiR1 : Measure (Fin (r + 1) → ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ volume
    have hlaw_r : P.map prefixX =
        volPiR.withDensity fun z ↦ ENNReal.ofReal (orderStatInitDensity d r μ f z) :=
      map_orderStatVec_init_eq_withDensity hr0 hrd.le hfm hf_nn hμ hindep hlaw
    have hlaw_r1 : P.map (fun ω (k : Fin (r + 1)) ↦
        TauCeti.orderStatistic
          ⟨k, Nat.succ_le_of_lt (lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hrd))⟩
          (fun l ↦ X l ω)) =
        volPiR1.withDensity fun w ↦ ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f w) :=
      map_orderStatVec_init_eq_withDensity (Nat.succ_pos r) (Nat.succ_le_of_lt hrd)
        hfm hf_nn hμ hindep hlaw
    let eR : (Fin (r + 1) → ℝ) ≃ᵐ ℝ × (Fin r → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)
    let snocEquiv : (Fin r → ℝ) × ℝ ≃ᵐ (Fin (r + 1) → ℝ) :=
      MeasurableEquiv.prodComm.trans eR.symm
    have hmp_snoc : MeasurePreserving snocEquiv (volPiR.prod volume) volPiR1 := by
      dsimp only [volPiR, volPiR1, snocEquiv, eR]
      exact (Measure.measurePreserving_swap).trans
        (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ volume) (Fin.last r)).symm
    have hsnoc_val : ∀ (z : Fin r → ℝ) (t : ℝ), snocEquiv (z, t) = Fin.snoc z t := by
      intro z t; ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [snocEquiv, eR]; rfl
      · intro j; simp [snocEquiv, eR]; rfl
    have hlaw_pair : P.map (fun ω ↦ (prefixX ω, orderStatVec X ω i)) =
        (volPiR.prod volume).withDensity fun p : (Fin r → ℝ) × ℝ ↦
          ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (Fin.snoc p.1 p.2)) := by
      have hcomp : (fun ω ↦ (prefixX ω, orderStatVec X ω i)) =
          snocEquiv.symm ∘ (fun ω (k : Fin (r + 1)) ↦
            TauCeti.orderStatistic
              ⟨k, Nat.succ_le_of_lt (lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hrd))⟩
              (fun l ↦ X l ω)) := by
        funext ω
        apply snocEquiv.injective
        simp only [Function.comp_apply, snocEquiv.apply_symm_apply, hsnoc_val]
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp only [Fin.snoc_last, orderStatVec_apply]; congr 1
        · intro j; simp only [Fin.snoc_castSucc, prefixX, orderStatVec_apply]; congr 1
      have hinit_meas : Measurable fun w : Fin (r + 1) → ℝ ↦
          ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f w) :=
        (measurable_orderStatInitDensity μ hfm).ennreal_ofReal
      have h_r1_meas : AEMeasurable (fun ω (k : Fin (r + 1)) ↦
          TauCeti.orderStatistic
            ⟨k, Nat.succ_le_of_lt (lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hrd))⟩
            (fun l ↦ X l ω)) P :=
        aemeasurable_pi_iff.mpr fun k ↦
          (TauCeti.measurable_orderStatistic _).comp_aemeasurable hX_meas
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable snocEquiv.symm.measurable.aemeasurable
        h_r1_meas, hlaw_r1]
      ext S hS
      rw [Measure.map_apply snocEquiv.symm.measurable hS,
        withDensity_apply _ (snocEquiv.symm.measurable hS), withDensity_apply _ hS,
        ← hmp_snoc.map_eq, setLIntegral_map (snocEquiv.symm.measurable hS)
          hinit_meas snocEquiv.measurable]
      have hpre' : snocEquiv ⁻¹' (snocEquiv.symm ⁻¹' S) = S := by
        ext p; simp
      rw [hpre']
      refine setLIntegral_congr_fun hS fun p _ ↦ ?_
      rw [hsnoc_val p.1 p.2]
    have hfin_pair : IsFiniteMeasure ((volPiR.prod volume).withDensity fun p : (Fin r → ℝ) × ℝ ↦
        ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (Fin.snoc p.1 p.2))) :=
      hlaw_pair ▸ Measure.isFiniteMeasure_map _ _
    have hsnoc_eq : (fun p : (Fin r → ℝ) × ℝ ↦ Fin.snoc p.1 p.2) = ⇑snocEquiv := by
      funext p
      exact (hsnoc_val p.1 p.2).symm
    have hmeas_snoc : Measurable fun p : (Fin r → ℝ) × ℝ ↦
        ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (Fin.snoc p.1 p.2)) := by
      have h1 : Measurable fun p : (Fin r → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (r + 1) → ℝ) := by
        rw [hsnoc_eq]; exact snocEquiv.measurable
      exact ((measurable_orderStatInitDensity μ hfm).comp h1).ennreal_ofReal
    rw [hlaw_r, hlaw_pair]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_orderStatInitDensity μ hfm).ennreal_ofReal
        (Kernel.measurable_coe κ hB) hA,
      ← lintegral_indicator (hA.prod hB),
      lintegral_prod _ (hmeas_snoc.indicator (hA.prod hB)).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA]
      dsimp [κ, κFun]
      split_ifs with hc
      · have hcd_z : Measurable fun t : ℝ ↦ ENNReal.ofReal (condDens z t) :=
          (ENNReal.measurable_ofReal.comp hcondDens_meas).comp
            (measurable_const.prodMk measurable_id)
        rw [withDensity_apply _ hB, ← lintegral_const_mul _ hcd_z, ← lintegral_indicator hB]
        refine lintegral_congr fun t ↦ ?_
        by_cases htB : t ∈ B
        · have hmem : (z, t) ∈ A ×ˢ B := ⟨hzA, htB⟩
          rw [Set.indicator_of_mem htB, Set.indicator_of_mem hmem,
            ← ENNReal.ofReal_mul (orderStatInitDensity_nonneg μ hf_nn z)]
          congr 1
          by_cases hmz : Monotone z
          · by_cases hzt : z lastIdx ≤ t
            · have hm_snoc : Monotone (Fin.snoc z t : Fin (r + 1) → ℝ) := by
                intro a b
                refine Fin.lastCases ?_ ?_ a
                · refine Fin.lastCases ?_ ?_ b
                  · intro _; exact le_rfl
                  · intro j h0; exact absurd h0 (not_le.mpr (Fin.castSucc_lt_last j))
                · intro j
                  refine Fin.lastCases ?_ ?_ b
                  · intro _
                    simp only [Fin.snoc_castSucc, Fin.snoc_last]
                    exact (hmz (Fin.le_iff_val_le_val.mpr (by dsimp [lastIdx]; omega))).trans hzt
                  · intro j₂ hij'
                    simp only [Fin.snoc_castSucc]
                    exact hmz (Fin.castSucc_le_castSucc_iff.mp hij')
              rw [orderStatInitDensity_of_monotone hr0 hrd.le hmz,
                orderStatInitDensity_of_monotone (Nat.succ_pos r) (Nat.succ_le_of_lt hrd) hm_snoc]
              dsimp [condDens]
              rw [ite_eq_left hzt, Fin.prod_univ_succAbove _ (Fin.last r)]
              simp only [Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc]
              have hd_sub : d - (r + 1) = m := by dsimp [m]; omega
              have hfact_div :
                  ((d.factorial / (d - r).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
                  ((d.factorial / (d - (r + 1)).factorial : ℕ) : ℝ) := by
                have hdvd1 : (d - r).factorial ∣ d.factorial :=
                  Nat.factorial_dvd_factorial (Nat.sub_le d r)
                have hdvd2 : (d - (r + 1)).factorial ∣ d.factorial :=
                  Nat.factorial_dvd_factorial (Nat.sub_le d (r + 1))
                rw [Nat.cast_div hdvd1 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
                  Nat.cast_div hdvd2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
                  hdm, hd_sub, Nat.factorial_succ, Nat.cast_mul]
                field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
                  (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
              have hlast_snoc :
                  (Fin.snoc z t : Fin (r + 1) → ℝ) ⟨r, Nat.lt_succ_self r⟩ = t :=
                @Fin.snoc_last r (fun _ ↦ ℝ) t z
              rw [hlast_snoc, hdm, hd_sub, div_pow]
              symm
              calc ((d.factorial / (m + 1).factorial : ℕ) : ℝ) *
                    survivalFun μ (z lastIdx) ^ (m + 1) * (∏ k : Fin r, f (z k)) *
                    (((m + 1 : ℕ) : ℝ) * (survivalFun μ t ^ m / survivalFun μ (z lastIdx) ^ m) *
                      (f t / survivalFun μ (z lastIdx)))
                  = (((d.factorial / (m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
                      survivalFun μ t ^ m * (f t * ∏ k : Fin r, f (z k)) := by
                    rw [pow_succ]
                    field_simp [hc.ne']
                _ = ((d.factorial / m.factorial : ℕ) : ℝ) *
                      survivalFun μ t ^ m * (f t * ∏ k : Fin r, f (z k)) := by
                    have hfact_div' :
                        ((d.factorial / (m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
                        ((d.factorial / m.factorial : ℕ) : ℝ) := by
                      rw [hdm, hd_sub] at hfact_div; exact hfact_div
                    rw [hfact_div']
            · have hnm_snoc : ¬ Monotone (Fin.snoc z t : Fin (r + 1) → ℝ) := by
                intro hm
                have hle := hm (Fin.castSucc_lt_last lastIdx).le
                simp only [Fin.snoc_castSucc, Fin.snoc_last] at hle
                exact hzt hle
              dsimp [condDens]
              rw [ite_eq_right hzt, mul_zero, orderStatInitDensity_of_not_monotone hnm_snoc]
          · have hnm_snoc : ¬ Monotone (Fin.snoc z t : Fin (r + 1) → ℝ) := by
              intro hm; exact hmz fun a b hab ↦ by
                simpa using hm (Fin.castSucc_le_castSucc_iff.mpr hab)
            rw [orderStatInitDensity_of_not_monotone hmz, zero_mul,
              orderStatInitDensity_of_not_monotone hnm_snoc]
        · have hnmem : (z, t) ∉ A ×ˢ B := fun h ↦ htB h.2
          rw [Set.indicator_of_notMem htB, Set.indicator_of_notMem hnmem]
      · have hsurv0 : survivalFun μ (z lastIdx) = 0 :=
          le_antisymm (not_lt.mp hc) (survivalFun_nonneg μ _)
        have hinit0 : orderStatInitDensity d r μ f z = 0 := by
          rw [orderStatInitDensity_def]
          split_ifs
          · rw [hdm, hsurv0, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul]
          · rfl
          · rfl
        rw [hinit0, ENNReal.ofReal_zero, zero_mul]
        have hslice_meas : Measurable fun y : ℝ ↦
            (A ×ˢ B).indicator
              (fun p ↦ ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (Fin.snoc p.1 p.2)))
              (z, y) :=
          (hmeas_snoc.indicator (hA.prod hB)).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_eq_zero_iff hslice_meas]
        have h_ae_lt : ∀ᵐ t ∂volume, t < z lastIdx ∨ f t = 0 := by
          have hIci0 : ∫⁻ t in Set.Ici (z lastIdx), ENNReal.ofReal (f t) ∂volume = 0 := by
            rw [← ofReal_survivalFun_eq_setLIntegral_Ici hμ (z lastIdx), hsurv0,
              ENNReal.ofReal_zero]
          have hae0 := (setLIntegral_eq_zero_iff measurableSet_Ici hfm.ennreal_ofReal).mp hIci0
          filter_upwards [hae0] with t ht
          by_cases hlt : t < z lastIdx
          · exact Or.inl hlt
          · right
            have h0 := ht (not_lt.mp hlt)
            exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm h0.le zero_le)) (hf_nn t)
        filter_upwards [h_ae_lt] with t ht
        change _ = (0 : ℝ≥0∞)
        by_cases htB : t ∈ B
        · have hmem : (z, t) ∈ A ×ˢ B := ⟨hzA, htB⟩
          rw [Set.indicator_of_mem hmem]
          rcases ht with hlt | hft0
          · have hnm_snoc : ¬ Monotone (Fin.snoc z t : Fin (r + 1) → ℝ) := by
              intro hm
              have hle := hm (Fin.castSucc_lt_last lastIdx).le
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hle
              linarith
            rw [orderStatInitDensity_of_not_monotone hnm_snoc, ENNReal.ofReal_zero]
          · by_cases hm_snoc : Monotone (Fin.snoc z t)
            · rw [orderStatInitDensity_of_monotone (Nat.succ_pos r) (Nat.succ_le_of_lt hrd) hm_snoc,
                Fin.prod_univ_succAbove _ (Fin.last r)]
              simp [hft0]
            · rw [orderStatInitDensity_of_not_monotone hm_snoc, ENNReal.ofReal_zero]
        · have hnmem : (z, t) ∉ A ×ˢ B := fun h ↦ htB h.2
          rw [Set.indicator_of_notMem hnmem]
    · rw [Set.indicator_of_notMem hzA]
      have hzero : ∀ t : ℝ,
          (A ×ˢ B).indicator
            (fun p ↦ ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (Fin.snoc p.1 p.2)))
            (z, t) = 0 := by
        intro t
        have hnmem : (z, t) ∉ A ×ˢ B := fun h ↦ hzA h.1
        rw [Set.indicator_of_notMem hnmem]
      simp_rw [hzero, lintegral_zero]
  have h_eval : ∀ (z : Fin r → ℝ) (t : ℝ),
      (κ z).real (Set.Ioi t) =
        if t < z lastIdx then 1
        else if 0 < survivalFun μ (z lastIdx) then
          (survivalFun μ t / survivalFun μ (z lastIdx)) ^ (m + 1)
        else 0 := by
    intro z t
    dsimp [κ, κFun]
    split_ifs with hc htc htc
    · rw [measureReal_def, withDensity_apply _ measurableSet_Ioi]
      have hsub : ∫⁻ s in Set.Ioi t, ENNReal.ofReal (condDens z s) ∂volume =
          ∫⁻ s in Set.Ici (z lastIdx), ENNReal.ofReal (condDens z s) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun s ↦ ?_
        by_cases hcs : z lastIdx ≤ s
        · have hts : t < s := htc.trans_le hcs
          rw [Set.indicator_of_mem hts, Set.indicator_of_mem hcs]
        · conv_rhs => rw [Set.indicator_of_notMem hcs]
          simp [condDens, hcs]
      have hmax : max (z lastIdx) (z lastIdx) = z lastIdx := max_self _
      rw [hsub, ← hmax, h_tail_lintegral z (z lastIdx) hc, hmax, div_self hc.ne', one_pow,
        ENNReal.ofReal_one, ENNReal.toReal_one]
    · rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
        setLIntegral_congr Ioi_ae_eq_Ici]
      have hct : z lastIdx ≤ t := not_lt.mp htc
      have hsub : ∫⁻ s in Set.Ici t, ENNReal.ofReal (condDens z s) ∂volume =
          ∫⁻ s in Set.Ici (max (z lastIdx) t), ENNReal.ofReal (condDens z s) ∂volume := by
        rw [max_eq_right hct]
      rw [hsub, h_tail_lintegral z t hc, max_eq_right hct,
        ENNReal.toReal_ofReal (pow_nonneg (div_nonneg (survivalFun_nonneg μ t) hc.le) _)]
    · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_mem htc, Pi.one_apply, ENNReal.toReal_one]
    · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem htc, ENNReal.toReal_zero]
  refine ⟨κ, hmarkov, hcond, fun t z z' hzz' ↦ ?_⟩
  dsimp only
  rw [h_eval z t, h_eval z' t]
  have hcc' : z lastIdx ≤ z' lastIdx := hzz' lastIdx
  by_cases h1 : t < z lastIdx
  · have h2 : t < z' lastIdx := h1.trans_le hcc'
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t < z' lastIdx
    · simp only [h2, ↓reduceIte]
      split_ifs with hc
      · exact pow_le_one₀ (div_nonneg (survivalFun_nonneg μ t) hc.le)
          (div_le_one_of_le₀ (antitone_survivalFun μ (not_lt.mp h1)) hc.le)
      · exact zero_le_one
    · simp only [h2, ↓reduceIte]
      split_ifs with hc hc' hc'
      · exact pow_le_pow_left₀ (div_nonneg (survivalFun_nonneg μ t) hc.le)
          (div_le_div_of_nonneg_left (survivalFun_nonneg μ t) hc' (antitone_survivalFun μ hcc')) _
      · have hsurv0' : survivalFun μ (z' lastIdx) = 0 :=
          le_antisymm (not_lt.mp hc') (survivalFun_nonneg μ _)
        have ht0 : survivalFun μ t = 0 :=
          le_antisymm ((antitone_survivalFun μ (not_lt.mp h2)).trans hsurv0'.le)
            (survivalFun_nonneg μ t)
        rw [ht0, zero_div, zero_pow (Nat.succ_ne_zero m)]
      · exact pow_nonneg (div_nonneg (survivalFun_nonneg μ t) hc'.le) _
      · exact le_rfl

private theorem witness_orderStat_expMeasure :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure 1
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k ω ↦ ω k
    IsPLRD (fun ω ↦ TauCeti.orderStatistic 0 (fun k ↦ X k ω))
        (fun ω ↦ TauCeti.orderStatistic 1 (fun k ↦ X k ω)) P ∧
      IsCondIncInSeq (fun k ω ↦ orderStatVec X ω k) P := by
  have hprob_exp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hμ : expMeasure 1 = volume.withDensity fun t ↦ ENNReal.ofReal (exponentialPDFReal 1 t) :=
    rfl
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure 1
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k ω ↦ ω k
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  exact ⟨orderStat_isPLRD (measurable_exponentialPDFReal 1)
      (exponentialPDFReal_nonneg one_pos) hμ hindep hlaw (i := 0) (j := 1) (by decide),
    orderStatVec_isCondIncInSeq (measurable_exponentialPDFReal 1)
      (exponentialPDFReal_nonneg one_pos) hμ hindep hlaw⟩

end OrderStatCIS

end Papers.arxiv_2501_08939
