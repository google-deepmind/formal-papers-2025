module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2501_11860.RenewalCoupling
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Genie-Aided ML Estimator and Coin-Flip Fubini Representation of the MSE

This module formalizes the Genie-Aided Maximum Likelihood (ML) despeckling estimator, its
pathwise MSE decomposition over constant runs, stationary marginals and second moments of the
first-order Markov piecewise-constant source, the exact Fubini / Bernoulli coin-flip
representation of the Genie-Aided ML MSE, a canonical coupled process witness under standard Lean
axioms, and the support-constrained MSE upper bound in *Bayesian Despeckling of Structured
Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.runIndices`, `genieMLEstimator`, `runIndices_eq_segInterval`,
  `genieMLEstimator_eq_of_runDecomposition`, `genieML_pathMSE_eq`.
* `Papers.arxiv_2501_11860.hasLaw_stationary_marginal`, `integral_sq_stationary_marginal`,
  `integral_sq_bounds_of_supp`, `genieML_mse_eq_bernoulli`.
* `Papers.arxiv_2501_11860.exists_canonicalMarkovSpeckleProcess`,
  `constrained_estimator_mse_le`.

## Source correspondence

* Section 3.2, Theorem 1 (`main.tex:346-365`) & Section 4
  (Eq. (16)–Eq. (22), `main.tex:577-658`).
* Section 5.2 (`main.tex:926-929`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Genie-Aided ML estimator and pathwise MSE decomposition -/

/-- The contiguous constant run of indices in `Fin n` containing `i` for `x : Fin n → ℝ`. -/
@[expose] noncomputable def runIndices {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n ↦ ∀ m : Fin n, min i l ≤ m → m ≤ max i l → x m = x i

/-- Definitional unfolding of `runIndices`. -/
theorem runIndices_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : runIndices x i =
    Finset.univ.filter fun l : Fin n ↦ ∀ m : Fin n, min i l ≤ m → m ≤ max i l → x m = x i := rfl

/-- Membership characterization for `runIndices`. -/
theorem mem_runIndices {n : ℕ} (x : Fin n → ℝ) (i l : Fin n) :
    l ∈ runIndices x i ↔ ∀ m : Fin n, min i l ≤ m → m ≤ max i l → x m = x i := by
  simp [runIndices_def]

/-- Every index belongs to its own contiguous constant run `runIndices x i`. -/
theorem self_mem_runIndices {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : i ∈ runIndices x i := by
  rw [mem_runIndices]; intro m hm1 hm2
  rw [min_self] at hm1; rw [max_self] at hm2; rw [le_antisymm hm2 hm1]

/-- Positive cardinality of `runIndices x i`. -/
theorem card_runIndices_pos {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : 0 < (runIndices x i).card :=
  Finset.card_pos.mpr ⟨i, self_mem_runIndices x i⟩

/-- Genie-Aided Maximum Likelihood despeckler: estimates `x_i` by the root-mean-square of `y`
over the contiguous constant run `runIndices x i` containing `i`. -/
@[expose] noncomputable def genieMLEstimator {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  √((∑ l ∈ runIndices x i, y l ^ 2) / ((runIndices x i).card : ℝ))

/-- Definitional unfolding of `genieMLEstimator`. -/
theorem genieMLEstimator_def {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) : genieMLEstimator x y i =
    √((∑ l ∈ runIndices x i, y l ^ 2) / ((runIndices x i).card : ℝ)) := rfl

private theorem segStart_succ_eq_add {k : ℕ} (lens : Fin (k + 1) → ℕ) (j₀ : Fin k) :
    segStart lens j₀.succ = segStart lens j₀.castSucc + lens j₀.castSucc := by
  rw [segStart_def, segStart_def]
  have hpt : ∀ r : Fin (k + 1), (if r < j₀.succ then lens r else 0) =
      (if r < j₀.castSucc then lens r else 0) + (if r = j₀.castSucc then lens r else 0) := by
    intro r
    have hlt_iff : r < j₀.succ ↔ r ≤ j₀.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    rcases lt_trichotomy r j₀.castSucc with h | rfl | h
    · simp [hlt_iff.mpr h.le, h, h.ne]
    · simp [hlt_iff.mpr le_rfl]
    · simp [hlt_iff, not_le_of_gt h, h.not_gt, h.ne']
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀.castSucc lens]; simp

/-- For a piecewise-constant sequence with distinct adjacent segment values, `runIndices x i`
coincides with the segment `segInterval n lens j` containing `i`. -/
theorem runIndices_eq_segInterval {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ lens j) (hsum : ∑ j : Fin (k + 1), lens j = n)
    (vals : Fin (k + 1) → ℝ) (hadj : ∀ j : Fin k, vals j.castSucc ≠ vals j.succ)
    {j : Fin (k + 1)} {i : Fin n} (hi : i ∈ segInterval n lens j) :
    runIndices (piecewiseConstSeq lens vals) i = segInterval n lens j := by
  have hi_bounds := (mem_segInterval lens j i).mp hi
  ext l; rw [mem_runIndices, mem_segInterval]
  refine ⟨fun hl ↦ ?_, fun hl m hm1 hm2 ↦ ?_⟩
  · let j' : Fin (k + 1) := segIndex lens l.1
    have hj' := (segIndex_eq_iff lens l.1 (hsum ▸ l.2) j').mp rfl
    rcases lt_trichotomy j' j with hlt | heq | hgt
    · have hj_pos : 1 ≤ j.1 := Nat.lt_of_le_of_lt (Nat.zero_le j'.1) hlt
      let j₀ : Fin k := ⟨j.1 - 1, by omega⟩
      have hj_eq : j = j₀.succ := by ext; dsimp [j₀]; omega
      have hstart_succ : segStart lens j = segStart lens j₀.castSucc + lens j₀.castSucc := by
        rw [hj_eq, segStart_succ_eq_add]
      have hle_start := segStart_add_le_segStart_of_lt lens hlt
      have hlen0 : 1 ≤ lens j₀.castSucc := hlen j₀.castSucc
      let m₀ : Fin n := ⟨segStart lens j - 1, by omega⟩
      have hm₀_mem : m₀ ∈ segInterval n lens j₀.castSucc :=
        (mem_segInterval _ _ _).mpr (by dsimp only [m₀]; omega)
      have heq_val := hl m₀ (min_le_iff.mpr (Or.inr (Fin.mk_le_mk.mpr (by omega))))
        (le_max_iff.mpr (Or.inl (Fin.mk_le_mk.mpr (by omega))))
      rw [piecewiseConstSeq_apply_mem lens hsum vals hm₀_mem,
        piecewiseConstSeq_apply_mem lens hsum vals hi, hj_eq] at heq_val
      exact False.elim (hadj j₀ heq_val)
    · rwa [heq] at hj'
    · let j₀ : Fin k := ⟨j.1, Nat.lt_of_lt_of_le hgt (Nat.lt_succ_iff.mp j'.2)⟩
      have hj_eq : j = j₀.castSucc := by ext; rfl
      have hstart_succ : segStart lens j₀.succ = segStart lens j + lens j := by
        rw [hj_eq, segStart_succ_eq_add]
      have hle_j' := segStart_add_le_segStart_of_lt lens hgt
      have hlen1 : 1 ≤ lens j₀.succ := hlen j₀.succ
      let m₀ : Fin n := ⟨segStart lens j + lens j, by have := l.2; omega⟩
      have hm₀_mem : m₀ ∈ segInterval n lens j₀.succ :=
        (mem_segInterval _ _ _).mpr (by dsimp only [m₀]; omega)
      have heq_val := hl m₀ (min_le_iff.mpr (Or.inl (Fin.mk_le_mk.mpr (by omega))))
        (le_max_iff.mpr (Or.inr (Fin.mk_le_mk.mpr (by omega))))
      rw [piecewiseConstSeq_apply_mem lens hsum vals hm₀_mem,
        piecewiseConstSeq_apply_mem lens hsum vals hi, hj_eq] at heq_val
      exact False.elim (hadj j₀ heq_val.symm)
  · have hm1' : min i.1 l.1 ≤ m.1 := min_le_iff.mpr (min_le_iff.mp hm1)
    have hm2' : m.1 ≤ max i.1 l.1 := le_max_iff.mpr (le_max_iff.mp hm2)
    rw [piecewiseConstSeq_apply_mem lens hsum vals ((mem_segInterval lens j m).mpr (by omega)),
      piecewiseConstSeq_apply_mem lens hsum vals hi]

/-- On segment `j` of a piecewise-constant sequence with distinct adjacent values, the
Genie-Aided ML estimator equals `√((1 / lens j) ∑_{l ∈ segInterval n lens j} y_l^2)`. -/
theorem genieMLEstimator_eq_of_runDecomposition {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ lens j) (hsum : ∑ j : Fin (k + 1), lens j = n)
    (vals : Fin (k + 1) → ℝ) (hadj : ∀ j : Fin k, vals j.castSucc ≠ vals j.succ)
    (y : Fin n → ℝ) {j : Fin (k + 1)} {i : Fin n} (hi : i ∈ segInterval n lens j) :
    genieMLEstimator (piecewiseConstSeq lens vals) y i =
      √((∑ l ∈ segInterval n lens j, y l ^ 2) / (lens j : ℝ)) := by
  rw [genieMLEstimator_def, runIndices_eq_segInterval lens hlen hsum vals hadj hi,
    card_segInterval lens hsum j]

/-- Exact pathwise MSE decomposition for the Genie-Aided ML estimator on a nonnegative
piecewise-constant signal `x = piecewiseConstSeq lens vals` under multiplicative noise
`y_i = x_i * w_i`. -/
theorem genieML_pathMSE_eq {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ lens j) (hsum : ∑ j : Fin (k + 1), lens j = n)
    (vals : Fin (k + 1) → ℝ) (hpos : ∀ j, 0 ≤ vals j)
    (hadj : ∀ j : Fin k, vals j.castSucc ≠ vals j.succ) (w : Fin n → ℝ) :
    let x := piecewiseConstSeq lens vals
    let y := fun i : Fin n ↦ x i * w i
    (1 / (n : ℝ)) * ∑ i : Fin n, (x i - genieMLEstimator x y i) ^ 2 =
      (1 / (n : ℝ)) * ∑ j : Fin (k + 1), vals j ^ 2 * ((lens j : ℝ) *
        (1 - √((∑ l ∈ segInterval n lens j, w l ^ 2) / (lens j : ℝ))) ^ 2) := by
  intro x y
  congr 1
  rw [sum_eq_sum_segInterval lens hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hseg : ∀ i ∈ segInterval n lens j, (x i - genieMLEstimator x y i) ^ 2 =
      vals j ^ 2 * (1 - √((∑ l ∈ segInterval n lens j, w l ^ 2) / (lens j : ℝ))) ^ 2 := by
    intro i hi
    have hxi : x i = vals j := piecewiseConstSeq_apply_mem lens hsum vals hi
    have hy_sum : ∑ l ∈ segInterval n lens j, y l ^ 2 =
        vals j ^ 2 * ∑ l ∈ segInterval n lens j, w l ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      dsimp only [y, x]; rw [piecewiseConstSeq_apply_mem lens hsum vals hl]; ring
    rw [genieMLEstimator_eq_of_runDecomposition lens hlen hsum vals hadj y hi, hy_sum,
      mul_div_assoc, Real.sqrt_mul (sq_nonneg (vals j)), Real.sqrt_sq (hpos j), hxi]
    ring
  rw [Finset.sum_congr rfl hseg, Finset.sum_const, card_segInterval lens hsum j, nsmul_eq_mul]
  ring

/-! ### Stationary marginals and second moment -/

private theorem markovChainLaw_map_eval_eq (πc : Measure ℝ) [IsProbabilityMeasure πc]
    (q₀ : unitInterval) :
    ∀ i : ℕ,
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)).map (fun x ↦ x i) = πc
  | 0 => TauCeti.Probability.markovChainLaw_map_eval_zero πc (markovAtomKernel πc q₀)
  | i + 1 => by
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ πc (markovAtomKernel πc q₀) i,
      markovChainLaw_map_eval_eq πc q₀ i]
    exact (invariant_markovAtomKernel πc q₀).def

/-- Every single-time marginal `X_i` of a stationary Markov chain with initial law `π_c` and
transition kernel `markovAtomKernel π_c q_0` has law `π_c`. -/
theorem hasLaw_stationary_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {πc : Measure ℝ} [IsProbabilityMeasure πc] (q₀ : unitInterval) {X : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (i : ℕ) : HasLaw (X i) πc P := by
  have heval : HasLaw (fun z : ℕ → ℝ ↦ z i) πc
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) :=
    ⟨(measurable_pi_apply i).aemeasurable, markovChainLaw_map_eval_eq πc q₀ i⟩
  exact heval.fun_comp hX

/-- Stationary second moment `E[X_i^2] = ∫ x^2 dπ_c` for every coordinate `i : ℕ`. -/
theorem integral_sq_stationary_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {πc : Measure ℝ} [IsProbabilityMeasure πc] (q₀ : unitInterval) {X : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (i : ℕ) : ∫ ω, (X i ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂πc := by
  have hi := hasLaw_stationary_marginal q₀ hX i
  rw [← hi.map_eq, integral_map hi.aemeasurable (by fun_prop)]

/-- Integrability and two-sided bounds `x_m^2 ≤ ∫ x^2 dπ_c ≤ x_M^2` whenever `0 ≤ x_m` and
`π_c` is supported on `[x_m, x_M]`. -/
theorem integral_sq_bounds_of_supp {xm xM : ℝ} (hxm : 0 ≤ xm) {πc : Measure ℝ}
    [IsProbabilityMeasure πc] (hsupp : πc (Set.Icc xm xM)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ x ^ 2) πc ∧
      xm ^ 2 ≤ ∫ x, x ^ 2 ∂πc ∧ ∫ x, x ^ 2 ∂πc ≤ xM ^ 2 := by
  have hbound : ∀ᵐ x ∂πc, xm ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ xM ^ 2 :=
    (ae_iff.mpr hsupp).mono fun x hx ↦
      ⟨pow_le_pow_left₀ hxm hx.1 2, pow_le_pow_left₀ (hxm.trans hx.1) hx.2 2⟩
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) πc :=
    Integrable.of_bound (by fun_prop) (xM ^ 2)
      (hbound.mono fun x hx ↦ (Real.norm_of_nonneg (sq_nonneg x)).trans_le hx.2)
  exact ⟨hint,
    by simpa using integral_mono_ae (integrable_const (xm ^ 2)) hint (hbound.mono fun _ h ↦ h.1),
    by simpa using integral_mono_ae hint (integrable_const (xM ^ 2)) (hbound.mono fun _ h ↦ h.2)⟩

private theorem ae_mem_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {πc : Measure ℝ} {Z : Ω → ℝ} (hZ : HasLaw Z πc P) {s : Set ℝ} (hs : MeasurableSet s)
    (hsupp : πc sᶜ = 0) : ∀ᵐ ω ∂P, Z ω ∈ s := by
  rw [ae_iff]
  change P (Z ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable hs.compl, hZ.map_eq]
  exact hsupp

private theorem hasLaw_eval_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (k : ℕ) :
    HasLaw (fun u : ℕ → α ↦ u k) μ (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
  have hres : (Measure.infinitePi fun _ : ℕ ↦ μ).map ({k} : Finset ℕ).restrict =
      Measure.pi (fun _ : ({k} : Finset ℕ) ↦ μ) := Measure.infinitePi_map_restrict _
  have hev := (measurePreserving_eval (fun _ : ({k} : Finset ℕ) ↦ μ)
    ⟨k, Finset.mem_singleton_self k⟩).map_eq
  rwa [← hres, Measure.map_map (measurable_pi_apply _) (by fun_prop)] at hev

/-! ### Exact Fubini / coin-flip representation of Genie-Aided ML MSE -/

private theorem measurableSet_runIndices_eq {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | runIndices x i = S} := by
  let A : Fin n → Set (Fin n → ℝ) := fun l ↦ {x | l ∈ runIndices x i}
  have hA : ∀ l : Fin n, MeasurableSet (A l) := fun l ↦ by
    have heq : A l = ⋂ r : Fin n,
        if min i l ≤ r ∧ r ≤ max i l then {x : Fin n → ℝ | x r = x i} else Set.univ := by
      ext x; simp only [A, Set.mem_iInter]; change l ∈ runIndices x i ↔ _; rw [mem_runIndices]
      refine ⟨fun h r ↦ ?_, fun h r hr1 hr2 ↦ by simpa [hr1, hr2] using h r⟩
      split_ifs with hr
      · exact h r hr.1 hr.2
      · trivial
    rw [heq]; refine MeasurableSet.iInter fun r ↦ ?_
    split_ifs
    · exact measurableSet_eq_fun (measurable_pi_apply r) (measurable_pi_apply i)
    · exact MeasurableSet.univ
  have hS : {x : Fin n → ℝ | runIndices x i = S} =
      ⋂ l : Fin n, if l ∈ S then A l else (A l)ᶜ := by
    ext x; simp only [Finset.ext_iff, Set.mem_iInter, A]
    change (∀ a, a ∈ runIndices x i ↔ a ∈ S) ↔ _
    refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩
    · split_ifs with hl
      · exact (h l).mpr hl
      · exact fun hx ↦ hl ((h l).mp hx)
    · by_cases hm : l ∈ S <;> simpa [hm, A] using h l
  rw [hS]; refine MeasurableSet.iInter fun l ↦ ?_
  split_ifs
  · exact hA l
  · exact (hA l).compl

private theorem measurable_genieMLEstimator {n : ℕ} (i : Fin n) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ genieMLEstimator p.1 p.2 i := by
  have hsum_eq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ genieMLEstimator p.1 p.2 i) =
      fun p ↦ ∑ S : Finset (Fin n),
        ({x : Fin n → ℝ | runIndices x i = S}.indicator (fun _ ↦ (1 : ℝ)) p.1) *
          √((∑ l ∈ S, p.2 l ^ 2) / (S.card : ℝ)) := by
    ext p; rw [Finset.sum_eq_single (runIndices p.1 i)]
    · rw [Set.indicator_of_mem rfl, one_mul, genieMLEstimator_def]
    · intro S _ hne; rw [Set.indicator_of_notMem hne.symm, zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [hsum_eq]
  refine Finset.measurable_sum Finset.univ fun S _ ↦ Measurable.mul
    ((measurable_const.indicator (measurableSet_runIndices_eq i S)).comp measurable_fst) ?_
  have hnum : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ l ∈ S, p.2 l ^ 2 :=
    Finset.measurable_sum S fun l _ ↦ ((measurable_pi_apply l).comp measurable_snd).pow_const 2
  exact Real.continuous_sqrt.measurable.comp (hnum.div_const _)

private theorem measurable_chainOfBool_fixed :
    ∀ {m : ℕ} (b : Fin m → Bool) (i : Fin (m + 1)),
      Measurable fun α : Fin (m + 1) → ℝ ↦ chainOfBool α b i
  | 0, _, _ => measurable_pi_apply 0
  | _ + 1, b, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
    · exact measurable_pi_apply 0
    · change Measurable fun α : Fin (_ + 2) → ℝ ↦
        if b 0 then chainOfBool (fun t ↦ α t.succ) (fun t ↦ b t.succ) r
        else chainOfBool (fun t ↦ if t.1 = 0 then α 0 else α t.succ) (fun t ↦ b t.succ) r
      split_ifs
      · exact (measurable_chainOfBool_fixed (fun t ↦ b t.succ) r).comp
          (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.succ)
      · refine (measurable_chainOfBool_fixed (fun t ↦ b t.succ) r).comp
          (measurable_pi_iff.mpr fun t ↦ ?_)
        by_cases ht : t.1 = 0 <;> simp [ht, measurable_pi_apply]

private def jumpIndices : ∀ {m : ℕ}, (Fin m → Bool) → List (Fin (m + 1))
  | 0, _ => [0]
  | _ + 1, b =>
    let tail := (jumpIndices (fun i ↦ b i.succ)).map Fin.succ
    if b 0 then 0 :: tail else 0 :: tail.tail

private theorem valsOfRuns_eq_map_jumpIndices :
    ∀ {m : ℕ} (α : Fin (m + 1) → ℝ) (b : Fin m → Bool), valsOfRuns α b = (jumpIndices b).map α
  | 0, _, _ => rfl
  | _ + 1, α, b => by
    have ih := valsOfRuns_eq_map_jumpIndices (fun i ↦ α i.succ) (fun i ↦ b i.succ)
    change (let tail := valsOfRuns (fun i ↦ α i.succ) (fun i ↦ b i.succ)
      if b 0 then α 0 :: tail else α 0 :: tail.tail) =
      (let tail := (jumpIndices (fun i ↦ b i.succ)).map Fin.succ
      if b 0 then 0 :: tail else 0 :: tail.tail).map α
    have hmap : ((jumpIndices (fun i ↦ b i.succ)).map Fin.succ).map α =
        valsOfRuns (fun i ↦ α i.succ) (fun i ↦ b i.succ) := by rw [ih, List.map_map]; rfl
    dsimp only; split_ifs <;> simp [List.map_tail, hmap]

private theorem jumpIndices_length {m : ℕ} (b : Fin m → Bool) :
    (jumpIndices b).length = (boolRuns b).length := by
  have h := congrArg List.length (valsOfRuns_eq_map_jumpIndices (fun _ ↦ (0 : ℝ)) b)
  rw [List.length_map, valsOfRuns_length] at h
  exact h.symm

private theorem map_step_eq_markovAtomKernel {πc : Measure ℝ} [IsProbabilityMeasure πc]
    (q₀ : unitInterval) (x : ℝ) :
    ((bernoulliMeasure true false q₀).prod πc).map
      (fun u : Bool × ℝ ↦ if u.1 then u.2 else x) = markovAtomKernel πc q₀ x := by
  classical
  let β : Measure Bool := bernoulliMeasure true false q₀
  have hstep_meas : Measurable (fun u : Bool × ℝ ↦ if u.1 then u.2 else x) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_snd measurable_const
  ext s hs
  rw [Measure.map_apply hstep_meas hs, markovAtomKernel_apply, Measure.atomMixture_apply _ _ _ hs]
  let T : Set ℝ := if x ∈ s then Set.univ else ∅
  have hT_meas : MeasurableSet T := by by_cases hxs : x ∈ s <;> simp [T, hxs]
  have hpre : ((fun u : Bool × ℝ ↦ if u.1 then u.2 else x) ⁻¹' s) =
      ({true} ×ˢ s) ∪ ({false} ×ˢ T) := by
    ext ⟨b, _⟩; dsimp only [T]; cases b <;> split_ifs with hxs <;> simp [hxs]
  have hdisj : Disjoint ({true} ×ˢ s) ({false} ×ˢ T) :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ Bool.noConfusion (h1.1.symm.trans h2.1)
  rw [hpre, measure_union hdisj ((MeasurableSet.singleton false).prod hT_meas),
    Measure.prod_prod, Measure.prod_prod]
  have hβ_true : β {true} = ENNReal.ofReal (q₀ : ℝ) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem q₀ (MeasurableSet.singleton true) rfl (by decide),
      ENNReal.ofReal_eq_coe_nnreal q₀.2.1]; rfl
  have hβ_false : β {false} = ENNReal.ofReal (1 - (q₀ : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem q₀ (MeasurableSet.singleton false) (by decide) rfl,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q₀.2.2)]; rfl
  have hπ_T : πc T = s.indicator 1 x := by dsimp only [T]; split_ifs with hxs <;> simp [hxs]
  rw [hβ_true, hβ_false, hπ_T, show (1 : ℝ) - (1 - (q₀ : ℝ)) = (q₀ : ℝ) by ring]
  exact add_comm _ _

private theorem ae_pairwise_ne_pi_of_nullSingleton {m : ℕ} {πc : Measure ℝ}
    [IsProbabilityMeasure πc] [NullSingletonClass πc] :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin (m + 1) ↦ πc),
      Pairwise (fun t₁ t₂ : Fin (m + 1) ↦ α t₁ ≠ α t₂) := by
  rw [← Measure.infinitePi_eq_pi (μ := fun _ : Fin (m + 1) ↦ πc)]
  have hall : ∀ᵐ α ∂(Measure.infinitePi fun _ : Fin (m + 1) ↦ πc),
      ∀ t₁ t₂ : Fin (m + 1), t₁ ≠ t₂ → α t₁ ≠ α t₂ := by
    rw [ae_all_iff]; intro t₁; rw [ae_all_iff]; intro t₂
    by_cases hne : t₁ = t₂
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hne)
    · exact (TauCeti.Probability.ae_eval_ne_eval_infinitePi
        (fun _ : Fin (m + 1) ↦ πc) hne).mono fun _ h _ ↦ h
  exact hall.mono fun _ hα t₁ t₂ hne ↦ hα t₁ t₂ hne

private theorem pi_bernoulli_real_singleton {m : ℕ} (q₀ : unitInterval) (b₀ : Fin m → Bool) :
    (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false q₀).real {b₀} = weightBool q₀ b₀ := by
  let β : Measure Bool := bernoulliMeasure true false q₀
  have huniv : ({b₀} : Set (Fin m → Bool)) = Set.univ.pi (fun i ↦ ({b₀ i} : Set Bool)) := by
    ext b; simp [funext_iff]
  rw [Measure.real_def, huniv, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ i : Fin m, (β {b₀ i}).toReal) = ∏ i : Fin m, if b₀ i then (q₀ : ℝ) else 1 - (q₀ : ℝ)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.real_def]
  cases b₀ i
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem q₀ (MeasurableSet.singleton false)
      (by decide) rfl
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem q₀ (MeasurableSet.singleton true)
      rfl (by decide)

private theorem integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs_int := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hcongr : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hcongr, Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int.1, by rw [integral_add hi_int hs_int.1, hs_int.2]⟩

private theorem integrable_and_integral_segMSE_pi_gaussian {m k : ℕ}
    (lens : Fin (k + 1) → ℕ) (hlen : ∀ j, 1 ≤ lens j) (hsum : ∑ j : Fin (k + 1), lens j = m + 1)
    (j : Fin (k + 1)) :
    let P_W : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
    let g : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
      (lens j : ℝ) *
        (1 - √((∑ l ∈ segInterval (m + 1) lens j, w l ^ 2) / (lens j : ℝ))) ^ 2
    Integrable g P_W ∧ ∫ w, g w ∂P_W = speckleSegmentMSE (lens j) := by
  intro P_W g
  let L : ℕ := lens j
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (hlen j)
  let S : Finset (Fin (m + 1)) := segInterval (m + 1) lens j
  let eS : Fin L ≃ S := (Finset.equivFinOfCardEq (card_segInterval lens hsum j)).symm
  let W_S : Fin L → (Fin (m + 1) → ℝ) → ℝ := fun r w ↦ w (eS r).1
  have hindep_S : iIndepFun W_S P_W :=
    (iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).precomp
      fun r₁ r₂ h ↦ eS.injective (Subtype.ext h)
  have hlaw_S : ∀ r : Fin L, HasLaw (W_S r) (gaussianReal 0 1) P_W :=
    fun r ↦ (measurePreserving_eval (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) (eS r).1).hasLaw
  have hg_eq : g = fun w ↦ (L : ℝ) * (1 - √((∑ r : Fin L, W_S r w ^ 2) / (L : ℝ))) ^ 2 := by
    ext w; dsimp only [g, L, S]
    rw [← Finset.sum_coe_sort S, (Fintype.sum_equiv eS _ _ fun _ ↦ rfl).symm]
  have hint : Integrable g P_W := by
    have hnum : Measurable fun w : Fin (m + 1) → ℝ ↦ ∑ l ∈ S, w l ^ 2 :=
      Finset.measurable_sum S fun l _ ↦ (measurable_pi_apply l).pow_const 2
    have hm_g : Measurable g := ((measurable_const.sub
      (Real.continuous_sqrt.measurable.comp (hnum.div_const _))).pow_const 2).const_mul _
    have hint_sq : ∀ r : Fin L, Integrable (fun w ↦ W_S r w ^ 2) P_W := fun r ↦
      ((hlaw_S r).memLp_comp (memLp_id_gaussianReal 2)).integrable_sq
    have hmaj : Integrable (fun w ↦ 2 * ((L : ℝ) + ∑ r : Fin L, W_S r w ^ 2)) P_W :=
      ((integrable_const (L : ℝ)).add
        (integrable_and_integral_finset_sum Finset.univ fun r _ ↦ hint_sq r).1).const_mul 2
    refine Integrable.mono' hmaj hm_g.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [hg_eq]
    set Q : ℝ := ∑ r : Fin L, W_S r w ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hL_pos.le (sq_nonneg _))]
    have hsq_le : (1 - √(Q / (L : ℝ))) ^ 2 ≤ 2 * (1 + Q / (L : ℝ)) := by
      have h1 : (1 - √(Q / (L : ℝ))) ^ 2 ≤ 2 * (1 + (√(Q / (L : ℝ))) ^ 2) := by
        nlinarith [sq_nonneg (1 + √(Q / (L : ℝ)))]
      rwa [Real.sq_sqrt (div_nonneg hQ hL_pos.le)] at h1
    calc (L : ℝ) * (1 - √(Q / (L : ℝ))) ^ 2
        ≤ (L : ℝ) * (2 * (1 + Q / (L : ℝ))) := mul_le_mul_of_nonneg_left hsq_le hL_pos.le
      _ = 2 * ((L : ℝ) + Q) := by field_simp [hL_pos.ne']
  exact ⟨hint, hg_eq ▸ speckleSegmentMSE_eq (hlen j) hindep_S hlaw_S⟩

/-- **Exact Fubini / Coin-Flip Representation of Genie-Aided ML MSE**: under a stationary
first-order Markov piecewise-constant source `X` with jump probability `q_0` and atomless slab
law `π_c` supported on `[x_m, x_M] ⊂ (0, ∞)`, independent of i.i.d. `N(0, 1)` multiplicative
speckle noise `W`, the finite-sample Genie-Aided ML MSE equals `(E[X_1^2] / n)` times the
`Bernoulli(q_0)` expectation of the sum of `speckleSegmentMSE` over run lengths `boolRuns b`. -/
theorem genieML_mse_eq_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm : 0 < xm)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (hsupp : πc (Set.Icc xm xM)ᶜ = 0) (q₀ : unitInterval)
    {X W : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    (hW : HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n,
        (X i ω - genieMLEstimator (fun j : Fin n ↦ X j ω)
          (fun j : Fin n ↦ X j ω * W j ω) i) ^ 2 ∂P =
      ((∫ x, x ^ 2 ∂πc) / (n : ℝ)) *
        ∑ b : Fin (n - 1) → Bool, weightBool q₀ b * ((boolRuns b).map speckleSegmentMSE).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let μX : Measure (ℕ → ℝ) := TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)
  let μW : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let G : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun p ↦
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1),
      (p.1 i - genieMLEstimator p.1 (fun j ↦ p.1 j * p.2 j) i) ^ 2
  have hG_meas : Measurable G := by
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    have hmul : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        (p.1, fun j : Fin (m + 1) ↦ p.1 j * p.2 j) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).mul
          ((measurable_pi_apply j).comp measurable_snd))
    exact (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_genieMLEstimator i).comp hmul)).pow_const 2
  let proj : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun z i ↦ z i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hstep1 :
      (∫ ω, (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1),
          (X i ω - genieMLEstimator (fun j : Fin (m + 1) ↦ X j ω)
            (fun j : Fin (m + 1) ↦ X j ω * W j ω) i) ^ 2 ∂P) =
        ∫ p : (ℕ → ℝ) × (ℕ → ℝ), G (proj p.1, proj p.2) ∂(μX.prod μW) :=
    ((indepFun_iff_hasLaw_prodMk_prod hX hW).mp hindep).integral_comp
      (f := fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ G (proj p.1, proj p.2))
      (hG_meas.comp (hproj_meas.prodMap hproj_meas)).aestronglyMeasurable
  let β : Measure Bool := bernoulliMeasure true false q₀
  let ρ : Measure (Bool × ℝ) := β.prod πc
  let P_U : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hf_meas : Measurable (Function.uncurry fun (x : ℝ) (u : Bool × ℝ) ↦
      if u.1 then u.2 else x) :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
      (measurable_snd.comp measurable_snd) measurable_fst
  let sim : (ℕ → Bool × ℝ) → (ℕ → ℝ) :=
    TauCeti.Probability.randomizedChain (fun u ↦ u.2) (fun x u ↦ if u.1 then u.2 else x)
  have hsim_meas : Measurable sim :=
    TauCeti.Probability.measurable_randomizedChain measurable_snd hf_meas
  have hsim_law : HasLaw sim μX P_U :=
    TauCeti.Probability.hasLaw_randomizedChain measurable_snd hf_meas
      (fun k ↦ measurable_pi_apply k) (TauCeti.Probability.iIndepFun_eval_infinitePi _)
      (hasLaw_eval_infinitePi ρ) πc (markovAtomKernel πc q₀) Measure.snd_prod
      (map_step_eq_markovAtomKernel q₀)
  have hstep2 :
      (∫ p : (ℕ → ℝ) × (ℕ → ℝ), G (proj p.1, proj p.2) ∂(μX.prod μW)) =
        ∫ q : (ℕ → Bool × ℝ) × (ℕ → ℝ), G (proj (sim q.1), proj q.2) ∂(P_U.prod μW) := by
    have hmap : (P_U.prod μW).map (Prod.map sim id) = μX.prod μW := by
      rw [← Measure.map_prod_map P_U μW hsim_meas measurable_id, hsim_law.map_eq, Measure.map_id]
    rw [← hmap, integral_map (f := fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ G (proj p.1, proj p.2))
      (hsim_meas.prodMap measurable_id).aemeasurable
      (hG_meas.comp (hproj_meas.prodMap hproj_meas)).aestronglyMeasurable]; rfl
  let P_B : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ β
  let P_A : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ πc
  let P_W : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  let ψ_U : (ℕ → Bool × ℝ) → (Fin m → Bool) × (Fin (m + 1) → ℝ) := fun u ↦
    (fun t : Fin m ↦ (u (t.1 + 1)).1, fun t : Fin (m + 1) ↦ (u t.1).2)
  have hψ_U_meas : Measurable ψ_U :=
    (measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply (t.1 + 1))).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_snd.comp (measurable_pi_apply t.1))
  have hψ_U_map : P_U.map ψ_U = P_B.prod P_A := by
    let rU : (ℕ → Bool × ℝ) → (Fin (m + 1) → Bool × ℝ) := fun u t ↦ u t.1
    have hrU_meas : Measurable rU := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
    have hrU_map : P_U.map rU = Measure.pi fun _ : Fin (m + 1) ↦ ρ :=
      (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ρ)).precomp
        Fin.val_injective).hasLaw_pi fun (t : Fin (m + 1)) ↦ hasLaw_eval_infinitePi ρ t.1).map_eq
    let P_B1 : Measure (Fin (m + 1) → Bool) := Measure.pi fun _ : Fin (m + 1) ↦ β
    let ev := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (Fin (m + 1))
    let tailB : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun v t ↦ v t.succ
    have htailB_meas : Measurable tailB := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.succ
    have htailB_map : P_B1.map tailB = P_B :=
      (((iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ β) fun _ ↦ aemeasurable_id).precomp
        (Fin.succ_injective m)).hasLaw_pi fun (t : Fin m) ↦
          (measurePreserving_eval (fun _ : Fin (m + 1) ↦ β) t.succ).hasLaw).map_eq
    have hcomp_eq : ψ_U = (Prod.map tailB id) ∘ ev ∘ rU := by ext u <;> rfl
    rw [hcomp_eq, ← Measure.map_map (htailB_meas.prodMap measurable_id)
        (ev.measurable.comp hrU_meas), ← Measure.map_map ev.measurable hrU_meas, hrU_map,
      (measurePreserving_arrowProdEquivProdArrow Bool ℝ (Fin (m + 1))
        (fun _ ↦ β) (fun _ ↦ πc)).map_eq,
      ← Measure.map_prod_map P_B1 P_A htailB_meas measurable_id, htailB_map, Measure.map_id]
  have hprojW_map : μW.map proj = P_W :=
    (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).precomp
      Fin.val_injective).hasLaw_pi
      fun (t : Fin (m + 1)) ↦ hasLaw_eval_infinitePi (gaussianReal 0 1) t.1).map_eq
  have hchain_meas :
      Measurable fun z : ((Fin m → Bool) × (Fin (m + 1) → ℝ)) × (Fin (m + 1) → ℝ) ↦
        G (chainOfBool z.1.2 z.1.1, z.2) := by
    have hsum_b : (fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ chainOfBool p.2 p.1) =
        fun p i ↦ ∑ b₀ : Fin m → Bool,
          ({b : Fin m → Bool | b = b₀}.indicator (fun _ ↦ (1 : ℝ)) p.1) * chainOfBool p.2 b₀ i := by
      ext p i; rw [Finset.sum_eq_single p.1]
      · rw [Set.indicator_of_mem rfl, one_mul]
      · intro b₀ _ hne; rw [Set.indicator_of_notMem hne.symm, zero_mul]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    have hc_meas : Measurable fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ chainOfBool p.2 p.1 :=
      hsum_b ▸ measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun b₀ _ ↦
        ((measurable_const.indicator (MeasurableSet.singleton b₀)).comp measurable_fst).mul
          ((measurable_chainOfBool_fixed b₀ i).comp measurable_snd)
    exact hG_meas.comp ((hc_meas.comp measurable_fst).prodMk measurable_snd)
  have hstep3 :
      (∫ q : (ℕ → Bool × ℝ) × (ℕ → ℝ), G (proj (sim q.1), proj q.2) ∂(P_U.prod μW)) =
        ∫ z : ((Fin m → Bool) × (Fin (m + 1) → ℝ)) × (Fin (m + 1) → ℝ),
          G (chainOfBool z.1.2 z.1.1, z.2) ∂((P_B.prod P_A).prod P_W) := by
    have hprod3_map : (P_U.prod μW).map (Prod.map ψ_U proj) = (P_B.prod P_A).prod P_W := by
      rw [← Measure.map_prod_map P_U μW hψ_U_meas hproj_meas, hψ_U_map, hprojW_map]
    rw [← hprod3_map, integral_map
      (f := fun z : ((Fin m → Bool) × (Fin (m + 1) → ℝ)) × (Fin (m + 1) → ℝ) ↦
        G (chainOfBool z.1.2 z.1.1, z.2))
      (hψ_U_meas.prodMap hproj_meas).aemeasurable hchain_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have hrc : proj (sim q.1) = chainOfBool (ψ_U q.1).2 (ψ_U q.1).1 := by
      ext i
      have h := randomizedChain_eq_chainOfBool (fun t ↦ (q.1 t).1) (fun t ↦ (q.1 t).2) i
      rwa [show (fun t : ℕ ↦ ((q.1 t).1, (q.1 t).2)) = q.1 by ext t <;> rfl] at h
    dsimp only [Function.comp_apply, Prod.map_apply]; rw [hrc]; rfl
  let kb : (Fin m → Bool) → ℕ := fun b₀ ↦ (boolRuns b₀).length - 1
  let lensb : ∀ b₀ : Fin m → Bool, Fin (kb b₀ + 1) → ℕ :=
    fun b₀ j ↦ (boolRuns b₀)[(boolRunFinEquiv b₀ j).1]'(boolRunFinEquiv b₀ j).2
  let idxb : ∀ b₀ : Fin m → Bool, Fin (kb b₀ + 1) → Fin (m + 1) :=
    fun b₀ j ↦ (jumpIndices b₀)[(boolRunFinEquiv b₀ j).1]'(by
      rw [jumpIndices_length]; exact (boolRunFinEquiv b₀ j).2)
  let uTerm : (Fin m → Bool) → (Fin m → Bool) → ℝ :=
    fun b₀ b ↦ ({b₀} : Set (Fin m → Bool)).indicator (1 : (Fin m → Bool) → ℝ) b
  let vTerm : ∀ b₀ : Fin m → Bool, Fin (kb b₀ + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun b₀ j α ↦ (α (idxb b₀ j)) ^ 2
  let gTerm : ∀ b₀ : Fin m → Bool, Fin (kb b₀ + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun b₀ j w ↦ (lensb b₀ j : ℝ) *
      (1 - √((∑ l ∈ segInterval (m + 1) (lensb b₀) j, w l ^ 2) / (lensb b₀ j : ℝ))) ^ 2
  let H : ((Fin m → Bool) × (Fin (m + 1) → ℝ)) × (Fin (m + 1) → ℝ) → ℝ := fun z ↦
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ b₀ : Fin m → Bool, ∑ j : Fin (kb b₀ + 1),
      (uTerm b₀ z.1.1 * vTerm b₀ j z.1.2) * gTerm b₀ j z.2
  have hae_Z : ∀ᵐ z ∂((P_B.prod P_A).prod P_W),
      (∀ t : Fin (m + 1), 0 ≤ z.1.2 t) ∧
        Pairwise (fun t₁ t₂ : Fin (m + 1) ↦ z.1.2 t₁ ≠ z.1.2 t₂) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae
      ((ae_all_iff.mpr fun t ↦ (ae_mem_of_hasLaw
        ((measurePreserving_eval (fun _ : Fin (m + 1) ↦ πc) t).hasLaw)
        isClosed_Icc.measurableSet hsupp).mono fun _ hα ↦ hxm.le.trans hα.1).and
        ae_pairwise_ne_pi_of_nullSingleton)
  have hstep4 : (∫ z, G (chainOfBool z.1.2 z.1.1, z.2) ∂((P_B.prod P_A).prod P_W)) =
      ∫ z, H z ∂((P_B.prod P_A).prod P_W) := by
    refine integral_congr_ae (hae_Z.mono fun z ⟨hnonneg, hne⟩ ↦ ?_)
    obtain ⟨hchain_eq, hlen_pos, hlen_sum, hadj⟩ :=
      exists_piecewiseConstSeq_chainOfBool z.1.2 hne z.1.1
    let valsb : Fin (kb z.1.1 + 1) → ℝ := fun j ↦
      (valsOfRuns z.1.2 z.1.1)[(boolRunFinEquiv z.1.1 j).1]'(by
        rw [valsOfRuns_length]; exact (boolRunFinEquiv z.1.1 j).2)
    have hvals_eq : ∀ j : Fin (kb z.1.1 + 1), valsb j = z.1.2 (idxb z.1.1 j) := fun j ↦ by
      have hget : ∀ (l : List (Fin (m + 1))) (v : List ℝ) (_ : v = l.map z.1.2) (idx : ℕ)
          (hv_lt : idx < v.length) (hl_lt : idx < l.length),
          v[idx]'hv_lt = z.1.2 (l[idx]'hl_lt) := by rintro l _ rfl _ _ _; exact List.getElem_map _
      exact hget _ _ (valsOfRuns_eq_map_jumpIndices z.1.2 z.1.1) _ _ _
    have hpath := genieML_pathMSE_eq (lensb z.1.1) hlen_pos hlen_sum valsb
      (fun j ↦ (hvals_eq j).symm ▸ hnonneg _) hadj z.2
    dsimp only [G, H]; rw [hchain_eq, hpath]; congr 1; rw [Finset.sum_eq_single z.1.1]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [uTerm, vTerm, gTerm]
      rw [Set.indicator_of_mem rfl, Pi.one_apply, one_mul, hvals_eq j]
    · exact fun b₀ _ hbne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        dsimp only [uTerm]; rw [Set.indicator_of_notMem hbne.symm, zero_mul, zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hπ_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) πc := (integral_sq_bounds_of_supp hxm.le hsupp).1
  have hu_val : ∀ b₀ : Fin m → Bool, ∫ b, uTerm b₀ b ∂P_B = weightBool q₀ b₀ := fun b₀ ↦ by
    dsimp only [uTerm]
    rw [integral_indicator_one (MeasurableSet.singleton b₀), pi_bernoulli_real_singleton q₀ b₀]
  have hv_val : ∀ (b₀ : Fin m → Bool) (j : Fin (kb b₀ + 1)),
      ∫ α, vTerm b₀ j α ∂P_A = ∫ x, x ^ 2 ∂πc :=
    fun b₀ j ↦ ((measurePreserving_eval (fun _ : Fin (m + 1) ↦ πc) (idxb b₀ j)).hasLaw
      ).integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) πc)
  have hg_both : ∀ (b₀ : Fin m → Bool) (j : Fin (kb b₀ + 1)),
      Integrable (gTerm b₀ j) P_W ∧ ∫ w, gTerm b₀ j w ∂P_W = speckleSegmentMSE (lensb b₀ j) := by
    intro b₀ j
    obtain ⟨_, hlen_pos, hlen_sum, _⟩ := exists_piecewiseConstSeq_chainOfBool
      (fun t : Fin (m + 1) ↦ (t.1 : ℝ))
      (fun _ _ hne ↦ Nat.cast_injective.ne (Fin.val_ne_of_ne hne)) b₀
    exact integrable_and_integral_segMSE_pi_gaussian (lensb b₀) hlen_pos hlen_sum j
  have hterm_int : ∀ (b₀ : Fin m → Bool) (j : Fin (kb b₀ + 1)),
      Integrable (fun z : ((Fin m → Bool) × (Fin (m + 1) → ℝ)) × (Fin (m + 1) → ℝ) ↦
        (uTerm b₀ z.1.1 * vTerm b₀ j z.1.2) * gTerm b₀ j z.2) ((P_B.prod P_A).prod P_W) :=
    fun b₀ j ↦ ((Integrable.of_finite.mul_prod
      (((measurePreserving_eval (fun _ : Fin (m + 1) ↦ πc) (idxb b₀ j)).hasLaw
        ).integrable_comp hπ_sq_int)).mul_prod (hg_both b₀ j).1)
  have hstep5 : (∫ z, H z ∂((P_B.prod P_A).prod P_W)) =
      ((∫ x, x ^ 2 ∂πc) / ((m + 1 : ℕ) : ℝ)) *
        ∑ b₀ : Fin m → Bool, weightBool q₀ b₀ * ((boolRuns b₀).map speckleSegmentMSE).sum := by
    dsimp only [H]
    rw [integral_const_mul, (integrable_and_integral_finset_sum Finset.univ fun b₀ _ ↦
      (integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hterm_int b₀ j).1).2]
    have hsum_b : ∀ b₀ : Fin m → Bool,
        (∫ z, (∑ j : Fin (kb b₀ + 1), (uTerm b₀ z.1.1 * vTerm b₀ j z.1.2) * gTerm b₀ j z.2)
          ∂((P_B.prod P_A).prod P_W)) =
          (weightBool q₀ b₀ * ∫ x, x ^ 2 ∂πc) * ((boolRuns b₀).map speckleSegmentMSE).sum := by
      intro b₀
      rw [(integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hterm_int b₀ j).2]
      have heach : ∀ j : Fin (kb b₀ + 1),
          (∫ z, (uTerm b₀ z.1.1 * vTerm b₀ j z.1.2) * gTerm b₀ j z.2
            ∂((P_B.prod P_A).prod P_W)) =
            (weightBool q₀ b₀ * ∫ x, x ^ 2 ∂πc) * speckleSegmentMSE (lensb b₀ j) := fun j ↦ by
        rw [integral_prod_mul (fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦
              uTerm b₀ p.1 * vTerm b₀ j p.2) (gTerm b₀ j),
          integral_prod_mul (uTerm b₀) (vTerm b₀ j), hu_val b₀, hv_val b₀ j, (hg_both b₀ j).2]
      simp_rw [heach, ← Finset.mul_sum]; congr 1
      let lm := (boolRuns b₀).map speckleSegmentMSE
      rw [Fintype.sum_equiv
          ((boolRunFinEquiv b₀).trans (Fin.castOrderIso (List.length_map _).symm).toEquiv)
          (fun j ↦ speckleSegmentMSE (lensb b₀ j)) (fun r : Fin lm.length ↦ lm[r.1])
          (fun _ ↦ (List.getElem_map _).symm), Fin.sum_univ_getElem]
    simp_rw [hsum_b]
    rw [show (∑ b₀ : Fin m → Bool,
          (weightBool q₀ b₀ * ∫ x, x ^ 2 ∂πc) * ((boolRuns b₀).map speckleSegmentMSE).sum) =
        (∫ x, x ^ 2 ∂πc) *
          ∑ b₀ : Fin m → Bool, weightBool q₀ b₀ * ((boolRuns b₀).map speckleSegmentMSE).sum by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]; rfl

/-! ### Non-vacuity witness and support-constrained estimator upper bound -/

private theorem nullSingletonClass_uniformMeasure (xm xM : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure xm xM) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

private theorem uniformMeasure_compl_Icc (xm xM : ℝ) :
    TauCeti.Probability.uniformMeasure xm xM (Set.Icc xm xM)ᶜ = 0 := by
  have hempty : (Set.Icc xm xM)ᶜ ∩ Set.Ioc xm xM = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩
    exact h1 ⟨h2.le, h3⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hempty, measure_empty, mul_zero]

/-- Explicit non-vacuous witness of a coupled probability space realizing a stationary first-order
Markov piecewise-constant process with slab law `TauCeti.Probability.uniformMeasure xm xM`
(`0 < xm < xM`) independent of i.i.d. `N(0, 1)` speckle noise. -/
theorem exists_canonicalMarkovSpeckleProcess {xm xM : ℝ} (hxm : 0 < xm) (hxM : xm < xM)
    (q₀ : unitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πc : Measure ℝ) (_ : IsProbabilityMeasure πc) (_ : NullSingletonClass πc)
      (X W : ℕ → Ω → ℝ),
      πc = TauCeti.Probability.uniformMeasure xm xM ∧
      πc (Set.Icc xm xM)ᶜ = 0 ∧
      HasLaw (fun ω k ↦ X k ω)
        (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P ∧
      HasLaw (fun ω k ↦ W k ω) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) P ∧
      IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ W k ω) P := by
  let πc : Measure ℝ := TauCeti.Probability.uniformMeasure xm xM
  let _ : IsProbabilityMeasure πc := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxM
  let _ : NullSingletonClass πc := nullSingletonClass_uniformMeasure xm xM
  let μX : Measure (ℕ → ℝ) := TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)
  let μW : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let Ω : Type := (ℕ → ℝ) × (ℕ → ℝ)
  let P : Measure Ω := μX.prod μW
  let X : ℕ → Ω → ℝ := fun k ω ↦ if 0 < ω.1 k then ω.1 k else xm
  let W : ℕ → Ω → ℝ := fun k ω ↦ ω.2 k
  have hfst : HasLaw (Prod.fst : Ω → ℕ → ℝ) μX P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hsnd : HasLaw (Prod.snd : Ω → ℕ → ℝ) μW P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hae_pos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < ω.1 k :=
    ae_all_iff.mpr fun k ↦ (ae_mem_of_hasLaw (hasLaw_stationary_marginal q₀ hfst k)
      isClosed_Icc.measurableSet (uniformMeasure_compl_Icc xm xM)).mono
      fun _ hω ↦ lt_of_lt_of_le hxm hω.1
  have hX_ae : (fun ω k ↦ X k ω) =ᵐ[P] Prod.fst :=
    hae_pos.mono fun ω hω ↦ funext fun k ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hω k))
  have hindep_base : IndepFun (Prod.fst : Ω → (ℕ → ℝ)) (Prod.snd : Ω → (ℕ → ℝ)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  exact ⟨Ω, inferInstance, P, inferInstance, πc, inferInstance, inferInstance, X, W,
    rfl, uniformMeasure_compl_Icc xm xM, hfst.congr hX_ae, hsnd,
    hindep_base.congr hX_ae.symm Filter.EventuallyEq.rfl⟩

/-- Any measurable estimator `Xhat` taking values in `[xm, xM]^n` achieves MSE at most
`(xM - xm)^2` against a stationary Markov source supported on `[xm, xM]`. -/
theorem constrained_estimator_mse_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {xm xM : ℝ} (hxm_le : xm ≤ xM)
    {πc : Measure ℝ} [IsProbabilityMeasure πc] (hsupp : πc (Set.Icc xm xM)ᶜ = 0)
    (q₀ : unitInterval) {X : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    {n : ℕ} (hn : 1 ≤ n) (Xhat : Ω → Fin n → ℝ) (hXhat_meas : Measurable Xhat)
    (hXhat_mem : ∀ ω i, Xhat ω i ∈ Set.Icc xm xM) :
    ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - Xhat ω i) ^ 2 ∂P ≤ (xM - xm) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff_nonneg : 0 ≤ xM - xm := sub_nonneg.mpr hxm_le
  have hae_X : ∀ᵐ ω ∂P, ∀ i : Fin n, X i.1 ω ∈ Set.Icc xm xM :=
    ae_all_iff.mpr fun i ↦ ae_mem_of_hasLaw (hasLaw_stationary_marginal q₀ hX i.1)
      isClosed_Icc.measurableSet hsupp
  let loss : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (X i.1 ω - Xhat ω i) ^ 2
  have hloss_meas : AEStronglyMeasurable loss P :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hasLaw_stationary_marginal q₀ hX i.1).aemeasurable.aestronglyMeasurable.sub
        ((measurable_pi_apply i).comp hXhat_meas).aestronglyMeasurable).pow 2).const_mul _
  have hloss_le : ∀ᵐ ω ∂P, loss ω ≤ (xM - xm) ^ 2 := by
    filter_upwards [hae_X] with ω hω
    have hterm : ∀ i : Fin n, (X i.1 ω - Xhat ω i) ^ 2 ≤ (xM - xm) ^ 2 := fun i ↦ by
      have habs : |X i.1 ω - Xhat ω i| ≤ xM - xm := abs_le.mpr
        ⟨by linarith [(hω i).1, (hXhat_mem ω i).2, hdiff_nonneg],
          by linarith [(hω i).2, (hXhat_mem ω i).1, hdiff_nonneg]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ i : Fin n, (X i.1 ω - Xhat ω i) ^ 2 ≤ (n : ℝ) * (xM - xm) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [nsmul_eq_mul])
    calc loss ω ≤ (1 / (n : ℝ)) * ((n : ℝ) * (xM - xm) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (xM - xm) ^ 2 := by field_simp [hn_pos.ne']
  have hloss_int : Integrable loss P := Integrable.of_bound hloss_meas ((xM - xm) ^ 2)
    (hloss_le.mono fun ω hω ↦ (Real.norm_of_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_le hω)
  exact (integral_mono_ae hloss_int (integrable_const ((xM - xm) ^ 2)) hloss_le).trans_eq (by simp)

/-! ### Absolute continuity, binomial jump count, and fixed-partition NLL optimality -/

/-- Any measure on `ℝ` absolutely continuous with respect to Lebesgue measure assigns zero mass
to every singleton (`NullSingletonClass`). -/
theorem nullSingletonClass_of_absolutelyContinuous {μ : Measure ℝ} (hμ : μ ≪ volume) :
    NullSingletonClass μ :=
  ⟨fun x ↦ hμ (measure_singleton x)⟩

private theorem measurable_jumpCount (n : ℕ) :
    Measurable (jumpCount : (Fin n → ℝ) → ℕ) := by
  classical
  have hfun : (jumpCount : (Fin n → ℝ) → ℕ) = fun u ↦ ∑ i : Fin (n - 1),
      if u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ then (1 : ℕ) else 0 := by
    ext u
    rw [jumpCount_def, Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply (⟨i.1, by omega⟩ : Fin n))
      (measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin n))).compl
    (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℕ)) measurable_const

private theorem measurable_chainOfBool (m : ℕ) :
    Measurable fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ chainOfBool p.2 p.1 := by
  have hsum_b : (fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ chainOfBool p.2 p.1) =
      fun p i ↦ ∑ b₀ : Fin m → Bool,
        ({b : Fin m → Bool | b = b₀}.indicator (fun _ ↦ (1 : ℝ)) p.1) *
          chainOfBool p.2 b₀ i := by
    ext p i; rw [Finset.sum_eq_single p.1]
    · rw [Set.indicator_of_mem rfl, one_mul]
    · intro b₀ _ hne; rw [Set.indicator_of_notMem hne.symm, zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  exact hsum_b ▸ measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun b₀ _ ↦
    ((measurable_const.indicator (MeasurableSet.singleton b₀)).comp measurable_fst).mul
      ((measurable_chainOfBool_fixed b₀ i).comp measurable_snd)

private theorem jumpCount_succ {m : ℕ} (u : Fin (m + 2) → ℝ) :
    jumpCount u = (if u 0 ≠ u 1 then 1 else 0) + jumpCount (fun r : Fin (m + 1) ↦ u r.succ) := by
  classical
  rw [jumpCount_def, jumpCount_def, Finset.card_filter, Finset.card_filter]
  have hcast :
      (∑ i : Fin (m + 2 - 1), if u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ then 1 else 0) =
        ∑ i : Fin (m + 1), if u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ then 1 else 0 :=
    Finset.sum_equiv (Fin.castOrderIso (by omega)).toEquiv (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hcast, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, zero_add]
  rfl

private theorem jumpCount_chainOfBool :
    ∀ {m : ℕ} (α : Fin (m + 1) → ℝ)
      (_hα : Pairwise (fun t₁ t₂ : Fin (m + 1) ↦ α t₁ ≠ α t₂)) (b : Fin m → Bool),
      jumpCount (chainOfBool α b) = (Finset.univ.filter fun t : Fin m ↦ b t = true).card
  | 0, _, _, b => by
    simp [jumpCount_def]
  | m + 1, α, hα, b => by
    rw [jumpCount_succ]
    have hcard : (Finset.univ.filter fun t : Fin (m + 1) ↦ b t = true).card =
        (if b 0 = true then 1 else 0) +
          (Finset.univ.filter fun t : Fin m ↦ b t.succ = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    rw [hcard]
    have h0 : chainOfBool α b 0 = α 0 := rfl
    cases hb0 : b 0
    · let α' : Fin (m + 1) → ℝ := fun t ↦ if t.1 = 0 then α 0 else α t.succ
      have hα' : Pairwise (fun t₁ t₂ : Fin (m + 1) ↦ α' t₁ ≠ α' t₂) := by
        intro t₁ t₂ hne
        rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨s₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨s₂, rfl⟩
        · exact False.elim (hne rfl)
        · simpa [α'] using hα (Fin.succ_ne_zero s₂.succ).symm
        · simpa [α'] using hα (Fin.succ_ne_zero s₁.succ)
        · simpa [α'] using hα (fun h ↦ hne (Fin.succ_injective (m + 1) h))
      have htail : (fun r : Fin (m + 1) ↦ chainOfBool α b r.succ) =
          chainOfBool α' (fun t ↦ b t.succ) := by
        ext r
        rw [chainOfBool_succ, hb0]
        rfl
      have h1 : chainOfBool α b 1 = α 0 := by
        change (fun r : Fin (m + 1) ↦ chainOfBool α b r.succ) 0 = α 0
        rw [htail, chainOfBool_apply_zero]
        simp [α']
      rw [h0, h1, htail, jumpCount_chainOfBool α' hα' (fun t ↦ b t.succ)]
      simp
    · let α' : Fin (m + 1) → ℝ := fun t ↦ α t.succ
      have hα' : Pairwise (fun t₁ t₂ : Fin (m + 1) ↦ α' t₁ ≠ α' t₂) :=
        fun _ _ hne ↦ hα (fun h ↦ hne (Fin.succ_injective (m + 1) h))
      have htail : (fun r : Fin (m + 1) ↦ chainOfBool α b r.succ) =
          chainOfBool α' (fun t ↦ b t.succ) := by
        ext r
        rw [chainOfBool_succ, hb0]
        rfl
      have h1 : chainOfBool α b 1 = α 1 := by
        change (fun r : Fin (m + 1) ↦ chainOfBool α b r.succ) 0 = α 1
        rw [htail, chainOfBool_apply_zero]
        rfl
      have hne01 : α 0 ≠ α 1 := hα (fun h ↦ by have := congrArg Fin.val h; simp at this)
      rw [h0, h1, htail, jumpCount_chainOfBool α' hα' (fun t ↦ b t.succ)]
      simp [hne01]

private theorem map_countTrue_pi_bernoulli (m : ℕ) (q₀ : unitInterval) :
    (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false q₀).map
        (fun b : Fin m → Bool ↦ (Finset.univ.filter fun t : Fin m ↦ b t = true).card) =
      ProbabilityTheory.binomial m q₀ := by
  let P_B : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false q₀
  let countTrue : (Fin m → Bool) → ℕ := fun b ↦
    (Finset.univ.filter fun t : Fin m ↦ b t = true).card
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (Measurable.of_discrete : Measurable countTrue) (measurableSet_singleton k)]
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun b : Fin m → Bool ↦ countTrue b = k
  have hpre : countTrue ⁻¹' {k} = ⋃ b ∈ S, ({b} : Set (Fin m → Bool)) := by
    ext b; simp [S]
  rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun _ _ ↦ MeasurableSet.of_discrete]
  have hwt : ∀ b ∈ S, P_B {b} =
      ENNReal.ofReal ((q₀ : ℝ) ^ k * (1 - (q₀ : ℝ)) ^ (m - k)) := by
    intro b hb
    have hcard : (Finset.univ.filter fun t : Fin m ↦ b t = true).card = k :=
      (Finset.mem_filter.mp hb).2
    have hnot : (Finset.univ.filter fun t : Fin m ↦ ¬ b t = true).card = m - k := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun t : Fin m ↦ b t = true)
      rw [Finset.card_fin] at hadd
      omega
    have hprod : weightBool q₀ b = (q₀ : ℝ) ^ k * (1 - (q₀ : ℝ)) ^ (m - k) := by
      rw [weightBool_def]
      have hite : (∏ t : Fin m, if b t then (q₀ : ℝ) else 1 - (q₀ : ℝ)) =
          (∏ _t ∈ Finset.univ.filter (fun t : Fin m ↦ b t = true), (q₀ : ℝ)) *
            (∏ _t ∈ Finset.univ.filter (fun t : Fin m ↦ ¬ b t = true), (1 - (q₀ : ℝ))) := by
        simpa using Finset.prod_ite (s := (Finset.univ : Finset (Fin m)))
          (p := fun t : Fin m ↦ b t = true) (fun _ ↦ (q₀ : ℝ)) (fun _ ↦ (1 - (q₀ : ℝ)))
      rw [hite, Finset.prod_const, Finset.prod_const, hcard, hnot]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_B {b}), ← Measure.real_def,
      pi_bernoulli_real_singleton q₀ b, hprod]
  rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ProbabilityTheory.binomial_singleton, mul_assoc]
  have hchoose : m.choose k = ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hcard_S : S.card = m.choose k := by
    rw [hchoose]
    refine Finset.card_bij
      (fun b _ ↦ Finset.univ.filter fun t : Fin m ↦ b t = true)
      (fun b hb ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun b₁ _ b₂ _ heq ↦ funext fun t ↦ by
        have hmem : t ∈ Finset.univ.filter (fun r : Fin m ↦ b₁ r = true) ↔
            t ∈ Finset.univ.filter (fun r : Fin m ↦ b₂ r = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hb1 : b₁ t <;> cases hb2 : b₂ t <;> simp_all)
      (fun s hs ↦ ?_)
    obtain ⟨_, hsc⟩ := Finset.mem_powersetCard.mp hs
    have hfilt : (Finset.univ.filter fun t : Fin m ↦ decide (t ∈ s) = true) = s := by
      ext t; simp
    exact ⟨fun t ↦ decide (t ∈ s),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [countTrue, hsc]⟩, hfilt⟩
  rw [hcard_S]

private theorem markovChain_map_restrict_eq (πc : Measure ℝ) [IsProbabilityMeasure πc]
    (q₀ : unitInterval) (m : ℕ) :
    (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)).map
        (fun z : ℕ → ℝ ↦ fun i : Fin (m + 1) ↦ z i.1) =
      ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false q₀).prod
        (Measure.pi fun _ : Fin (m + 1) ↦ πc)).map
        (fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ chainOfBool p.2 p.1) := by
  let β : Measure Bool := bernoulliMeasure true false q₀
  let ρ : Measure (Bool × ℝ) := β.prod πc
  let P_U : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hf_meas : Measurable (Function.uncurry fun (x : ℝ) (u : Bool × ℝ) ↦
      if u.1 then u.2 else x) :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
      (measurable_snd.comp measurable_snd) measurable_fst
  let sim : (ℕ → Bool × ℝ) → (ℕ → ℝ) :=
    TauCeti.Probability.randomizedChain (fun u ↦ u.2) (fun x u ↦ if u.1 then u.2 else x)
  have hsim_meas : Measurable sim :=
    TauCeti.Probability.measurable_randomizedChain measurable_snd hf_meas
  have hsim_law : HasLaw sim
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P_U :=
    TauCeti.Probability.hasLaw_randomizedChain measurable_snd hf_meas
      (fun k ↦ measurable_pi_apply k) (TauCeti.Probability.iIndepFun_eval_infinitePi _)
      (hasLaw_eval_infinitePi ρ) πc (markovAtomKernel πc q₀) Measure.snd_prod
      (map_step_eq_markovAtomKernel q₀)
  let P_B : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ β
  let P_A : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ πc
  let ψ_U : (ℕ → Bool × ℝ) → (Fin m → Bool) × (Fin (m + 1) → ℝ) := fun u ↦
    (fun t : Fin m ↦ (u (t.1 + 1)).1, fun t : Fin (m + 1) ↦ (u t.1).2)
  have hψ_U_meas : Measurable ψ_U :=
    (measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply (t.1 + 1))).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_snd.comp (measurable_pi_apply t.1))
  have hψ_U_map : P_U.map ψ_U = P_B.prod P_A := by
    let rU : (ℕ → Bool × ℝ) → (Fin (m + 1) → Bool × ℝ) := fun u t ↦ u t.1
    have hrU_meas : Measurable rU := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
    have hrU_map : P_U.map rU = Measure.pi fun _ : Fin (m + 1) ↦ ρ :=
      (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ρ)).precomp
        Fin.val_injective).hasLaw_pi fun (t : Fin (m + 1)) ↦ hasLaw_eval_infinitePi ρ t.1).map_eq
    let P_B1 : Measure (Fin (m + 1) → Bool) := Measure.pi fun _ : Fin (m + 1) ↦ β
    let ev := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (Fin (m + 1))
    let tailB : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun v t ↦ v t.succ
    have htailB_meas : Measurable tailB := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.succ
    have htailB_map : P_B1.map tailB = P_B :=
      (((iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ β) fun _ ↦ aemeasurable_id).precomp
        (Fin.succ_injective m)).hasLaw_pi fun (t : Fin m) ↦
          (measurePreserving_eval (fun _ : Fin (m + 1) ↦ β) t.succ).hasLaw).map_eq
    have hcomp_eq : ψ_U = (Prod.map tailB id) ∘ ev ∘ rU := by ext u <;> rfl
    rw [hcomp_eq, ← Measure.map_map (htailB_meas.prodMap measurable_id)
        (ev.measurable.comp hrU_meas), ← Measure.map_map ev.measurable hrU_meas, hrU_map,
      (measurePreserving_arrowProdEquivProdArrow Bool ℝ (Fin (m + 1))
        (fun _ ↦ β) (fun _ ↦ πc)).map_eq,
      ← Measure.map_prod_map P_B1 P_A htailB_meas measurable_id, htailB_map, Measure.map_id]
  let proj : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun z i ↦ z i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hcomp : proj ∘ sim =
      (fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ chainOfBool p.2 p.1) ∘ ψ_U := by
    ext q i
    have h := randomizedChain_eq_chainOfBool (fun t ↦ (q t).1) (fun t ↦ (q t).2) i
    rwa [show (fun t : ℕ ↦ ((q t).1, (q t).2)) = q by ext t <;> rfl] at h
  rw [← hsim_law.map_eq, Measure.map_map hproj_meas hsim_meas, hcomp,
    ← Measure.map_map (measurable_chainOfBool m) hψ_U_meas, hψ_U_map]

/-- For a stationary first-order Markov piecewise-constant chain `X` with jump probability `q_0`
and atomless slab law `π_c` (`NullSingletonClass π_c`), the finite-horizon jump count
`jumpCount (X_0, ..., X_{n-1})` is distributed as `Binomial(n - 1, q_0)`. -/
theorem hasLaw_jumpCount_markovChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {πc : Measure ℝ} [IsProbabilityMeasure πc] [NullSingletonClass πc]
    (q₀ : unitInterval) {X : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)) P)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ jumpCount (fun i : Fin n ↦ X i ω))
      (ProbabilityTheory.binomial (n - 1) q₀) P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let proj : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun z i ↦ z i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas : Measurable (fun z : ℕ → ℝ ↦ jumpCount (proj z)) :=
    (measurable_jumpCount (m + 1)).comp hproj_meas
  let μX : Measure (ℕ → ℝ) := TauCeti.Probability.markovChainLaw πc (markovAtomKernel πc q₀)
  have hstep1 : HasLaw (fun ω ↦ jumpCount (proj (fun k ↦ X k ω))) (μX.map (jumpCount ∘ proj)) P :=
    (⟨hmeas.aemeasurable,
      rfl⟩ : HasLaw (jumpCount ∘ proj) (μX.map (jumpCount ∘ proj)) μX).fun_comp hX
  let P_B : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false q₀
  let P_A : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ πc
  let countTrue : (Fin m → Bool) → ℕ := fun b ↦
    (Finset.univ.filter fun t : Fin m ↦ b t = true).card
  have hae : (fun p : (Fin m → Bool) × (Fin (m + 1) →
    ℝ) ↦ jumpCount (chainOfBool p.2 p.1)) =ᵐ[P_B.prod P_A]
      fun p ↦ countTrue p.1 :=
    (Measure.quasiMeasurePreserving_snd.ae ae_pairwise_ne_pi_of_nullSingleton).mono fun p hp ↦
      jumpCount_chainOfBool p.2 hp p.1
  have hmap : μX.map (jumpCount ∘ proj) = ProbabilityTheory.binomial m q₀ := by
    calc μX.map (jumpCount ∘ proj)
        = (μX.map proj).map jumpCount :=
          (Measure.map_map (measurable_jumpCount (m + 1)) hproj_meas).symm
      _ = ((P_B.prod P_A).map fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦
            chainOfBool p.2 p.1).map jumpCount := by
            rw [markovChain_map_restrict_eq πc q₀ m]
      _ = (P_B.prod P_A).map fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦
            jumpCount (chainOfBool p.2 p.1) :=
            Measure.map_map (measurable_jumpCount (m + 1)) (measurable_chainOfBool m)
      _ = (P_B.prod P_A).map fun p : (Fin m → Bool) × (Fin (m + 1) → ℝ) ↦ countTrue p.1 :=
            Measure.map_congr hae
      _ = ((P_B.prod P_A).map Prod.fst).map countTrue :=
            (Measure.map_map (Measurable.of_discrete : Measurable countTrue) measurable_fst).symm
      _ = P_B.map countTrue := by
            change (P_B.prod P_A).fst.map countTrue = P_B.map countTrue
            rw [Measure.fst_prod]
      _ = ProbabilityTheory.binomial m q₀ := map_countTrue_pi_bernoulli m q₀
  simpa [proj, hmap] using hstep1

/-- For any piecewise-constant signal `x = piecewiseConstSeq lens vals` with distinct adjacent
segment values and strictly positive segment energy `∑_{l ∈ I_j} y_l^2 > 0` on every segment,
the unconstrained Genie-Aided ML estimator `xHat = genieMLEstimator x y` is strictly positive
everywhere and minimizes the Gaussian-speckle negative log-likelihood
`∑_i (log (u_i^2) + y_i^2 / u_i^2)` over all positive piecewise-constant sequences
`u = piecewiseConstSeq lens candVals` sharing the same partition. -/
theorem genieMLEstimator_minimizes_fixedPartition_nll {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ lens j) (hsum : ∑ j : Fin (k + 1), lens j = n)
    (vals : Fin (k + 1) → ℝ) (hadj : ∀ j : Fin k, vals j.castSucc ≠ vals j.succ)
    {y : Fin n → ℝ} (hy : ∀ j, 0 < ∑ l ∈ segInterval n lens j, y l ^ 2)
    (candVals : Fin (k + 1) → ℝ) (hcand : ∀ j, 0 < candVals j) :
    let x := piecewiseConstSeq lens vals
    let xHat := genieMLEstimator x y
    let u := piecewiseConstSeq lens candVals
    (∀ i, 0 < xHat i) ∧
      (∑ i : Fin n, (Real.log (xHat i ^ 2) + y i ^ 2 / xHat i ^ 2)) ≤
        ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) := by
  intro x xHat u
  refine ⟨fun i ↦ ?_, ?_⟩
  · let j : Fin (k + 1) := segIndex lens i.1
    have hi : i ∈ segInterval n lens j :=
      (mem_segInterval lens j i).mpr ((segIndex_eq_iff lens i.1 (hsum ▸ i.2) j).mp rfl)
    rw [show xHat i = √((∑ l ∈ segInterval n lens j, y l ^ 2) / (lens j : ℝ)) from
      genieMLEstimator_eq_of_runDecomposition lens hlen hsum vals hadj y hi]
    exact Real.sqrt_pos.mpr (div_pos (hy j) (Nat.cast_pos.mpr (hlen j)))
  · rw [sum_eq_sum_segInterval lens hsum, sum_eq_sum_segInterval lens hsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set S : ℝ := ∑ l ∈ segInterval n lens j, y l ^ 2
    set m : ℝ := (lens j : ℝ)
    have hS : 0 < S := hy j
    have hm : 0 < m := Nat.cast_pos.mpr (hlen j)
    have ha : 0 < candVals j := hcand j
    have hcard : ((segInterval n lens j).card : ℝ) = m := by
      dsimp only [m]
      exact_mod_cast card_segInterval lens hsum j
    have hlhs : (∑ i ∈ segInterval n lens j, (Real.log (xHat i ^ 2) + y i ^ 2 / xHat i ^ 2)) =
        m * Real.log (S / m) + m := by
      have hterm : ∀ i ∈ segInterval n lens j,
          Real.log (xHat i ^ 2) + y i ^ 2 / xHat i ^ 2 =
            Real.log (S / m) + y i ^ 2 / (S / m) := fun i hi ↦ by
        have hxhat : xHat i = √(S / m) :=
          genieMLEstimator_eq_of_runDecomposition lens hlen hsum vals hadj y hi
        rw [hxhat, Real.sq_sqrt (div_pos hS hm).le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard, ← Finset.sum_div]
      change m * Real.log (S / m) + S / (S / m) = m * Real.log (S / m) + m
      have hdiv : S / (S / m) = m := by field_simp [hS.ne', hm.ne']
      rw [hdiv]
    have hrhs : (∑ i ∈ segInterval n lens j, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2)) =
        m * Real.log (candVals j ^ 2) + S / candVals j ^ 2 := by
      have hterm : ∀ i ∈ segInterval n lens j,
          Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2 =
            Real.log (candVals j ^ 2) + y i ^ 2 / candVals j ^ 2 := fun i hi ↦ by
        dsimp only [u]
        rw [piecewiseConstSeq_apply_mem lens hsum candVals hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard, ← Finset.sum_div]
    rw [hlhs, hrhs]
    have hlog := Real.one_sub_inv_le_log_of_pos
      (div_pos (sq_pos_of_pos ha) (div_pos hS hm))
    rw [Real.log_div (sq_pos_of_pos ha).ne' (div_pos hS hm).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hm.le
    have hleft : m * (1 - (candVals j ^ 2 / (S / m))⁻¹) = m - S / candVals j ^ 2 := by
      field_simp [hm.ne', hS.ne', ha.ne']
    rw [hleft, mul_sub] at hmul
    linarith

end Papers.arxiv_2501_11860
