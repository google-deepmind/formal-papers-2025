module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2509_04144.Arrowhead
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Exact Asymptotic Distribution, Markov Kernel, Stochastic Bounds, and Chi-Squared Limit

Formalization of the exact weak-instrument asymptotic distribution of the conditional
likelihood-ratio (CLR) test statistic, its Markov kernel in the concentration eigenvalues, the
Moreira (2003) closed form for `m = 1`, the Kleibergen (2007) stochastic upper bound and strict
dominance for distinct eigenvalues, and the strong-instrument `χ²(m)` limit as `λ₁ → +∞` from
Malte Londschien, *The exact distribution of the conditional likelihood-ratio test in instrumental
variables regression* (`arXiv:2509.04144v2`).

## Source correspondence (`main.tex`)

- `\label{theorem:1}` (`main.tex:92-100`): `chiSquaredProdMeasure`, `clrStatFromChiSq`,
  `clrLimitLaw`, `isProbabilityMeasure_clrLimitLaw`, `clrLimitLaw_nonneg`, `clrLimitKernel`,
  `clrLimitKernel_apply_of_monotone`, `isMarkovKernel_clrLimitKernel`.
- `\label{cor:1}` (`main.tex:205-215`): `moreiraLimitLaw`, `clrLimitLaw_finOne_eq_moreiraLimitLaw`.
- `\label{cor:2}` (`main.tex:227-261`): `kleibergenUpperLaw`,
  `clrLimitLaw_kleibergenUpperLaw_isMonotoneCoupling`,
  `clrLimitLaw_isStochasticallyDominated_kleibergenUpperLaw`,
  `clrLimitLaw_Ioi_le_kleibergenUpperLaw_Ioi`.
- Section 4 (`main.tex:42, 254, 284, 298, 310`): `clrLimitLaw_Ioi_lt_kleibergenUpperLaw_Ioi`,
  `not_clrLimitLaw_eq_kleibergenUpperLaw`, `clrLimitLaw_eq_kleibergenUpperLaw_of_const`,
  `clrLimitLaw_eq_kleibergenUpperLaw_iff`, `tendsto_clrLimitLaw_chiSquaredMeasure`,
  `tendsto_clrLimitKernel_chiSquaredMeasure`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_2509_04144

noncomputable section

private def prependCoord {m : ℕ} (q0 : ℝ) (q : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases q0 q

@[simp]
private lemma prependCoord_zero {m : ℕ} (q0 : ℝ) (q : Fin m → ℝ) :
    prependCoord q0 q 0 = q0 := rfl

@[simp]
private lemma prependCoord_succ {m : ℕ} (q0 : ℝ) (q : Fin m → ℝ) (i : Fin m) :
    prependCoord q0 q i.succ = q i := rfl

private lemma prependCoord_nonneg {m : ℕ} {q0 : ℝ} {q : Fin m → ℝ}
    (hq0 : 0 ≤ q0) (hq : ∀ i, 0 ≤ q i) (j : Fin (m + 1)) :
    0 ≤ prependCoord q0 q j :=
  Fin.cases (motive := fun j ↦ 0 ≤ prependCoord q0 q j) hq0 hq j

private lemma prependCoord_pos {m : ℕ} {q0 : ℝ} {q : Fin m → ℝ}
    (hq0 : 0 < q0) (hq : ∀ i, 0 < q i) (j : Fin (m + 1)) :
    0 < prependCoord q0 q j :=
  Fin.cases (motive := fun j ↦ 0 < prependCoord q0 q j) hq0 hq j

/-! ### Section 1: Joint Chi-Squared Law, CLR Limit Law, and Markov Kernel (`\label{theorem:1}`) -/

/-- Joint product distribution of independent `q₀ ~ χ²(k - m)` and `q₁, …, qₘ ~ χ²(1)`
(`main.tex:92`). -/
def chiSquaredProdMeasure (k m : ℕ) : Measure (ℝ × (Fin m → ℝ)) :=
  (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)).prod
    (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)

theorem chiSquaredProdMeasure_def (k m : ℕ) :
    chiSquaredProdMeasure k m =
      (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)).prod
        (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) := rfl

/-- When `m ≤ k`, `chiSquaredProdMeasure k m` is a Borel probability measure. -/
theorem isProbabilityMeasure_chiSquaredProdMeasure {k m : ℕ} (hm : m ≤ k) :
    IsProbabilityMeasure (chiSquaredProdMeasure k m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (sub_nonneg.mpr (Nat.cast_le.mpr hm))
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  rw [chiSquaredProdMeasure]; infer_instance

private lemma ae_prod_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {P : α → Prop} {Q : β → Prop} (hP : ∀ᵐ x ∂μ, P x) (hQ : ∀ᵐ y ∂ν, Q y) :
    ∀ᵐ p ∂μ.prod ν, P p.1 ∧ Q p.2 := by
  have h1 : ∀ᵐ p ∂μ.prod ν, P p.1 := by
    rw [ae_iff, show {p : α × β | ¬ P p.1} = {x : α | ¬ P x} ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, ae_iff.1 hP, zero_mul]
  have h2 : ∀ᵐ p ∂μ.prod ν, Q p.2 := by
    rw [ae_iff, show {p : α × β | ¬ Q p.2} = Set.univ ×ˢ {y : β | ¬ Q y} by ext; simp,
      Measure.prod_prod, ae_iff.1 hQ, mul_zero]
  filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩

private lemma ae_pi_chiSquared_one (m : ℕ) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂TauCeti.Probability.chiSquaredMeasure 1, P x) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1),
      ∀ i : Fin m, P (y i) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine Filter.eventually_all.2 fun i ↦ ?_
  have hev := @Measure.tendsto_eval_ae_ae (Fin m) (fun _ ↦ ℝ) _ _
    (fun _ ↦ TauCeti.Probability.chiSquaredMeasure 1) (fun _ ↦ inferInstance) i
  exact hev.eventually hP

/-- Almost every sample `(q₀, (q₁, …, qₘ))` under `chiSquaredProdMeasure k m` has nonnegative
coordinates. -/
theorem ae_nonneg_chiSquaredProdMeasure (k m : ℕ) :
    ∀ᵐ p ∂chiSquaredProdMeasure k m, 0 ≤ p.1 ∧ ∀ i : Fin m, 0 ≤ p.2 i := by
  rcases le_or_gt m k with hmk | hkm
  · let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (Nat.cast_le.mpr hmk))
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    exact ae_prod_of_ae
      (μ := TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m))
      (ν := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (TauCeti.Probability.ae_nonneg_chiSquaredMeasure ((k : ℝ) - m))
      (ae_pi_chiSquared_one m (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1))
  · have hneg : (k : ℝ) - m < 0 := sub_neg.mpr (Nat.cast_lt.mpr hkm)
    simp [chiSquaredProdMeasure, TauCeti.Probability.chiSquaredMeasure_of_neg hneg]

/-- When `m < k`, almost every sample `(q₀, (q₁, …, qₘ))` under `chiSquaredProdMeasure k m` has
strictly positive coordinates. -/
theorem ae_pos_chiSquaredProdMeasure {k m : ℕ} (hm : m < k) :
    ∀ᵐ p ∂chiSquaredProdMeasure k m, 0 < p.1 ∧ ∀ i : Fin m, 0 < p.2 i := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
      (sub_pos.mpr (Nat.cast_lt.mpr hm)).le
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact ae_prod_of_ae
    (μ := TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m))
    (ν := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)
    (TauCeti.Probability.ae_pos_chiSquaredMeasure (sub_pos.mpr (Nat.cast_lt.mpr hm)))
    (ae_pi_chiSquared_one m (TauCeti.Probability.ae_pos_chiSquaredMeasure zero_lt_one))

/-- Exact asymptotic CLR statistic `∑_{i=0}^m qᵢ - μ_min(λ, q)` evaluated at `q = (p.1, p.2)`
(`\label{theorem:1}`, `main.tex:99`). -/
def clrStatFromChiSq {m : ℕ} (lam : Fin m → ℝ) (p : ℝ × (Fin m → ℝ)) : ℝ :=
  (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (Fin.cases (motive := fun _ ↦ ℝ) p.1 p.2)

theorem clrStatFromChiSq_def {m : ℕ} (lam : Fin m → ℝ) (p : ℝ × (Fin m → ℝ)) :
    clrStatFromChiSq lam p =
      (p.1 + ∑ i : Fin m, p.2 i) -
        muMin lam (Fin.cases (motive := fun _ ↦ ℝ) p.1 p.2) := rfl

private lemma measurable_prependCoord_prod (m : ℕ) :
    Measurable fun p : ℝ × (Fin m → ℝ) ↦ prependCoord p.1 p.2 :=
  measurable_pi_iff.2 fun j ↦ Fin.cases measurable_fst
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j

/-- Nonnegativity of `clrStatFromChiSq lam p` when `0 < m`, `λ` is monotone, and `p ≥ 0`. -/
theorem clrStatFromChiSq_nonneg {m : ℕ} (hm : 0 < m) {lam : Fin m → ℝ}
    (hmono : Monotone lam) {p : ℝ × (Fin m → ℝ)}
    (hp0 : 0 ≤ p.1) (hp : ∀ i, 0 ≤ p.2 i) :
    0 ≤ clrStatFromChiSq lam p := by
  have hmu : muMin lam (prependCoord p.1 p.2) ≤ p.1 := by
    simpa [prependCoord] using muMin_le_qZero (prependCoord_nonneg hp0 hp) hmono hm
  have hsum : 0 ≤ ∑ i : Fin m, p.2 i := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hp i
  rw [clrStatFromChiSq]
  change 0 ≤ (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (prependCoord p.1 p.2); linarith

/-- Almost-everywhere measurability of `clrStatFromChiSq lam` under `chiSquaredProdMeasure k m`
for nonnegative monotone `λ`. -/
theorem aemeasurable_clrStatFromChiSq (k m : ℕ) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    AEMeasurable (clrStatFromChiSq lam) (chiSquaredProdMeasure k m) := by
  let S : Set (Fin (m + 1) → ℝ) := {q | ∀ j, 0 ≤ q j}
  let g : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    (p.1 + ∑ i : Fin m, p.2 i) - Set.piecewise S (muMin lam) 0 (prependCoord p.1 p.2)
  have hg_meas : Measurable g :=
    (measurable_fst.add
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)).sub
      ((measurable_piecewise_muMin_right hlam hmono).comp (measurable_prependCoord_prod m))
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
  dsimp [g]
  rw [clrStatFromChiSq, Set.piecewise_eq_of_mem _ _ _ (prependCoord_nonneg hp0 hp)]
  rfl

/-- Exact weak-instrument asymptotic distribution of the CLR test statistic `LR(β₀)` conditional
on the concentration matrix eigenvalues `λ = (λ₁, …, λₘ)` (`\label{theorem:1}`,
`main.tex:98-100`). -/
def clrLimitLaw (k m : ℕ) (lam : Fin m → ℝ) : Measure ℝ :=
  (chiSquaredProdMeasure k m).map (clrStatFromChiSq lam)

theorem clrLimitLaw_def (k m : ℕ) (lam : Fin m → ℝ) :
    clrLimitLaw k m lam = (chiSquaredProdMeasure k m).map (clrStatFromChiSq lam) := rfl

/-- For `m ≤ k` and nonnegative monotone `λ`, `clrLimitLaw k m lam` is a Borel probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_clrLimitLaw {k m : ℕ} (hm : m ≤ k) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    IsProbabilityMeasure (clrLimitLaw k m lam) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_clrStatFromChiSq k m hlam hmono)).2
    (isProbabilityMeasure_chiSquaredProdMeasure hm)

/-- The exact CLR limit law is supported on `[0, ∞)`. -/
theorem clrLimitLaw_nonneg (k m : ℕ) (hm : 0 < m) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    ∀ᵐ x ∂clrLimitLaw k m lam, 0 ≤ x := by
  rw [clrLimitLaw, ae_map_iff (aemeasurable_clrStatFromChiSq k m hlam hmono) measurableSet_Ici]
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
  exact clrStatFromChiSq_nonneg hm hmono hp0 hp

/-- `clrLimitLaw k m lam` assigns zero mass to `(-∞, 0)`. -/
theorem clrLimitLaw_Iio_zero (k m : ℕ) (hm : 0 < m) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    clrLimitLaw k m lam (Set.Iio 0) = 0 := by
  have h : clrLimitLaw k m lam {x | ¬ 0 ≤ x} = 0 := ae_iff.1 (clrLimitLaw_nonneg k m hm hlam hmono)
  convert h using 2; ext x; simp

private lemma measurableSet_nonneg_monotone (m : ℕ) :
    MeasurableSet {lam : Fin m → ℝ | (∀ i, 0 ≤ lam i) ∧ Monotone lam} := by
  have h1 : MeasurableSet {lam : Fin m → ℝ | ∀ i, 0 ≤ lam i} := by
    rw [show {lam : Fin m → ℝ | ∀ i, 0 ≤ lam i} = ⋂ i : Fin m, {lam | 0 ≤ lam i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {lam : Fin m → ℝ | Monotone lam} := by
    rw [show {lam : Fin m → ℝ | Monotone lam} =
        ⋂ (i : Fin m) (j : Fin m) (_ : i ≤ j), {lam | lam i ≤ lam j} by ext; simp [Monotone]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact h1.inter h2

private lemma measurable_uncurry_clrStatFromChiSq_restricted {m : ℕ} (hm : 0 < m) :
    Measurable (Function.uncurry fun (lam : Fin m → ℝ) (p : ℝ × (Fin m → ℝ)) ↦
      if ((∀ i, 0 ≤ lam i) ∧ Monotone lam) ∧ (0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i) then
        clrStatFromChiSq lam p
      else 0) := by
  classical
  let S : Set ((Fin m → ℝ) × (ℝ × (Fin m → ℝ))) :=
    {x | ((∀ i, 0 ≤ x.1 i) ∧ Monotone x.1) ∧ (0 ≤ x.2.1 ∧ ∀ i, 0 ≤ x.2.2 i)}
  have hS_meas : MeasurableSet S := by
    have h1 := (measurableSet_nonneg_monotone m).preimage
      (measurable_fst : Measurable fun x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) ↦ x.1)
    have ha : MeasurableSet {x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) | 0 ≤ x.2.1} :=
      measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
    have hb : MeasurableSet {x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) | ∀ i, 0 ≤ x.2.2 i} := by
      rw [show {x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) | ∀ i, 0 ≤ x.2.2 i} =
          ⋂ i : Fin m, {x | 0 ≤ x.2.2 i} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact h1.inter (ha.inter hb)
  refine measurable_of_Ici fun t ↦ ?_
  have hsum_meas : Measurable fun x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) ↦
      x.2.1 + ∑ i : Fin m, x.2.2 i :=
    (measurable_fst.comp measurable_snd).add (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hpre : (Function.uncurry fun (lam : Fin m → ℝ) (p : ℝ × (Fin m → ℝ)) ↦
        if ((∀ i, 0 ≤ lam i) ∧ Monotone lam) ∧ (0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i) then
          clrStatFromChiSq lam p
        else 0) ⁻¹' Set.Ici t =
      (S ∩ {x | 0 ≤ (x.2.1 + ∑ i, x.2.2 i) - t ∧
        (x.1 ⟨0, hm⟩ ≤ (x.2.1 + ∑ i, x.2.2 i) - t ∨
          0 ≤ secularFun x.1 (prependCoord x.2.1 x.2.2) ((x.2.1 + ∑ i, x.2.2 i) - t))}) ∪
      (Sᶜ ∩ {x | t ≤ (0 : ℝ)}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hxS : x ∈ S
    · have hiff := muMin_le_iff hxS.1.1 (prependCoord_nonneg hxS.2.1 hxS.2.2) hxS.1.2 hm
        ((x.2.1 + ∑ i, x.2.2 i) - t)
      have hxS_cond : ((∀ i, 0 ≤ x.1 i) ∧ Monotone x.1) ∧ (0 ≤ x.2.1 ∧ ∀ i, 0 ≤ x.2.2 i) := hxS
      simp only [Function.uncurry, ite_eq_left hxS_cond, hxS, true_and, not_true_eq_false,
        false_and, or_false, clrStatFromChiSq, Set.mem_ofPred_eq]
      change t ≤ (x.2.1 + ∑ i, x.2.2 i) - muMin x.1 (prependCoord x.2.1 x.2.2) ↔
        0 ≤ x.2.1 + ∑ i, x.2.2 i - t ∧
          (x.1 ⟨0, hm⟩ ≤ x.2.1 + ∑ i, x.2.2 i - t ∨
            0 ≤ secularFun x.1 (prependCoord x.2.1 x.2.2) (x.2.1 + ∑ i, x.2.2 i - t))
      exact (le_sub_comm (a := t) (b := x.2.1 + ∑ i, x.2.2 i)
        (c := muMin x.1 (prependCoord x.2.1 x.2.2))).trans hiff
    · have hxS_cond : ¬(((∀ i, 0 ≤ x.1 i) ∧ Monotone x.1) ∧ (0 ≤ x.2.1 ∧ ∀ i, 0 ≤ x.2.2 i)) :=
        hxS
      simp only [Function.uncurry, ite_eq_right hxS_cond, hxS, false_and, not_false_eq_true,
        true_and, false_or, Set.mem_ofPred_eq]
  rw [hpre]
  refine (hS_meas.inter ?_).union
    (hS_meas.compl.inter (measurableSet_le measurable_const measurable_const))
  have hdiff_meas : Measurable fun x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) ↦
      (x.2.1 + ∑ i, x.2.2 i) - t := hsum_meas.sub measurable_const
  have hsec_meas : Measurable fun x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) ↦
      secularFun x.1 (prependCoord x.2.1 x.2.2) ((x.2.1 + ∑ i, x.2.2 i) - t) := by
    have hq_meas : Measurable fun x : (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) ↦
        prependCoord x.2.1 x.2.2 := (measurable_prependCoord_prod m).comp measurable_snd
    refine (hdiff_meas.sub
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp hq_meas)).sub ?_
    exact Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i.succ).comp hq_meas)).div
        (hdiff_meas.sub ((measurable_pi_apply i).comp measurable_fst))
  exact (measurableSet_le measurable_const hdiff_meas).inter
    ((measurableSet_le ((measurable_pi_apply ⟨0, hm⟩).comp measurable_fst) hdiff_meas).union
      (measurableSet_le measurable_const hsec_meas))

/-- Markov kernel `λ ↦ clrLimitLaw k m λ` on monotone nonnegative concentration eigenvalues
`λ : Fin m → ℝ`, extended by `χ²(m)` off the monotone nonnegative cone so it is a Markov
kernel everywhere on `Fin m → ℝ` (`\label{theorem:1}`, `main.tex:98-100`). -/
def clrLimitKernel (k m : ℕ) (hm : m ≤ k) : ProbabilityTheory.Kernel (Fin m → ℝ) ℝ where
  toFun lam :=
    if (∀ i, 0 ≤ lam i) ∧ Monotone lam then clrLimitLaw k m lam
    else TauCeti.Probability.chiSquaredMeasure m
  measurable' := by
    by_cases hm0 : 0 < m
    · let f : (Fin m → ℝ) → (ℝ × (Fin m → ℝ)) → ℝ := fun lam p ↦
        if ((∀ i, 0 ≤ lam i) ∧ Monotone lam) ∧ (0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i) then
          clrStatFromChiSq lam p
        else 0
      let _ : IsProbabilityMeasure (chiSquaredProdMeasure k m) :=
        isProbabilityMeasure_chiSquaredProdMeasure hm
      have hf_meas : Measurable (fun lam : Fin m → ℝ ↦ (chiSquaredProdMeasure k m).map (f lam)) :=
        TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
          (measurable_uncurry_clrStatFromChiSq_restricted hm0)
      have heq : (fun lam : Fin m → ℝ ↦
          if (∀ i, 0 ≤ lam i) ∧ Monotone lam then clrLimitLaw k m lam
          else TauCeti.Probability.chiSquaredMeasure m) =
          fun lam : Fin m → ℝ ↦
            if (∀ i, 0 ≤ lam i) ∧ Monotone lam then (chiSquaredProdMeasure k m).map (f lam)
            else TauCeti.Probability.chiSquaredMeasure m := by
        funext lam
        split_ifs with hlam
        · rw [clrLimitLaw]; refine Measure.map_congr ?_
          filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p hp; simp [f, hlam, hp]
        · rfl
      rw [heq]; exact Measurable.ite (measurableSet_nonneg_monotone m) hf_meas measurable_const
    · have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hm_eq; exact Subsingleton.measurable

/-- On monotone nonnegative eigenvalue vectors `λ`, `clrLimitKernel k m hm λ` agrees with
`clrLimitLaw k m λ`. -/
theorem clrLimitKernel_apply_of_monotone (k m : ℕ) (hm : m ≤ k) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    clrLimitKernel k m hm lam = clrLimitLaw k m lam :=
  ite_eq_left ⟨hlam, hmono⟩

/-- `clrLimitKernel k m hm` is a Markov kernel for all `m ≤ k`. -/
theorem isMarkovKernel_clrLimitKernel (k m : ℕ) (hm : m ≤ k) :
    ProbabilityTheory.IsMarkovKernel (clrLimitKernel k m hm) := by
  refine ⟨fun lam ↦ ?_⟩
  change IsProbabilityMeasure (if (∀ i, 0 ≤ lam i) ∧ Monotone lam then clrLimitLaw k m lam
    else TauCeti.Probability.chiSquaredMeasure m)
  split_ifs with hlam
  · exact isProbabilityMeasure_clrLimitLaw hm hlam.1 hlam.2
  · exact TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)

/-! ### Section 2: Moreira (2003) Closed Form for `m = 1` (`\label{cor:1}`) -/

/-- Moreira (2003) asymptotic distribution `Γ(k - 1, 1, λ₁)` of the CLR test statistic for a
single endogenous variable `m = 1` (`\label{cor:1}`, `main.tex:214`). -/
def moreiraLimitLaw (k : ℕ) (lam1 : ℝ) : Measure ℝ :=
  ((TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - 1)).prod
    (TauCeti.Probability.chiSquaredMeasure 1)).map
    fun p : ℝ × ℝ ↦ (p.1 + p.2 - lam1 + √((p.1 + p.2 + lam1) ^ 2 - 4 * p.1 * lam1)) / 2

private lemma measurable_moreiraFormula (lam1 : ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      (p.1 + p.2 - lam1 + √((p.1 + p.2 + lam1) ^ 2 - 4 * p.1 * lam1)) / 2 := by fun_prop

/-- For `1 ≤ k`, `moreiraLimitLaw k lam1` is a Borel probability measure. -/
theorem isProbabilityMeasure_moreiraLimitLaw {k : ℕ} (hk : 1 ≤ k) (lam1 : ℝ) :
    IsProbabilityMeasure (moreiraLimitLaw k lam1) := by
  have hk' : 0 ≤ (k : ℝ) - 1 := by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk'
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_moreiraFormula lam1).aemeasurable).2 inferInstance

/-- **Moreira (2003) closed form (`\label{cor:1}`, `main.tex:205-215`).** For `m = 1`, `1 ≤ k`, and
`0 ≤ λ₁`, `clrLimitLaw k 1 λ = moreiraLimitLaw k (λ 0)`. -/
theorem clrLimitLaw_finOne_eq_moreiraLimitLaw (k : ℕ) (hk : 1 ≤ k)
    {lam : Fin 1 → ℝ} (hlam : 0 ≤ lam 0) :
    clrLimitLaw k 1 lam = moreiraLimitLaw k (lam 0) := by
  have hk' : 0 ≤ (k : ℝ) - 1 := by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk'
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let g : ℝ × (Fin 1 → ℝ) → ℝ × ℝ := Prod.map id (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving g (chiSquaredProdMeasure k 1)
      ((TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - 1)).prod
        (TauCeti.Probability.chiSquaredMeasure 1)) := by
    rw [chiSquaredProdMeasure, show ((k : ℝ) - (1 : ℕ)) = (k : ℝ) - 1 by simp]
    exact (MeasurePreserving.id (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - 1))).prod
      (MeasureTheory.measurePreserving_funUnique
        (TauCeti.Probability.chiSquaredMeasure 1) (Fin 1))
  rw [moreiraLimitLaw, ← hmp.map_eq,
    Measure.map_map (measurable_moreiraFormula (lam 0)) hmp.measurable, clrLimitLaw]
  refine Measure.map_congr ?_
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k 1] with p ⟨hp0, hp⟩
  have hsum := sum_sub_muMin_finOne_eq hlam (prependCoord_nonneg hp0 hp)
  rw [Fin.sum_univ_two] at hsum
  simp only [clrStatFromChiSq, prependCoord, Fin.sum_univ_one, Fin.cases_zero,
    Function.comp_apply, g, MeasurableEquiv.funUnique_apply] at hsum ⊢
  exact hsum

/-! ### Section 3: Kleibergen (2007) Upper Bound (`\label{cor:2}`) and Strict Dominance -/

/-- Kleibergen (2007) stochastic upper bound distribution `Γ(k - m, m, λ₁)` (`\label{cor:2}`,
`main.tex:232`). -/
def kleibergenUpperLaw (k m : ℕ) (lam1 : ℝ) : Measure ℝ :=
  ((TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)).prod
    (TauCeti.Probability.chiSquaredMeasure m)).map
    fun p : ℝ × ℝ ↦ (p.1 + p.2 - lam1 + √((p.1 + p.2 + lam1) ^ 2 - 4 * p.1 * lam1)) / 2

/-- For `m ≤ k`, `kleibergenUpperLaw k m lam1` is a Borel probability measure. -/
theorem isProbabilityMeasure_kleibergenUpperLaw {k m : ℕ} (hm : m ≤ k) (lam1 : ℝ) :
    IsProbabilityMeasure (kleibergenUpperLaw k m lam1) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
      (sub_nonneg.mpr (Nat.cast_le.mpr hm))
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure m) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_moreiraFormula lam1).aemeasurable).2 inferInstance

/-- For `m = 1`, Moreira's law and Kleibergen's upper-bound law coincide (`main.tex:204`). -/
theorem moreiraLimitLaw_eq_kleibergenUpperLaw_one (k : ℕ) (lam1 : ℝ) :
    moreiraLimitLaw k lam1 = kleibergenUpperLaw k 1 lam1 := by
  simp [moreiraLimitLaw, kleibergenUpperLaw]

private lemma map_sum_pi_chiSquared_one (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map
      (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i) =
    TauCeti.Probability.chiSquaredMeasure m := by
  let P := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hind : ProbabilityTheory.iIndepFun (fun (i : Fin m) (y : Fin m → ℝ) ↦ y i) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin m, ProbabilityTheory.HasLaw (fun y : Fin m → ℝ ↦ y i)
      (TauCeti.Probability.chiSquaredMeasure 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) i).map_eq⟩
  simpa using (TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hind hlaw).map_eq

private lemma map_prod_sum_chiSquaredProdMeasure (k m : ℕ) :
    (chiSquaredProdMeasure k m).map (fun p : ℝ × (Fin m → ℝ) ↦ (p.1, ∑ i : Fin m, p.2 i)) =
      (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)).prod
        (TauCeti.Probability.chiSquaredMeasure m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hsum_meas : Measurable (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hprod :
      ((TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)).map id).prod
        ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map
          (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i)) =
      (chiSquaredProdMeasure k m).map (Prod.map id (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i)) :=
    Measure.map_prod_map _ _ measurable_id hsum_meas
  rw [Measure.map_id, map_sum_pi_chiSquared_one m] at hprod; exact hprod.symm

private lemma sub_moreiraRootMinus_eq {lam1 q0 s : ℝ}
    (hlam : 0 ≤ lam1) (hq0 : 0 ≤ q0) (hs : 0 ≤ s) :
    (q0 + s) - moreiraRootMinus lam1 q0 s =
      (q0 + s - lam1 + √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1)) / 2 := by
  let lam' : Fin 1 → ℝ := fun _ ↦ lam1
  let q' : Fin 2 → ℝ := ![q0, s]
  have hq' : ∀ j : Fin 2, 0 ≤ q' j := fun j ↦ by fin_cases j <;> assumption
  have h1 := sum_sub_muMin_finOne_eq (lam := lam') (q := q') hlam hq'
  have h2 := muMin_finOne_eq_moreiraRootMinus (lam := lam') (q := q') hlam hq'
  rw [Fin.sum_univ_two] at h1
  simp only [q', lam', Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2; linarith

private lemma aemeasurable_kleibergenStat (k m : ℕ) {lam1 : ℝ} (hlam1 : 0 ≤ lam1) :
    AEMeasurable (fun p : ℝ × (Fin m → ℝ) ↦
      (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus lam1 p.1 (∑ i : Fin m, p.2 i))
      (chiSquaredProdMeasure k m) := by
  let g : ℝ × (Fin m → ℝ) → ℝ × ℝ := fun p ↦ (p.1, ∑ i : Fin m, p.2 i)
  have hg_meas : Measurable g := measurable_fst.prodMk
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
  refine ⟨(fun u : ℝ × ℝ ↦
      (u.1 + u.2 - lam1 + √((u.1 + u.2 + lam1) ^ 2 - 4 * u.1 * lam1)) / 2) ∘ g,
    (measurable_moreiraFormula lam1).comp hg_meas, ?_⟩
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
  have h := sub_moreiraRootMinus_eq hlam1 hp0
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hp i)
  simpa [g] using h

private lemma kleibergenUpperLaw_eq_map_moreiraRootMinus (k m : ℕ) (hm0 : 0 < m)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    kleibergenUpperLaw k m (lam ⟨0, hm0⟩) =
      (chiSquaredProdMeasure k m).map fun p : ℝ × (Fin m → ℝ) ↦
        (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i) := by
  let g : ℝ × (Fin m → ℝ) → ℝ × ℝ := fun p ↦ (p.1, ∑ i : Fin m, p.2 i)
  have hg_meas : Measurable g := measurable_fst.prodMk
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
  rw [kleibergenUpperLaw, ← map_prod_sum_chiSquaredProdMeasure k m,
    Measure.map_map (measurable_moreiraFormula (lam ⟨0, hm0⟩)) hg_meas]
  refine Measure.map_congr ?_
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
  have h := (sub_moreiraRootMinus_eq (hlam ⟨0, hm0⟩) hp0
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hp i)).symm
  simpa [g] using h

/-- Almost-surely ordered coupling between `clrLimitLaw k m λ` and
`kleibergenUpperLaw k m (λ 0)` realized on the common probability space
`chiSquaredProdMeasure k m` (`\label{cor:2}`, `main.tex:254-261`). -/
theorem clrLimitLaw_kleibergenUpperLaw_isMonotoneCoupling (k m : ℕ) (hm0 : 0 < m) (hmk : m ≤ k)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    ProbabilityTheory.IsMonotoneCoupling
      ((chiSquaredProdMeasure k m).map fun p : ℝ × (Fin m → ℝ) ↦
        (clrStatFromChiSq lam p,
          (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i)))
      (clrLimitLaw k m lam) (kleibergenUpperLaw k m (lam ⟨0, hm0⟩)) := by
  let _ : IsProbabilityMeasure (chiSquaredProdMeasure k m) :=
    isProbabilityMeasure_chiSquaredProdMeasure hmk
  have hX_meas := aemeasurable_clrStatFromChiSq k m hlam hmono
  have hY_meas := aemeasurable_kleibergenStat k m (hlam ⟨0, hm0⟩)
  refine ProbabilityTheory.isMonotoneCoupling_iff.2 ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hX_meas.prodMk hY_meas), clrLimitLaw]; rfl
  · rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hX_meas.prodMk hY_meas), kleibergenUpperLaw_eq_map_moreiraRootMinus k m hm0 hlam]; rfl
  · rw [ae_map_iff (hX_meas.prodMk hY_meas) (measurableSet_le measurable_fst measurable_snd)]
    filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
    have hle := moreiraRootMinus_le_muMin hlam (prependCoord_nonneg hp0 hp) hmono hm0
    rw [clrStatFromChiSq]
    change (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (prependCoord p.1 p.2) ≤
      (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i)
    simp only [prependCoord_zero, prependCoord_succ] at hle; linarith

/-- **Kleibergen (2007) stochastic upper bound (`\label{cor:2}`, `main.tex:227-261`).** For
`0 < m ≤ k` and monotone nonnegative `λ : Fin m → ℝ`, `clrLimitLaw k m λ` is first-order
stochastically dominated by `kleibergenUpperLaw k m (λ 0)`. -/
theorem clrLimitLaw_isStochasticallyDominated_kleibergenUpperLaw (k m : ℕ) (hm0 : 0 < m)
    (hmk : m ≤ k) {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    ProbabilityTheory.IsStochasticallyDominated
      (clrLimitLaw k m lam) (kleibergenUpperLaw k m (lam ⟨0, hm0⟩)) :=
  (clrLimitLaw_kleibergenUpperLaw_isMonotoneCoupling k m hm0 hmk hlam hmono
    ).isStochasticallyDominated

/-- Upper-tail inequality `P_{exact}(X > x) ≤ P_{Kleibergen}(X > x)` for every `x : ℝ`
(`\label{cor:2}`, `main.tex:231`). -/
theorem clrLimitLaw_Ioi_le_kleibergenUpperLaw_Ioi (k m : ℕ) (hm0 : 0 < m) (hmk : m ≤ k)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) (x : ℝ) :
    clrLimitLaw k m lam (Set.Ioi x) ≤ kleibergenUpperLaw k m (lam ⟨0, hm0⟩) (Set.Ioi x) :=
  (clrLimitLaw_isStochasticallyDominated_kleibergenUpperLaw k m hm0 hmk hlam hmono
    ).measure_upperSet_le measurableSet_Ioi (IsUpperSet.Ioi x)

private lemma continuousAt_muMin_of_pos {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) (hm : 0 < m) (hlam0_pos : 0 < lam ⟨0, hm⟩)
    {q₀ : Fin (m + 1) → ℝ} (hq₀ : ∀ j, 0 < q₀ j) :
    ContinuousAt (muMin lam) q₀ := by
  have hq₀_nn : ∀ j, 0 ≤ q₀ j := fun j ↦ (hq₀ j).le
  have hlt_lam : muMin lam q₀ < lam ⟨0, hm⟩ := by
    by_contra hge
    have ht := tendsto_secularFun_atTop hlam hq₀_nn hmono hm
      (mul_pos hlam0_pos (hq₀ ⟨1, Nat.succ_lt_succ hm⟩))
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (((tendsto_atTop.mp ht 1).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds hlam0_pos))).and self_mem_nhdsWithin).exists
    have hle_u := (muMin_le_iff hlam hq₀_nn hmono hm u).mpr
      ⟨(mem_Ioi.mp hu2).le, Or.inr (by linarith)⟩
    linarith [mem_Iio.mp hu3]
  have hg_cont (t : ℝ) : Continuous fun q : Fin (m + 1) → ℝ ↦ secularFun lam q t := by
    change Continuous fun q : Fin (m + 1) → ℝ ↦
      (t - ∑ j : Fin (m + 1), q j) - ∑ i : Fin m, (lam i * q i.succ) / (t - lam i)
    fun_prop
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ε' := min (ε / 2) ((lam ⟨0, hm⟩ - muMin lam q₀) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt_lam))
  have hhi_lt : muMin lam q₀ + ε' < lam ⟨0, hm⟩ := by
    have : ε' ≤ (lam ⟨0, hm⟩ - muMin lam q₀) / 2 := min_le_right _ _; linarith
  have hg_zero := secularFun_muMin hlam hq₀_nn hmono hm hlt_lam
  have hg_hi_pos : 0 < secularFun lam q₀ (muMin lam q₀ + ε') := by
    have := strictMonoOn_secularFun hlam hq₀_nn hmono hm
      (mem_Iio.mpr hlt_lam) (mem_Iio.mpr hhi_lt) (by linarith)
    linarith
  have hev_hi : ∀ᶠ q in 𝓝 q₀, 0 < secularFun lam q (muMin lam q₀ + ε') :=
    (hg_cont (muMin lam q₀ + ε')).continuousAt.eventually (Ioi_mem_nhds hg_hi_pos)
  have hev_pos : ∀ᶠ q in 𝓝 q₀, ∀ j : Fin (m + 1), 0 < q j :=
    eventually_all.2 fun j ↦ (continuous_apply j).continuousAt.eventually (Ioi_mem_nhds (hq₀ j))
  have hev_lo : ∀ᶠ q in 𝓝 q₀, muMin lam q₀ - ε' ≤ muMin lam q := by
    by_cases hlo_pos : 0 < muMin lam q₀ - ε'
    · have hlo_lt_lam : muMin lam q₀ - ε' < lam ⟨0, hm⟩ := by linarith
      have hg_lo_neg : secularFun lam q₀ (muMin lam q₀ - ε') < 0 := by
        have := strictMonoOn_secularFun hlam hq₀_nn hmono hm
          (mem_Iio.mpr hlo_lt_lam) (mem_Iio.mpr hlt_lam) (by linarith)
        linarith
      have hev_g : ∀ᶠ q in 𝓝 q₀, secularFun lam q (muMin lam q₀ - ε') < 0 :=
        (hg_cont (muMin lam q₀ - ε')).continuousAt.eventually (Iio_mem_nhds hg_lo_neg)
      filter_upwards [hev_g, hev_pos] with q hgq hqp
      by_contra! hlt_q
      have hle_t := (muMin_le_iff hlam (fun j ↦ (hqp j).le) hmono hm (muMin lam q₀ - ε')).mp
        hlt_q.le
      rcases hle_t.2 with h1 | h2 <;> linarith
    · filter_upwards [hev_pos] with q hqp
      linarith [muMin_nonneg (lam := lam) (fun j ↦ (hqp j).le)]
  have hev_all : ∀ᶠ q in 𝓝 q₀, dist (muMin lam q) (muMin lam q₀) < ε := by
    filter_upwards [hev_hi, hev_lo, hev_pos] with q hghi hglo hqp
    have hup : muMin lam q ≤ muMin lam q₀ + ε' :=
      (muMin_le_iff hlam (fun j ↦ (hqp j).le) hmono hm (muMin lam q₀ + ε')).mpr
        ⟨by linarith [muMin_nonneg (lam := lam) hq₀_nn], Or.inr hghi.le⟩
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  exact Metric.eventually_nhds_iff.mp hev_all

private lemma chiSquaredMeasure_Ioo_ball_pos {d x δ : ℝ} (hd : 0 < d) (hx : 0 < x) (hδ : 0 < δ) :
    0 < TauCeti.Probability.chiSquaredMeasure d (Set.Ioo (x - δ) (x + δ)) := by
  let δ' := min δ (x / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (half_pos hx)
  have ha : 0 ≤ x - δ' := by linarith [min_le_right δ (x / 2)]
  have hsub' : Set.Ioo (x - δ') (x + δ') ⊆ Set.Ioo (x - δ) (x + δ) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left δ (x / 2)]) (by linarith [min_le_left δ (x / 2)])
  refine lt_of_lt_of_le ?_ (measure_mono hsub')
  rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hd,
    withDensity_apply _ measurableSet_Ioo,
    lintegral_pos_iff_support (TauCeti.Probability.measurable_chiSquaredPDF d)]
  have hsupp : Set.Ioo (x - δ') (x + δ') ⊆
      Function.support (TauCeti.Probability.chiSquaredPDF d) := by
    intro t ht
    rw [Function.mem_support, TauCeti.Probability.chiSquaredPDF_of_nonneg (ha.trans ht.1.le),
      ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (mul_pos (rpow_pos_of_pos (ha.trans_lt ht.1) _) (Real.exp_pos _))
      (mul_pos (rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (half_pos hd)))
  have hvol : 0 < volume (Set.Ioo (x - δ') (x + δ')) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
  rw [← Measure.restrict_apply_self] at hvol
  exact hvol.trans_le (measure_mono hsupp)

private lemma chiSquaredProdMeasure_pos_of_isOpen_nonempty {k m : ℕ} (hmk : m < k)
    {W : Set (ℝ × (Fin m → ℝ))} (hW_open : IsOpen W)
    (hW_sub : W ⊆ {p : ℝ × (Fin m → ℝ) | 0 < p.1 ∧ ∀ i : Fin m, 0 < p.2 i})
    (hW_ne : W.Nonempty) :
    0 < chiSquaredProdMeasure k m W := by
  obtain ⟨p₀, hp₀⟩ := hW_ne
  rw [isOpen_prod_iff] at hW_open
  obtain ⟨U, V, hU_open, hV_open, hp₀U, hp₀V, hUV⟩ := hW_open p₀.1 p₀.2 hp₀
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hU_open p₀.1 hp₀U
  rw [isOpen_pi_iff'] at hV_open
  obtain ⟨u, hu_open, hu_sub⟩ := hV_open p₀.2 hp₀V
  choose δ hδ_pos hδ_sub using fun i : Fin m ↦
    Metric.isOpen_iff.mp (hu_open i).1 (p₀.2 i) (hu_open i).2
  let B0 : Set ℝ := Set.Ioo (p₀.1 - δ₀) (p₀.1 + δ₀)
  let Bpi : Set (Fin m → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (p₀.2 i - δ i) (p₀.2 i + δ i)
  have hB_sub : B0 ×ˢ Bpi ⊆ W := by
    refine (Set.prod_mono ?_ ?_).trans hUV
    · intro t ht
      refine hδ₀_sub (Metric.mem_ball.2 ?_)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    · intro y hy
      refine hu_sub fun i _ ↦ hδ_sub i (Metric.mem_ball.2 ?_)
      have hyi := hy i (Set.mem_univ i)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyi.1, hyi.2]
  have hp₀_pos := hW_sub hp₀
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine lt_of_lt_of_le ?_ (measure_mono hB_sub)
  rw [chiSquaredProdMeasure, Measure.prod_prod, Measure.pi_pi]
  exact ENNReal.mul_pos
    (chiSquaredMeasure_Ioo_ball_pos (sub_pos.mpr (Nat.cast_lt.mpr hmk)) hp₀_pos.1 hδ₀_pos).ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (chiSquaredMeasure_Ioo_ball_pos zero_lt_one (hp₀_pos.2 i) (hδ_pos i)).ne')

private lemma exists_witness_clrStat_lt_and_gt_moreira {m : ℕ} (hm0 : 0 < m)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (hlam0_pos : 0 < lam ⟨0, hm0⟩) (hne_const : ∃ i : Fin m, lam ⟨0, hm0⟩ < lam i)
    {x : ℝ} (hx : 0 < x) :
    ∃ p : ℝ × (Fin m → ℝ), (0 < p.1 ∧ ∀ i : Fin m, 0 < p.2 i) ∧
      clrStatFromChiSq lam p < x ∧
      x < (p.1 + ∑ i : Fin m, p.2 i) -
        moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i) := by
  let lam0 := lam ⟨0, hm0⟩
  let muStar := lam0 / 2
  have hmuStar_pos : 0 < muStar := half_pos hlam0_pos
  have hden_pos (i : Fin m) : 0 < lam i - muStar := by
    have hli : lam0 ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
    dsimp only [muStar, lam0] at hli ⊢; linarith
  let CX : ℝ := ∑ i : Fin m, lam i / (lam i - muStar)
  have hCX_pos : 0 < CX := Finset.sum_pos (fun i _ ↦ div_pos
    (hlam0_pos.trans_le (hmono (Fin.le_def.mpr (Nat.zero_le _)))) (hden_pos i))
    ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  let qRay : ℝ → ℝ × (Fin m → ℝ) := fun t ↦
    (muStar + t * ∑ i : Fin m, muStar / (lam i - muStar), fun _ ↦ t)
  have hqRay_pos {t : ℝ} (ht : 0 < t) :
      0 < (qRay t).1 ∧ ∀ i : Fin m, 0 < (qRay t).2 i := by
    refine ⟨?_, fun _ ↦ ht⟩
    have hsum_nn : 0 ≤ ∑ i : Fin m, muStar / (lam i - muStar) :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ div_nonneg hmuStar_pos.le (hden_pos i).le
    have : 0 ≤ t * ∑ i : Fin m, muStar / (lam i - muStar) := mul_nonneg ht.le hsum_nn
    dsimp only [qRay]; linarith
  have hmu_ray {t : ℝ} (ht : 0 < t) :
      muMin lam (prependCoord (qRay t).1 (qRay t).2) = muStar := by
    have hq_nn := prependCoord_nonneg (hqRay_pos ht).1.le fun i ↦ ((hqRay_pos ht).2 i).le
    have hg_zero : secularFun lam (prependCoord (qRay t).1 (qRay t).2) muStar = 0 := by
      change (muStar - ∑ j : Fin (m + 1), prependCoord (qRay t).1 (qRay t).2 j) -
        ∑ i : Fin m, (lam i * (prependCoord (qRay t).1 (qRay t).2) i.succ) /
          (muStar - lam i) = 0
      rw [Fin.sum_univ_succ]
      have hdiff_i (i : Fin m) :
          t + (lam i * t) / (muStar - lam i) = -(t * (muStar / (lam i - muStar))) := by
        have hd1 : muStar - lam i ≠ 0 := sub_ne_zero.mpr (sub_pos.mp (hden_pos i)).ne
        have hd2 : lam i - muStar ≠ 0 := (hden_pos i).ne'; field_simp [hd1, hd2]; ring
      have hsum_comb :
          (∑ _ : Fin m, t) + ∑ i : Fin m, (lam i * t) / (muStar - lam i) =
            -t * ∑ i : Fin m, muStar / (lam i - muStar) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hdiff_i, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      simp only [prependCoord, Fin.cases_zero, Fin.cases_succ, qRay] at hsum_comb ⊢; linarith
    exact (eq_muMin_of_secularFun_eq_zero hlam hq_nn hmono hm0
      hmuStar_pos.le (by dsimp only [muStar, lam0]; linarith) hg_zero).symm
  have hX_ray {t : ℝ} (ht : 0 < t) : clrStatFromChiSq lam (qRay t) = CX * t := by
    rw [clrStatFromChiSq]
    change ((qRay t).1 + ∑ i : Fin m, (qRay t).2 i) -
      muMin lam (prependCoord (qRay t).1 (qRay t).2) = CX * t
    rw [hmu_ray ht]; dsimp only [qRay, CX]
    have hterm (i : Fin m) :
        t * (muStar / (lam i - muStar)) + t = lam i / (lam i - muStar) * t := by
      have hd : lam i - muStar ≠ 0 := (hden_pos i).ne'; field_simp [hd]; ring
    calc
      muStar + t * (∑ i : Fin m, muStar / (lam i - muStar)) + (∑ _ : Fin m, t) - muStar
        = (∑ i : Fin m, t * (muStar / (lam i - muStar))) + ∑ _ : Fin m, t := by
          rw [Finset.mul_sum]; ring
      _ = ∑ i : Fin m, (t * (muStar / (lam i - muStar)) + t) := Finset.sum_add_distrib.symm
      _ = (∑ i : Fin m, lam i / (lam i - muStar)) * t := by simp_rw [hterm, ← Finset.sum_mul]
  let r := x / CX
  have hr_pos : 0 < r := div_pos hx hCX_pos
  let Y : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus lam0 p.1 (∑ i : Fin m, p.2 i)
  have hY_gt_r : x < Y (qRay r) := by
    have hlt := moreiraRootMinus_lt_muMin hlam
      (prependCoord_pos (hqRay_pos hr_pos).1 fun i ↦ (hqRay_pos hr_pos).2 i)
      hmono hm0 hlam0_pos hne_const
    simp only [prependCoord_zero, prependCoord_succ] at hlt
    have hX_eq : clrStatFromChiSq lam (qRay r) = x := by
      rw [hX_ray hr_pos]; exact mul_div_cancel₀ x hCX_pos.ne'
    rw [clrStatFromChiSq] at hX_eq
    change ((qRay r).1 + ∑ i : Fin m, (qRay r).2 i) -
      muMin lam (prependCoord (qRay r).1 (qRay r).2) = x at hX_eq
    dsimp only [Y]; linarith
  have hY_contAt : ContinuousAt (fun t : ℝ ↦ Y (qRay t)) r := by
    let Yformula : ℝ → ℝ := fun t ↦
      ((qRay t).1 + ∑ i : Fin m, (qRay t).2 i - lam0 +
        √(((qRay t).1 + ∑ i : Fin m, (qRay t).2 i + lam0) ^ 2 - 4 * (qRay t).1 * lam0)) / 2
    have hYf_cont : Continuous Yformula := by dsimp only [Yformula, qRay]; fun_prop
    refine hYf_cont.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hr_pos] with t ht
    have hpos_t := hqRay_pos ht
    exact (sub_moreiraRootMinus_eq hlam0_pos.le hpos_t.1.le
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hpos_t.2 i).le)).symm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hY_contAt (Y (qRay r) - x) (by linarith)
  let δ' := min (r / 2) (δ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hr_pos) (half_pos hδ_pos)
  let r' := r - δ'
  have hr'_pos : 0 < r' := by have : δ' ≤ r / 2 := min_le_left _ _; linarith
  have hdist : dist r' r < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; have : δ' ≤ δ / 2 := min_le_right _ _; linarith
  have hY_r' : x < Y (qRay r') := by
    have hval := hδ hdist; rw [Real.dist_eq, abs_lt] at hval; linarith
  have hX_r' : clrStatFromChiSq lam (qRay r') < x := by
    rw [hX_ray hr'_pos]
    exact (mul_lt_mul_of_pos_left (by linarith) hCX_pos).trans_eq (mul_div_cancel₀ x hCX_pos.ne')
  exact ⟨qRay r', hqRay_pos hr'_pos, hX_r', hY_r'⟩

/-- **Strict stochastic dominance (`§4`, `main.tex:284`).** When `0 < m < k`, `0 < λ₁`, and not
all eigenvalues `λ₁, …, λₘ` are equal, `clrLimitLaw k m λ` is strictly stochastically smaller
than Kleibergen's bound `kleibergenUpperLaw k m λ₁`: for every `x > 0`,
`P_{exact}(X > x) < P_{Kleibergen}(X > x)`. -/
theorem clrLimitLaw_Ioi_lt_kleibergenUpperLaw_Ioi
    (k m : ℕ) (hm0 : 0 < m) (hmk : m < k)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (hlam0_pos : 0 < lam ⟨0, hm0⟩) (hne_const : ∃ i : Fin m, lam ⟨0, hm0⟩ < lam i)
    {x : ℝ} (hx : 0 < x) :
    clrLimitLaw k m lam (Set.Ioi x) < kleibergenUpperLaw k m (lam ⟨0, hm0⟩) (Set.Ioi x) := by
  let P := chiSquaredProdMeasure k m
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_chiSquaredProdMeasure hmk.le
  let X : ℝ × (Fin m → ℝ) → ℝ := clrStatFromChiSq lam
  let Y : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i)
  have hX_meas := aemeasurable_clrStatFromChiSq k m hlam hmono
  have hY_meas := aemeasurable_kleibergenStat k m (hlam ⟨0, hm0⟩)
  let A : Set (ℝ × (Fin m → ℝ)) := {p | x < X p}
  let B : Set (ℝ × (Fin m → ℝ)) := {p | x < Y p}
  let Upos : Set (ℝ × (Fin m → ℝ)) := {p | 0 < p.1 ∧ ∀ i : Fin m, 0 < p.2 i}
  let W : Set (ℝ × (Fin m → ℝ)) := Upos ∩ {p | X p < x ∧ x < Y p}
  have hUpos_open : IsOpen Upos := by
    have h1 : IsOpen {p : ℝ × (Fin m → ℝ) | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × (Fin m → ℝ) | ∀ i : Fin m, 0 < p.2 i} := by
      rw [show {p : ℝ × (Fin m → ℝ) | ∀ i : Fin m, 0 < p.2 i} = ⋂ i : Fin m, {p | 0 < p.2 i} by
        ext; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
    exact h1.inter h2
  have hW_open : IsOpen W := by
    have hX_contOn : ContinuousOn X Upos := by
      intro p hp
      let prepend : ℝ × (Fin m → ℝ) → Fin (m + 1) → ℝ := fun r ↦ prependCoord r.1 r.2
      have hcases_cont : Continuous prepend :=
        continuous_pi fun j ↦ Fin.cases continuous_fst
          (fun i ↦ (continuous_apply i).comp continuous_snd) j
      have hmu_cont : ContinuousAt ((muMin lam) ∘ prepend) p :=
        ContinuousAt.comp (g := muMin lam) (f := prepend) (x := p)
          (continuousAt_muMin_of_pos hlam hmono hm0 hlam0_pos (prependCoord_pos hp.1 hp.2))
          hcases_cont.continuousAt
      have hsum_cont : Continuous fun r : ℝ × (Fin m → ℝ) ↦ r.1 + ∑ i : Fin m, r.2 i := by fun_prop
      exact (hsum_cont.continuousAt.sub hmu_cont).continuousWithinAt
    have hY_contOn : ContinuousOn Y Upos := by
      let Yf : ℝ × (Fin m → ℝ) → ℝ := fun r ↦
        (r.1 + ∑ i : Fin m, r.2 i - lam ⟨0, hm0⟩ +
          √((r.1 + ∑ i : Fin m, r.2 i + lam ⟨0, hm0⟩) ^ 2 - 4 * r.1 * lam ⟨0, hm0⟩)) / 2
      have hYf_cont : Continuous Yf := by dsimp only [Yf]; fun_prop
      refine hYf_cont.continuousOn.congr fun p hp ↦ ?_
      exact sub_moreiraRootMinus_eq (hlam ⟨0, hm0⟩) hp.1.le
        (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hp.2 i).le)
    have h1 : IsOpen (Upos ∩ X ⁻¹' Set.Iio x) :=
      hX_contOn.isOpen_inter_preimage hUpos_open isOpen_Iio
    have h2 : IsOpen (Upos ∩ Y ⁻¹' Set.Ioi x) :=
      hY_contOn.isOpen_inter_preimage hUpos_open isOpen_Ioi
    convert h1.inter h2 using 1; ext p; simp [W, and_left_comm, and_assoc]
  have hW_ne : W.Nonempty := by
    obtain ⟨p, hp1, hp2, hp3⟩ :=
      exists_witness_clrStat_lt_and_gt_moreira hm0 hlam hmono hlam0_pos hne_const hx
    exact ⟨p, hp1, hp2, hp3⟩
  have hW_pos : 0 < P W :=
    chiSquaredProdMeasure_pos_of_isOpen_nonempty hmk hW_open Set.inter_subset_left hW_ne
  have hA_eq : clrLimitLaw k m lam (Set.Ioi x) = P A := by
    rw [clrLimitLaw, Measure.map_apply_of_aemeasurable hX_meas measurableSet_Ioi]; rfl
  have hB_eq : kleibergenUpperLaw k m (lam ⟨0, hm0⟩) (Set.Ioi x) = P B := by
    rw [kleibergenUpperLaw_eq_map_moreiraRootMinus k m hm0 hlam,
      Measure.map_apply_of_aemeasurable hY_meas measurableSet_Ioi]; rfl
  rw [hA_eq, hB_eq]
  let Qnn : Set (ℝ × (Fin m → ℝ)) := {p | 0 ≤ p.1 ∧ ∀ i : Fin m, 0 ≤ p.2 i}
  have hAQ_eq_A : P (A ∩ Qnn) = P A := by
    refine measure_congr ?_
    filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p hp
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp⟩⟩
  have hAQW_disj : Disjoint (A ∩ Qnn) W :=
    Set.disjoint_left.2 fun p hpA hpW ↦ not_lt_of_ge hpA.1.le hpW.2.1
  have hAQW_sub_B : (A ∩ Qnn) ∪ W ⊆ B := by
    rintro p (⟨hpA, hp_nn⟩ | hpW)
    · have hle := moreiraRootMinus_le_muMin hlam (prependCoord_nonneg hp_nn.1 hp_nn.2) hmono hm0
      simp only [prependCoord_zero, prependCoord_succ] at hle
      simp only [A, B, X, Y, Set.mem_ofPred_eq, clrStatFromChiSq] at hpA ⊢
      change x < (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (prependCoord p.1 p.2) at hpA; linarith
    · exact hpW.2.2
  calc
    P A = P (A ∩ Qnn) := hAQ_eq_A.symm
    _ < P (A ∩ Qnn) + P W := ENNReal.lt_add_right (measure_ne_top P (A ∩ Qnn)) hW_pos.ne'
    _ = P ((A ∩ Qnn) ∪ W) := (measure_union₀ hW_open.nullMeasurableSet hAQW_disj.aedisjoint).symm
    _ ≤ P B := measure_mono hAQW_sub_B

/-- For `0 < m < k`, `0 < λ₁`, and non-constant eigenvalues `λ`, the exact CLR limit law and
Kleibergen's upper-bound law are distinct (`§4`, `main.tex:284`). -/
theorem not_clrLimitLaw_eq_kleibergenUpperLaw
    (k m : ℕ) (hm0 : 0 < m) (hmk : m < k)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (hlam0_pos : 0 < lam ⟨0, hm0⟩) (hne_const : ∃ i : Fin m, lam ⟨0, hm0⟩ < lam i) :
    clrLimitLaw k m lam ≠ kleibergenUpperLaw k m (lam ⟨0, hm0⟩) := by
  intro heq
  have hlt := clrLimitLaw_Ioi_lt_kleibergenUpperLaw_Ioi k m hm0 hmk hlam hmono hlam0_pos hne_const
    zero_lt_one
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- **Sharpness of Kleibergen's upper bound when all eigenvalues coincide
(`main.tex:42, 254, 310`)**: if `λᵢ = λ₀` for every `i`, then `clrLimitLaw k m λ` equals
`kleibergenUpperLaw k m (λ 0)` identically. -/
theorem clrLimitLaw_eq_kleibergenUpperLaw_of_const (k m : ℕ) (hm0 : 0 < m)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hconst : ∀ i : Fin m, lam i = lam ⟨0, hm0⟩) :
    clrLimitLaw k m lam = kleibergenUpperLaw k m (lam ⟨0, hm0⟩) := by
  rw [kleibergenUpperLaw_eq_map_moreiraRootMinus k m hm0 hlam, clrLimitLaw]
  refine Measure.map_congr ?_
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
  have heq := moreiraRootMinus_eq_muMin_of_const hlam (prependCoord_nonneg hp0 hp) hm0 hconst
  simp only [prependCoord_zero, prependCoord_succ] at heq
  rw [clrStatFromChiSq]
  change (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (prependCoord p.1 p.2) =
    (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i)
  rw [← heq]

/-- In the just-identified case `m = k`, `q₀ ~ χ²(0) = δ₀`, so `μ_min = μ_- = 0` almost surely
and `clrLimitLaw k k λ = kleibergenUpperLaw k k (λ 0)`. -/
theorem clrLimitLaw_eq_kleibergenUpperLaw_of_eq (k m : ℕ) (hm0 : 0 < m) (hm_eq : m = k)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    clrLimitLaw k m lam = kleibergenUpperLaw k m (lam ⟨0, hm0⟩) := by
  subst hm_eq
  rw [kleibergenUpperLaw_eq_map_moreiraRootMinus m m hm0 hlam, clrLimitLaw]
  refine Measure.map_congr ?_
  have hfst0 : ∀ᵐ p ∂chiSquaredProdMeasure m m, p.1 = 0 := by
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    rw [ae_iff, show {p : ℝ × (Fin m → ℝ) | ¬ p.1 = 0} = {x : ℝ | ¬ x = 0} ×ˢ Set.univ by
        ext; simp,
      chiSquaredProdMeasure, Measure.prod_prod, sub_self,
      TauCeti.Probability.chiSquaredMeasure_zero, Measure.dirac_apply,
      Set.indicator_of_notMem (by simp), zero_mul]
  filter_upwards [ae_nonneg_chiSquaredProdMeasure m m, hfst0] with p ⟨hp0, hp⟩ hp1
  have hmu0 : muMin lam (prependCoord p.1 p.2) = 0 := by
    refine le_antisymm ?_ (muMin_nonneg (prependCoord_nonneg hp0 hp))
    have hq0 := muMin_le_qZero (prependCoord_nonneg hp0 hp) hmono hm0
    simpa [hp1] using hq0
  have hsum_nn : 0 ≤ ∑ i : Fin m, p.2 i := Finset.sum_nonneg fun i _ ↦ hp i
  have hmor0 : moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i) = 0 := by
    refine le_antisymm ?_ (moreiraRootMinus_nonneg (hlam ⟨0, hm0⟩) hp0 hsum_nn)
    have hle := (moreiraRootMinus_le_min (hlam ⟨0, hm0⟩) hp0 hsum_nn).trans (min_le_right _ _)
    linarith [hp1]
  rw [clrStatFromChiSq]
  change (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (prependCoord p.1 p.2) =
    (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i)
  rw [hmu0, hmor0]

/-- When the smallest concentration eigenvalue `λ₀ = 0`, `μ_min = μ_- = 0` identically, so
`clrLimitLaw k m λ = kleibergenUpperLaw k m 0`. -/
theorem clrLimitLaw_eq_kleibergenUpperLaw_of_lamZero_eq_zero (k m : ℕ) (hm0 : 0 < m)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hlam0 : lam ⟨0, hm0⟩ = 0) :
    clrLimitLaw k m lam = kleibergenUpperLaw k m (lam ⟨0, hm0⟩) := by
  rw [kleibergenUpperLaw_eq_map_moreiraRootMinus k m hm0 hlam, clrLimitLaw]
  refine Measure.map_congr ?_
  filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
  have hmu0 : muMin lam (prependCoord p.1 p.2) = 0 := by
    refine le_antisymm ?_ (muMin_nonneg (prependCoord_nonneg hp0 hp))
    exact (muMin_le_lamZero hlam (prependCoord_nonneg hp0 hp) hm0).trans_eq hlam0
  have hsum_nn : 0 ≤ ∑ i : Fin m, p.2 i := Finset.sum_nonneg fun i _ ↦ hp i
  have hmor0 : moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i) = 0 := by
    refine le_antisymm ?_ (moreiraRootMinus_nonneg (hlam ⟨0, hm0⟩) hp0 hsum_nn)
    exact ((moreiraRootMinus_le_min (hlam ⟨0, hm0⟩) hp0 hsum_nn).trans
      (min_le_left _ _)).trans_eq hlam0
  rw [clrStatFromChiSq]
  change (p.1 + ∑ i : Fin m, p.2 i) - muMin lam (prependCoord p.1 p.2) =
    (p.1 + ∑ i : Fin m, p.2 i) - moreiraRootMinus (lam ⟨0, hm0⟩) p.1 (∑ i : Fin m, p.2 i)
  rw [hmu0, hmor0]

/-- **Exact equality characterization for Kleibergen's upper bound (`main.tex:42, 254, 284, 310`)**:
for `0 < m ≤ k` and monotone nonnegative `λ`, `clrLimitLaw k m λ = kleibergenUpperLaw k m (λ 0)`
if and only if `m = k` (just-identified), `λ 0 = 0`, or all eigenvalues `λᵢ` equal `λ 0`. -/
theorem clrLimitLaw_eq_kleibergenUpperLaw_iff (k m : ℕ) (hm0 : 0 < m) (hmk : m ≤ k)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    clrLimitLaw k m lam = kleibergenUpperLaw k m (lam ⟨0, hm0⟩) ↔
      m = k ∨ lam ⟨0, hm0⟩ = 0 ∨ ∀ i : Fin m, lam i = lam ⟨0, hm0⟩ := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne_mk, hne_0, hne_const⟩
    have hlt_mk : m < k := lt_of_le_of_ne hmk hne_mk
    have hlam0_pos : 0 < lam ⟨0, hm0⟩ := (hlam ⟨0, hm0⟩).lt_of_ne' hne_0
    obtain ⟨i₀, hi₀⟩ := hne_const
    have hlt_i : lam ⟨0, hm0⟩ < lam i₀ :=
      (hmono (Fin.le_def.mpr (Nat.zero_le _))).lt_of_ne (Ne.symm hi₀)
    exact not_clrLimitLaw_eq_kleibergenUpperLaw k m hm0 hlt_mk hlam hmono hlam0_pos ⟨i₀, hlt_i⟩
      heq
  · rintro (rfl | h0 | hconst)
    · exact clrLimitLaw_eq_kleibergenUpperLaw_of_eq m m hm0 rfl hlam hmono
    · exact clrLimitLaw_eq_kleibergenUpperLaw_of_lamZero_eq_zero k m hm0 hlam h0
    · exact clrLimitLaw_eq_kleibergenUpperLaw_of_const k m hm0 hlam hconst

/-! ### Section 4: Strong-Instrument Chi-Squared Limit `λ₁ → +∞` (`§4`, `main.tex:298`) -/

private lemma map_sum_snd_chiSquaredProdMeasure {k m : ℕ} (hmk : m ≤ k) :
    (chiSquaredProdMeasure k m).map (fun p : ℝ × (Fin m → ℝ) ↦ ∑ i : Fin m, p.2 i) =
      TauCeti.Probability.chiSquaredMeasure m := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
      (sub_nonneg.mpr (Nat.cast_le.mpr hmk))
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  rw [show (fun p : ℝ × (Fin m → ℝ) ↦ ∑ i : Fin m, p.2 i) =
      (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i) ∘ Prod.snd from rfl,
    ← Measure.map_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_snd,
    show (chiSquaredProdMeasure k m).map Prod.snd =
      Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1 by
        simp [chiSquaredProdMeasure, Measure.map_snd_prod],
    map_sum_pi_chiSquared_one m]

/-- **Strong-instrument limit (`§4`, `main.tex:298`).** For `0 < m ≤ k`, as `λ₁ → +∞` among
monotone nonnegative eigenvalue vectors `λ : Fin m → ℝ`, `clrLimitLaw k m λ` converges weakly in
`ProbabilityMeasure ℝ` to `χ²(m)`. -/
theorem tendsto_clrLimitLaw_chiSquaredMeasure (k m : ℕ) (hm0 : 0 < m) (hmk : m ≤ k) :
    Tendsto
      (fun lam : {lam : Fin m → ℝ // (∀ i, 0 ≤ lam i) ∧ Monotone lam} ↦
        @MeasureTheory.Measure.toProbabilityMeasure ℝ _ (clrLimitLaw k m lam.1)
          (isProbabilityMeasure_clrLimitLaw hmk lam.2.1 lam.2.2))
      (Filter.comap (fun lam : {lam : Fin m → ℝ // (∀ i, 0 ≤ lam i) ∧ Monotone lam} ↦
        lam.1 ⟨0, hm0⟩) Filter.atTop)
      (nhds (@MeasureTheory.Measure.toProbabilityMeasure ℝ _
        (TauCeti.Probability.chiSquaredMeasure m)
        (TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)))) := by
  let SubCone := {lam : Fin m → ℝ // (∀ i, 0 ≤ lam i) ∧ Monotone lam}
  let P := chiSquaredProdMeasure k m
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_chiSquaredProdMeasure hmk
  let L := Filter.comap (fun lam : SubCone ↦ lam.1 ⟨0, hm0⟩) Filter.atTop
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlim_int : Tendsto (fun lam : SubCone ↦ ∫ p, f (clrStatFromChiSq lam.1 p) ∂P)
      L (nhds (∫ p, f (∑ i : Fin m, p.2 i) ∂P)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖f‖) ?_ ?_ (integrable_const ‖f‖) ?_
    · exact Eventually.of_forall fun lam ↦ f.continuous.aestronglyMeasurable.comp_aemeasurable
        (aemeasurable_clrStatFromChiSq k m lam.2.1 lam.2.2)
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _
    · filter_upwards [ae_nonneg_chiSquaredProdMeasure k m] with p ⟨hp0, hp⟩
      have hstat := tendsto_sum_sub_muMin_atTop hm0 (prependCoord_nonneg hp0 hp)
        (fun (lam : SubCone) ↦ lam.2.1) (fun (lam : SubCone) ↦ lam.2.2) tendsto_comap
      rw [Fin.sum_univ_succ] at hstat
      simp only [prependCoord, Fin.cases_zero, Fin.cases_succ] at hstat
      exact (f.continuous.tendsto _).comp hstat
  have h_eq_lhs (lam : SubCone) :
      (∫ x, f x ∂((@MeasureTheory.Measure.toProbabilityMeasure ℝ _ (clrLimitLaw k m lam.1)
        (isProbabilityMeasure_clrLimitLaw hmk lam.2.1 lam.2.2)) : Measure ℝ)) =
      ∫ p, f (clrStatFromChiSq lam.1 p) ∂P := by
    rw [MeasureTheory.Measure.coe_toProbabilityMeasure, clrLimitLaw]
    exact MeasureTheory.integral_map (aemeasurable_clrStatFromChiSq k m lam.2.1 lam.2.2)
      f.continuous.aestronglyMeasurable
  have h_eq_rhs : (∫ x, f x ∂((@MeasureTheory.Measure.toProbabilityMeasure ℝ _
      (TauCeti.Probability.chiSquaredMeasure m)
      (TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m))) :
      Measure ℝ)) = ∫ p, f (∑ i : Fin m, p.2 i) ∂P := by
    rw [MeasureTheory.Measure.coe_toProbabilityMeasure, ← map_sum_snd_chiSquaredProdMeasure hmk]
    exact MeasureTheory.integral_map (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp measurable_snd).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [h_eq_lhs, h_eq_rhs]; exact hlim_int

/-- **Strong-instrument limit on `Fin m → ℝ` (`§4`, `main.tex:298`).** Along the filter
`comap (fun λ ↦ λ 0) atTop ⊓ principal {λ | (∀ i, 0 ≤ λ i) ∧ Monotone λ}`, the Markov kernel
`clrLimitKernel k m hmk λ` converges weakly in `ProbabilityMeasure ℝ` to `χ²(m)`. -/
theorem tendsto_clrLimitKernel_chiSquaredMeasure (k m : ℕ) (hm0 : 0 < m) (hmk : m ≤ k) :
    Tendsto
      (fun lam : Fin m → ℝ ↦
        @MeasureTheory.Measure.toProbabilityMeasure ℝ _ (clrLimitKernel k m hmk lam)
          ((isMarkovKernel_clrLimitKernel k m hmk).isProbabilityMeasure lam))
      (Filter.comap (fun lam : Fin m → ℝ ↦ lam ⟨0, hm0⟩) Filter.atTop ⊓
        Filter.principal {lam : Fin m → ℝ | (∀ i, 0 ≤ lam i) ∧ Monotone lam})
      (nhds (@MeasureTheory.Measure.toProbabilityMeasure ℝ _
        (TauCeti.Probability.chiSquaredMeasure m)
        (TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)))) := by
  let S : Set (Fin m → ℝ) := {lam : Fin m → ℝ | (∀ i, 0 ≤ lam i) ∧ Monotone lam}
  rw [← Filter.tendsto_comap'_iff (i := (Subtype.val : S → Fin m → ℝ)) (by
    simpa [Subtype.range_val] using Filter.mem_inf_of_right (Filter.mem_principal_self S))]
  refine ((tendsto_clrLimitLaw_chiSquaredMeasure k m hm0 hmk).mono_left
    (by rw [Filter.comap_inf, Filter.comap_comap]; exact inf_le_left)).congr fun lam ↦ ?_
  dsimp only [Function.comp_apply]; congr 1
  exact (clrLimitKernel_apply_of_monotone k m hmk lam.2.1 lam.2.2).symm
end
end Papers.arxiv_2509_04144
