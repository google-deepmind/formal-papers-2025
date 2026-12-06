module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shital Saha, Suchandan Kayal, "Multivariate
   R\'enyi inaccuracy measures based on copulas: properties and application", arXiv:2502.17215v1,
   https://arxiv.org/abs/2502.17215. Original paper copyright (c) 2025 Shital Saha, Suchandan
   Kayal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Trivariate Joe, Gumbel-Hougaard, and Frank Copula Families

This module constructs genuine `MultivariateCopula 3` objects for the three trivariate parametric
copula families analyzed in Sections 6 and 7 of Saha and Kayal, *Multivariate Rényi inaccuracy
measures based on copulas: properties and application* (arXiv:2502.17215v1):

1. **Three-dimensional smooth copula builder**: `hyperrectVol_three_eq`,
   `hyperrectVol_three_nonneg_of_Ioo`, and `hyperrectVol_three_nonneg_of_continuousOn` prove
   3-increasingness of smooth trivariate generators via iterated Fundamental Theorem of Calculus
   and interior approximation.
2. **Trivariate Joe copula (`θ ≥ 1`)**: `joeCopula3`, closed-form evaluation `joeCopula3_apply`,
   and dominance bound `joeCopula3_ge_indep`.
3. **Trivariate Gumbel–Hougaard copula (`φ ≥ 1`)**: `gumbelCopula3`, closed-form evaluation
   `gumbelCopula3_apply`, and dominance bound `gumbelCopula3_ge_indep`.
4. **Trivariate Frank copula (`θ > 0`)**: `frankCopula3` and closed-form evaluation
   `frankCopula3_apply`.

## Main declarations

* `Papers.«arxiv-2502.17215».joe3Fun`, `Papers.«arxiv-2502.17215».joeCopula3`,
  `Papers.«arxiv-2502.17215».joeCopula3_apply`,
  `Papers.«arxiv-2502.17215».joeCopula3_ge_indep`.
* `Papers.«arxiv-2502.17215».gumbel3Fun`, `Papers.«arxiv-2502.17215».gumbelCopula3`,
  `Papers.«arxiv-2502.17215».gumbelCopula3_apply`,
  `Papers.«arxiv-2502.17215».gumbelCopula3_ge_indep`.
* `Papers.«arxiv-2502.17215».frank3Fun`, `Papers.«arxiv-2502.17215».frankCopula3`,
  `Papers.«arxiv-2502.17215».frankCopula3_apply`.

## Source correspondence

* Section 6 (`(6.2)`–`(6.3)`): `joeCopula3`, `gumbelCopula3`, `joeCopula3_ge_indep`,
  `gumbelCopula3_ge_indep`.
* Section 7 (`Table 2` copula families): `frankCopula3`, `joeCopula3`, `gumbelCopula3`.

## Formalization notes

None in the copula definitions formalized by this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-! ### 1. Three-Dimensional Smooth Archimedean Copula Builder -/

private lemma hyperrectVol_three_eq (G : ℝ → ℝ → ℝ → ℝ) (a b : Fin 3 → unitInterval) :
    hyperrectVol (fun u : Fin 3 → unitInterval ↦ G (u 0) (u 1) (u 2)) a b =
      (G (b 0) (b 1) (b 2) - G (a 0) (b 1) (b 2) -
          G (b 0) (a 1) (b 2) + G (a 0) (a 1) (b 2)) -
        (G (b 0) (b 1) (a 2) - G (a 0) (b 1) (a 2) -
          G (b 0) (a 1) (a 2) + G (a 0) (a 1) (a 2)) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [hyperrectVol_def]
  rw [show (∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card *
      G (boxVertex a b S 0) (boxVertex a b S 1) (boxVertex a b S 2)) =
      Finset.sum {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
        (fun S ↦ (-1 : ℝ) ^ S.card *
          G (boxVertex a b S 0) (boxVertex a b S 1) (boxVertex a b S 2)) by rw [← huniv]]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  simp only [Finset.card_empty, Finset.card_singleton, hc01, hc02, hc12, hc012,
    boxVertex_apply, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, Fin.isValue]
  norm_num
  ring

private lemma intervalIntegrable_parametric_Ioo {d₁₂ : ℝ → ℝ → ℝ → ℝ}
    (hc₁₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    {a₀ b₀ a₁ b₁ z : ℝ} (ha₀b₀ : a₀ ≤ b₀) (ha₁b₁ : a₁ ≤ b₁)
    (hsub0 : Set.Icc a₀ b₀ ⊆ Set.Ioo (0 : ℝ) 1) (hsub1 : Set.Icc a₁ b₁ ⊆ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun x ↦ ∫ y in a₁..b₁, d₁₂ x y z) volume a₀ b₀ := by
  let p₀ : ℝ → ℝ := fun x ↦ (Set.projIcc a₀ b₀ ha₀b₀ x : ℝ)
  let p₁ : ℝ → ℝ := fun y ↦ (Set.projIcc a₁ b₁ ha₁b₁ y : ℝ)
  have hp₀_cont : Continuous p₀ := continuous_subtype_val.comp continuous_projIcc
  have hp₁_cont : Continuous p₁ := continuous_subtype_val.comp continuous_projIcc
  have hp_cont : Continuous (fun q : ℝ × ℝ ↦ d₁₂ (p₀ q.1) (p₁ q.2) z) := by
    change Continuous ((fun p : ℝ × ℝ × ℝ ↦ d₁₂ p.1 p.2.1 p.2.2) ∘
      fun q : ℝ × ℝ ↦ (p₀ q.1, p₁ q.2, z))
    exact hc₁₂.comp_continuous
      ((hp₀_cont.comp continuous_fst).prodMk
        ((hp₁_cont.comp continuous_snd).prodMk continuous_const))
      fun q ↦ ⟨hsub0 (Set.projIcc a₀ b₀ ha₀b₀ q.1).2,
        hsub1 (Set.projIcc a₁ b₁ ha₁b₁ q.2).2, hz⟩
  have hcont_int : Continuous (fun x ↦ ∫ y in a₁..b₁, d₁₂ (p₀ x) (p₁ y) z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp_cont a₁ b₁
  have heq_on : Set.EqOn (fun x ↦ ∫ y in a₁..b₁, d₁₂ (p₀ x) (p₁ y) z)
      (fun x ↦ ∫ y in a₁..b₁, d₁₂ x y z) (Set.Icc a₀ b₀) := by
    intro x hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy' : y ∈ Set.Icc a₁ b₁ := Set.uIcc_of_le ha₁b₁ ▸ hy
    simp only [p₀, p₁, Set.projIcc_of_mem ha₀b₀ hx, Set.projIcc_of_mem ha₁b₁ hy']
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₀b₀]
  exact (hcont_int.continuousOn.congr heq_on.symm).integrableOn_Icc

private lemma hyperrectVol_three_nonneg_of_Ioo
    {G d₁ d₁₂ d₁₂₃ : ℝ → ℝ → ℝ → ℝ}
    (hd₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ G t y z) (d₁ x y z) x)
    (hd₁₂ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ d₁ x t z) (d₁₂ x y z) y)
    (hd₁₂₃ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ d₁₂ x y t) (d₁₂₃ x y z) z)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hc₁₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hc₁₂₃ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁₂₃ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ d₁₂₃ x y z)
    {a b : Fin 3 → unitInterval} (hab : a ≤ b)
    (ha : ∀ i, (a i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ i, (b i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ hyperrectVol (fun u : Fin 3 → unitInterval ↦ G (u 0) (u 1) (u 2)) a b := by
  let a₀ : ℝ := a 0; let b₀ : ℝ := b 0
  let a₁ : ℝ := a 1; let b₁ : ℝ := b 1
  let a₂ : ℝ := a 2; let b₂ : ℝ := b 2
  have ha₀b₀ : a₀ ≤ b₀ := hab 0
  have ha₁b₁ : a₁ ≤ b₁ := hab 1
  have ha₂b₂ : a₂ ≤ b₂ := hab 2
  have hsub0 : Set.Icc a₀ b₀ ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le (ha 0).1 hx.1, lt_of_le_of_lt hx.2 (hb 0).2⟩
  have hsub1 : Set.Icc a₁ b₁ ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le (ha 1).1 hx.1, lt_of_le_of_lt hx.2 (hb 1).2⟩
  have hsub2 : Set.Icc a₂ b₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le (ha 2).1 hx.1, lt_of_le_of_lt hx.2 (hb 2).2⟩
  have hint_d₁ {y z : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
      IntervalIntegrable (fun x ↦ d₁ x y z) volume a₀ b₀ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₀b₀]
    exact (hc₁.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      fun x hx ↦ ⟨hsub0 hx, hy, hz⟩).integrableOn_Icc
  have hstep1 {y z : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
      G b₀ y z - G a₀ y z = ∫ x in a₀..b₀, d₁ x y z :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd₁ x (hsub0 (Set.uIcc_of_le ha₀b₀ ▸ hx)) y hy z hz)
      (hint_d₁ hy hz)).symm
  have hint_d₁₂ {x z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
      IntervalIntegrable (fun y ↦ d₁₂ x y z) volume a₁ b₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₁b₁]
    exact (hc₁₂.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun y hy ↦ ⟨hx, hsub1 hy, hz⟩).integrableOn_Icc
  have hstep2 {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
      G b₀ b₁ z - G a₀ b₁ z - G b₀ a₁ z + G a₀ a₁ z =
        ∫ x in a₀..b₀, ∫ y in a₁..b₁, d₁₂ x y z := by
    calc G b₀ b₁ z - G a₀ b₁ z - G b₀ a₁ z + G a₀ a₁ z
        = (G b₀ b₁ z - G a₀ b₁ z) - (G b₀ a₁ z - G a₀ a₁ z) := by ring
      _ = (∫ x in a₀..b₀, d₁ x b₁ z) - (∫ x in a₀..b₀, d₁ x a₁ z) := by
          rw [hstep1 (hb 1) hz, hstep1 (ha 1) hz]
      _ = ∫ x in a₀..b₀, (d₁ x b₁ z - d₁ x a₁ z) :=
          (intervalIntegral.integral_sub (hint_d₁ (hb 1) hz) (hint_d₁ (ha 1) hz)).symm
      _ = ∫ x in a₀..b₀, ∫ y in a₁..b₁, d₁₂ x y z := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := hsub0 (Set.uIcc_of_le ha₀b₀ ▸ hx)
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun y hy ↦ hd₁₂ x hx' y (hsub1 (Set.uIcc_of_le ha₁b₁ ▸ hy)) z hz)
            (hint_d₁₂ hx' hz)).symm
  have hint_d₁₂₃ {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
      IntervalIntegrable (fun z ↦ d₁₂₃ x y z) volume a₂ b₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha₂b₂]
    exact (hc₁₂₃.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun z hz ↦ ⟨hx, hy, hsub2 hz⟩).integrableOn_Icc
  rw [hyperrectVol_three_eq, hstep2 (hb 2), hstep2 (ha 2),
    ← intervalIntegral.integral_sub
      (intervalIntegrable_parametric_Ioo hc₁₂ ha₀b₀ ha₁b₁ hsub0 hsub1 (hb 2))
      (intervalIntegrable_parametric_Ioo hc₁₂ ha₀b₀ ha₁b₁ hsub0 hsub1 (ha 2))]
  refine intervalIntegral.integral_nonneg ha₀b₀ fun x hx ↦ ?_
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := hsub0 hx
  have hsub_y : (∫ y in a₁..b₁, d₁₂ x y b₂) - (∫ y in a₁..b₁, d₁₂ x y a₂) =
      ∫ y in a₁..b₁, ∫ z in a₂..b₂, d₁₂₃ x y z := by
    rw [← intervalIntegral.integral_sub (hint_d₁₂ hx' (hb 2)) (hint_d₁₂ hx' (ha 2))]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := hsub1 (Set.uIcc_of_le ha₁b₁ ▸ hy)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz ↦ hd₁₂₃ x hx' y hy' z (hsub2 (Set.uIcc_of_le ha₂b₂ ▸ hz)))
      (hint_d₁₂₃ hx' hy')).symm
  rw [hsub_y]
  refine intervalIntegral.integral_nonneg ha₁b₁ fun y hy ↦ ?_
  have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := hsub1 hy
  exact intervalIntegral.integral_nonneg ha₂b₂ fun z hz ↦ hnn x hx' y hy' z (hsub2 hz)

private lemma hyperrectVol_three_nonneg_of_continuousOn
    {G d₁ d₁₂ d₁₂₃ : ℝ → ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hd₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ G t y z) (d₁ x y z) x)
    (hd₁₂ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ d₁ x t z) (d₁₂ x y z) y)
    (hd₁₂₃ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ d₁₂ x y t) (d₁₂₃ x y z) z)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hc₁₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hc₁₂₃ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ d₁₂₃ p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ d₁₂₃ x y z)
    {a b : Fin 3 → unitInterval} (hab : a ≤ b) :
    0 ≤ hyperrectVol (fun u : Fin 3 → unitInterval ↦ G (u 0) (u 1) (u 2)) a b := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4)
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδ_le (n : ℕ) : δ n ≤ 1 / 4 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let shrink (n : ℕ) (x : unitInterval) : unitInterval :=
    ⟨(1 - 2 * δ n) * (x : ℝ) + δ n,
      ⟨by nlinarith [hδ_pos n, hδ_le n, x.2.1], by nlinarith [hδ_pos n, hδ_le n, x.2.2]⟩⟩
  let aₙ : ℕ → Fin 3 → unitInterval := fun n i ↦ shrink n (a i)
  let bₙ : ℕ → Fin 3 → unitInterval := fun n i ↦ shrink n (b i)
  have haₙ_mem (n : ℕ) (i : Fin 3) : (aₙ n i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 := (a i).2.1; have h1 := (a i).2.2
    exact ⟨by nlinarith [hδ_pos n, hδ_le n], by nlinarith [hδ_pos n, hδ_le n]⟩
  have hbₙ_mem (n : ℕ) (i : Fin 3) : (bₙ n i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 := (b i).2.1; have h1 := (b i).2.2
    exact ⟨by nlinarith [hδ_pos n, hδ_le n], by nlinarith [hδ_pos n, hδ_le n]⟩
  have haₙ_le (n : ℕ) : aₙ n ≤ bₙ n := fun i ↦ Subtype.coe_le_coe.mp (by
    change (1 - 2 * δ n) * (a i : ℝ) + δ n ≤ (1 - 2 * δ n) * (b i : ℝ) + δ n
    have hpos : 0 ≤ 1 - 2 * δ n := by linarith [hδ_le n]
    linarith [mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr (hab i)) hpos])
  have hvol_nn (n : ℕ) :
      0 ≤ hyperrectVol (fun u : Fin 3 → unitInterval ↦ G (u 0) (u 1) (u 2)) (aₙ n) (bₙ n) :=
    hyperrectVol_three_nonneg_of_Ioo hd₁ hd₁₂ hd₁₂₃ hc₁ hc₁₂ hc₁₂₃ hnn (haₙ_le n)
      (haₙ_mem n) (hbₙ_mem n)
  have hlim (x : unitInterval) : Tendsto (fun n ↦ (shrink n x : ℝ)) atTop (𝓝 (x : ℝ)) := by
    have h1 : Tendsto (fun n ↦ (1 - 2 * δ n) * (x : ℝ) + δ n) atTop
        (𝓝 ((1 - 2 * 0) * (x : ℝ) + 0)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hδ_tend)).mul tendsto_const_nhds).add
        hδ_tend
    simpa using h1
  have hG_lim (x y z : unitInterval) :
      Tendsto (fun n ↦ G (shrink n x) (shrink n y) (shrink n z)) atTop (𝓝 (G x y z)) := by
    have hp : Tendsto (fun n ↦ ((shrink n x : ℝ), (shrink n y : ℝ), (shrink n z : ℝ)))
        atTop (𝓝 ((x : ℝ), (y : ℝ), (z : ℝ))) :=
      (hlim x).prodMk_nhds ((hlim y).prodMk_nhds (hlim z))
    have hmem : ∀ n, ((shrink n x : ℝ), (shrink n y : ℝ), (shrink n z : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun n ↦ ⟨(shrink n x).2, (shrink n y).2, (shrink n z).2⟩
    have hpt : ((x : ℝ), (y : ℝ), (z : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨x.2, y.2, z.2⟩
    exact (hG_cont.continuousWithinAt hpt).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp (Eventually.of_forall hmem))
  have hvol_lim : Tendsto
      (fun n ↦ hyperrectVol (fun u : Fin 3 → unitInterval ↦ G (u 0) (u 1) (u 2)) (aₙ n) (bₙ n))
      atTop (𝓝 (hyperrectVol (fun u : Fin 3 → unitInterval ↦ G (u 0) (u 1) (u 2)) a b)) := by
    simp_rw [hyperrectVol_three_eq]
    exact ((((((hG_lim (b 0) (b 1) (b 2)).sub (hG_lim (a 0) (b 1) (b 2))).sub
      (hG_lim (b 0) (a 1) (b 2))).add (hG_lim (a 0) (a 1) (b 2))).sub
      ((((hG_lim (b 0) (b 1) (a 2)).sub (hG_lim (a 0) (b 1) (a 2))).sub
      (hG_lim (b 0) (a 1) (a 2))).add (hG_lim (a 0) (a 1) (a 2)))))
  exact ge_of_tendsto hvol_lim (Eventually.of_forall hvol_nn)

private lemma cont_fst_box {s : Set ℝ} :
    ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ r.1) (s ×ˢ s ×ˢ s) :=
  continuous_fst.continuousOn

private lemma cont_snd1_box {s : Set ℝ} :
    ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ r.2.1) (s ×ˢ s ×ˢ s) :=
  (continuous_fst.comp continuous_snd).continuousOn

private lemma cont_snd2_box {s : Set ℝ} :
    ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ r.2.2) (s ×ˢ s ×ˢ s) :=
  (continuous_snd.comp continuous_snd).continuousOn

/-! ### 2. Trivariate Joe Copula (`θ ≥ 1`) -/

/-- Underlying real formula for the trivariate Joe copula (`θ ≥ 1`). -/
@[nolint defsWithUnderscore] def joe3Fun (θ x y z : ℝ) : ℝ :=
  1 - (1 - (1 - (1 - x) ^ θ) * (1 - (1 - y) ^ θ) * (1 - (1 - z) ^ θ)) ^ (1 / θ)

theorem joe3Fun_def (θ x y z : ℝ) :
    joe3Fun θ x y z =
      1 - (1 - (1 - (1 - x) ^ θ) * (1 - (1 - y) ^ θ) * (1 - (1 - z) ^ θ)) ^ (1 / θ) := (rfl)

private def joeQ (θ t : ℝ) : ℝ := 1 - (1 - t) ^ θ

private def joeQ' (θ t : ℝ) : ℝ := θ * (1 - t) ^ (θ - 1)

private def joeW (θ x y z : ℝ) : ℝ := joeQ θ x * joeQ θ y * joeQ θ z

private def joeS (θ x y z : ℝ) : ℝ := 1 - joeW θ x y z

private def joeD1 (θ x y z : ℝ) : ℝ :=
  (1 / θ) * joeS θ x y z ^ (1 / θ - 1) * joeQ' θ x * joeQ θ y * joeQ θ z

private def joeD12 (θ x y z : ℝ) : ℝ :=
  (1 / θ) * joeQ' θ x * joeQ' θ y * joeQ θ z * joeS θ x y z ^ (1 / θ - 2) *
    (1 - (1 / θ) * joeW θ x y z)

private def joeD123 (θ x y z : ℝ) : ℝ :=
  (1 / θ) * joeQ' θ x * joeQ' θ y * joeQ' θ z * joeS θ x y z ^ (1 / θ - 3) *
    ((1 - joeW θ x y z) ^ 2 + 3 * (1 - 1 / θ) * joeW θ x y z * (1 - joeW θ x y z) +
      (1 - 1 / θ) * (2 - 1 / θ) * joeW θ x y z ^ 2)

private lemma joeW_mem_Ioo {θ x y z : ℝ} (hθ_pos : 0 < θ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    joeW θ x y z ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < joeS θ x y z := by
  have hq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : joeQ θ t ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [joeQ]
    have h1 : 0 < (1 - t) ^ θ := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
    have h2 : (1 - t) ^ θ < 1 :=
      Real.rpow_lt_one (sub_nonneg.mpr ht.2.le) (sub_lt_self 1 ht.1) hθ_pos
    exact ⟨sub_pos.mpr h2, sub_lt_self 1 h1⟩
  have hqx := hq hx; have hqy := hq hy; have hqz := hq hz
  have hW : joeW θ x y z ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [joeW]
    have hxy : joeQ θ x * joeQ θ y < 1 := by nlinarith [hqx.1, hqx.2, hqy.1, hqy.2]
    exact ⟨mul_pos (mul_pos hqx.1 hqy.1) hqz.1, by nlinarith [hqz.1, hqz.2, hqx.1, hqy.1]⟩
  exact ⟨hW, sub_pos.mpr hW.2⟩

private lemma joeQ_hasDerivAt (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (joeQ θ) (joeQ' θ t) t := by
  have h1 := ((hasDerivAt_id t).const_sub 1).rpow_const (p := θ) (Or.inl (sub_pos.mpr ht.2).ne')
  have h2 := h1.const_sub 1
  have hq' : -(-1 * θ * (1 - t) ^ (θ - 1)) = joeQ' θ t := by dsimp only [joeQ']; ring
  exact hq' ▸ h2

private lemma joe3_hasDerivAt_d1_d12 {θ x y z : ℝ} (hθ_pos : 0 < θ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ joe3Fun θ t y z) (joeD1 θ x y z) x ∧
      HasDerivAt (fun t ↦ joeD1 θ x t z) (joeD12 θ x y z) y := by
  let p : ℝ := 1 / θ
  have hSpos : 0 < joeS θ x y z := (joeW_mem_Ioo hθ_pos hx hy hz).2
  refine ⟨?_, ?_⟩
  · have hW_d : HasDerivAt (fun t ↦ joeW θ t y z) (joeQ' θ x * joeQ θ y * joeQ θ z) x :=
      ((joeQ_hasDerivAt θ hx).mul_const (joeQ θ y)).mul_const (joeQ θ z)
    have hsub := ((hW_d.const_sub 1).rpow_const (p := p) (Or.inl hSpos.ne')).const_sub 1
    have heq : -(-(joeQ' θ x * joeQ θ y * joeQ θ z) * p * (1 - joeW θ x y z) ^ (p - 1)) =
        joeD1 θ x y z := by dsimp only [joeD1, joeS, p]; ring
    have hfun : (fun t ↦ joe3Fun θ t y z) = fun t ↦ 1 - (1 - joeW θ t y z) ^ p := by
      ext t; rw [joe3Fun_def]; dsimp only [joeW, joeQ, p]
    rw [hfun, ← heq]
    exact hsub
  · have hW_d : HasDerivAt (fun t ↦ joeW θ x t z) (joeQ θ x * joeQ' θ y * joeQ θ z) y := by
      dsimp only [joeW]
      have h1 := ((joeQ_hasDerivAt θ hy).const_mul (joeQ θ x)).mul_const (joeQ θ z)
      simpa only [mul_assoc] using h1
    have hSp : HasDerivAt (fun t ↦ joeS θ x t z ^ (p - 1))
        ((p - 1) * joeS θ x y z ^ (p - 2) * (-(joeQ θ x * joeQ' θ y * joeQ θ z))) y := by
      have hr := (hW_d.const_sub 1).rpow_const (p := p - 1) (Or.inl hSpos.ne')
      have heq : -(joeQ θ x * joeQ' θ y * joeQ θ z) * (p - 1) * joeS θ x y z ^ (p - 1 - 1) =
          (p - 1) * joeS θ x y z ^ (p - 2) * (-(joeQ θ x * joeQ' θ y * joeQ θ z)) := by ring_nf
      exact heq ▸ hr
    have hprod := (hSp.const_mul (p * joeQ' θ x * joeQ θ z)).fun_mul (joeQ_hasDerivAt θ hy)
    have hrhs : (fun t ↦ joeD1 θ x t z) =
        fun t ↦ (p * joeQ' θ x * joeQ θ z * joeS θ x t z ^ (p - 1)) * joeQ θ t := by
      ext t; dsimp only [joeD1, p]; ring
    have hSpow : joeS θ x y z ^ (p - 1) = joeS θ x y z * joeS θ x y z ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hSpos, Real.rpow_one]
    have hlhs : p * joeQ' θ x * joeQ θ z *
          ((p - 1) * joeS θ x y z ^ (p - 2) * -(joeQ θ x * joeQ' θ y * joeQ θ z)) * joeQ θ y +
        p * joeQ' θ x * joeQ θ z * joeS θ x y z ^ (p - 1) * joeQ' θ y = joeD12 θ x y z := by
      dsimp only [joeD12, p]; rw [hSpow]; dsimp only [joeS, joeW]; ring
    rw [hrhs, ← hlhs]
    exact hprod

private lemma joe3_hasDerivAt_d123 {θ x y z : ℝ} (hθ_pos : 0 < θ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ joeD12 θ x y t) (joeD123 θ x y z) z := by
  let p : ℝ := 1 / θ
  have hSpos : 0 < joeS θ x y z := (joeW_mem_Ioo hθ_pos hx hy hz).2
  have hW_d : HasDerivAt (fun t ↦ joeW θ x y t) (joeQ θ x * joeQ θ y * joeQ' θ z) z :=
    (joeQ_hasDerivAt θ hz).const_mul (joeQ θ x * joeQ θ y)
  have hSp : HasDerivAt (fun t ↦ joeS θ x y t ^ (p - 2))
      ((p - 2) * joeS θ x y z ^ (p - 3) * (-(joeQ θ x * joeQ θ y * joeQ' θ z))) z := by
    have hr := (hW_d.const_sub 1).rpow_const (p := p - 2) (Or.inl hSpos.ne')
    have heq : -(joeQ θ x * joeQ θ y * joeQ' θ z) * (p - 2) * joeS θ x y z ^ (p - 2 - 1) =
        (p - 2) * joeS θ x y z ^ (p - 3) * (-(joeQ θ x * joeQ θ y * joeQ' θ z)) := by ring_nf
    exact heq ▸ hr
  have hlin : HasDerivAt (fun t ↦ 1 - p * joeW θ x y t)
      (-p * (joeQ θ x * joeQ θ y * joeQ' θ z)) z := by
    have hr := (hW_d.const_mul p).const_sub 1
    have heq : -(p * (joeQ θ x * joeQ θ y * joeQ' θ z)) =
        -p * (joeQ θ x * joeQ θ y * joeQ' θ z) := by ring
    exact heq ▸ hr
  have h12 := ((joeQ_hasDerivAt θ hz).fun_mul (hSp.fun_mul hlin)).const_mul
    (p * joeQ' θ x * joeQ' θ y)
  have hrhs : (fun t ↦ joeD12 θ x y t) = fun t ↦
      (p * joeQ' θ x * joeQ' θ y) *
        (joeQ θ t * (joeS θ x y t ^ (p - 2) * (1 - p * joeW θ x y t))) := by
    ext t; dsimp only [joeD12, p]; ring
  have hSpow : joeS θ x y z ^ (p - 2) = joeS θ x y z * joeS θ x y z ^ (p - 3) := by
    rw [show p - 2 = 1 + (p - 3) by ring, Real.rpow_add hSpos, Real.rpow_one]
  have hlhs : p * joeQ' θ x * joeQ' θ y *
      (joeQ' θ z * (joeS θ x y z ^ (p - 2) * (1 - p * joeW θ x y z)) +
        joeQ θ z * ((p - 2) * joeS θ x y z ^ (p - 3) * -(joeQ θ x * joeQ θ y * joeQ' θ z) *
          (1 - p * joeW θ x y z) +
        joeS θ x y z ^ (p - 2) * (-p * (joeQ θ x * joeQ θ y * joeQ' θ z)))) = joeD123 θ x y z := by
    dsimp only [joeD123, p]; rw [hSpow]; dsimp only [joeS, joeW]; ring
  rw [hrhs, ← hlhs]
  exact h12

private lemma joe3_hyperrectVol_nonneg {θ : ℝ} (hθ : 1 ≤ θ) (a b : Fin 3 → unitInterval)
    (hab : a ≤ b) :
    0 ≤ hyperrectVol (fun u : Fin 3 → unitInterval ↦ joe3Fun θ (u 0) (u 1) (u 2)) a b := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hp_pos : 0 < 1 / θ := one_div_pos.mpr hθ_pos
  have hp_le : 1 / θ ≤ 1 := div_le_one_of_le₀ hθ hθ_pos.le
  have hG_cont : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joe3Fun θ r.1 r.2.1 r.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hq_cont : ContinuousOn (joeQ θ) (Set.Icc 0 1) :=
      continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr hθ_pos.le)
    have hW_cont : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joeW θ r.1 r.2.1 r.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((hq_cont.comp cont_fst_box fun _ hr ↦ hr.1).mul
        (hq_cont.comp cont_snd1_box fun _ hr ↦ hr.2.1)).mul
        (hq_cont.comp cont_snd2_box fun _ hr ↦ hr.2.2)
    exact continuousOn_const.sub ((continuousOn_const.sub hW_cont).rpow_const
      fun _ _ ↦ Or.inr hp_pos.le)
  have hq'_cont : ContinuousOn (joeQ' θ) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ ht ↦ Or.inl (sub_pos.mpr ht.2).ne')
  have hq_cont_Ioo : ContinuousOn (joeQ θ) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ ht ↦ Or.inl (sub_pos.mpr ht.2).ne')
  have hW_cont_Ioo : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joeW θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((hq_cont_Ioo.comp cont_fst_box fun _ hr ↦ hr.1).mul
      (hq_cont_Ioo.comp cont_snd1_box fun _ hr ↦ hr.2.1)).mul
      (hq_cont_Ioo.comp cont_snd2_box fun _ hr ↦ hr.2.2)
  have hS_cont_Ioo : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joeS θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub hW_cont_Ioo
  have hc₁ : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joeD1 θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (((continuousOn_const.mul (hS_cont_Ioo.rpow_const fun _ hr ↦
      Or.inl (joeW_mem_Ioo hθ_pos hr.1 hr.2.1 hr.2.2).2.ne')).mul
      (hq'_cont.comp cont_fst_box fun _ hr ↦ hr.1)).mul
      (hq_cont_Ioo.comp cont_snd1_box fun _ hr ↦ hr.2.1)).mul
      (hq_cont_Ioo.comp cont_snd2_box fun _ hr ↦ hr.2.2)
  have hc₁₂ : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joeD12 θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((((continuousOn_const.mul
      (hq'_cont.comp cont_fst_box fun _ hr ↦ hr.1)).mul
      (hq'_cont.comp cont_snd1_box fun _ hr ↦ hr.2.1)).mul
      (hq_cont_Ioo.comp cont_snd2_box fun _ hr ↦ hr.2.2)).mul
      (hS_cont_Ioo.rpow_const fun _ hr ↦
        Or.inl (joeW_mem_Ioo hθ_pos hr.1 hr.2.1 hr.2.2).2.ne')).mul
      (continuousOn_const.sub (continuousOn_const.mul hW_cont_Ioo))
  have hc₁₂₃ : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ joeD123 θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((((continuousOn_const.mul
      (hq'_cont.comp cont_fst_box fun _ hr ↦ hr.1)).mul
      (hq'_cont.comp cont_snd1_box fun _ hr ↦ hr.2.1)).mul
      (hq'_cont.comp cont_snd2_box fun _ hr ↦ hr.2.2)).mul
      (hS_cont_Ioo.rpow_const fun _ hr ↦
        Or.inl (joeW_mem_Ioo hθ_pos hr.1 hr.2.1 hr.2.2).2.ne')).mul
      ((((continuousOn_const.sub hW_cont_Ioo).pow 2).add
        ((continuousOn_const.mul hW_cont_Ioo).mul (continuousOn_const.sub hW_cont_Ioo))).add
        (continuousOn_const.mul (hW_cont_Ioo.pow 2)))
  refine hyperrectVol_three_nonneg_of_continuousOn hG_cont
    (fun _ hx _ hy _ hz ↦ (joe3_hasDerivAt_d1_d12 hθ_pos hx hy hz).1)
    (fun _ hx _ hy _ hz ↦ (joe3_hasDerivAt_d1_d12 hθ_pos hx hy hz).2)
    (fun _ hx _ hy _ hz ↦ joe3_hasDerivAt_d123 hθ_pos hx hy hz)
    hc₁ hc₁₂ hc₁₂₃ ?_ hab
  intro x hx y hy z hz
  dsimp only [joeD123]
  have hq'x : 0 ≤ joeQ' θ x := mul_nonneg hθ_pos.le (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
  have hq'y : 0 ≤ joeQ' θ y := mul_nonneg hθ_pos.le (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)
  have hq'z : 0 ≤ joeQ' θ z := mul_nonneg hθ_pos.le (Real.rpow_nonneg (sub_pos.mpr hz.2).le _)
  have hWS := joeW_mem_Ioo hθ_pos hx hy hz
  have hS_nn : 0 ≤ joeS θ x y z ^ (1 / θ - 3) := Real.rpow_nonneg hWS.2.le _
  have hpoly : 0 ≤ (1 - joeW θ x y z) ^ 2 +
      3 * (1 - 1 / θ) * joeW θ x y z * (1 - joeW θ x y z) +
      (1 - 1 / θ) * (2 - 1 / θ) * joeW θ x y z ^ 2 := by
    have hp1 : 0 ≤ 1 - 1 / θ := sub_nonneg.mpr hp_le
    have hp2 : 0 ≤ 2 - 1 / θ := by linarith
    have h1W : 0 ≤ 1 - joeW θ x y z := sub_nonneg.mpr hWS.1.2.le
    have hW0 : 0 ≤ joeW θ x y z := hWS.1.1.le
    positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp_pos.le hq'x) hq'y) hq'z)
    hS_nn) hpoly

private lemma joe3_isMultivariateCopula {θ : ℝ} (hθ : 1 ≤ θ) :
    IsMultivariateCopula 3 (fun u : Fin 3 → unitInterval ↦ joe3Fun θ (u 0) (u 1) (u 2)) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  rw [isMultivariateCopula_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u ⟨i, hi⟩
    fin_cases i
    · have hi0 : (u 0 : ℝ) = 0 := congrArg Subtype.val hi
      simp [joe3Fun_def, hi0, Real.one_rpow]
    · have hi1 : (u 1 : ℝ) = 0 := congrArg Subtype.val hi
      simp [joe3Fun_def, hi1, Real.one_rpow]
    · have hi2 : (u 2 : ℝ) = 0 := congrArg Subtype.val hi
      simp [joe3Fun_def, hi2, Real.one_rpow]
  · intro i t
    fin_cases i
    · simp only [joe3Fun_def, Fin.zero_eta, Fin.isValue]
      have h00 : (Function.update (1 : Fin 3 → unitInterval) 0 t 0 : ℝ) = t := by simp
      have h10 : (Function.update (1 : Fin 3 → unitInterval) 0 t 1 : ℝ) = 1 := rfl
      have h20 : (Function.update (1 : Fin 3 → unitInterval) 0 t 2 : ℝ) = 1 := rfl
      rw [h00, h10, h20]
      simp only [sub_self, Real.zero_rpow hθ_pos.ne', sub_zero, mul_one, sub_sub_cancel, one_div]
      rw [← Real.rpow_mul (sub_nonneg.mpr t.2.2), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
      ring
    · simp only [joe3Fun_def, Fin.mk_one, Fin.isValue]
      have h01 : (Function.update (1 : Fin 3 → unitInterval) 1 t 0 : ℝ) = 1 := rfl
      have h11 : (Function.update (1 : Fin 3 → unitInterval) 1 t 1 : ℝ) = t := by simp
      have h21 : (Function.update (1 : Fin 3 → unitInterval) 1 t 2 : ℝ) = 1 := rfl
      rw [h01, h11, h21]
      simp only [sub_self, Real.zero_rpow hθ_pos.ne', sub_zero, mul_one, one_mul,
        sub_sub_cancel, one_div]
      rw [← Real.rpow_mul (sub_nonneg.mpr t.2.2), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
      ring
    · simp only [joe3Fun_def, Fin.reduceFinMk, Fin.isValue]
      have h02 : (Function.update (1 : Fin 3 → unitInterval) 2 t 0 : ℝ) = 1 := rfl
      have h12 : (Function.update (1 : Fin 3 → unitInterval) 2 t 1 : ℝ) = 1 := rfl
      have h22 : (Function.update (1 : Fin 3 → unitInterval) 2 t 2 : ℝ) = t := by simp
      rw [h02, h12, h22]
      simp only [sub_self, Real.zero_rpow hθ_pos.ne', sub_zero, mul_one, one_mul,
        sub_sub_cancel, one_div]
      rw [← Real.rpow_mul (sub_nonneg.mpr t.2.2), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
      ring
  · intro a b hab; exact joe3_hyperrectVol_nonneg hθ a b hab

/-- Trivariate Joe copula (`θ ≥ 1`). -/
@[nolint defsWithUnderscore] def joeCopula3 (θ : ℝ) (hθ : 1 ≤ θ) : MultivariateCopula 3 :=
  MultivariateCopula.ofIsMultivariateCopula _ (joe3_isMultivariateCopula hθ)

@[simp, grind =]
theorem joeCopula3_apply (θ : ℝ) (hθ : 1 ≤ θ) (u : Fin 3 → unitInterval) :
    joeCopula3 θ hθ u = joe3Fun θ (u 0) (u 1) (u 2) :=
  MultivariateCopula.ofIsMultivariateCopula_apply _ _ u

private lemma bernoulli_rpow_le {θ t : ℝ} (hθ : 1 ≤ θ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 + θ * (t - 1) ≤ t ^ θ := by
  let g : ℝ → ℝ := fun s ↦ s ^ θ - 1 - θ * (s - 1)
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
    · exact (((continuousOn_id (s := Set.Ioc (0 : ℝ) 1)).rpow_const
        fun _ hs ↦ Or.inl hs.1.ne').sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · intro s hs
      rw [interior_Ioc] at hs
      have hd := (hasDerivAt_id s).rpow_const (p := θ) (Or.inl hs.1.ne')
      have hd' := (hd.sub_const 1).fun_sub (((hasDerivAt_id s).sub_const 1).const_mul θ)
      exact hd'.hasDerivWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      simp only [id_eq, one_mul]
      have hle : s ^ (θ - 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le (sub_nonneg.mpr hθ)
      nlinarith [lt_of_lt_of_le zero_lt_one hθ]
  have h1 : g 1 ≤ g t := hanti ⟨ht0, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  simp only [g, Real.one_rpow, sub_self, mul_zero] at h1
  linarith

private lemma joeAuxK_monotoneOn {θ : ℝ} (hθ : 1 ≤ θ) :
    MonotoneOn (fun t : ℝ ↦ (1 - t) * t ^ (θ - 1) / (1 - t ^ θ)) (Set.Ioo 0 1) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
  · refine ContinuousOn.div ?_ (continuousOn_const.sub
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.1.ne')) ?_
    · exact (continuousOn_const.sub continuousOn_id).mul
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.1.ne')
    · intro t ht; exact (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hθ_pos)).ne'
  · intro t ht
    rw [interior_Ioo] at ht
    have hnum : HasDerivAt (fun s : ℝ ↦ (1 - s) * s ^ (θ - 1))
        ((-1) * t ^ (θ - 1) + (1 - t) * ((θ - 1) * t ^ (θ - 2))) t := by
      have h1 := (hasDerivAt_id t).const_sub 1
      have h2 := (hasDerivAt_id t).rpow_const (p := θ - 1) (Or.inl ht.1.ne')
      have heq : -1 * t ^ (θ - 1) + (1 - t) * (1 * (θ - 1) * t ^ (θ - 1 - 1)) =
          (-1) * t ^ (θ - 1) + (1 - t) * ((θ - 1) * t ^ (θ - 2)) := by
        rw [show θ - 1 - 1 = θ - 2 by ring]; ring
      exact heq ▸ (by simpa only [id_eq] using h1.fun_mul h2)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s ^ θ) (-(θ * t ^ (θ - 1))) t := by
      have hr := (hasDerivAt_id t).rpow_const (p := θ) (Or.inl ht.1.ne')
      simpa only [id_eq, one_mul] using hr.const_sub 1
    have hden_ne : 1 - t ^ θ ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hθ_pos)).ne'
    exact (hnum.fun_div hden hden_ne).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    have ht2 : t ^ (θ - 1) = t * t ^ (θ - 2) := by
      conv_lhs => rw [show θ - 1 = 1 + (θ - 2) by ring, Real.rpow_add ht.1, Real.rpow_one]
    have htθ : t ^ θ = t * t ^ (θ - 1) := by
      conv_lhs => rw [show θ = 1 + (θ - 1) by ring, Real.rpow_add ht.1, Real.rpow_one]
    have hbern := bernoulli_rpow_le hθ ht.1 ht.2.le
    have hid : ((-1) * t ^ (θ - 1) + (1 - t) * ((θ - 1) * t ^ (θ - 2))) * (1 - t ^ θ) -
        (1 - t) * t ^ (θ - 1) * (-(θ * t ^ (θ - 1))) =
        t ^ (θ - 2) * (t ^ θ - (1 + θ * (t - 1))) := by
      rw [htθ, ht2]; ring
    refine div_nonneg ?_ (sq_nonneg _)
    rw [hid]
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sub_nonneg.mpr hbern)

private def joeGenLog (θ u : ℝ) : ℝ := -Real.log (1 - (1 - Real.exp (-u)) ^ θ)

private lemma joeGenLog_convexOn {θ : ℝ} (hθ : 1 ≤ θ) :
    ConvexOn ℝ (Set.Ici 0) (joeGenLog θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have harg_pos {u : ℝ} (hu : 0 ≤ u) : 0 < 1 - (1 - Real.exp (-u)) ^ θ := by
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    exact sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr h1) (sub_lt_self 1 (Real.exp_pos _)) hθ_pos)
  let k : ℝ → ℝ := fun t ↦ (1 - t) * t ^ (θ - 1) / (1 - t ^ θ)
  have hcont : ContinuousOn (joeGenLog θ) (Set.Ici 0) := by
    refine ContinuousOn.neg (ContinuousOn.log ?_ fun u hu ↦ (harg_pos hu).ne')
    exact continuousOn_const.sub ((continuousOn_const.sub
      (Real.continuous_exp.comp continuous_neg).continuousOn).rpow_const
      fun _ _ ↦ Or.inr hθ_pos.le)
  have hderiv (u : ℝ) (hu : u ∈ interior (Set.Ici (0 : ℝ))) :
      HasDerivAt (joeGenLog θ) (θ * k (1 - Real.exp (-u))) u := by
    rw [interior_Ici] at hu
    have hbase_pos : 0 < 1 - Real.exp (-u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-u)) u := by
      simpa using ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).const_sub (1 : ℝ)
    have hrpow := hbase.rpow_const (p := θ) (Or.inl hbase_pos.ne')
    have hneg := ((hrpow.const_sub 1).log (harg_pos hu.le).ne').neg
    have heq : -((-(Real.exp (-u) * θ * (1 - Real.exp (-u)) ^ (θ - 1))) /
        (1 - (1 - Real.exp (-u)) ^ θ)) = θ * k (1 - Real.exp (-u)) := by
      dsimp only [k]; ring
    exact heq ▸ hneg
  have hdiff : DifferentiableOn ℝ (joeGenLog θ) (interior (Set.Ici 0)) :=
    fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (joeGenLog θ)) (interior (Set.Ici 0)) := by
    intro u₁ hu₁ u₂ hu₂ hle
    rw [(hderiv u₁ hu₁).deriv, (hderiv u₂ hu₂).deriv]
    rw [interior_Ici] at hu₁ hu₂
    have hm₁ : 1 - Real.exp (-u₁) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₁)), sub_lt_self 1 (Real.exp_pos _)⟩
    have hm₂ : 1 - Real.exp (-u₂) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₂)), sub_lt_self 1 (Real.exp_pos _)⟩
    have h12 : 1 - Real.exp (-u₁) ≤ 1 - Real.exp (-u₂) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hle)) 1
    exact mul_le_mul_of_nonneg_left (joeAuxK_monotoneOn hθ hm₁ hm₂ h12) hθ_pos.le
  exact MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont hdiff hmono

private lemma joe_supermult {θ : ℝ} (hθ : 1 ≤ θ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - x * y) ^ θ ≤ (1 - (1 - x) ^ θ) * (1 - (1 - y) ^ θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [Real.one_rpow]
  · rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp [Real.one_rpow]
    · have harg_pos {u : ℝ} (hu : 0 ≤ u) : 0 < 1 - (1 - Real.exp (-u)) ^ θ := by
        have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
        exact sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr h1)
          (sub_lt_self 1 (Real.exp_pos _)) hθ_pos)
      have hconv := joeGenLog_convexOn hθ
      have h0 : joeGenLog θ 0 = 0 := by
        dsimp only [joeGenLog]; simp [Real.zero_rpow hθ_pos.ne']
      let a := -Real.log x
      let b := -Real.log y
      have ha0 : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2)
      have hb0 : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos hy0.le hy.2)
      have hsuper : joeGenLog θ a + joeGenLog θ b ≤ joeGenLog θ (a + b) := by
        rcases eq_or_lt_of_le (add_nonneg ha0 hb0) with hab0 | hab_pos
        · have ha_zero : a = 0 := by linarith
          have hb_zero : b = 0 := by linarith
          simp [ha_zero, hb_zero, h0]
        · have ha_cvx := hconv.2 (show a + b ∈ Set.Ici 0 from hab_pos.le)
            (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
            (div_nonneg ha0 hab_pos.le) (div_nonneg hb0 hab_pos.le)
            (by field_simp [hab_pos.ne'])
          have hb_cvx := hconv.2 (show a + b ∈ Set.Ici 0 from hab_pos.le)
            (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
            (div_nonneg hb0 hab_pos.le) (div_nonneg ha0 hab_pos.le)
            (by field_simp [hab_pos.ne']; ring)
          have ha_arg : (a / (a + b)) • (a + b) + (b / (a + b)) • 0 = a := by
            simp only [smul_eq_mul, mul_zero, add_zero]; field_simp [hab_pos.ne']
          have hb_arg : (b / (a + b)) • (a + b) + (a / (a + b)) • 0 = b := by
            simp only [smul_eq_mul, mul_zero, add_zero]; field_simp [hab_pos.ne']
          rw [ha_arg, h0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at ha_cvx
          rw [hb_arg, h0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hb_cvx
          calc joeGenLog θ a + joeGenLog θ b
              ≤ (a / (a + b)) * joeGenLog θ (a + b) +
                (b / (a + b)) * joeGenLog θ (a + b) := add_le_add ha_cvx hb_cvx
            _ = joeGenLog θ (a + b) := by rw [← add_mul]; field_simp [hab_pos.ne']
      have hexp : Real.exp (-joeGenLog θ (a + b)) ≤ Real.exp (-(joeGenLog θ a + joeGenLog θ b)) :=
        Real.exp_le_exp.mpr (neg_le_neg hsuper)
      rw [show -(joeGenLog θ a + joeGenLog θ b) = -joeGenLog θ a + -joeGenLog θ b by ring,
        Real.exp_add] at hexp
      have hxa : Real.exp (-a) = x := by simp only [a, neg_neg, Real.exp_log hx0]
      have hyb : Real.exp (-b) = y := by simp only [b, neg_neg, Real.exp_log hy0]
      have hxyp : Real.exp (-(a + b)) = x * y := by
        rw [show -(a + b) = Real.log x + Real.log y by simp only [a, b]; ring,
          Real.exp_add, Real.exp_log hx0, Real.exp_log hy0]
      have h_ea : Real.exp (-joeGenLog θ a) = 1 - (1 - x) ^ θ := by
        dsimp only [joeGenLog]; rw [neg_neg, Real.exp_log (harg_pos ha0), hxa]
      have h_eb : Real.exp (-joeGenLog θ b) = 1 - (1 - y) ^ θ := by
        dsimp only [joeGenLog]; rw [neg_neg, Real.exp_log (harg_pos hb0), hyb]
      have h_eab : Real.exp (-joeGenLog θ (a + b)) = 1 - (1 - x * y) ^ θ := by
        dsimp only [joeGenLog]; rw [neg_neg, Real.exp_log (harg_pos (add_nonneg ha0 hb0)), hxyp]
      rwa [h_eab, h_ea, h_eb] at hexp

/-- For `θ ≥ 1`, the trivariate Joe copula pointwise dominates `MultivariateCopula.indep 3`. -/
theorem joeCopula3_ge_indep {θ : ℝ} (hθ : 1 ≤ θ) (u : Fin 3 → unitInterval) :
    MultivariateCopula.indep 3 u ≤ joeCopula3 θ hθ u := by
  rw [MultivariateCopula.indep_apply, Fin.prod_univ_three, joeCopula3_apply, joe3Fun_def]
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have h1 : 1 - (1 - (u 0 : ℝ) * (u 1 : ℝ)) ^ θ ≤
      (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) :=
    joe_supermult hθ (u 0).2 (u 1).2
  have h2 : 1 - (1 - ((u 0 : ℝ) * (u 1 : ℝ)) * (u 2 : ℝ)) ^ θ ≤
      (1 - (1 - (u 0 : ℝ) * (u 1 : ℝ)) ^ θ) * (1 - (1 - (u 2 : ℝ)) ^ θ) :=
    joe_supermult hθ ⟨mul_nonneg (u 0).2.1 (u 1).2.1,
      (mul_le_of_le_one_left (u 1).2.1 (u 0).2.2).trans (u 1).2.2⟩ (u 2).2
  have hq2 : 0 ≤ 1 - (1 - (u 2 : ℝ)) ^ θ :=
    sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr (u 2).2.2)
      (sub_le_self _ (u 2).2.1) hθ_pos.le)
  have hchain : 1 - (1 - (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ)) ^ θ ≤
      (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) * (1 - (1 - (u 2 : ℝ)) ^ θ) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 hq2)
  have hrhs_le : (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) *
      (1 - (1 - (u 2 : ℝ)) ^ θ) ≤ 1 := by
    have hq0 : (1 - (1 - (u 0 : ℝ)) ^ θ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr (u 0).2.2)
        (sub_le_self _ (u 0).2.1) hθ_pos.le), sub_le_self _ (Real.rpow_nonneg
        (sub_nonneg.mpr (u 0).2.2) _)⟩
    have hq1 : (1 - (1 - (u 1 : ℝ)) ^ θ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr (u 1).2.2)
        (sub_le_self _ (u 1).2.1) hθ_pos.le), sub_le_self _ (Real.rpow_nonneg
        (sub_nonneg.mpr (u 1).2.2) _)⟩
    have hq2' : (1 - (1 - (u 2 : ℝ)) ^ θ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hq2, sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr (u 2).2.2) _)⟩
    exact (mul_le_of_le_one_left hq2'.1
      ((mul_le_of_le_one_left hq1.1 hq0.2).trans hq1.2)).trans hq2'.2
  have hsub_le : 1 - (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) *
      (1 - (1 - (u 2 : ℝ)) ^ θ) ≤ (1 - (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ)) ^ θ := by linarith
  have hpow : (1 - (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) *
      (1 - (1 - (u 2 : ℝ)) ^ θ)) ^ (1 / θ) ≤
      1 - (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ) := by
    have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrhs_le) hsub_le (one_div_nonneg.mpr hθ_pos.le)
    have hprod_nn : 0 ≤ 1 - (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (u 2).2.1
        ((mul_le_of_le_one_left (u 1).2.1 (u 0).2.2).trans (u 1).2.2)).trans (u 2).2.2)
    rwa [← Real.rpow_mul hprod_nn, mul_one_div_cancel hθ_pos.ne', Real.rpow_one] at hp
  linarith

/-! ### 3. Trivariate Gumbel-Hougaard Copula (`φ ≥ 1`) -/

/-- Underlying real formula for the trivariate Gumbel-Hougaard copula (`φ ≥ 1`). -/
@[nolint defsWithUnderscore] def gumbel3Fun (φ x y z : ℝ) : ℝ :=
  if x = 0 ∨ y = 0 ∨ z = 0 then 0
  else Real.exp (-((-Real.log x) ^ φ + (-Real.log y) ^ φ + (-Real.log z) ^ φ) ^ (1 / φ))

theorem gumbel3Fun_def (φ x y z : ℝ) :
    gumbel3Fun φ x y z =
      if x = 0 ∨ y = 0 ∨ z = 0 then 0
      else Real.exp (-((-Real.log x) ^ φ + (-Real.log y) ^ φ + (-Real.log z) ^ φ) ^ (1 / φ)) :=
  (rfl)

private lemma gumbel3_le_min {φ x y z : ℝ} (hφ : 1 ≤ φ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ gumbel3Fun φ x y z ∧ gumbel3Fun φ x y z ≤ min x (min y z) := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  rw [gumbel3Fun_def]
  split_ifs with h0
  · exact ⟨le_rfl, le_min hx.1 (le_min hy.1 hz.1)⟩
  · push Not at h0
    obtain ⟨hx0, hy0, hz0⟩ := h0
    have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hyp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hzp : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    have hlx : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2)
    have hly : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.1 hy.2)
    have hlz : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1 hz.2)
    let S := (-Real.log x) ^ φ + (-Real.log y) ^ φ + (-Real.log z) ^ φ
    have hbound {w : ℝ} (hw : 0 ≤ w) (hw_le : w ^ φ ≤ S) :
        Real.exp (-(S ^ (1 / φ))) ≤ Real.exp (-w) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hw _) hw_le (one_div_nonneg.mpr hφ_pos.le)
      rwa [← Real.rpow_mul hw, mul_one_div_cancel hφ_pos.ne', Real.rpow_one] at hp
    refine ⟨(Real.exp_pos _).le, le_min ?_ (le_min ?_ ?_)⟩
    · calc Real.exp (-(S ^ (1 / φ))) ≤ Real.exp (-(-Real.log x)) :=
            hbound hlx (by linarith [Real.rpow_nonneg hly φ, Real.rpow_nonneg hlz φ])
        _ = x := by rw [neg_neg, Real.exp_log hxp]
    · calc Real.exp (-(S ^ (1 / φ))) ≤ Real.exp (-(-Real.log y)) :=
            hbound hly (by linarith [Real.rpow_nonneg hlx φ, Real.rpow_nonneg hlz φ])
        _ = y := by rw [neg_neg, Real.exp_log hyp]
    · calc Real.exp (-(S ^ (1 / φ))) ≤ Real.exp (-(-Real.log z)) :=
            hbound hlz (by linarith [Real.rpow_nonneg hlx φ, Real.rpow_nonneg hly φ])
        _ = z := by rw [neg_neg, Real.exp_log hzp]

private def gumbelL (φ t : ℝ) : ℝ := (-Real.log t) ^ φ

private def gumbelL' (φ t : ℝ) : ℝ := -φ * (-Real.log t) ^ (φ - 1) / t

private def gumbelS (φ x y z : ℝ) : ℝ := gumbelL φ x + gumbelL φ y + gumbelL φ z

private def gumbelF (φ x y z : ℝ) : ℝ := Real.exp (-(gumbelS φ x y z ^ (1 / φ)))

private def gumbelD1 (φ x y z : ℝ) : ℝ :=
  -(1 / φ) * gumbelL' φ x * gumbelS φ x y z ^ (1 / φ - 1) * gumbelF φ x y z

private def gumbelD12 (φ x y z : ℝ) : ℝ :=
  gumbelL' φ x * gumbelL' φ y * (1 / φ) * gumbelS φ x y z ^ (1 / φ - 2) * gumbelF φ x y z *
    ((1 - 1 / φ) + (1 / φ) * gumbelS φ x y z ^ (1 / φ))

private def gumbelD123 (φ x y z : ℝ) : ℝ :=
  -(gumbelL' φ x * gumbelL' φ y * gumbelL' φ z) * (1 / φ) * gumbelS φ x y z ^ (1 / φ - 3) *
    gumbelF φ x y z * ((1 - 1 / φ) * (2 - 1 / φ) +
      3 * (1 / φ) * (1 - 1 / φ) * gumbelS φ x y z ^ (1 / φ) +
      (1 / φ) ^ 2 * (gumbelS φ x y z ^ (1 / φ)) ^ 2)

private lemma gumbelS_pos (φ : ℝ) {x y z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gumbelS φ x y z := by
  have hL {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < gumbelL φ t :=
    Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg ht.1 ht.2)) _
  exact add_pos (add_pos (hL hx) (hL hy)) (hL hz)

private lemma gumbelL_hasDerivAt (φ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (gumbelL φ) (gumbelL' φ t) t := by
  have hlog := ((Real.hasDerivAt_log ht.1.ne').neg).rpow_const (p := φ)
    (Or.inl (neg_pos.mpr (Real.log_neg ht.1 ht.2)).ne')
  have heq : -(t⁻¹) * φ * (-Real.log t) ^ (φ - 1) = gumbelL' φ t := by dsimp only [gumbelL']; ring
  exact heq ▸ hlog

private lemma gumbel3_hasDerivAt_d1_d12 (φ : ℝ) {x y z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ gumbel3Fun φ t y z) (gumbelD1 φ x y z) x ∧
      HasDerivAt (fun t ↦ gumbelD1 φ x t z) (gumbelD12 φ x y z) y := by
  let r : ℝ := 1 / φ
  have hSpos := gumbelS_pos φ hx hy hz
  refine ⟨?_, ?_⟩
  · have hS_d : HasDerivAt (fun t ↦ gumbelS φ t y z) (gumbelL' φ x) x :=
      ((gumbelL_hasDerivAt φ hx).add_const (gumbelL φ y)).add_const (gumbelL φ z)
    have hr := (hS_d.rpow_const (p := r) (Or.inl hSpos.ne')).neg.exp
    have heq : Real.exp (-(gumbelS φ x y z ^ r)) * -(gumbelL' φ x * r * gumbelS φ x y z ^ (r - 1)) =
        gumbelD1 φ x y z := by dsimp only [gumbelD1, gumbelF, r]; ring
    have hF_d : HasDerivAt (fun t ↦ gumbelF φ t y z) (gumbelD1 φ x y z) x := heq ▸ hr
    have hEv : (fun t ↦ gumbel3Fun φ t y z) =ᶠ[𝓝 x] (fun t ↦ gumbelF φ t y z) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [gumbel3Fun_def]; dsimp only [gumbelF, gumbelS, gumbelL]
      exact ite_eq_right (not_or.mpr ⟨ht.1.ne', not_or.mpr ⟨hy.1.ne', hz.1.ne'⟩⟩)
    exact hF_d.congr_of_eventuallyEq hEv
  · have hS_d : HasDerivAt (fun t ↦ gumbelS φ x t z) (gumbelL' φ y) y := by
      dsimp only [gumbelS]
      simpa using ((gumbelL_hasDerivAt φ hy).const_add (gumbelL φ x)).add_const (gumbelL φ z)
    have hSr : HasDerivAt (fun t ↦ gumbelS φ x t z ^ (r - 1))
        ((r - 1) * gumbelS φ x y z ^ (r - 2) * gumbelL' φ y) y := by
      have hr := hS_d.rpow_const (p := r - 1) (Or.inl hSpos.ne')
      have heq : gumbelL' φ y * (r - 1) * gumbelS φ x y z ^ (r - 1 - 1) =
          (r - 1) * gumbelS φ x y z ^ (r - 2) * gumbelL' φ y := by ring_nf
      exact heq ▸ hr
    have hF_d : HasDerivAt (fun t ↦ gumbelF φ x t z)
        (-(r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ y) * gumbelF φ x y z) y := by
      have hr := (hS_d.rpow_const (p := r) (Or.inl hSpos.ne')).neg.exp
      have heq : Real.exp (-(gumbelS φ x y z ^ r)) *
          -(gumbelL' φ y * r * gumbelS φ x y z ^ (r - 1)) =
          -(r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ y) * gumbelF φ x y z := by
        dsimp only [gumbelF, r]; ring
      exact heq ▸ hr
    have hprod := (hSr.fun_mul hF_d).const_mul (-r * gumbelL' φ x)
    have hrhs : (fun t ↦ gumbelD1 φ x t z) =
        fun t ↦ (-r * gumbelL' φ x) * (gumbelS φ x t z ^ (r - 1) * gumbelF φ x t z) := by
      ext t; dsimp only [gumbelD1, r]; ring
    have hS_pow : (gumbelS φ x y z ^ (r - 1)) ^ 2 =
        gumbelS φ x y z ^ (r - 2) * gumbelS φ x y z ^ r := by
      rw [sq, ← Real.rpow_add hSpos, ← Real.rpow_add hSpos]; congr 1; ring
    have hlhs : -r * gumbelL' φ x *
        ((r - 1) * gumbelS φ x y z ^ (r - 2) * gumbelL' φ y * gumbelF φ x y z +
          gumbelS φ x y z ^ (r - 1) *
            (-(r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ y) * gumbelF φ x y z)) =
        gumbelD12 φ x y z := by
      dsimp only [gumbelD12, r]
      linear_combination (r ^ 2 * gumbelL' φ x * gumbelL' φ y * gumbelF φ x y z) * hS_pow
    rw [hrhs, ← hlhs]
    exact hprod

private lemma gumbel3_hasDerivAt_d123 (φ : ℝ) {x y z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ gumbelD12 φ x y t) (gumbelD123 φ x y z) z := by
  let r : ℝ := 1 / φ
  have hSpos := gumbelS_pos φ hx hy hz
  have hS_d : HasDerivAt (fun t ↦ gumbelS φ x y t) (gumbelL' φ z) z :=
    (gumbelL_hasDerivAt φ hz).const_add (gumbelL φ x + gumbelL φ y)
  have hSr2 : HasDerivAt (fun t ↦ gumbelS φ x y t ^ (r - 2))
      ((r - 2) * gumbelS φ x y z ^ (r - 3) * gumbelL' φ z) z := by
    have hr := hS_d.rpow_const (p := r - 2) (Or.inl hSpos.ne')
    have heq : gumbelL' φ z * (r - 2) * gumbelS φ x y z ^ (r - 2 - 1) =
        (r - 2) * gumbelS φ x y z ^ (r - 3) * gumbelL' φ z := by ring_nf
    exact heq ▸ hr
  have hSr : HasDerivAt (fun t ↦ gumbelS φ x y t ^ r)
      (r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z) z := by
    have hr := hS_d.rpow_const (p := r) (Or.inl hSpos.ne')
    have heq : gumbelL' φ z * r * gumbelS φ x y z ^ (r - 1) =
        r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z := by ring
    exact heq ▸ hr
  have hlin : HasDerivAt (fun t ↦ (1 - r) + r * gumbelS φ x y t ^ r)
      (r * (r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z)) z :=
    (hSr.const_mul r).const_add (1 - r)
  have hF_d : HasDerivAt (fun t ↦ gumbelF φ x y t)
      (-(r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z) * gumbelF φ x y z) z := by
    have hr := (hS_d.rpow_const (p := r) (Or.inl hSpos.ne')).neg.exp
    have heq : Real.exp (-(gumbelS φ x y z ^ r)) *
        -(gumbelL' φ z * r * gumbelS φ x y z ^ (r - 1)) =
        -(r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z) * gumbelF φ x y z := by
      dsimp only [gumbelF, r]; ring
    exact heq ▸ hr
  have hprod := ((hSr2.fun_mul hF_d).fun_mul hlin).const_mul (gumbelL' φ x * gumbelL' φ y * r)
  have hrhs : (fun t ↦ gumbelD12 φ x y t) = fun t ↦
      (gumbelL' φ x * gumbelL' φ y * r) *
        (gumbelS φ x y t ^ (r - 2) * gumbelF φ x y t * ((1 - r) + r * gumbelS φ x y t ^ r)) := by
    ext t; dsimp only [gumbelD12, r]; ring
  have hS1 : gumbelS φ x y z ^ (r - 2) * gumbelS φ x y z ^ (r - 1) =
      gumbelS φ x y z ^ (r - 3) * gumbelS φ x y z ^ r := by
    rw [← Real.rpow_add hSpos, ← Real.rpow_add hSpos]; congr 1; ring
  have hS2 : gumbelS φ x y z ^ (r - 2) * gumbelS φ x y z ^ (r - 1) * gumbelS φ x y z ^ r =
      gumbelS φ x y z ^ (r - 3) * (gumbelS φ x y z ^ r) ^ 2 := by
    rw [hS1]; ring
  have hlhs : gumbelL' φ x * gumbelL' φ y * r *
      (((r - 2) * gumbelS φ x y z ^ (r - 3) * gumbelL' φ z * gumbelF φ x y z +
          gumbelS φ x y z ^ (r - 2) *
            (-(r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z) * gumbelF φ x y z)) *
        (1 - r + r * gumbelS φ x y z ^ r) +
      gumbelS φ x y z ^ (r - 2) * gumbelF φ x y z *
        (r * (r * gumbelS φ x y z ^ (r - 1) * gumbelL' φ z))) = gumbelD123 φ x y z := by
    dsimp only [gumbelD123, r]
    linear_combination
      (gumbelL' φ x * gumbelL' φ y * gumbelL' φ z * r * (2 * r ^ 2 - r) * gumbelF φ x y z) * hS1 -
      (gumbelL' φ x * gumbelL' φ y * gumbelL' φ z * r ^ 3 * gumbelF φ x y z) * hS2
  rw [hrhs, ← hlhs]
  exact hprod

private lemma gumbel3Fun_continuousOn {φ : ℝ} (hφ : 1 ≤ φ) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbel3Fun φ q.1 q.2.1 q.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  intro q hq
  by_cases h0 : q.1 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0
  · have hmin0 : min q.1 (min q.2.1 q.2.2) = 0 := by
      refine le_antisymm ?_ (le_min hq.1.1 (le_min hq.2.1.1 hq.2.2.1))
      rcases h0 with hx0 | hy0 | hz0
      · exact (min_le_left _ _).trans hx0.le
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans hy0.le)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans hz0.le)
    have hval0 : gumbel3Fun φ q.1 q.2.1 q.2.2 = 0 := by
      rw [gumbel3Fun_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h
    rw [ContinuousWithinAt, hval0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (eventually_nhdsWithin_of_forall fun p hp ↦ (gumbel3_le_min hφ hp.1 hp.2.1 hp.2.2).1)
      (eventually_nhdsWithin_of_forall fun p hp ↦ (gumbel3_le_min hφ hp.1 hp.2.1 hp.2.2).2)
    rw [← hmin0]
    exact (continuous_fst.min ((continuous_fst.comp continuous_snd).min
      (continuous_snd.comp continuous_snd))).continuousWithinAt
  · push Not at h0
    obtain ⟨hx0, hy0, hz0⟩ := h0
    have hx_pos : 0 < q.1 := lt_of_le_of_ne hq.1.1 (Ne.symm hx0)
    have hy_pos : 0 < q.2.1 := lt_of_le_of_ne hq.2.1.1 (Ne.symm hy0)
    have hz_pos : 0 < q.2.2 := lt_of_le_of_ne hq.2.2.1 (Ne.symm hz0)
    have hF_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ gumbelF φ p.1 p.2.1 p.2.2) q := by
      refine ContinuousOn.continuousAt ?_
        ((isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds ⟨hx_pos, hy_pos, hz_pos⟩)
      have hLc : ContinuousOn (gumbelL φ) (Set.Ioi 0) :=
        ((Real.continuousOn_log.mono
          (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht)).neg).rpow_const
          fun _ _ ↦ Or.inr hφ_pos.le
      have hSc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ gumbelS φ p.1 p.2.1 p.2.2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        ((hLc.comp cont_fst_box fun _ hp ↦ hp.1).add
          (hLc.comp cont_snd1_box fun _ hp ↦ hp.2.1)).add
          (hLc.comp cont_snd2_box fun _ hp ↦ hp.2.2)
      exact Real.continuous_exp.comp_continuousOn
        ((hSc.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hφ_pos.le)).neg)
    have hEv : (fun p : ℝ × ℝ × ℝ ↦ gumbel3Fun φ p.1 p.2.1 p.2.2) =ᶠ[𝓝 q]
        (fun p : ℝ × ℝ × ℝ ↦ gumbelF φ p.1 p.2.1 p.2.2) := by
      filter_upwards [(isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds
        ⟨hx_pos, hy_pos, hz_pos⟩] with p hp
      rw [gumbel3Fun_def]; dsimp only [gumbelF, gumbelS, gumbelL]
      exact ite_eq_right (not_or.mpr ⟨hp.1.ne', not_or.mpr ⟨hp.2.1.ne', hp.2.2.ne'⟩⟩)
    exact (hF_cont.congr hEv.symm).continuousWithinAt

private lemma gumbel3_hyperrectVol_nonneg {φ : ℝ} (hφ : 1 ≤ φ) (a b : Fin 3 → unitInterval)
    (hab : a ≤ b) :
    0 ≤ hyperrectVol (fun u : Fin 3 → unitInterval ↦ gumbel3Fun φ (u 0) (u 1) (u 2)) a b := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  have hlog_Ioo : ContinuousOn Real.log (Set.Ioo (0 : ℝ) 1) :=
    Real.continuousOn_log.mono (show Set.Ioo (0 : ℝ) 1 ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ht.1.ne')
  have hL_cont : ContinuousOn (gumbelL φ) (Set.Ioo (0 : ℝ) 1) :=
    (hlog_Ioo.neg).rpow_const fun _ _ ↦ Or.inr hφ_pos.le
  have hL'_cont : ContinuousOn (gumbelL' φ) (Set.Ioo (0 : ℝ) 1) :=
    (continuousOn_const.mul ((hlog_Ioo.neg).rpow_const
      fun _ ht ↦ Or.inl (neg_pos.mpr (Real.log_neg ht.1 ht.2)).ne')).div continuousOn_id
      fun _ ht ↦ ht.1.ne'
  have hS_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbelS φ q.1 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((hL_cont.comp cont_fst_box fun _ hq ↦ hq.1).add
      (hL_cont.comp cont_snd1_box fun _ hq ↦ hq.2.1)).add
      (hL_cont.comp cont_snd2_box fun _ hq ↦ hq.2.2)
  have hSr_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbelS φ q.1 q.2.1 q.2.2 ^ (1 / φ))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    hS_cont.rpow_const fun _ hq ↦ Or.inl (gumbelS_pos φ hq.1 hq.2.1 hq.2.2).ne'
  have hF_cont_Ioo : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbelF φ q.1 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn hSr_cont.neg
  have hc₁ : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbelD1 φ q.1 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (((continuousOn_const.mul (hL'_cont.comp cont_fst_box fun _ hq ↦ hq.1)).mul
      (hS_cont.rpow_const fun _ hq ↦ Or.inl (gumbelS_pos φ hq.1 hq.2.1 hq.2.2).ne')).mul
      hF_cont_Ioo)
  have hc₁₂ : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbelD12 φ q.1 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((((((hL'_cont.comp cont_fst_box fun _ hq ↦ hq.1).mul
      (hL'_cont.comp cont_snd1_box fun _ hq ↦ hq.2.1)).mul continuousOn_const).mul
      (hS_cont.rpow_const fun _ hq ↦ Or.inl (gumbelS_pos φ hq.1 hq.2.1 hq.2.2).ne')).mul
      hF_cont_Ioo).mul (continuousOn_const.add (continuousOn_const.mul hSr_cont)))
  have hc₁₂₃ : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gumbelD123 φ q.1 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (((((((hL'_cont.comp cont_fst_box fun _ hq ↦ hq.1).mul
      (hL'_cont.comp cont_snd1_box fun _ hq ↦ hq.2.1)).mul
      (hL'_cont.comp cont_snd2_box fun _ hq ↦ hq.2.2)).neg.mul continuousOn_const).mul
      (hS_cont.rpow_const fun _ hq ↦ Or.inl (gumbelS_pos φ hq.1 hq.2.1 hq.2.2).ne')).mul
      hF_cont_Ioo).mul
      ((continuousOn_const.add (continuousOn_const.mul hSr_cont)).add
        (continuousOn_const.mul (hSr_cont.pow 2))))
  refine hyperrectVol_three_nonneg_of_continuousOn (gumbel3Fun_continuousOn hφ)
    (fun _ hx _ hy _ hz ↦ (gumbel3_hasDerivAt_d1_d12 φ hx hy hz).1)
    (fun _ hx _ hy _ hz ↦ (gumbel3_hasDerivAt_d1_d12 φ hx hy hz).2)
    (fun _ hx _ hy _ hz ↦ gumbel3_hasDerivAt_d123 φ hx hy hz)
    hc₁ hc₁₂ hc₁₂₃ ?_ hab
  intro x hx y hy z hz
  dsimp only [gumbelD123]
  have hL'_neg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : gumbelL' φ t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hφ_pos.le)
      (Real.rpow_nonneg (neg_pos.mpr (Real.log_neg ht.1 ht.2)).le _)) ht.1.le
  have hneg3 : 0 ≤ -(gumbelL' φ x * gumbelL' φ y * gumbelL' φ z) := by
    have : gumbelL' φ x * gumbelL' φ y * gumbelL' φ z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (hL'_neg hx) (hL'_neg hy))
        (hL'_neg hz)
    linarith
  have hr_pos : 0 < 1 / φ := one_div_pos.mpr hφ_pos
  have hr_le : 1 / φ ≤ 1 := div_le_one_of_le₀ hφ hφ_pos.le
  have hSpos := gumbelS_pos φ hx hy hz
  have hS_nn : 0 ≤ gumbelS φ x y z ^ (1 / φ - 3) := Real.rpow_nonneg hSpos.le _
  have hSr_nn : 0 ≤ gumbelS φ x y z ^ (1 / φ) := Real.rpow_nonneg hSpos.le _
  have hF_nn : 0 ≤ gumbelF φ x y z := (Real.exp_pos _).le
  have hpoly : 0 ≤ (1 - 1 / φ) * (2 - 1 / φ) +
      3 * (1 / φ) * (1 - 1 / φ) * gumbelS φ x y z ^ (1 / φ) +
      (1 / φ) ^ 2 * (gumbelS φ x y z ^ (1 / φ)) ^ 2 := by
    have hr1 : 0 ≤ 1 - 1 / φ := sub_nonneg.mpr hr_le
    have hr2 : 0 ≤ 2 - 1 / φ := by linarith
    positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hneg3 hr_pos.le) hS_nn) hF_nn) hpoly

private lemma gumbel3_isMultivariateCopula {φ : ℝ} (hφ : 1 ≤ φ) :
    IsMultivariateCopula 3 (fun u : Fin 3 → unitInterval ↦ gumbel3Fun φ (u 0) (u 1) (u 2)) := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  rw [isMultivariateCopula_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u ⟨i, hi⟩
    fin_cases i
    · have hi0 : (u 0 : ℝ) = 0 := congrArg Subtype.val hi
      simp [gumbel3Fun_def, hi0]
    · have hi1 : (u 1 : ℝ) = 0 := congrArg Subtype.val hi
      simp [gumbel3Fun_def, hi1]
    · have hi2 : (u 2 : ℝ) = 0 := congrArg Subtype.val hi
      simp [gumbel3Fun_def, hi2]
  · intro i t
    fin_cases i
    · rcases eq_or_lt_of_le t.2.1 with h0 | ht_pos
      · simp [gumbel3Fun_def, ← h0]
      · simp only [gumbel3Fun_def, Fin.zero_eta, Fin.isValue]
        have h00 : (Function.update (1 : Fin 3 → unitInterval) 0 t 0 : ℝ) = t := by simp
        have h10 : (Function.update (1 : Fin 3 → unitInterval) 0 t 1 : ℝ) = 1 := rfl
        have h20 : (Function.update (1 : Fin 3 → unitInterval) 0 t 2 : ℝ) = 1 := rfl
        rw [h00, h10, h20, ite_eq_right (not_or.mpr ⟨ht_pos.ne', by norm_num⟩)]
        simp only [Real.log_one, neg_zero, Real.zero_rpow hφ_pos.ne', add_zero, one_div]
        have hlog : 0 ≤ -Real.log (t : ℝ) := neg_nonneg.mpr (Real.log_nonpos t.2.1 t.2.2)
        rw [← Real.rpow_mul hlog, mul_inv_cancel₀ hφ_pos.ne', Real.rpow_one, neg_neg,
          Real.exp_log ht_pos]
    · rcases eq_or_lt_of_le t.2.1 with h0 | ht_pos
      · simp [gumbel3Fun_def, ← h0]
      · simp only [gumbel3Fun_def, Fin.mk_one, Fin.isValue]
        have h01 : (Function.update (1 : Fin 3 → unitInterval) 1 t 0 : ℝ) = 1 := rfl
        have h11 : (Function.update (1 : Fin 3 → unitInterval) 1 t 1 : ℝ) = t := by simp
        have h21 : (Function.update (1 : Fin 3 → unitInterval) 1 t 2 : ℝ) = 1 := rfl
        rw [h01, h11, h21,
          ite_eq_right (not_or.mpr ⟨by norm_num, not_or.mpr ⟨ht_pos.ne', by norm_num⟩⟩)]
        simp only [Real.log_one, neg_zero, Real.zero_rpow hφ_pos.ne', add_zero, zero_add, one_div]
        have hlog : 0 ≤ -Real.log (t : ℝ) := neg_nonneg.mpr (Real.log_nonpos t.2.1 t.2.2)
        rw [← Real.rpow_mul hlog, mul_inv_cancel₀ hφ_pos.ne', Real.rpow_one, neg_neg,
          Real.exp_log ht_pos]
    · rcases eq_or_lt_of_le t.2.1 with h0 | ht_pos
      · simp [gumbel3Fun_def, ← h0]
      · simp only [gumbel3Fun_def, Fin.reduceFinMk, Fin.isValue]
        have h02 : (Function.update (1 : Fin 3 → unitInterval) 2 t 0 : ℝ) = 1 := rfl
        have h12 : (Function.update (1 : Fin 3 → unitInterval) 2 t 1 : ℝ) = 1 := rfl
        have h22 : (Function.update (1 : Fin 3 → unitInterval) 2 t 2 : ℝ) = t := by simp
        rw [h02, h12, h22,
          ite_eq_right (not_or.mpr ⟨by norm_num, not_or.mpr ⟨by norm_num, ht_pos.ne'⟩⟩)]
        simp only [Real.log_one, neg_zero, Real.zero_rpow hφ_pos.ne', zero_add, one_div]
        have hlog : 0 ≤ -Real.log (t : ℝ) := neg_nonneg.mpr (Real.log_nonpos t.2.1 t.2.2)
        rw [← Real.rpow_mul hlog, mul_inv_cancel₀ hφ_pos.ne', Real.rpow_one, neg_neg,
          Real.exp_log ht_pos]
  · intro a b hab; exact gumbel3_hyperrectVol_nonneg hφ a b hab

/-- Trivariate Gumbel-Hougaard copula (`φ ≥ 1`). -/
@[nolint defsWithUnderscore] def gumbelCopula3 (φ : ℝ) (hφ : 1 ≤ φ) : MultivariateCopula 3 :=
  MultivariateCopula.ofIsMultivariateCopula _ (gumbel3_isMultivariateCopula hφ)

@[simp, grind =]
theorem gumbelCopula3_apply (φ : ℝ) (hφ : 1 ≤ φ) (u : Fin 3 → unitInterval) :
    gumbelCopula3 φ hφ u = gumbel3Fun φ (u 0) (u 1) (u 2) :=
  MultivariateCopula.ofIsMultivariateCopula_apply _ _ u

/-- For `φ ≥ 1`, the trivariate Gumbel-Hougaard copula dominates `MultivariateCopula.indep 3`. -/
theorem gumbelCopula3_ge_indep {φ : ℝ} (hφ : 1 ≤ φ) (u : Fin 3 → unitInterval) :
    MultivariateCopula.indep 3 u ≤ gumbelCopula3 φ hφ u := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  rw [MultivariateCopula.indep_apply, Fin.prod_univ_three, gumbelCopula3_apply, gumbel3Fun_def]
  split_ifs with h0
  · rcases h0 with h | h | h <;> simp [h]
  · push Not at h0
    obtain ⟨h00, h01, h02⟩ := h0
    have hp0 : 0 < (u 0 : ℝ) := lt_of_le_of_ne (u 0).2.1 (Ne.symm h00)
    have hp1 : 0 < (u 1 : ℝ) := lt_of_le_of_ne (u 1).2.1 (Ne.symm h01)
    have hp2 : 0 < (u 2 : ℝ) := lt_of_le_of_ne (u 2).2.1 (Ne.symm h02)
    let a := -Real.log (u 0 : ℝ)
    let b := -Real.log (u 1 : ℝ)
    let c := -Real.log (u 2 : ℝ)
    have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos (u 0).2.1 (u 0).2.2)
    have hb : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos (u 1).2.1 (u 1).2.2)
    have hc : 0 ≤ c := neg_nonneg.mpr (Real.log_nonpos (u 2).2.1 (u 2).2.2)
    have h12 : (a ^ φ + b ^ φ) ^ (1 / φ) ≤ a + b := Real.rpow_add_rpow_le_add ha hb hφ
    have h12_nn : 0 ≤ (a ^ φ + b ^ φ) ^ (1 / φ) :=
      Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) _
    have h123 : ((a ^ φ + b ^ φ) + c ^ φ) ^ (1 / φ) ≤ a + b + c := by
      have hid : a ^ φ + b ^ φ = ((a ^ φ + b ^ φ) ^ (1 / φ)) ^ φ := by
        rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)),
          one_div_mul_cancel hφ_pos.ne', Real.rpow_one]
      rw [hid]
      linarith [Real.rpow_add_rpow_le_add h12_nn hc hφ]
    have hexp_eq : (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ) = Real.exp (-(a + b + c)) := by
      rw [show -(a + b + c) = Real.log (u 0 : ℝ) + Real.log (u 1 : ℝ) + Real.log (u 2 : ℝ) by
          simp only [a, b, c]; ring,
        Real.exp_add, Real.exp_add, Real.exp_log hp0, Real.exp_log hp1, Real.exp_log hp2]
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (neg_le_neg h123)

/-! ### 4. Trivariate Frank Copula (`θ > 0`) -/

/-- Underlying real formula for the trivariate Frank copula (`θ > 0`). -/
@[nolint defsWithUnderscore] def frank3Fun (θ x y z : ℝ) : ℝ :=
  -(1 / θ) * Real.log (1 + (Real.exp (-θ * x) - 1) * (Real.exp (-θ * y) - 1) *
    (Real.exp (-θ * z) - 1) / (Real.exp (-θ) - 1) ^ 2)

theorem frank3Fun_def (θ x y z : ℝ) :
    frank3Fun θ x y z = -(1 / θ) * Real.log (1 + (Real.exp (-θ * x) - 1) *
      (Real.exp (-θ * y) - 1) * (Real.exp (-θ * z) - 1) / (Real.exp (-θ) - 1) ^ 2) := (rfl)

private def frankC (θ : ℝ) : ℝ := 1 - Real.exp (-θ)

private def frankV (θ t : ℝ) : ℝ := 1 - Real.exp (-θ * t)

private def frankV' (θ t : ℝ) : ℝ := θ * Real.exp (-θ * t)

private def frankW (θ x y z : ℝ) : ℝ := frankV θ x * frankV θ y * frankV θ z / frankC θ ^ 2

private def frankS (θ x y z : ℝ) : ℝ := 1 - frankW θ x y z

private def frankD1 (θ x y z : ℝ) : ℝ :=
  (1 / θ) * (frankV' θ x * frankV θ y * frankV θ z / frankC θ ^ 2) / frankS θ x y z

private def frankD12 (θ x y z : ℝ) : ℝ :=
  (1 / θ) * (frankV' θ x * frankV' θ y * frankV θ z / frankC θ ^ 2) / frankS θ x y z ^ 2

private def frankD123 (θ x y z : ℝ) : ℝ :=
  (1 / θ) * (frankV' θ x * frankV' θ y * frankV' θ z / frankC θ ^ 2) *
    (1 + frankW θ x y z) / frankS θ x y z ^ 3

private lemma frankW_mem_and_S_pos {θ x y z : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    frankW θ x y z ∈ Set.Icc (0 : ℝ) (frankC θ) ∧ 0 < frankS θ x y z := by
  have hc_pos : 0 < frankC θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))
  have hc_lt : frankC θ < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hv_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : frankV θ t ∈ Set.Icc (0 : ℝ) (frankC θ) :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hθ.le) ht.1)),
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) 1⟩
  have hvx := hv_mem hx; have hvy := hv_mem hy; have hvz := hv_mem hz
  have hW : frankW θ x y z ∈ Set.Icc (0 : ℝ) (frankC θ) := by
    dsimp only [frankW]
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg hvx.1 hvy.1) hvz.1) (sq_nonneg _), ?_⟩
    rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
    have h1 : frankV θ x * frankV θ y ≤ frankC θ * frankC θ :=
      mul_le_mul hvx.2 hvy.2 hvy.1 hc_pos.le
    nlinarith [hvz.1, hvz.2, mul_nonneg hvx.1 hvy.1]
  exact ⟨hW, lt_of_lt_of_le (sub_pos.mpr hc_lt) (sub_le_sub_left hW.2 1)⟩

private lemma frank3Fun_eq_log_S (θ x y z : ℝ) :
    frank3Fun θ x y z = -(1 / θ) * Real.log (frankS θ x y z) := by
  rw [frank3Fun_def]
  dsimp only [frankS, frankW, frankV, frankC]
  ring_nf

private lemma frank3_hasDerivAt_all {θ x y z : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ frank3Fun θ t y z) (frankD1 θ x y z) x ∧
      HasDerivAt (fun t ↦ frankD1 θ x t z) (frankD12 θ x y z) y ∧
      HasDerivAt (fun t ↦ frankD12 θ x y t) (frankD123 θ x y z) z := by
  have hc_pos : 0 < frankC θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))
  have hSpos : 0 < frankS θ x y z :=
    (frankW_mem_and_S_pos hθ ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ ⟨hz.1.le, hz.2.le⟩).2
  have hv_deriv (t : ℝ) : HasDerivAt (frankV θ) (frankV' θ t) t := by
    have h1 := ((hasDerivAt_id t).const_mul (-θ)).exp.const_sub 1
    have heq : -(Real.exp (-θ * t) * (-θ * 1)) = frankV' θ t := by dsimp only [frankV']; ring
    exact heq ▸ h1
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [frank3Fun_eq_log_S]
    have hW_d : HasDerivAt (fun t ↦ frankW θ t y z)
        (frankV' θ x * frankV θ y * frankV θ z / frankC θ ^ 2) x :=
      (((hv_deriv x).mul_const (frankV θ y)).mul_const (frankV θ z)).div_const (frankC θ ^ 2)
    have hmul := ((hW_d.const_sub 1).log hSpos.ne').const_mul (-(1 / θ))
    have heq : -(1 / θ) * (-(frankV' θ x * frankV θ y * frankV θ z / frankC θ ^ 2) /
        frankS θ x y z) = frankD1 θ x y z := by dsimp only [frankD1]; ring
    exact heq ▸ hmul
  · have hW_d : HasDerivAt (fun t ↦ frankW θ x t z)
        (frankV θ x * frankV' θ y * frankV θ z / frankC θ ^ 2) y := by
      dsimp only [frankW]
      have h1 := (((hv_deriv y).const_mul (frankV θ x)).mul_const (frankV θ z)).div_const
        (frankC θ ^ 2)
      simpa only [mul_assoc] using h1
    have hdiv := ((hv_deriv y).fun_div (hW_d.const_sub 1) hSpos.ne').const_mul
      ((1 / θ) * (frankV' θ x * frankV θ z / frankC θ ^ 2))
    have hrhs : (fun t ↦ frankD1 θ x t z) =
        fun t ↦ ((1 / θ) * (frankV' θ x * frankV θ z / frankC θ ^ 2)) *
          (frankV θ t / frankS θ x t z) := by
      ext t; dsimp only [frankD1]; ring
    have hlhs : (1 / θ) * (frankV' θ x * frankV θ z / frankC θ ^ 2) *
        ((frankV' θ y * frankS θ x y z -
          frankV θ y * -(frankV θ x * frankV' θ y * frankV θ z / frankC θ ^ 2)) /
          frankS θ x y z ^ 2) = frankD12 θ x y z := by
      dsimp only [frankD12, frankS, frankW]; field_simp [hc_pos.ne', hSpos.ne']; ring
    rw [hrhs, ← hlhs]
    exact hdiv
  · have hW_d : HasDerivAt (fun t ↦ frankW θ x y t)
        (frankV θ x * frankV θ y * frankV' θ z / frankC θ ^ 2) z :=
      ((hv_deriv z).const_mul (frankV θ x * frankV θ y)).div_const (frankC θ ^ 2)
    have hS2 : HasDerivAt (fun t ↦ frankS θ x y t ^ 2)
        (2 * frankS θ x y z * (-(frankV θ x * frankV θ y * frankV' θ z / frankC θ ^ 2))) z := by
      have hp := (hW_d.const_sub 1).pow 2
      have heq : 2 * frankS θ x y z ^ (2 - 1) *
          -(frankV θ x * frankV θ y * frankV' θ z / frankC θ ^ 2) =
          2 * frankS θ x y z * (-(frankV θ x * frankV θ y * frankV' θ z / frankC θ ^ 2)) := by
        ring
      exact heq ▸ hp
    have hdiv := ((hv_deriv z).fun_div hS2 (sq_pos_of_pos hSpos).ne').const_mul
      ((1 / θ) * (frankV' θ x * frankV' θ y / frankC θ ^ 2))
    have hrhs : (fun t ↦ frankD12 θ x y t) =
        fun t ↦ ((1 / θ) * (frankV' θ x * frankV' θ y / frankC θ ^ 2)) *
          (frankV θ t / frankS θ x y t ^ 2) := by
      ext t; dsimp only [frankD12]; ring
    have hlhs : (1 / θ) * (frankV' θ x * frankV' θ y / frankC θ ^ 2) *
        ((frankV' θ z * frankS θ x y z ^ 2 -
          frankV θ z * (2 * frankS θ x y z *
            -(frankV θ x * frankV θ y * frankV' θ z / frankC θ ^ 2))) /
          (frankS θ x y z ^ 2) ^ 2) = frankD123 θ x y z := by
      dsimp only [frankD123, frankS, frankW]; field_simp [hc_pos.ne', hSpos.ne']; ring
    rw [hrhs, ← hlhs]
    exact hdiv

private lemma frank3_hyperrectVol_nonneg {θ : ℝ} (hθ : 0 < θ) (a b : Fin 3 → unitInterval)
    (hab : a ≤ b) :
    0 ≤ hyperrectVol (fun u : Fin 3 → unitInterval ↦ frank3Fun θ (u 0) (u 1) (u 2)) a b := by
  have hS_pos_Ioo {x y z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
      (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < frankS θ x y z :=
    (frankW_mem_and_S_pos hθ ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ ⟨hz.1.le, hz.2.le⟩).2
  have hv_c : Continuous (frankV θ) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hv'_c : Continuous (frankV' θ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hW_c : Continuous (fun r : ℝ × ℝ × ℝ ↦ frankW θ r.1 r.2.1 r.2.2) :=
    (((hv_c.comp continuous_fst).mul (hv_c.comp (continuous_fst.comp continuous_snd))).mul
      (hv_c.comp (continuous_snd.comp continuous_snd))).div_const (frankC θ ^ 2)
  have hS_c : Continuous (fun r : ℝ × ℝ × ℝ ↦ frankS θ r.1 r.2.1 r.2.2) :=
    continuous_const.sub hW_c
  have hG_cont : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ frank3Fun θ r.1 r.2.1 r.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hr_eq : (fun r : ℝ × ℝ × ℝ ↦ frank3Fun θ r.1 r.2.1 r.2.2) =
        fun r ↦ -(1 / θ) * Real.log (frankS θ r.1 r.2.1 r.2.2) :=
      funext fun r ↦ frank3Fun_eq_log_S θ r.1 r.2.1 r.2.2
    rw [hr_eq]
    exact continuousOn_const.mul (hS_c.continuousOn.log fun r hr ↦
      (frankW_mem_and_S_pos hθ hr.1 hr.2.1 hr.2.2).2.ne')
  have hc₁ : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ frankD1 θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (continuous_const.mul ((((hv'_c.comp continuous_fst).mul
      (hv_c.comp (continuous_fst.comp continuous_snd))).mul
      (hv_c.comp (continuous_snd.comp continuous_snd))).div_const
      (frankC θ ^ 2))).continuousOn.div
      hS_c.continuousOn fun _ hr ↦ (hS_pos_Ioo hr.1 hr.2.1 hr.2.2).ne'
  have hc₁₂ : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ frankD12 θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (continuous_const.mul ((((hv'_c.comp continuous_fst).mul
      (hv'_c.comp (continuous_fst.comp continuous_snd))).mul
      (hv_c.comp (continuous_snd.comp continuous_snd))).div_const
      (frankC θ ^ 2))).continuousOn.div
      (hS_c.pow 2).continuousOn fun _ hr ↦ (pow_pos (hS_pos_Ioo hr.1 hr.2.1 hr.2.2) 2).ne'
  have hc₁₂₃ : ContinuousOn (fun r : ℝ × ℝ × ℝ ↦ frankD123 θ r.1 r.2.1 r.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((continuous_const.mul ((((hv'_c.comp continuous_fst).mul
      (hv'_c.comp (continuous_fst.comp continuous_snd))).mul
      (hv'_c.comp (continuous_snd.comp continuous_snd))).div_const (frankC θ ^ 2))).mul
      (continuous_const.add hW_c)).continuousOn.div (hS_c.pow 3).continuousOn
      fun _ hr ↦ (pow_pos (hS_pos_Ioo hr.1 hr.2.1 hr.2.2) 3).ne'
  refine hyperrectVol_three_nonneg_of_continuousOn hG_cont
    (fun _ hx _ hy _ hz ↦ (frank3_hasDerivAt_all hθ hx hy hz).1)
    (fun _ hx _ hy _ hz ↦ (frank3_hasDerivAt_all hθ hx hy hz).2.1)
    (fun _ hx _ hy _ hz ↦ (frank3_hasDerivAt_all hθ hx hy hz).2.2)
    hc₁ hc₁₂ hc₁₂₃ ?_ hab
  intro x hx y hy z hz
  dsimp only [frankD123]
  have hv'x : 0 < frankV' θ x := mul_pos hθ (Real.exp_pos _)
  have hv'y : 0 < frankV' θ y := mul_pos hθ (Real.exp_pos _)
  have hv'z : 0 < frankV' θ z := mul_pos hθ (Real.exp_pos _)
  have h1W : 0 ≤ 1 + frankW θ x y z := by
    have hW0 :=
      (frankW_mem_and_S_pos hθ ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ ⟨hz.1.le, hz.2.le⟩).1.1
    linarith
  have hS3 : 0 < frankS θ x y z ^ 3 := pow_pos (hS_pos_Ioo hx hy hz) 3
  exact div_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hθ.le)
    (div_nonneg (mul_nonneg (mul_nonneg hv'x.le hv'y.le) hv'z.le) (sq_nonneg _))) h1W) hS3.le

private lemma frank3_isMultivariateCopula {θ : ℝ} (hθ : 0 < θ) :
    IsMultivariateCopula 3 (fun u : Fin 3 → unitInterval ↦ frank3Fun θ (u 0) (u 1) (u 2)) := by
  have hden : Real.exp (-θ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)))
  rw [isMultivariateCopula_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u ⟨i, hi⟩
    fin_cases i
    · have hi0 : (u 0 : ℝ) = 0 := congrArg Subtype.val hi
      simp [frank3Fun_def, hi0]
    · have hi1 : (u 1 : ℝ) = 0 := congrArg Subtype.val hi
      simp [frank3Fun_def, hi1]
    · have hi2 : (u 2 : ℝ) = 0 := congrArg Subtype.val hi
      simp [frank3Fun_def, hi2]
  · intro i t
    fin_cases i
    · simp only [frank3Fun_def, Fin.zero_eta, Fin.isValue]
      have h00 : (Function.update (1 : Fin 3 → unitInterval) 0 t 0 : ℝ) = t := by simp
      have h10 : (Function.update (1 : Fin 3 → unitInterval) 0 t 1 : ℝ) = 1 := rfl
      have h20 : (Function.update (1 : Fin 3 → unitInterval) 0 t 2 : ℝ) = 1 := rfl
      rw [h00, h10, h20]
      simp only [mul_one, mul_assoc]
      rw [← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]
      simp [Real.log_exp, hθ.ne']
    · simp only [frank3Fun_def, Fin.mk_one, Fin.isValue]
      have h01 : (Function.update (1 : Fin 3 → unitInterval) 1 t 0 : ℝ) = 1 := rfl
      have h11 : (Function.update (1 : Fin 3 → unitInterval) 1 t 1 : ℝ) = t := by simp
      have h21 : (Function.update (1 : Fin 3 → unitInterval) 1 t 2 : ℝ) = 1 := rfl
      rw [h01, h11, h21]
      simp only [mul_one]
      rw [mul_comm (Real.exp (-θ) - 1) _, mul_assoc, ← sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]
      simp [Real.log_exp, hθ.ne']
    · simp only [frank3Fun_def, Fin.reduceFinMk, Fin.isValue]
      have h02 : (Function.update (1 : Fin 3 → unitInterval) 2 t 0 : ℝ) = 1 := rfl
      have h12 : (Function.update (1 : Fin 3 → unitInterval) 2 t 1 : ℝ) = 1 := rfl
      have h22 : (Function.update (1 : Fin 3 → unitInterval) 2 t 2 : ℝ) = t := by simp
      rw [h02, h12, h22]
      simp only [mul_one]
      rw [← sq, mul_comm ((Real.exp (-θ) - 1) ^ 2) _,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]
      simp [Real.log_exp, hθ.ne']
  · intro a b hab; exact frank3_hyperrectVol_nonneg hθ a b hab

/-- Trivariate Frank copula (`θ > 0`). -/
@[nolint defsWithUnderscore] def frankCopula3 (θ : ℝ) (hθ : 0 < θ) : MultivariateCopula 3 :=
  MultivariateCopula.ofIsMultivariateCopula _ (frank3_isMultivariateCopula hθ)

@[simp, grind =]
theorem frankCopula3_apply (θ : ℝ) (hθ : 0 < θ) (u : Fin 3 → unitInterval) :
    frankCopula3 θ hθ u = frank3Fun θ (u 0) (u 1) (u 2) :=
  MultivariateCopula.ofIsMultivariateCopula_apply _ _ u

end Papers.arxiv_2502_17215
