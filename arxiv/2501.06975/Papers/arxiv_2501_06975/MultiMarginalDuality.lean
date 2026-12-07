module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06975.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Variational.YosidaDomination
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Multi-Marginal Convex Duality, Diagonal Parametrization, and Potential Construction

Formalization of §2.4 and the corresponding supplementary results of
*Monotone Curve Estimation via Convex Duality* (`arXiv:2501.06975v2`):

- $c$-conjugate tuples lie in duality position, and the multi-marginal $c$-transform
  $\bigl(\bigoplus_{j \ne i} f_j\bigr)^c$ is lower-semicontinuous with convex epigraph
  (`MonotoneCurve.tex:555`).
- Remark `fg`: $c$-conjugacy of $\mathbf{f}$ is equivalent to $\tilde{c}$-conjugacy of the
  quadratic lift $g_i = f_i + x^2 / 2$ (`MonotoneCurve.tex:556-558`).
- Lemma `lemma1`: for any $\mathbf{f}$ in duality position, the zero set
  $\Gamma_{\mathbf{f}} = \{\mathbf{x} \mid H(\mathbf{x}; \mathbf{f}) = 0\}$ is coordinatewise
  monotone (`supp_monotone.tex:31-43`).
- Subdifferential characterization of quadratic lifts $s \in \partial g_i(t) \iff
  t = \mathrm{prox}_{f_i}(s)$, duality upper bound $\sum_i g_i^*(s) \le s^2 / 2$, forward
  first-order condition $H(\mathbf{x}; \mathbf{f}) = 0 \implies \mathbf{x} =
  \gamma_{\mathbf{f}}(s(\mathbf{x}))$ (`MonotoneCurve.tex:569`), and conjugate representation of
  the multi-marginal $c$-transform.

## Main declarations

- `Papers.arxiv_2501_06975.IsCConjugate.isInDuality`,
  `lowerSemicontinuous_cTransformTuple`, `convex_epigraph_cTransformTuple`,
  `isProperLscConvex_cTransformTuple`
- `Papers.arxiv_2501_06975.isCConjugate_iff_isTildeCConjugate_quadLift`
- `Papers.arxiv_2501_06975.isCoordMonotone_zeroSetGamma`
- `Papers.arxiv_2501_06975.mem_subdifferential_quadLift_iff`,
  `mem_subdifferential_quadLift_tuple_iff`, `fenchelConjugate_quadLift_sum_le_real`,
  `sum_fenchelConjugate_quadLift_le`, `mem_subdifferential_quadLift_of_lossH_eq_zero`,
  `curveFromTuple_diagSum_of_mem_zeroSetGamma`,
  `cTransformTuple_add_quadHalf_eq_fenchelConjugate`

## Formalization notes

See `MultiMarginalCharacterization.lean` and `README.md` (`## Formalization Notes`) for the Case-1
note on the reverse first-order condition in `MonotoneCurve.tex:569`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

/-! ### Section 1: $c$-conjugacy, duality position, and $c$-transform convexity -/

section CTransformConvexity

private lemma sum_ne_bot_of_forall_ne_bot {ι : Type*} (s : Finset ι) (u : ι → EReal)
    (hu : ∀ j ∈ s, u j ≠ ⊥) : ∑ j ∈ s, u j ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr
        ⟨hu a (Finset.mem_insert_self a s), ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)⟩

private lemma exists_eq_top_of_sum_eq_top {ι : Type*} (s : Finset ι) (u : ι → EReal)
    (h : ∑ j ∈ s, u j = ⊤) : ∃ j ∈ s, u j = ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp at h
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha] at h
      rcases EReal.add_eq_top_iff.mp h with ⟨hatop, _⟩ | ⟨_, hstop⟩
      · exact ⟨a, Finset.mem_insert_self a s, hatop⟩
      · obtain ⟨j, hj, hju⟩ := ih hstop
        exact ⟨j, Finset.mem_insert_of_mem hj, hju⟩

private lemma sum_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι) (u : ι → EReal)
    (hu : ∀ j ∈ s, u j ≠ ⊥) {a : ι} (ha : a ∈ s) (hatop : u a = ⊤) :
    ∑ j ∈ s, u j = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s u ha, hatop]
  exact EReal.top_add_of_ne_bot
    (sum_ne_bot_of_forall_ne_bot _ _ fun j hj ↦ hu j (Finset.mem_of_mem_erase hj))

private lemma ereal_add_coe_le_iff {a b : EReal} {r : ℝ} :
    a + (r : EReal) ≤ b ↔ a ≤ b - (r : EReal) := by
  cases a using EReal.rec with
  | bot => simp
  | top =>
      cases b using EReal.rec with
      | bot => simp [EReal.bot_sub]
      | top => rw [EReal.top_sub_coe]; simp
      | coe s => simp only [EReal.top_add_coe, ← EReal.coe_sub, top_le_iff, EReal.coe_ne_top]
  | coe s =>
      cases b using EReal.rec with
      | bot => simp [EReal.bot_sub, ← EReal.coe_add]
      | top => rw [EReal.top_sub_coe]; simp
      | coe t =>
          simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          exact le_sub_iff_add_le.symm

/-- Every $c$-conjugate tuple $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$ is in duality
position (`MonotoneCurve.tex:555`). -/
theorem IsCConjugate.isInDuality {k : ℕ} {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) :
    IsInDuality f := by
  rw [isCConjugate_def] at hf
  rw [isInDuality_def]
  refine ⟨hf.1, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [lossH_nonneg_iff]
    simp
  · let i₀ : Fin k := ⟨0, hk⟩
    rw [lossH_nonneg_iff, ← Finset.add_sum_erase Finset.univ (fun j ↦ f j (x.ofLp j))
      (Finset.mem_univ i₀)]
    by_cases htop : ∃ j : Fin k, f j (x.ofLp j) = ⊤
    · obtain ⟨j, hj⟩ := htop
      by_cases hji : j = i₀
      · subst hji
        rw [hj, EReal.top_add_of_ne_bot]
        · exact le_top
        · exact sum_ne_bot_of_forall_ne_bot _ _ fun l _ ↦ (hf.1 l).ne_bot _
      · have hsum : ∑ l ∈ Finset.univ.erase i₀, f l (x.ofLp l) = ⊤ :=
          sum_eq_top_of_mem_eq_top _ _ (fun l _ ↦ (hf.1 l).ne_bot _)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
        rw [hsum, EReal.add_top_of_ne_bot ((hf.1 i₀).ne_bot _)]
        exact le_top
    · push Not at htop
      have hsub : ∀ j : Fin k, f j (x.ofLp j) ≠ ⊤ := htop
      have hbot : ∀ j : Fin k, f j (x.ofLp j) ≠ ⊥ := fun j ↦ (hf.1 j).ne_bot _
      have hle := le_cTransformTuple f (i := i₀) (t := x.ofLp i₀) rfl
      rw [← hf.2 i₀ (x.ofLp i₀)] at hle
      have hle' := add_le_add hle
        (le_rfl : (∑ j ∈ Finset.univ.erase i₀, f j (x.ofLp j)) ≤ _)
      have hsum_coe :
          ∑ j ∈ Finset.univ.erase i₀, f j (x.ofLp j) =
            ((∑ j ∈ Finset.univ.erase i₀, (f j (x.ofLp j)).toReal : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (EReal.coe_toReal (hsub j) (hbot j)).symm
      rw [hsum_coe, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
        neg_add_cancel, EReal.coe_zero, add_zero, ← hsum_coe] at hle'
      exact hle'

private def coordZeroReplace {k : ℕ} (i : Fin k) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ if j = i then t else y.ofLp j)

private lemma coordZeroReplace_ofLp_eq {k : ℕ} (i : Fin k) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : (coordZeroReplace i t y).ofLp i = t := by
  simp [coordZeroReplace]

private lemma coordZeroReplace_ofLp_ne {k : ℕ} (i : Fin k) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) {j : Fin k} (hji : j ≠ i) :
    (coordZeroReplace i t y).ofLp j = y.ofLp j := by
  simp [coordZeroReplace, hji]

private lemma multiCost_coordZeroReplace_sub {k : ℕ} (i : Fin k) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    multiCost (coordZeroReplace i t x) - multiCost x =
      (t - x.ofLp i) * ∑ j ∈ Finset.univ.erase i, x.ofLp j := by
  have hz2 := two_mul_multiCost_eq (coordZeroReplace i t x)
  have hx2 := two_mul_multiCost_eq x
  let S : ℝ := ∑ j ∈ Finset.univ.erase i, x.ofLp j
  have hs_z : diagSum (coordZeroReplace i t x) = t + S := by
    rw [diagSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      coordZeroReplace_ofLp_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact coordZeroReplace_ofLp_ne i t x (Finset.ne_of_mem_erase hj)
  have hs_x : diagSum x = x.ofLp i + S := by
    rw [diagSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsq : ∑ j : Fin k, (coordZeroReplace i t x).ofLp j ^ 2 - ∑ j : Fin k, x.ofLp j ^ 2 =
      t ^ 2 - x.ofLp i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (coordZeroReplace i t x).ofLp j ^ 2)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ x.ofLp j ^ 2) (Finset.mem_univ i),
      coordZeroReplace_ofLp_eq]
    have heq : ∑ j ∈ Finset.univ.erase i, (coordZeroReplace i t x).ofLp j ^ 2 =
        ∑ j ∈ Finset.univ.erase i, x.ofLp j ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [coordZeroReplace_ofLp_ne i t x (Finset.ne_of_mem_erase hj)]
    rw [heq]
    ring
  rw [hs_z] at hz2
  rw [hs_x] at hx2
  linarith

private lemma multiCost_coordZeroReplace {k : ℕ} (i : Fin k) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) (hy : y.ofLp i = 0) :
    multiCost (coordZeroReplace i t y) =
      multiCost y + t * ∑ j ∈ Finset.univ.erase i, y.ofLp j := by
  have h := multiCost_coordZeroReplace_sub i t y
  rw [hy, sub_zero] at h
  linarith

private lemma cTransformTuple_eq_iSup_affine {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k)
    (t : ℝ) :
    cTransformTuple f i t =
      ⨆ y : {y : EuclideanSpace ℝ (Fin k) // y.ofLp i = 0},
        ((t * ∑ j ∈ Finset.univ.erase i, y.1.ofLp j : ℝ) : EReal) +
          ((multiCost y.1 : EReal) - ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j)) := by
  apply le_antisymm
  · rw [cTransformTuple_le_iff]
    intro x hx
    let y₀ : EuclideanSpace ℝ (Fin k) := coordZeroReplace i 0 x
    have hy₀ : y₀.ofLp i = 0 := coordZeroReplace_ofLp_eq i 0 x
    let y : {y : EuclideanSpace ℝ (Fin k) // y.ofLp i = 0} := ⟨y₀, hy₀⟩
    have hxy : coordZeroReplace i t y.1 = x := by
      ext j
      by_cases hji : j = i
      · subst hji; rw [coordZeroReplace_ofLp_eq, hx]
      · rw [coordZeroReplace_ofLp_ne _ _ _ hji]
        exact coordZeroReplace_ofLp_ne i 0 x hji
    have hcost := multiCost_coordZeroReplace i t y.1 y.2
    rw [hxy] at hcost
    have hsum : ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j) =
        ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact congrArg (f j) (coordZeroReplace_ofLp_ne i 0 x (Finset.ne_of_mem_erase hj)).symm
    rw [hcost, hsum, EReal.coe_add, add_comm (multiCost y.1 : EReal), sub_eq_add_neg, add_assoc]
    refine le_iSup_of_le y ?_
    rw [← sub_eq_add_neg]
  · refine iSup_le fun ⟨y, hy⟩ ↦ ?_
    let x := coordZeroReplace i t y
    have hx : x.ofLp i = t := coordZeroReplace_ofLp_eq i t y
    have hcost := multiCost_coordZeroReplace i t y hy
    have hsum : ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j) =
        ∑ j ∈ Finset.univ.erase i, f j (y.ofLp j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coordZeroReplace_ofLp_ne _ _ _ (Finset.ne_of_mem_erase hj)]
    have hle := le_cTransformTuple f (i := i) (t := t) (x := x) hx
    rw [hcost, hsum, EReal.coe_add, add_comm (multiCost y : EReal), sub_eq_add_neg, add_assoc]
      at hle
    rwa [← sub_eq_add_neg] at hle

/-- The multi-marginal $c$-transform $\bigl(\bigoplus_{j \ne i} f_j\bigr)^c$ is lower
semicontinuous whenever each $f_j$ ($j \ne i$) never takes the value $\bot$
(`MonotoneCurve.tex:555`). -/
theorem lowerSemicontinuous_cTransformTuple {k : ℕ} {f : Fin k → ℝ → EReal} {i : Fin k}
    (hf : ∀ j : Fin k, j ≠ i → ∀ t : ℝ, f j t ≠ ⊥) :
    LowerSemicontinuous (cTransformTuple f i) := by
  have heq : cTransformTuple f i =
      fun t ↦ ⨆ y : {y : EuclideanSpace ℝ (Fin k) // y.ofLp i = 0},
        ((t * ∑ j ∈ Finset.univ.erase i, y.1.ofLp j : ℝ) : EReal) +
          ((multiCost y.1 : EReal) - ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j)) :=
    funext (cTransformTuple_eq_iSup_affine f i)
  rw [heq]
  refine lowerSemicontinuous_iSup fun y ↦ ?_
  generalize hc_def :
    (multiCost y.1 : EReal) - ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j) = c
  have hc_top : c ≠ ⊤ := by
    have hbot : ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j) ≠ ⊥ :=
      sum_ne_bot_of_forall_ne_bot _ _ fun j hj ↦ hf j (Finset.ne_of_mem_erase hj) _
    intro htop
    rw [← hc_def, sub_eq_add_neg] at htop
    rcases EReal.add_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact EReal.coe_ne_top _ h1
    · exact hbot (neg_inj.mp (by simpa using h2))
  cases c using EReal.rec with
  | bot =>
      have hconst : (fun t : ℝ ↦
          ((t * ∑ j ∈ Finset.univ.erase i, y.1.ofLp j : ℝ) : EReal) + ⊥) = fun _ ↦ ⊥ := by
        ext t; rw [EReal.add_bot]
      rw [hconst]
      exact lowerSemicontinuous_const
  | top => exact absurd rfl hc_top
  | coe r =>
      have hcont : Continuous (fun t : ℝ ↦
          ((t * ∑ j ∈ Finset.univ.erase i, y.1.ofLp j : ℝ) : EReal) + (r : EReal)) := by
        simp_rw [← EReal.coe_add]
        exact EReal.continuous_coe_iff.mpr
          ((continuous_id.mul continuous_const).add continuous_const)
      exact hcont.lowerSemicontinuous

/-- The multi-marginal $c$-transform $\bigl(\bigoplus_{j \ne i} f_j\bigr)^c$ has convex
epigraph whenever each $f_j$ ($j \ne i$) never takes the value $\bot$
(`MonotoneCurve.tex:555`). -/
theorem convex_epigraph_cTransformTuple {k : ℕ} {f : Fin k → ℝ → EReal} {i : Fin k}
    (hf : ∀ j : Fin k, j ≠ i → ∀ t : ℝ, f j t ≠ ⊥) :
    Convex ℝ {p : ℝ × ℝ | cTransformTuple f i p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | cTransformTuple f i p.1 ≤ (p.2 : EReal)} =
      ⋂ y : {y : EuclideanSpace ℝ (Fin k) // y.ofLp i = 0},
        {p : ℝ × ℝ |
          ((p.1 * ∑ j ∈ Finset.univ.erase i, y.1.ofLp j : ℝ) : EReal) +
            ((multiCost y.1 : EReal) - ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j)) ≤
              (p.2 : EReal)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, cTransformTuple_eq_iSup_affine f i p.1,
      iSup_le_iff]
  rw [heq]
  refine convex_iInter fun y ↦ ?_
  generalize hc_def :
    (multiCost y.1 : EReal) - ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j) = c
  have hc_top : c ≠ ⊤ := by
    have hbot : ∑ j ∈ Finset.univ.erase i, f j (y.1.ofLp j) ≠ ⊥ :=
      sum_ne_bot_of_forall_ne_bot _ _ fun j hj ↦ hf j (Finset.ne_of_mem_erase hj) _
    intro htop
    rw [← hc_def, sub_eq_add_neg] at htop
    rcases EReal.add_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact EReal.coe_ne_top _ h1
    · exact hbot (neg_inj.mp (by simpa using h2))
  cases c using EReal.rec with
  | bot =>
      have huniv : {p : ℝ × ℝ |
          ((p.1 * ∑ j ∈ Finset.univ.erase i, y.1.ofLp j : ℝ) : EReal) + ⊥ ≤
            (p.2 : EReal)} = Set.univ := by
        ext p; simp
      rw [huniv]
      exact convex_univ
  | top => exact absurd rfl hc_top
  | coe r =>
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp hq ⊢
      have h1 := mul_le_mul_of_nonneg_left hp ha
      have h2 := mul_le_mul_of_nonneg_left hq hb
      have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
      linarith

/-- Whenever $(\bigoplus_{j \ne i} f_j)^c$ is proper and each $f_j$ ($j \ne i$) avoids $\bot$,
the $c$-transform belongs to $\mathcal{A}(\mathbb{R})$ (`MonotoneCurve.tex:555`). -/
theorem isProperLscConvex_cTransformTuple {k : ℕ} {f : Fin k → ℝ → EReal} {i : Fin k}
    (hf : ∀ j : Fin k, j ≠ i → ∀ t : ℝ, f j t ≠ ⊥)
    (hprop : TauCeti.IsProper (cTransformTuple f i)) :
    IsProperLscConvex (cTransformTuple f i) := by
  rw [isProperLscConvex_iff]
  exact ⟨hprop, lowerSemicontinuous_cTransformTuple hf, convex_epigraph_cTransformTuple hf⟩

/-! ### Section 2: Remark `fg` ($c$-conjugacy via quadratic lift) and Lemma `lemma1` -/

private lemma tildeCost_sub_sum_quadLift {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : ∀ j : Fin k, ∀ u : ℝ, f j u ≠ ⊥) (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    (tildeCost x : EReal) - ∑ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j) =
      ((multiCost x : EReal) - ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j)) +
        (quadHalf (x.ofLp i) : EReal) := by
  by_cases htop : ∃ j ∈ Finset.univ.erase i, f j (x.ofLp j) = ⊤
  · obtain ⟨j, hj, hjtop⟩ := htop
    have hsum1 : ∑ l ∈ Finset.univ.erase i, f l (x.ofLp l) = ⊤ :=
      sum_eq_top_of_mem_eq_top _ _ (fun l _ ↦ hf l _) hj hjtop
    have hsum2 : ∑ l ∈ Finset.univ.erase i, quadLift f l (x.ofLp l) = ⊤ :=
      sum_eq_top_of_mem_eq_top _ _
        (fun l _ ↦ by
          rw [quadLift_apply]
          exact EReal.add_ne_bot_iff.mpr ⟨hf l _, EReal.coe_ne_bot _⟩)
        hj (by simp [quadLift_apply, hjtop])
    rw [hsum1, hsum2, EReal.sub_top, EReal.sub_top, EReal.bot_add]
  · push Not at htop
    have hsum1 : ∑ l ∈ Finset.univ.erase i, f l (x.ofLp l) =
        ((∑ l ∈ Finset.univ.erase i, (f l (x.ofLp l)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      exact (EReal.coe_toReal (htop l hl) (hf l _)).symm
    have hsum2 : ∑ l ∈ Finset.univ.erase i, quadLift f l (x.ofLp l) =
        ((∑ l ∈ Finset.univ.erase i, ((f l (x.ofLp l)).toReal + quadHalf (x.ofLp l)) : ℝ) :
          EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hterm : f l (x.ofLp l) = ((f l (x.ofLp l)).toReal : EReal) :=
        (EReal.coe_toReal (htop l hl) (hf l _)).symm
      rw [quadLift_apply]
      conv_lhs => rw [hterm, ← EReal.coe_add]
    rw [hsum1, hsum2, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have h2 := two_mul_multiCost_eq x
    have hsplit : ∑ l : Fin k, (x.ofLp l) ^ 2 =
        (x.ofLp i) ^ 2 + ∑ l ∈ Finset.univ.erase i, (x.ofLp l) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun l ↦ (x.ofLp l) ^ 2) (Finset.mem_univ i)).symm
    simp only [tildeCost_def, quadHalf_def, Finset.sum_add_distrib]
    rw [← Finset.sum_div]
    linarith

private lemma cTransformTuple_add_quadHalf_eq_tildeCTransformTuple {k : ℕ}
    {f : Fin k → ℝ → EReal} (hf : ∀ j : Fin k, ∀ u : ℝ, f j u ≠ ⊥) (i : Fin k) (t : ℝ) :
    cTransformTuple f i t + (quadHalf t : EReal) =
      tildeCTransformTuple (quadLift f) i t := by
  apply le_antisymm
  · rw [ereal_add_coe_le_iff, cTransformTuple_le_iff]
    intro x hx
    rw [← ereal_add_coe_le_iff]
    conv_lhs => rw [← hx, ← tildeCost_sub_sum_quadLift hf i x]
    rw [tildeCTransformTuple_def]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · rw [tildeCTransformTuple_def]
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    rw [tildeCost_sub_sum_quadLift hf i x, hx]
    exact add_le_add (le_cTransformTuple f hx) le_rfl

/-- Remark `fg` (`MonotoneCurve.tex:556-558`): for a tuple
$\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$, $\mathbf{f}$ is $c$-conjugate if and only if its
quadratic lift $g_i = f_i + x^2/2$ is $\tilde{c}$-conjugate. -/
theorem isCConjugate_iff_isTildeCConjugate_quadLift {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : ∀ i : Fin k, IsProperLscConvex (f i)) :
    IsCConjugate f ↔ IsTildeCConjugate (quadLift f) := by
  rw [isCConjugate_def, isTildeCConjugate_def]
  have hf_bot : ∀ j : Fin k, ∀ u : ℝ, f j u ≠ ⊥ := fun j u ↦ (hf j).ne_bot u
  constructor
  · rintro ⟨_, hct⟩
    refine ⟨fun i ↦ isProperLscConvex_quadLift hf i, fun i t ↦ ?_⟩
    rw [quadLift_apply, hct i t, cTransformTuple_add_quadHalf_eq_tildeCTransformTuple hf_bot i t]
  · rintro ⟨_, htilde⟩
    refine ⟨hf, fun i t ↦ ?_⟩
    have heq := htilde i t
    rw [quadLift_apply, ← cTransformTuple_add_quadHalf_eq_tildeCTransformTuple hf_bot i t] at heq
    have hsub := congrArg (· - (quadHalf t : EReal)) heq
    rw [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hsub
    exact hsub

private lemma multiCost_swap_sum {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    multiCost x + multiCost y -
        (multiCost (coordZeroReplace i (y.ofLp i) x) +
          multiCost (coordZeroReplace i (x.ofLp i) y)) =
      (x.ofLp i - y.ofLp i) * ∑ j ∈ Finset.univ.erase i, (x.ofLp j - y.ofLp j) := by
  have hx := multiCost_coordZeroReplace_sub i (y.ofLp i) x
  have hy := multiCost_coordZeroReplace_sub i (x.ofLp i) y
  rw [Finset.sum_sub_distrib]
  linarith

/-- Lemma `lemma1` (`supp_monotone.tex:31-43`): for any tuple
$\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$ in duality position, the zero set
$\Gamma_{\mathbf{f}} = \{\mathbf{x} \in \mathbb{R}^k \mid H(\mathbf{x}; \mathbf{f}) = 0\}$
is coordinatewise monotone. -/
theorem isCoordMonotone_zeroSetGamma {k : ℕ} {f : Fin k → ℝ → EReal} (hf : IsInDuality f) :
    IsCoordMonotone (zeroSetGamma f) := by
  rw [isInDuality_def] at hf
  rw [isCoordMonotone_def]
  intro y hy x hx i j
  rw [mem_zeroSetGamma_iff, lossH_eq_zero_iff] at hx hy
  have hx_ne_top : ∀ l : Fin k, f l (x.ofLp l) ≠ ⊤ := by
    intro l htop
    have hsum := sum_eq_top_of_mem_eq_top Finset.univ (fun r ↦ f r (x.ofLp r))
      (fun r _ ↦ (hf.1 r).ne_bot _) (Finset.mem_univ l) htop
    rw [hsum] at hx
    exact EReal.top_ne_coe _ hx
  have hy_ne_top : ∀ l : Fin k, f l (y.ofLp l) ≠ ⊤ := by
    intro l htop
    have hsum := sum_eq_top_of_mem_eq_top Finset.univ (fun r ↦ f r (y.ofLp r))
      (fun r _ ↦ (hf.1 r).ne_bot _) (Finset.mem_univ l) htop
    rw [hsum] at hy
    exact EReal.top_ne_coe _ hy
  have hx_real : ∑ l : Fin k, (f l (x.ofLp l)).toReal = multiCost x := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_finsetSum, ← hx]
    refine Finset.sum_congr rfl fun l _ ↦ EReal.coe_toReal (hx_ne_top l) ((hf.1 l).ne_bot _)
  have hy_real : ∑ l : Fin k, (f l (y.ofLp l)).toReal = multiCost y := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_finsetSum, ← hy]
    refine Finset.sum_congr rfl fun l _ ↦ EReal.coe_toReal (hy_ne_top l) ((hf.1 l).ne_bot _)
  have hswap : ∀ l : Fin k,
      0 ≤ (x.ofLp l - y.ofLp l) * ∑ r ∈ Finset.univ.erase l, (x.ofLp r - y.ofLp r) := by
    intro l
    let x' := coordZeroReplace l (y.ofLp l) x
    let y' := coordZeroReplace l (x.ofLp l) y
    have hdx' := (lossH_nonneg_iff f x').mp (hf.2 x')
    have hdy' := (lossH_nonneg_iff f y').mp (hf.2 y')
    have hx'_sum : ∑ r : Fin k, f r (x'.ofLp r) =
        ((∑ r : Fin k, (f r (x'.ofLp r)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrl : r = l
      · subst hrl
        rw [coordZeroReplace_ofLp_eq]
        exact (EReal.coe_toReal (hy_ne_top r) ((hf.1 r).ne_bot _)).symm
      · rw [coordZeroReplace_ofLp_ne _ _ _ hrl]
        exact (EReal.coe_toReal (hx_ne_top r) ((hf.1 r).ne_bot _)).symm
    have hy'_sum : ∑ r : Fin k, f r (y'.ofLp r) =
        ((∑ r : Fin k, (f r (y'.ofLp r)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrl : r = l
      · subst hrl
        rw [coordZeroReplace_ofLp_eq]
        exact (EReal.coe_toReal (hx_ne_top r) ((hf.1 r).ne_bot _)).symm
      · rw [coordZeroReplace_ofLp_ne _ _ _ hrl]
        exact (EReal.coe_toReal (hy_ne_top r) ((hf.1 r).ne_bot _)).symm
    rw [hx'_sum, EReal.coe_le_coe_iff] at hdx'
    rw [hy'_sum, EReal.coe_le_coe_iff] at hdy'
    have hsum_xy : ∑ r : Fin k, ((f r (x'.ofLp r)).toReal + (f r (y'.ofLp r)).toReal) =
        ∑ r : Fin k, ((f r (x.ofLp r)).toReal + (f r (y.ofLp r)).toReal) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
      congr 1
      · simp only [x', y', coordZeroReplace_ofLp_eq]; ring
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrl := Finset.ne_of_mem_erase hr
        simp only [x', y', coordZeroReplace_ofLp_ne _ _ _ hrl]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hx_real, hy_real] at hsum_xy
    rw [← multiCost_swap_sum x y l]
    linarith
  let d : Fin k → ℝ := fun r ↦ x.ofLp r - y.ofLp r
  change 0 ≤ d i * d j
  have hsign : ∀ r : Fin k, 0 ≤ d r * ∑ m ∈ Finset.univ.erase r, d m := hswap
  rcases lt_trichotomy (d i) 0 with hneg | hzero | hpos
  · by_contra hlt
    push Not at hlt
    have hdj_pos : 0 < d j := by nlinarith
    have hne : i ≠ j := by rintro rfl; nlinarith [sq_nonneg (d i)]
    have h1 : ∑ m ∈ Finset.univ.erase i, d m ≤ 0 := nonpos_of_mul_nonneg_right (hsign i) hneg
    have h2 : 0 ≤ ∑ m ∈ Finset.univ.erase j, d m := nonneg_of_mul_nonneg_right (hsign j) hdj_pos
    have hid : ∑ m ∈ Finset.univ.erase j, d m =
        (∑ m ∈ Finset.univ.erase i, d m) + d i - d j := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      ring
    linarith
  · simp [hzero]
  · by_contra hlt
    push Not at hlt
    have hdj_neg : d j < 0 := by nlinarith
    have hne : i ≠ j := by rintro rfl; nlinarith [sq_nonneg (d i)]
    have h1 : 0 ≤ ∑ m ∈ Finset.univ.erase i, d m := nonneg_of_mul_nonneg_right (hsign i) hpos
    have h2 : ∑ m ∈ Finset.univ.erase j, d m ≤ 0 := nonpos_of_mul_nonneg_right (hsign j) hdj_neg
    have hid : ∑ m ∈ Finset.univ.erase j, d m =
        (∑ m ∈ Finset.univ.erase i, d m) + d i - d j := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      ring
    linarith

end CTransformConvexity

/-! ### Section 3: 1D Moreau bridge and forward first-order condition -/

section ProximalDuality

private lemma iSup_coe_sub_ereal (a : ℝ) (u : ℝ → EReal) :
    (⨆ t : ℝ, (a : EReal) - u t) = (a : EReal) - ⨅ t : ℝ, u t := by
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add le_rfl (EReal.neg_le_neg_iff.mpr (iInf_le u t))
  · have hbound : ∀ b : EReal, (∀ t : ℝ, (a : EReal) - u t ≤ b) →
        (a : EReal) - ⨅ t : ℝ, u t ≤ b := by
      intro b hb
      cases b using EReal.rec with
      | bot =>
          have htop : ∀ t : ℝ, u t = ⊤ := by
            intro t
            have ht := hb t
            cases hut : u t using EReal.rec with
            | bot => rw [hut, sub_eq_add_neg] at ht; simp at ht
            | top => rfl
            | coe v =>
                rw [hut, ← EReal.coe_sub] at ht
                exact absurd ht (not_le_of_gt (EReal.bot_lt_coe _))
          have hinf : (⨅ t : ℝ, u t) = ⊤ := by simp [htop]
          rw [hinf, EReal.sub_top]
      | top => exact le_top
      | coe r =>
          have hle_u : ∀ t : ℝ, ((a - r : ℝ) : EReal) ≤ u t := by
            intro t
            have ht := hb t
            cases hut : u t using EReal.rec with
            | bot => rw [hut, sub_eq_add_neg] at ht; simp at ht
            | top => exact le_top
            | coe v =>
                rw [hut, ← EReal.coe_sub, EReal.coe_le_coe_iff] at ht
                rw [EReal.coe_le_coe_iff]
                linarith
          have hinf := le_iInf hle_u
          cases hinf_v : (⨅ t : ℝ, u t) using EReal.rec with
          | bot =>
              rw [hinf_v] at hinf
              exact absurd hinf (not_le_of_gt (EReal.bot_lt_coe _))
          | top => rw [EReal.sub_top]; exact bot_le
          | coe w =>
              rw [hinf_v, EReal.coe_le_coe_iff] at hinf
              rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
              linarith
    exact hbound _ fun t ↦ le_iSup (fun s ↦ (a : EReal) - u s) t

private lemma fenchelConjugate_quadLift_eq {φ : ℝ → EReal} (hφ : IsProperLscConvex φ) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ φ t + (quadHalf t : EReal)) s =
      ((quadHalf s - TauCeti.moreauEnvelope φ 1 s : ℝ) : EReal) := by
  rw [isProperLscConvex_iff] at hφ
  rw [TauCeti.fenchelConjugate_apply]
  have hterm : ∀ t : ℝ,
      (innerₗ ℝ t s : EReal) - (φ t + (quadHalf t : EReal)) =
        (quadHalf s : EReal) -
          (φ t + ((edist s t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal)) := by
    intro t
    have hdist : ((edist s t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((dist s t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) : ℝ) : EReal) :=
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (zero_lt_one' ℝ≥0) s t
    rw [hdist]
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    cases hφt : φ t using EReal.rec with
    | bot => exact absurd hφt (hφ.1.ne_bot t)
    | top => simp [EReal.sub_top]
    | coe v =>
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
          quadHalf_def, Real.dist_eq, sq_abs]
        norm_num
        ring
  simp_rw [hterm]
  rw [iSup_coe_sub_ereal (quadHalf s), ← TauCeti.moreauYosida_eq_iInf]
  rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida hφ.1 hφ.2.2 hφ.2.1 (zero_lt_one' ℝ≥0) s,
    ← EReal.coe_sub]

private lemma fenchelConjugate_quadLift_eq_moreau {φ : ℝ → EReal} (hφ : IsProperLscConvex φ)
    (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ φ t + (quadHalf t : EReal)) s =
      ((TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) φ) 1 s : ℝ) : EReal) := by
  rw [fenchelConjugate_quadLift_eq hφ s]
  rw [isProperLscConvex_iff] at hφ
  have hdec := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate_one
    hφ.1 hφ.2.2 hφ.2.1 s
  have hnorm : ‖s‖ ^ 2 / 2 = quadHalf s := by
    rw [quadHalf_def, Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hdec
  congr 1
  linarith

private lemma fenchelConjugate_quadLift_toReal_eq_moreau {φ : ℝ → EReal}
    (hφ : IsProperLscConvex φ) (s : ℝ) :
    (TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ φ t + (quadHalf t : EReal)) s).toReal =
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) φ) 1 s := by
  rw [fenchelConjugate_quadLift_eq_moreau hφ s, EReal.toReal_coe]

private lemma hasDerivAt_fenchelConjugate_quadLift {φ : ℝ → EReal} (hφ : IsProperLscConvex φ)
    (s : ℝ) :
    HasDerivAt
      (fun u ↦ (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun t ↦ φ t + (quadHalf t : EReal)) u).toReal)
      (TauCeti.proximalMap φ 1 s) s := by
  have heq : (fun u ↦ (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun t ↦ φ t + (quadHalf t : EReal)) u).toReal) =
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) φ) 1 :=
    funext (fenchelConjugate_quadLift_toReal_eq_moreau hφ)
  rw [heq]
  rw [isProperLscConvex_iff] at hφ
  have hconj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hφ.1 hφ.2.2 hφ.2.1
  have hconj_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) φ
  have hconj_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ
  have hd := TauCeti.hasDerivAt_moreauEnvelope_real hconj_prop hconj_conv hconj_lsc
    (zero_lt_one' ℝ≥0) s
  have hprox := TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one hφ.1 hφ.2.2 hφ.2.1 s
  have hyos : TauCeti.yosidaApprox (TauCeti.fenchelConjugate (innerₗ ℝ) φ) 1 s =
      TauCeti.proximalMap φ 1 s := by
    rw [TauCeti.yosidaApprox_apply]
    simp only [NNReal.coe_one, inv_one, one_smul]
    linarith
  rwa [hyos] at hd

private lemma convexOn_fenchelConjugate_quadLift {φ : ℝ → EReal} (hφ : IsProperLscConvex φ) :
    ConvexOn ℝ Set.univ
      (fun u ↦ (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun t ↦ φ t + (quadHalf t : EReal)) u).toReal) := by
  have heq : (fun u ↦ (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun t ↦ φ t + (quadHalf t : EReal)) u).toReal) =
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) φ) 1 :=
    funext (fenchelConjugate_quadLift_toReal_eq_moreau hφ)
  rw [heq]
  rw [isProperLscConvex_iff] at hφ
  exact TauCeti.convexOn_moreauEnvelope
    (TauCeti.isProper_fenchelConjugate_innerₗ hφ.1 hφ.2.2 hφ.2.1)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) φ)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ)
    (zero_lt_one' ℝ≥0)

/-- Characterization of the subdifferential of a quadratic lift `φ(t) + t^2/2` via the
proximal operator: $s \in \partial(\varphi + q)(t) \iff t = \mathrm{prox}_\varphi(s)$. -/
theorem mem_subdifferential_quadLift_iff {φ : ℝ → EReal} (hφ : IsProperLscConvex φ) (s t : ℝ) :
    s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ φ u + (quadHalf u : EReal)) t ↔
      t = TauCeti.proximalMap φ 1 s := by
  rw [isProperLscConvex_iff] at hφ
  rw [TauCeti.mem_subdifferential_iff,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ.1 hφ.2.2 hφ.2.1 (zero_lt_one' ℝ≥0),
    TauCeti.mem_moreauYosidaResolvent_iff]
  have hdiff : ∀ u : ℝ,
      ((edist s u ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((dist s u ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) : ℝ) : EReal) :=
    fun u ↦ TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (zero_lt_one' ℝ≥0) s u
  constructor
  · rintro ⟨hbot, htop, hle⟩
    have hφ_bot : φ t ≠ ⊥ := by
      intro ht; rw [ht, EReal.bot_add] at hbot; exact hbot rfl
    have hφ_top : φ t ≠ ⊤ := by
      intro ht; rw [ht, EReal.top_add_coe] at htop; exact htop rfl
    refine ⟨edist_ne_top s t, fun u _ ↦ ?_⟩
    rw [hdiff t, hdiff u]
    have hle' := hle u
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hle'
    cases hφu : φ u using EReal.rec with
    | bot => exact absurd hφu (hφ.1.ne_bot u)
    | top => simp
    | coe r =>
        rw [hφu] at hle'
        rw [← EReal.coe_toReal hφ_top hφ_bot] at hle' ⊢
        simp only [← EReal.coe_add, EReal.coe_le_coe_iff, quadHalf_def, Real.dist_eq, sq_abs]
          at hle' ⊢
        norm_num at hle' ⊢
        linarith
  · rintro ⟨_, hle⟩
    have hφ_bot : φ t ≠ ⊥ := hφ.1.ne_bot t
    have hφ_top : φ t ≠ ⊤ := by
      obtain ⟨u₀, hu₀⟩ := hφ.1.exists_ne_top
      have h0 := hle u₀ (edist_ne_top s u₀)
      rw [hdiff t, hdiff u₀] at h0
      intro ht
      rw [ht, EReal.top_add_coe] at h0
      rw [← EReal.coe_toReal hu₀ (hφ.1.ne_bot u₀), ← EReal.coe_add] at h0
      exact absurd h0 (not_le_of_gt (EReal.coe_lt_top _))
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hφ_bot, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hφ_top (EReal.coe_ne_top _), fun u ↦ ?_⟩
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    have h0 := hle u (edist_ne_top s u)
    rw [hdiff t, hdiff u] at h0
    cases hφu : φ u using EReal.rec with
    | bot => exact absurd hφu (hφ.1.ne_bot u)
    | top => simp
    | coe r =>
        rw [hφu] at h0
        rw [← EReal.coe_toReal hφ_top hφ_bot] at h0 ⊢
        simp only [← EReal.coe_add, EReal.coe_le_coe_iff, quadHalf_def, Real.dist_eq, sq_abs]
          at h0 ⊢
        norm_num at h0 ⊢
        linarith

/-- Specialization of `mem_subdifferential_quadLift_iff` to the tuple component `quadLift f i`. -/
theorem mem_subdifferential_quadLift_tuple_iff {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : ∀ i : Fin k, IsProperLscConvex (f i)) (i : Fin k) (s t : ℝ) :
    s ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) t ↔
      t = TauCeti.proximalMap (f i) 1 s := by
  have heq : quadLift f i = fun u ↦ f i u + (quadHalf u : EReal) :=
    funext (quadLift_apply f i)
  rw [heq]
  exact mem_subdifferential_quadLift_iff (hf i) s t

/-- Real-valued version of $\sum_{i=1}^k g_i^*(s) \le s^2 / 2$ for tuples in duality position. -/
theorem fenchelConjugate_quadLift_sum_le_real {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : IsInDuality f) (s : ℝ) :
    ∑ i : Fin k, (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal ≤ quadHalf s := by
  rw [isInDuality_def] at hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, quadHalf_def]; positivity
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpick : ∀ i : Fin k, ∃ t : ℝ,
        quadLift f i t ≠ ⊤ ∧
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal - ε / (k : ℝ) ≤
          t * s - (quadLift f i t).toReal := by
      intro i
      have hconj_eq :
          TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s =
            (((TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal : ℝ) : EReal) := by
        have heq : quadLift f i = fun t ↦ f i t + (quadHalf t : EReal) :=
          funext (quadLift_apply f i)
        rw [heq, fenchelConjugate_quadLift_eq_moreau (hf.1 i) s, EReal.toReal_coe]
      set G := (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal
      have hlt : ((G - ε / (k : ℝ) : ℝ) : EReal) <
          TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s := by
        rw [hconj_eq, EReal.coe_lt_coe_iff]
        linarith [div_pos hε hk_pos]
      rw [TauCeti.fenchelConjugate_apply] at hlt
      obtain ⟨t, ht⟩ := lt_iSup_iff.mp hlt
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at ht
      have hgt : quadLift f i t ≠ ⊤ := by
        intro htop
        rw [htop, EReal.sub_top] at ht
        exact not_lt_of_ge bot_le ht
      have hgb : quadLift f i t ≠ ⊥ := by
        rw [quadLift_apply]
        exact EReal.add_ne_bot_iff.mpr ⟨(hf.1 i).ne_bot t, EReal.coe_ne_bot _⟩
      rw [← EReal.coe_toReal hgt hgb, ← EReal.coe_sub, EReal.coe_lt_coe_iff, mul_comm s t] at ht
      exact ⟨t, hgt, ht.le⟩
    choose t hgt hle using hpick
    let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 t
    have hdual := hf.2 x
    rw [lossH_eq_tildeLossH_quadLift, tildeLossH_def] at hdual
    have hsum_coe : ∑ i : Fin k, quadLift f i (x.ofLp i) =
        ((∑ i : Fin k, (quadLift f i (t i)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgb : quadLift f i (t i) ≠ ⊥ := by
        rw [quadLift_apply]
        exact EReal.add_ne_bot_iff.mpr ⟨(hf.1 i).ne_bot _, EReal.coe_ne_bot _⟩
      exact (EReal.coe_toReal (hgt i) hgb).symm
    rw [hsum_coe, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hdual
    have hquad_sum : ∑ i : Fin k, (t i * s - (quadLift f i (t i)).toReal) ≤ quadHalf s := by
      have hx_sum : diagSum x = ∑ i : Fin k, t i := by rw [diagSum_def]
      have hcost : (diagSum x) * s - quadHalf (diagSum x) ≤ quadHalf s := by
        simp only [quadHalf_def]
        nlinarith [sq_nonneg (diagSum x - s)]
      have htilde : tildeCost x = quadHalf (diagSum x) := by rw [tildeCost_def, quadHalf_def]
      have hlin : ∑ i : Fin k, t i * s = (diagSum x) * s := by
        rw [hx_sum, Finset.sum_mul]
      rw [Finset.sum_sub_distrib, hlin]
      rw [htilde] at hdual
      linarith
    have hsum_le :
        ∑ i : Fin k, ((TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal -
          ε / (k : ℝ)) ≤
        ∑ i : Fin k, (t i * s - (quadLift f i (t i)).toReal) :=
      Finset.sum_le_sum fun i _ ↦ hle i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne'] at hsum_le
    linarith

/-- For any tuple $\mathbf{f}$ in duality position,
$\sum_{i=1}^k g_i^*(s) \le s^2/2$ for all $s \in \mathbb{R}$. -/
theorem sum_fenchelConjugate_quadLift_le {k : ℕ} {f : Fin k → ℝ → EReal} (hf : IsInDuality f)
    (s : ℝ) :
    ∑ i : Fin k, TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s ≤ (quadHalf s : EReal) := by
  have hreal := fenchelConjugate_quadLift_sum_le_real hf s
  rw [isInDuality_def] at hf
  have hsum : ∑ i : Fin k, TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s =
      ((∑ i : Fin k,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : quadLift f i = fun t ↦ f i t + (quadHalf t : EReal) := funext (quadLift_apply f i)
    rw [heq, fenchelConjugate_quadLift_eq_moreau (hf.1 i) s, EReal.toReal_coe]
  rw [hsum, EReal.coe_le_coe_iff]
  exact hreal

/-- For any tuple $\mathbf{f}$ in duality position, $H(\mathbf{x}; \mathbf{f}) = 0$ implies
$s(\mathbf{x}) \in \partial g_i(x_i)$ for every coordinate $i$, and hence
$\mathbf{x} = \gamma_{\mathbf{f}}(s(\mathbf{x}))$ (`MonotoneCurve.tex:569`). -/
theorem mem_subdifferential_quadLift_of_lossH_eq_zero {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : IsInDuality f) {x : EuclideanSpace ℝ (Fin k)} (hx : lossH f x = 0) (i : Fin k) :
    diagSum x ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i) := by
  have hf_in := hf
  rw [isInDuality_def] at hf
  rw [lossH_eq_tildeLossH_quadLift, tildeLossH_def] at hx
  have hsum_g : ∑ j : Fin k, quadLift f j (x.ofLp j) = (tildeCost x : EReal) := by
    have h' := congrArg (· + (tildeCost x : EReal)) hx
    dsimp only at h'
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, zero_add] at h'
  have hg_bot : ∀ j : Fin k, quadLift f j (x.ofLp j) ≠ ⊥ := fun j ↦ by
    rw [quadLift_apply]
    exact EReal.add_ne_bot_iff.mpr ⟨(hf.1 j).ne_bot _, EReal.coe_ne_bot _⟩
  have hg_top : ∀ j : Fin k, quadLift f j (x.ofLp j) ≠ ⊤ := by
    intro j hjtop
    have hsum_top := sum_eq_top_of_mem_eq_top Finset.univ (fun l ↦ quadLift f l (x.ofLp l))
      (fun l _ ↦ hg_bot l) (Finset.mem_univ j) hjtop
    rw [hsum_top] at hsum_g
    exact EReal.top_ne_coe _ hsum_g
  set s : ℝ := diagSum x
  have hG_coe : ∀ j : Fin k,
      TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s =
        (((TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal : ℝ) : EReal) := by
    intro j
    have heq : quadLift f j = fun t ↦ f j t + (quadHalf t : EReal) := funext (quadLift_apply f j)
    rw [heq, fenchelConjugate_quadLift_eq_moreau (hf.1 j) s, EReal.toReal_coe]
  have hfy : ∀ j : Fin k,
      x.ofLp j * s ≤
        (quadLift f j (x.ofLp j)).toReal +
          (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal := by
    intro j
    have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ) (hg_top j)
      (by rw [hG_coe j]; exact EReal.coe_ne_top _)
    simpa only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s] using hle
  have hsum_g_real : ∑ j : Fin k, (quadLift f j (x.ofLp j)).toReal = quadHalf s := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_finsetSum]
    have heq : ∑ j : Fin k, ((quadLift f j (x.ofLp j)).toReal : EReal) =
        ∑ j : Fin k, quadLift f j (x.ofLp j) :=
      Finset.sum_congr rfl fun j _ ↦ EReal.coe_toReal (hg_top j) (hg_bot j)
    rw [heq, hsum_g, tildeCost_def, quadHalf_def]
  have hsum_G_le := fenchelConjugate_quadLift_sum_le_real hf_in s
  have hgap_nonneg : ∀ j : Fin k,
      0 ≤ (quadLift f j (x.ofLp j)).toReal +
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal - x.ofLp j * s :=
    fun j ↦ sub_nonneg.mpr (hfy j)
  have hsum_gap : ∑ j : Fin k,
      ((quadLift f j (x.ofLp j)).toReal +
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal - x.ofLp j * s) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_g_real,
      ← diagSum_def]
    change quadHalf s + ∑ j : Fin k,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal - s * s ≤ 0
    have hq : quadHalf s = s * s / 2 := by rw [quadHalf_def]; ring
    linarith
  have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hgap_nonneg j) |>.mp
    (le_antisymm hsum_gap (Finset.sum_nonneg fun j _ ↦ hgap_nonneg j)) i (Finset.mem_univ i)
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
  rw [← EReal.coe_toReal (hg_top i) (hg_bot i), hG_coe i, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  linarith

/-- For any tuple $\mathbf{f}$ in duality position and $\mathbf{x} \in \Gamma_{\mathbf{f}}$,
$\mathbf{x} = \gamma_{\mathbf{f}}(s(\mathbf{x}))$. -/
theorem curveFromTuple_diagSum_of_mem_zeroSetGamma {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : IsInDuality f) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ zeroSetGamma f) :
    x = curveFromTuple f (diagSum x) := by
  ext i
  rw [curveFromTuple_apply_ofLp]
  rw [mem_zeroSetGamma_iff] at hx
  exact (mem_subdifferential_quadLift_tuple_iff ((isInDuality_def f).mp hf).1 i
    (diagSum x) (x.ofLp i)).mp (mem_subdifferential_quadLift_of_lossH_eq_zero hf hx i)

/-- Conjugate identity connecting the multi-marginal $c$-transform of `f` to the Fenchel conjugate
of the residual $s^2 / 2 - \sum_{j \ne i} g_j^*(s)$. -/
theorem cTransformTuple_add_quadHalf_eq_fenchelConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : ∀ j : Fin k, IsProperLscConvex (f j)) (i : Fin k) (t : ℝ) :
    cTransformTuple f i t + (quadHalf t : EReal) =
      TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ ((quadHalf s - ∑ j ∈ Finset.univ.erase i,
          (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal : ℝ) : EReal)) t := by
  let G : Fin k → ℝ → ℝ := fun j s ↦
    (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal
  have hG_coe : ∀ j s, TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s = (G j s : EReal) := by
    intro j s
    have heq : quadLift f j = fun u ↦ f j u + (quadHalf u : EReal) := funext (quadLift_apply f j)
    simp only [G, heq, fenchelConjugate_quadLift_eq_moreau (hf j) s, EReal.toReal_coe]
  have hf_bot : ∀ j u, f j u ≠ ⊥ := fun j u ↦ (hf j).ne_bot u
  rw [cTransformTuple_add_quadHalf_eq_tildeCTransformTuple hf_bot i t, tildeCTransformTuple_def]
  apply le_antisymm
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    by_cases htop : ∃ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j) = ⊤
    · obtain ⟨j, hj, hjtop⟩ := htop
      have hsum_top : ∑ l ∈ Finset.univ.erase i, quadLift f l (x.ofLp l) = ⊤ :=
        sum_eq_top_of_mem_eq_top _ _
          (fun l _ ↦ by
            rw [quadLift_apply]
            exact EReal.add_ne_bot_iff.mpr ⟨(hf l).ne_bot _, EReal.coe_ne_bot _⟩)
          hj hjtop
      rw [hsum_top, EReal.sub_top]
      exact bot_le
    · push Not at htop
      have hgb : ∀ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j) ≠ ⊥ := fun j _ ↦ by
        rw [quadLift_apply]
        exact EReal.add_ne_bot_iff.mpr ⟨(hf j).ne_bot _, EReal.coe_ne_bot _⟩
      set s : ℝ := diagSum x
      have hfy : ∀ j ∈ Finset.univ.erase i,
          x.ofLp j * s - (quadLift f j (x.ofLp j)).toReal ≤ G j s := by
        intro j hj
        have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ) (htop j hj)
          (by rw [hG_coe j s]; exact EReal.coe_ne_top _)
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s] at hle
        linarith
      have hsum_fy := Finset.sum_le_sum hfy
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_fy
      have hsum_x : ∑ j ∈ Finset.univ.erase i, x.ofLp j = s - t := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ x.ofLp j) (Finset.mem_univ i)
        rw [hx, ← diagSum_def] at hadd
        change t + ∑ j ∈ Finset.univ.erase i, x.ofLp j = s at hadd
        linarith
      rw [hsum_x] at hsum_fy
      have hsum_coe : ∑ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j) =
          ((∑ j ∈ Finset.univ.erase i, (quadLift f j (x.ofLp j)).toReal : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        exact Finset.sum_congr rfl fun j hj ↦ (EReal.coe_toReal (htop j hj) (hgb j hj)).symm
      rw [hsum_coe, ← EReal.coe_sub]
      refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) _ s t)
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, tildeCost_def, quadHalf_def]
      change diagSum x ^ 2 / 2 - ∑ j ∈ Finset.univ.erase i, (quadLift f j (x.ofLp j)).toReal ≤
        t * s - (s ^ 2 / 2 - ∑ j ∈ Finset.univ.erase i,
          (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal)
      linarith
  · rw [TauCeti.fenchelConjugate_le_iff]
    intro s
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub]
    set target : ℝ := s * t - (quadHalf s - ∑ j ∈ Finset.univ.erase i, G j s)
    have harb : ∀ ε : ℝ, 0 < ε →
        ((target - ε : ℝ) : EReal) ≤
          ⨆ x : EuclideanSpace ℝ (Fin k), ⨆ (_ : x.ofLp i = t),
            (tildeCost x : EReal) - ∑ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j) := by
      intro ε hε
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hpick : ∀ j : Fin k, ∃ u : ℝ,
          quadLift f j u ≠ ⊤ ∧ G j s - ε / (k : ℝ) ≤ u * s - (quadLift f j u).toReal := by
        intro j
        have hlt : ((G j s - ε / (k : ℝ) : ℝ) : EReal) <
            TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s := by
          rw [hG_coe j s, EReal.coe_lt_coe_iff]
          linarith [div_pos hε hk_pos]
        rw [TauCeti.fenchelConjugate_apply] at hlt
        obtain ⟨u, hu⟩ := lt_iSup_iff.mp hlt
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hu
        have hut : quadLift f j u ≠ ⊤ := by
          intro htop
          rw [htop, EReal.sub_top] at hu
          exact not_lt_of_ge bot_le hu
        have hub : quadLift f j u ≠ ⊥ := by
          rw [quadLift_apply]
          exact EReal.add_ne_bot_iff.mpr ⟨(hf j).ne_bot u, EReal.coe_ne_bot _⟩
        rw [← EReal.coe_toReal hut hub, ← EReal.coe_sub, EReal.coe_lt_coe_iff, mul_comm s u] at hu
        exact ⟨u, hut, hu.le⟩
      choose u hut hule using hpick
      let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j ↦ if j = i then t else u j
      have hx : x.ofLp i = t := by simp [x]
      have hx_ne : ∀ j ∈ Finset.univ.erase i, x.ofLp j = u j := fun j hj ↦ by
        simp [x, Finset.ne_of_mem_erase hj]
      refine le_trans ?_ (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
      have hsum_coe : ∑ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j) =
          ((∑ j ∈ Finset.univ.erase i, (quadLift f j (u j)).toReal : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hx_ne j hj]
        have hub : quadLift f j (u j) ≠ ⊥ := by
          rw [quadLift_apply]
          exact EReal.add_ne_bot_iff.mpr ⟨(hf j).ne_bot _, EReal.coe_ne_bot _⟩
        exact (EReal.coe_toReal (hut j) hub).symm
      rw [hsum_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hdiag : diagSum x = t + ∑ j ∈ Finset.univ.erase i, u j := by
        rw [diagSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hx]
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ hx_ne j hj
      have hquad_ineq : (diagSum x) * s - quadHalf s ≤ tildeCost x := by
        simp only [tildeCost_def, quadHalf_def]
        nlinarith [sq_nonneg (diagSum x - s)]
      have hsum_u := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hule j
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.sum_mul] at hsum_u
      have hcard : ((Finset.univ.erase i : Finset (Fin k)).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans (by simp))
      have hcard_eps : ((Finset.univ.erase i : Finset (Fin k)).card : ℝ) * (ε / (k : ℝ)) ≤ ε := by
        calc ((Finset.univ.erase i : Finset (Fin k)).card : ℝ) * (ε / (k : ℝ))
            ≤ (k : ℝ) * (ε / (k : ℝ)) := by gcongr
          _ = ε := mul_div_cancel₀ _ hk_pos.ne'
      rw [quadHalf_def] at hquad_ineq
      simp only [target, quadHalf_def, nsmul_eq_mul] at hsum_u ⊢
      rw [hdiag, add_mul] at hquad_ineq
      linarith
    generalize hS_def :
      (⨆ x : EuclideanSpace ℝ (Fin k), ⨆ (_ : x.ofLp i = t),
        (tildeCost x : EReal) - ∑ j ∈ Finset.univ.erase i, quadLift f j (x.ofLp j)) = S
    rw [hS_def] at harb
    cases hS : S using EReal.rec with
    | bot =>
        have h1 := harb 1 zero_lt_one
        rw [hS] at h1
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe w =>
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hε' := harb ε hε
        rw [hS, EReal.coe_le_coe_iff] at hε'
        linarith

end ProximalDuality

end Papers.arxiv_2501_06975

end
end

