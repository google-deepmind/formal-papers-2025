module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Imanzadeh Fard, M. R. Azimi, I.
   Akbarbaglu, "$J$-class weighted translations on locally compact groups", arXiv:2506.04730
   (v2), https://arxiv.org/abs/2506.04730. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.JClass
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2506_04730.WeightedTranslation

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Papers.arxiv_2506_04730.AperiodicCriteria
import Papers.arxiv_2506_04730.AperiodicSufficiency
import Papers.arxiv_2506_04730.TorsionCriteria

/-!
# Concrete Realizations and Non-Separable Example

This module formalizes Example 2.9, the non-separable group realization of Remark 2.7, and the
torsion-element realization in the Conclusions of Imanzadeh Fard, Azimi, and Akbarbaglu,
*"$J$-class weighted translations on locally compact groups"*, `arXiv:2506.04730v2`, together with
historical context from an earlier draft of the manuscript, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.04730».passesThroughCompacts_real_of_ne_zero`: every nonzero
  $a \in \mathbb{R}$ passes through compact subsets of $(\mathbb{R}, +)$.
- `Papers.«arxiv-2506.04730».example26Weight`,
  `Papers.«arxiv-2506.04730».example26_extendedLimitSet_zero_eq_univ`, and
  `Papers.«arxiv-2506.04730».example26_not_isHypercyclic`: Example 2.9 on $(\mathbb{R}, +)$ with
  Lebesgue measure, showing $J_{T_{a,w}}(0) = L^p(\mathbb{R})$ while $T_{a,w}$ is not
  hypercyclic.
- `Papers.«arxiv-2506.04730».PosReal`, `Papers.«arxiv-2506.04730».haarPosReal`,
  `Papers.«arxiv-2506.04730».example27_unbounded_exp_not_memLp`,
  `Papers.«arxiv-2506.04730».example27RepairedWeight`,
  `Papers.«arxiv-2506.04730».example27Repaired_extendedLimitSet_zero_eq_univ_and_not_isHypercyclic`:
  historical Example 2.7 from the initial draft on $(\mathbb{R}^+, \times)$ with Haar measure
  $dx / x$ (removed in `arXiv:2506.04730v2`), including the counterexample showing that
  $\omega(x) = \exp(x)$ does not preserve $L^p(\mathbb{R}^+, dx/x)$ and the bounded-weight
  realization $\omega(x) = 1 + x / (1 + x)$.
- `Papers.«arxiv-2506.04730».nonseparable_extendedLimitSet_zero_eq_univ`: Remark 2.7 realization on
  the uncountable discrete group $\mathbb{R}^{(\mathbb{Z})}$ where $J_{T_{a,\omega}}(0) = L^p(G)$
  holds on a non-separable $L^p$ space.
- `Papers.«arxiv-2506.04730».torsion_zmod2_extendedLimitSet_zero_eq_univ`: torsion-element
  realization on $\mathbb{Z}/2\mathbb{Z}$ with $J_{T_{a,\omega}}(0) = L^p(\mathbb{Z}/2\mathbb{Z})$.

## Source correspondence

- `example26Weight`, `example26_extendedLimitSet_zero_eq_univ`, `example26_not_isHypercyclic`:
  Section 2, Example 2.9 (`jvectoronLCG-77-arxiv.tex`).
- `example27_unbounded_exp_not_memLp`, `example27RepairedWeight`,
  `example27Repaired_extendedLimitSet_zero_eq_univ_and_not_isHypercyclic`:
  historical Example 2.7 from the initial draft (removed in `arXiv:2506.04730v2`).
- `nonseparable_extendedLimitSet_zero_eq_univ`: Section 2, Remark 2.7, and Section 3
  (`jvectoronLCG-77-arxiv.tex`).
- `torsion_zmod2_extendedLimitSet_zero_eq_univ`: Section 3 (`jvectoronLCG-77-arxiv.tex`).
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2506_04730

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc
    (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ i ∈ s, f i := prod_le_prod_nonneg s (fun _ _ ↦ zero_le_one) hf

/-! ### Common non-hypercyclicity criterion for weights bounded below by $1$ -/

section NonHypercyclicOfWeightGeOne

/-- If $\omega(x) \ge 1$ everywhere on $G$ and $L^p(G, \mu)$ is nontrivial, then
$\|T_{a,\omega}^n f\|_{L^p} \ge \|f\|_{L^p}$ for every $f \in L^p(G, \mu)$ and $n \in \mathbb{N}$,
so $T_{a,\omega}$ is not hypercyclic. -/
theorem not_isHypercyclic_of_one_le_weight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] [Nontrivial (Lp ℂ p μ)] (a : G)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ) (hω_ge_one : ∀ x, 1 ≤ ω x) :
    ¬ Dynamics.IsHypercyclic (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hnorm_ge : ∀ (n : ℕ) (f : Lp ℂ p μ), ‖f‖ ≤ ‖(T ^ n) f‖ := by
    intro n f
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_weightedTranslation_pow]
    refine eLpNorm_mono_eNorm (Lp.aestronglyMeasurable f) fun x ↦ ?_
    have hfw_ge : 1 ≤ forwardWeightProd a ω n x := by
      rw [forwardWeightProd_apply]
      exact one_le_prod_of_one_le _ fun i _ ↦ hω_ge_one _
    rw [eNorm_mul, ← ofReal_norm (forwardWeightProd a ω n x : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (forwardWeightProd_pos a hω_pos n x).le]
    calc
      ‖f x‖ₑ = 1 * ‖f x‖ₑ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (forwardWeightProd a ω n x) * ‖f x‖ₑ :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hfw_ge)
          zero_le
  rw [Dynamics.isHypercyclic_iff]
  rintro ⟨f, hf⟩
  rw [Dynamics.isHypercyclicVector_iff] at hf
  by_cases hf0 : f = 0
  · subst hf0
    obtain ⟨g, hg0⟩ := exists_ne (0 : Lp ℂ p μ)
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      hf.inter_open_nonempty (Metric.ball g (‖g‖ / 2)) Metric.isOpen_ball
        ⟨g, Metric.mem_ball_self (half_pos hg_pos)⟩
    dsimp only at hy_ball
    have h0 : ((weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd ^ n)
        (0 : Lp ℂ p μ)) = 0 := map_zero _
    rw [h0, Metric.mem_ball, dist_zero_left] at hy_ball
    linarith
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      hf.inter_open_nonempty (Metric.ball (0 : Lp ℂ p μ) (‖f‖ / 2)) Metric.isOpen_ball
        ⟨0, by simp [Metric.mem_ball, half_pos hf_pos]⟩
    rw [Metric.mem_ball, dist_zero_right] at hy_ball
    have hle := hnorm_ge n f
    linarith

end NonHypercyclicOfWeightGeOne

/-! ### Example 2.9: Piecewise weight on $(\mathbb{R}, +)$ -/

section Example26

/-- Borel measurable space structure on `Multiplicative ℝ`. -/
local instance instMeasurableSpaceMultReal : MeasurableSpace (Multiplicative ℝ) :=
  borel (Multiplicative ℝ)

/-- Borel space instance on `Multiplicative ℝ`. -/
local instance instBorelSpaceMultReal : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩

/-- Every nonzero real number $a \ne 0$ passes through compact subsets of $(\mathbb{R}, +)$. -/
theorem passesThroughCompacts_real_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    PassesThroughCompacts (G := Multiplicative ℝ) (Multiplicative.ofAdd a) := by
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, fun m _ ↦ ⟨by simp, by simp⟩⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (1 : Multiplicative ℝ)
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * max R 0) / |a|)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_gt : 2 * max R 0 < (m : ℝ) * |a| := by
      have h1 : (2 * max R 0) / |a| < (m : ℝ) := hN.trans_le (Nat.cast_le.mpr hm)
      exact (div_lt_iff₀ ha_pos).mp h1
    constructor
    · rw [Set.disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      have hxR : |Multiplicative.toAdd (y * Multiplicative.ofAdd a ^ m)| ≤ max R 0 := by
        have h1 : dist (Multiplicative.toAdd (y * Multiplicative.ofAdd a ^ m))
            (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hx)
        rw [Real.dist_eq, toAdd_one, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hyR : |Multiplicative.toAdd y| ≤ max R 0 := by
        have h1 : dist (Multiplicative.toAdd y)
            (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hy)
        rw [Real.dist_eq, toAdd_one, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hadd : Multiplicative.toAdd (y * Multiplicative.ofAdd a ^ m) =
          Multiplicative.toAdd y + (m : ℝ) * a := by
        simp [nsmul_eq_mul]
      rw [hadd] at hxR
      have htri : (m : ℝ) * |a| ≤
          |Multiplicative.toAdd y + (m : ℝ) * a| + |Multiplicative.toAdd y| := by
        have h1 : |(m : ℝ) * a| = (m : ℝ) * |a| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        rw [← h1]
        calc
          |(m : ℝ) * a| = |(Multiplicative.toAdd y + (m : ℝ) * a) - Multiplicative.toAdd y| := by
            ring_nf
          _ ≤ |Multiplicative.toAdd y + (m : ℝ) * a| + |Multiplicative.toAdd y| := abs_sub _ _
      linarith
    · rw [Set.disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      have hxR : |Multiplicative.toAdd (y * Multiplicative.ofAdd a ^ (-(m : ℤ)))| ≤ max R 0 := by
        have h1 : dist (Multiplicative.toAdd (y * Multiplicative.ofAdd a ^ (-(m : ℤ))))
            (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hx)
        rw [Real.dist_eq, toAdd_one, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hyR : |Multiplicative.toAdd y| ≤ max R 0 := by
        have h1 : dist (Multiplicative.toAdd y)
            (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hy)
        rw [Real.dist_eq, toAdd_one, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hadd : Multiplicative.toAdd (y * Multiplicative.ofAdd a ^ (-(m : ℤ))) =
          Multiplicative.toAdd y - (m : ℝ) * a := by
        simp [sub_eq_add_neg]
      rw [hadd] at hxR
      have htri : (m : ℝ) * |a| ≤
          |Multiplicative.toAdd y - (m : ℝ) * a| + |Multiplicative.toAdd y| := by
        have h1 : |(m : ℝ) * a| = (m : ℝ) * |a| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        rw [← h1]
        calc
          |(m : ℝ) * a| = |Multiplicative.toAdd y - (Multiplicative.toAdd y - (m : ℝ) * a)| := by
            ring_nf
          _ ≤ |Multiplicative.toAdd y| + |Multiplicative.toAdd y - (m : ℝ) * a| := abs_sub _ _
          _ = |Multiplicative.toAdd y - (m : ℝ) * a| + |Multiplicative.toAdd y| := add_comm _ _
      linarith

/-- The piecewise weight $w : \mathbb{R} \to (0, \infty)$ from Example 2.9:
$w(x) = \alpha$ for $x \ge 1$, $w(x) = -x/2 + 1$ for $-1 < x < 1$, and $w(x) = \beta$ for
$x \le -1$, with $1 < \alpha < \beta$. -/
noncomputable def example26Weight (α β : ℝ) (x : Multiplicative ℝ) : ℝ :=
  if 1 ≤ Multiplicative.toAdd x then α
  else if Multiplicative.toAdd x ≤ -1 then β
  else -Multiplicative.toAdd x / 2 + 1

theorem example26Weight_measurable (α β : ℝ) : Measurable (example26Weight α β) := by
  unfold example26Weight
  refine Measurable.ite (measurableSet_Ici.preimage continuous_toAdd.measurable) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage continuous_toAdd.measurable) measurable_const ?_
  exact ((continuous_toAdd.measurable.neg.div_const 2).add measurable_const)

theorem example26Weight_ge_half {α β : ℝ} (hα : 1 < α) (hβ : α < β) (x : Multiplicative ℝ) :
    1 / 2 ≤ example26Weight α β x := by
  unfold example26Weight
  split_ifs with h1 h2
  · linarith
  · linarith
  · push Not at h1 h2
    have h2x : (-Multiplicative.toAdd x / 2) * 2 = -Multiplicative.toAdd x := by ring
    linarith

theorem example26Weight_pos {α β : ℝ} (hα : 1 < α) (hβ : α < β) (x : Multiplicative ℝ) :
    0 < example26Weight α β x :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (example26Weight_ge_half hα hβ x)

theorem example26Weight_bddAbove {α β : ℝ} (hβ : α < β) :
    BddAbove (Set.range (example26Weight α β)) := by
  refine ⟨max β (3 / 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold example26Weight
  split_ifs with h1 h2
  · exact le_max_of_le_left hβ.le
  · exact le_max_left _ _
  · push Not at h1 h2
    have h2x : (-Multiplicative.toAdd x / 2) * 2 = -Multiplicative.toAdd x := by ring
    exact le_max_of_le_right (by linarith)

/-- Lebesgue measure on $(\mathbb{R}, +) \cong \mathrm{Multiplicative}\,\mathbb{R}$. -/
noncomputable def lebesgueAddMult : Measure (Multiplicative ℝ) :=
  Measure.map Multiplicative.ofAdd volume

theorem lebesgueAddMult_def :
    lebesgueAddMult = Measure.map Multiplicative.ofAdd volume := by
  rw [lebesgueAddMult]

theorem example26Weight_memLp {α β : ℝ} (hα : 1 < α) (hβ : α < β) :
    MemLp (example26Weight α β) ∞ lebesgueAddMult := by
  refine memLp_top_of_bound (example26Weight_measurable α β).aestronglyMeasurable
    (max β (3 / 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (example26Weight_pos hα hβ x).le]
  exact le_csSup (example26Weight_bddAbove hβ) ⟨x, rfl⟩ |> fun h ↦ by
    unfold example26Weight at h ⊢
    split_ifs with h1 h2
    · exact le_max_of_le_left hβ.le
    · exact le_max_left _ _
    · push Not at h1 h2
      have h2x : (-Multiplicative.toAdd x / 2) * 2 = -Multiplicative.toAdd x := by ring
      exact le_max_of_le_right (by linarith)

scoped instance lebesgueAddMult_isMulRightInvariant : lebesgueAddMult.IsMulRightInvariant := by
  constructor
  intro g
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_mul_const g) hs]
  simp only [lebesgueAddMult, Measure.map_apply continuous_ofAdd.measurable
    (hs.preimage (measurable_mul_const g)),
    Measure.map_apply continuous_ofAdd.measurable hs]
  have hpre : Multiplicative.ofAdd ⁻¹' ((· * g) ⁻¹' s) =
      (· + Multiplicative.toAdd g) ⁻¹' (Multiplicative.ofAdd ⁻¹' s) := by
    ext t; simp
  rw [hpre]
  exact measure_preimage_add_right volume (Multiplicative.toAdd g) _

scoped instance lebesgueAddMult_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts lebesgueAddMult := by
  constructor
  intro K hK
  rw [lebesgueAddMult, Measure.map_apply continuous_ofAdd.measurable hK.measurableSet]
  have hpre : Multiplicative.ofAdd ⁻¹' K = Multiplicative.toAdd '' K := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun h ↦ ⟨Multiplicative.ofAdd t, h, toAdd_ofAdd t⟩,
      fun ⟨x, hx, hxt⟩ ↦ hxt ▸ (ofAdd_toAdd x).symm ▸ hx⟩
  rw [hpre]
  exact (hK.image continuous_toAdd).measure_lt_top

/-- **Example 2.9 (part 1)** (`jvectoronLCG-77-arxiv.tex`, Section 2):
On $G = (\mathbb{R}, +)$ with Lebesgue measure, for any $1 < \alpha < \beta$ and any nonzero
$a \in \mathbb{R}$, the weighted translation $T_{a, w}$ satisfies
$J_{T_{a, w}}(0) = L^p(\mathbb{R})$ for all $1 \le p < \infty$. -/
theorem example26_extendedLimitSet_zero_eq_univ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {α β a : ℝ} (hα : 1 < α) (hβ : α < β) (ha : a ≠ 0) :
    Dynamics.extendedLimitSet
        (weightedTranslation lebesgueAddMult (p := p)
          (Multiplicative.ofAdd a) (example26Weight α β)
          (example26Weight_measurable α β) (example26Weight_pos hα hβ)
          (example26Weight_memLp hα hβ)) 0 =
      Set.univ := by
  have h_reg : lebesgueAddMult.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_of_secondCountable lebesgueAddMult
  rw [extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts lebesgueAddMult hp_top
    (Multiplicative.ofAdd a) (passesThroughCompacts_real_of_ne_zero ha) (example26Weight α β)
    (example26Weight_measurable α β) (example26Weight_pos hα hβ)
    (example26Weight_memLp hα hβ)]
  intro Δ hΔ _
  refine ⟨fun _ ↦ Δ, fun k ↦ k, strictMono_id, fun _ ↦ Subset.rfl, fun _ ↦ hΔ.measurableSet,
    tendsto_const_nhds, ?_⟩
  rcases Δ.eq_empty_or_nonempty with rfl | _
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    simp
  obtain ⟨R, hR⟩ := hΔ.isBounded.subset_closedBall (1 : Multiplicative ℝ)
  let c : ℝ := min α β
  have hc_gt_one : 1 < c := lt_min hα (hα.trans hβ)
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + 1) / |a|)
  have h_large : ∀ (i : ℕ) (x : Multiplicative ℝ), N ≤ i → x ∈ Δ →
      c ≤ example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) := by
    intro i x hi hx
    have hxR : |Multiplicative.toAdd x| ≤ R := by
      have h1 : dist (Multiplicative.toAdd x)
          (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hx)
      rwa [Real.dist_eq, toAdd_one, sub_zero] at h1
    have hi_gt : R + 1 < (i : ℝ) * |a| := by
      have h1 : (R + 1) / |a| < (i : ℝ) := hN.trans_le (Nat.cast_le.mpr hi)
      exact (div_lt_iff₀ ha_pos).mp h1
    have hshift : Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) =
        Multiplicative.toAdd x - (i : ℝ) * a := by
      simp [sub_eq_add_neg]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos'
    · have habs : |a| = -a := abs_of_neg ha_neg
      rw [habs] at hi_gt
      have hge1 : 1 ≤ Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) := by
        rw [hshift]
        have : -R ≤ Multiplicative.toAdd x := (abs_le.mp hxR).1
        nlinarith
      simp only [example26Weight, hge1, ↓reduceIte]
      exact min_le_left α β
    · have habs : |a| = a := abs_of_pos ha_pos'
      rw [habs] at hi_gt
      have hle_neg1 : Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) ≤ -1 := by
        rw [hshift]
        have : Multiplicative.toAdd x ≤ R := (abs_le.mp hxR).2
        nlinarith
      have hnot_ge1 : ¬ (1 ≤ Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (-(i : ℤ)))) := by
        linarith
      simp only [example26Weight, hnot_ge1, hle_neg1, ↓reduceIte]
      exact min_le_right α β
  have h_bound : ∀ (k : ℕ) (x : Multiplicative ℝ), x ∈ Δ →
      invBackwardWeightProd (Multiplicative.ofAdd a) (example26Weight α β) k x ≤
        (2 : ℝ) ^ N * (c⁻¹) ^ (k - N) := by
    intro k x hx
    rw [invBackwardWeightProd_apply, inv_le_iff_one_le_mul₀'
      (Finset.prod_pos fun _ _ ↦ example26Weight_pos hα hβ _)]
    by_cases hkN : k ≤ N
    · have hsub : k - N = 0 := Nat.sub_eq_zero_of_le hkN
      rw [hsub, pow_zero, mul_one]
      have hprod : ((2 : ℝ)⁻¹) ^ k ≤
          ∏ i ∈ Finset.range k,
            example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) := by
        calc
          ((2 : ℝ)⁻¹) ^ k = ∏ _i ∈ Finset.range k, (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i ∈ Finset.range k,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i _ ↦
              example26Weight_ge_half hα hβ _
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hkN
      calc
        (1 : ℝ) = ((2 : ℝ)⁻¹) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ (∏ i ∈ Finset.range k,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ)))) * (2 : ℝ) ^ N :=
          mul_le_mul hprod h2k (pow_nonneg (by norm_num) k)
            (Finset.prod_nonneg fun _ _ ↦ (example26Weight_pos hα hβ _).le)
    · push Not at hkN
      have hsplit : Finset.range k = Finset.Ico 0 N ∪ Finset.Ico N k := by
        rw [Finset.range_eq_Ico]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hkN.le).symm
      rw [hsplit, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 N k)]
      have h1 : ((2 : ℝ)⁻¹) ^ N ≤ ∏ i ∈ Finset.Ico 0 N,
          example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) := by
        calc
          ((2 : ℝ)⁻¹) ^ N = ∏ _i ∈ Finset.Ico 0 N, (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i ∈ Finset.Ico 0 N,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i _ ↦
              example26Weight_ge_half hα hβ _
      have h2 : c ^ (k - N) ≤ ∏ i ∈ Finset.Ico N k,
          example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) := by
        calc
          c ^ (k - N) = ∏ _i ∈ Finset.Ico N k, c := by
            simp [Finset.prod_const, Nat.card_Ico]
          _ ≤ ∏ i ∈ Finset.Ico N k,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ hc_pos.le) fun i hi ↦
              h_large i x (Finset.mem_Ico.mp hi).1 hx
      have hc_id : c ^ (k - N) * (c⁻¹) ^ (k - N) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow]
      have h2_id : (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ N = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (1 : ℝ) = ((2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ N) * (c ^ (k - N) * (c⁻¹) ^ (k - N)) := by
          rw [h2_id, hc_id, mul_one]
        _ ≤ ((2 : ℝ) ^ N * ∏ i ∈ Finset.Ico 0 N,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ)))) *
            ((∏ i ∈ Finset.Ico N k,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ)))) *
              (c⁻¹) ^ (k - N)) := by
          have hleft : (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ N ≤
              (2 : ℝ) ^ N * ∏ i ∈ Finset.Ico 0 N,
                example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) N)
          have hright : c ^ (k - N) * (c⁻¹) ^ (k - N) ≤
              (∏ i ∈ Finset.Ico N k,
                example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ)))) *
                (c⁻¹) ^ (k - N) :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg (inv_nonneg.mpr hc_pos.le) _)
          have hprod1_nn :
              0 ≤ ∏ i ∈ Finset.Ico 0 N,
                example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) :=
            Finset.prod_nonneg fun _ _ ↦ (example26Weight_pos hα hβ _).le
          have hprod2_nn :
              0 ≤ ∏ i ∈ Finset.Ico N k,
                example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))) :=
            Finset.prod_nonneg fun _ _ ↦ (example26Weight_pos hα hβ _).le
          exact mul_le_mul hleft hright (by positivity) (by positivity)
        _ = ((∏ i ∈ Finset.Ico 0 N,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ)))) *
            (∏ i ∈ Finset.Ico N k,
              example26Weight α β (x * Multiplicative.ofAdd a ^ (-(i : ℤ))))) *
            ((2 : ℝ) ^ N * (c⁻¹) ^ (k - N)) := by ring
  have hb_tendsto : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ N * (c⁻¹) ^ (k - N))
      Filter.atTop (nhds 0) := by
    have hc_inv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt_one
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (c⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hc_pos.le) hc_inv_lt
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul (hpow.comp (tendsto_sub_atTop_nat N))
  have hofReal : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ N * (c⁻¹) ^ (k - N)))
      Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
    fun k ↦ essSup_ofReal_restrict_le lebesgueAddMult hΔ.measurableSet fun x hx ↦ h_bound k x hx

/-- **Example 2.9 (part 2)** (`jvectoronLCG-77-arxiv.tex`, Section 2):
The weighted translation $T_{a, w}$ in Example 2.9 is not hypercyclic on $L^p(\mathbb{R})$. -/
theorem example26_not_isHypercyclic {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {α β a : ℝ} (hα : 1 < α) (hβ : α < β) (ha : a ≠ 0) :
    ¬ Dynamics.IsHypercyclic
        (weightedTranslation lebesgueAddMult (p := p)
          (Multiplicative.ofAdd a) (example26Weight α β)
          (example26Weight_measurable α β) (example26Weight_pos hα hβ)
          (example26Weight_memLp hα hβ)) := by
  have h_reg : lebesgueAddMult.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_of_secondCountable lebesgueAddMult
  let T := weightedTranslation lebesgueAddMult (p := p)
    (Multiplicative.ofAdd a) (example26Weight α β)
    (example26Weight_measurable α β) (example26Weight_pos hα hβ)
    (example26Weight_memLp hα hβ)
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  intro hhyp
  obtain ⟨f, hf⟩ := Dynamics.isHypercyclic_iff.mp hhyp
  have hf_ne : f ≠ 0 := by
    rintro rfl
    let K₀ : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
    have hK₀ : IsCompact K₀ := isCompact_Icc.image continuous_ofAdd
    let g₀ : Lp ℂ p lebesgueAddMult :=
      indicatorConstLp p hK₀.measurableSet (IsCompact.measure_lt_top hK₀).ne (1 : ℂ)
    have hg₀_pos : 0 < ‖g₀‖ := by
      rw [norm_indicatorConstLp hp_ne_zero hp_top]
      have hμK₀ : 0 < lebesgueAddMult K₀ := by
        rw [lebesgueAddMult, Measure.map_apply continuous_ofAdd.measurable hK₀.measurableSet]
        have hpre : Multiplicative.ofAdd ⁻¹' K₀ = Set.Icc (0 : ℝ) 1 := by ext t; simp [K₀]
        rw [hpre, Real.volume_Icc]
        norm_num
      exact mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (ENNReal.toReal_pos hμK₀.ne' (IsCompact.measure_lt_top hK₀).ne) _)
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      (Dynamics.isHypercyclicVector_iff.mp hf).inter_open_nonempty
        (Metric.ball g₀ (‖g₀‖ / 2)) Metric.isOpen_ball
        ⟨g₀, Metric.mem_ball_self (half_pos hg₀_pos)⟩
    dsimp only at hy_ball
    have h0 : (T ^ n) (0 : Lp ℂ p lebesgueAddMult) = 0 := map_zero _
    rw [h0, Metric.mem_ball, dist_zero_left] at hy_ball
    linarith
  have hex_m : ∃ m : ℕ, 0 < lebesgueAddMult {x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖} := by
    by_contra hall
    push Not at hall
    have hnull_m : ∀ m : ℕ, lebesgueAddMult {x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖} = 0 :=
      fun m ↦ nonpos_iff_eq_zero.mp (hall m)
    have hsub : {x | f x ≠ 0} ⊆ ⋃ m : ℕ, {x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖} := by
      intro x hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact Set.mem_iUnion.mpr ⟨m, hm.le⟩
    have hae0 : f =ᵐ[lebesgueAddMult] (0 : Multiplicative ℝ → ℂ) := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null hsub (measure_iUnion_null hnull_m)
    exact hf_ne (Lp.ext (hae0.trans (Lp.coeFn_zero ℂ p lebesgueAddMult).symm))
  obtain ⟨m, hm_pos⟩ := hex_m
  let A : Set (Multiplicative ℝ) := {x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖}
  have hA_meas : MeasurableSet A :=
    Measurable.norm (Lp.stronglyMeasurable f).measurable measurableSet_Ici
  obtain ⟨Δ, hΔ_sub, hΔ, hΔ_pos⟩ := hA_meas.exists_lt_isCompact hm_pos
  obtain ⟨R, hR⟩ := hΔ.isBounded.subset_closedBall (1 : Multiplicative ℝ)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + 1) / |a|)
  have h_large : ∀ (i : ℕ) (x : Multiplicative ℝ), N ≤ i → x ∈ Δ →
      1 ≤ example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1)) := by
    intro i x hi hx
    have hxR : |Multiplicative.toAdd x| ≤ R := by
      have h1 : dist (Multiplicative.toAdd x)
          (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hx)
      rwa [Real.dist_eq, toAdd_one, sub_zero] at h1
    have hi_gt : R + 1 < ((i + 1 : ℕ) : ℝ) * |a| := by
      have h1 : (R + 1) / |a| < ((i + 1 : ℕ) : ℝ) := by
        have : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (hN.trans_le (Nat.cast_le.mpr hi)).trans this
      exact (div_lt_iff₀ ha_pos).mp h1
    have hshift : Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (i + 1)) =
        Multiplicative.toAdd x + ((i + 1 : ℕ) : ℝ) * a := by
      simp [nsmul_eq_mul]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos'
    · have habs : |a| = -a := abs_of_neg ha_neg
      rw [habs] at hi_gt
      have hle_neg1 : Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (i + 1)) ≤ -1 := by
        rw [hshift]
        have : Multiplicative.toAdd x ≤ R := (abs_le.mp hxR).2
        nlinarith
      have hnot_ge1 : ¬ (1 ≤ Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (i + 1))) := by
        linarith
      simp only [example26Weight, hnot_ge1, hle_neg1, ↓reduceIte]
      exact (hα.trans hβ).le
    · have habs : |a| = a := abs_of_pos ha_pos'
      rw [habs] at hi_gt
      have hge1 : 1 ≤ Multiplicative.toAdd (x * Multiplicative.ofAdd a ^ (i + 1)) := by
        rw [hshift]
        have : -R ≤ Multiplicative.toAdd x := (abs_le.mp hxR).1
        nlinarith
      simp only [example26Weight, hge1, ↓reduceIte]
      exact hα.le
  have h_lower : ∀ (n : ℕ) (x : Multiplicative ℝ), x ∈ Δ →
      ((2 : ℝ)⁻¹) ^ N ≤ forwardWeightProd (Multiplicative.ofAdd a) (example26Weight α β) n x := by
    intro n x hx
    rw [forwardWeightProd_apply]
    by_cases hnN : n ≤ N
    · calc
        ((2 : ℝ)⁻¹) ^ N ≤ ((2 : ℝ)⁻¹) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN
        _ = ∏ _i ∈ Finset.range n, (1 / 2 : ℝ) := by simp
        _ ≤ ∏ i ∈ Finset.range n, example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1)) :=
          prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i _ ↦
            example26Weight_ge_half hα hβ _
    · push Not at hnN
      have hsplit : Finset.range n = Finset.Ico 0 N ∪ Finset.Ico N n := by
        rw [Finset.range_eq_Ico]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hnN.le).symm
      rw [hsplit, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 N n)]
      have h1 : ((2 : ℝ)⁻¹) ^ N ≤
          ∏ i ∈ Finset.Ico 0 N, example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1)) := by
        calc
          ((2 : ℝ)⁻¹) ^ N = ∏ _i ∈ Finset.Ico 0 N, (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i ∈ Finset.Ico 0 N, example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1)) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i _ ↦
              example26Weight_ge_half hα hβ _
      have h2 : 1 ≤
          ∏ i ∈ Finset.Ico N n, example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1)) :=
        one_le_prod_of_one_le _ fun i hi ↦ h_large i x (Finset.mem_Ico.mp hi).1 hx
      calc
        ((2 : ℝ)⁻¹) ^ N = ((2 : ℝ)⁻¹) ^ N * 1 := (mul_one _).symm
        _ ≤ (∏ i ∈ Finset.Ico 0 N, example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1))) *
            (∏ i ∈ Finset.Ico N n, example26Weight α β (x * Multiplicative.ofAdd a ^ (i + 1))) :=
          mul_le_mul h1 h2 zero_le_one
            (Finset.prod_nonneg fun _ _ ↦ (example26Weight_pos hα hβ _).le)
  let c : ℝ := ((2 : ℝ)⁻¹) ^ N
  have hc_pos : 0 < c := pow_pos (by norm_num) N
  let δ : ℝ := (lebesgueAddMult Δ).toReal / 2
  have hΔ_fin : lebesgueAddMult Δ ≠ ∞ := (IsCompact.measure_lt_top hΔ).ne
  have hδ_pos : 0 < δ := half_pos (ENNReal.toReal_pos hΔ_pos.ne' hΔ_fin)
  have hδ_lt : ENNReal.ofReal δ < lebesgueAddMult Δ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hΔ_fin,
      ENNReal.ofReal_ofNat]
    exact ENNReal.half_lt_self hΔ_pos.ne' hΔ_fin
  obtain ⟨n, E, _, hE_meas, hAE_lt, hess_le⟩ :=
    forwardWeightProd_essSup_tendsto_zero_of_isJVector lebesgueAddMult hp_top
      (Multiplicative.ofAdd a) (example26Weight α β)
      (example26Weight_measurable α β) (example26Weight_pos hα hβ)
      (example26Weight_memLp hα hβ) (hf.isJVector f) hf_ne m hm_pos (half_pos hc_pos) hδ_pos
  have hEΔ_pos : 0 < lebesgueAddMult (E ∩ Δ) := by
    by_contra h0
    have hzero : lebesgueAddMult (E ∩ Δ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hsub_sdiff : Δ ⊆ (E ∩ Δ) ∪ (A \ E) := by
      intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inl ⟨hxE, hx⟩
      · exact Or.inr ⟨hΔ_sub hx, hxE⟩
    have hle : lebesgueAddMult Δ ≤ lebesgueAddMult (E ∩ Δ) + lebesgueAddMult (A \ E) :=
      (measure_mono hsub_sdiff).trans (measure_union_le _ _)
    rw [hzero, zero_add] at hle
    exact not_lt_of_ge hle (hAE_lt.trans hδ_lt)
  have hne0 : (lebesgueAddMult.restrict (E ∩ Δ)) ≠ 0 := by
    intro h0
    have : (lebesgueAddMult.restrict (E ∩ Δ)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at this
    exact hEΔ_pos.ne' this
  have : NeZero (lebesgueAddMult.restrict (E ∩ Δ)) := ⟨hne0⟩
  have h_ess_ge : ENNReal.ofReal c ≤
      essSup (fun x ↦ ENNReal.ofReal
        (forwardWeightProd (Multiplicative.ofAdd a) (example26Weight α β) n x))
        (lebesgueAddMult.restrict E) := by
    calc
      ENNReal.ofReal c =
          essSup (fun _ : Multiplicative ℝ ↦ ENNReal.ofReal c)
            (lebesgueAddMult.restrict (E ∩ Δ)) := (essSup_const (ENNReal.ofReal c) hne0).symm
      _ ≤ essSup (fun x ↦ ENNReal.ofReal
            (forwardWeightProd (Multiplicative.ofAdd a) (example26Weight α β) n x))
            (lebesgueAddMult.restrict (E ∩ Δ)) := by
        refine essSup_mono_ae ?_
        filter_upwards [ae_restrict_mem (hE_meas.inter hΔ.measurableSet)] with x hx
        exact ENNReal.ofReal_le_ofReal (h_lower n x hx.2)
      _ ≤ essSup (fun x ↦ ENNReal.ofReal
            (forwardWeightProd (Multiplicative.ofAdd a) (example26Weight α β) n x))
            (lebesgueAddMult.restrict E) :=
        essSup_mono_measure (Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous
  have hc_le : c ≤ c / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (half_pos hc_pos).le).mp (h_ess_ge.trans hess_le)
  linarith

end Example26

/-! ### Historical v1 Example 2.7 (removed in v2): $(\mathbb{R}^+, \times)$, counterexample for
$\exp$, and bounded-weight realization -/

section Example27

/-- The multiplicative group $\mathbb{R}^+ = \{x \in \mathbb{R} : 0 < x\}$ of positive reals. -/
abbrev PosReal := {x : ℝ // 0 < x}

local instance instIsTopologicalGroupPosReal : IsTopologicalGroup PosReal where
  continuous_mul :=
    (continuous_subtype_val.fst'.mul continuous_subtype_val.snd').subtype_mk _
  continuous_inv :=
    (continuous_subtype_val.inv₀ fun x : PosReal ↦ x.2.ne').subtype_mk _

local instance instLocallyCompactSpacePosReal : LocallyCompactSpace PosReal :=
  isOpen_Ioi.locallyCompactSpace

private lemma continuous_log_posReal : Continuous (fun x : PosReal ↦ Real.log x.1) :=
  (Real.continuousOn_log.domRestrict).comp
    (continuous_subtype_val.codRestrict fun x : PosReal ↦ x.2.ne')

/-- Continuous group isomorphism $(\mathbb{R}, +) \simeq_t \mathbb{R}^+$ given by
$t \mapsto e^t$. -/
noncomputable def expPosRealHomeomorph : Multiplicative ℝ ≃ₜ PosReal where
  toFun t := ⟨Real.exp (Multiplicative.toAdd t), Real.exp_pos (Multiplicative.toAdd t)⟩
  invFun x := Multiplicative.ofAdd (Real.log x.1)
  left_inv t := by ext; simp
  right_inv x := by ext; exact Real.exp_log x.2
  continuous_toFun := (Real.continuous_exp.comp continuous_toAdd).subtype_mk _
  continuous_invFun := continuous_ofAdd.comp continuous_log_posReal

/-- The right-invariant Haar measure $dx / x$ on $(\mathbb{R}^+, \times)$, realized as the
pushforward of Lebesgue measure under $t \mapsto e^t$. -/
noncomputable def haarPosReal : Measure PosReal :=
  Measure.map (fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) volume

private lemma measurableEmbedding_expPosReal :
    MeasurableEmbedding (fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) := by
  let h : ℝ ≃ₜ PosReal :=
    { toFun := fun t ↦ ⟨Real.exp t, Real.exp_pos t⟩
      invFun := fun x ↦ Real.log x.1
      left_inv := fun t ↦ Real.log_exp t
      right_inv := fun x ↦ by ext; exact Real.exp_log x.2
      continuous_toFun := Real.continuous_exp.subtype_mk _
      continuous_invFun := continuous_log_posReal }
  exact h.measurableEmbedding

local instance instIsMulRightInvariantHaarPosReal : haarPosReal.IsMulRightInvariant := by
  constructor
  intro g
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_mul_const g) hs]
  simp only [haarPosReal,
    Measure.map_apply measurableEmbedding_expPosReal.measurable
      (hs.preimage (measurable_mul_const g)),
    Measure.map_apply measurableEmbedding_expPosReal.measurable hs]
  have hpre : (fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) ⁻¹' ((· * g) ⁻¹' s) =
      (· + Real.log g.1) ⁻¹'
        ((fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) ⁻¹' s) := by
    ext t
    simp only [Set.mem_preimage]
    refine iff_of_eq (congrArg (· ∈ s) ?_)
    ext
    simp [Real.exp_add, Real.exp_log g.2]
  rw [hpre]
  exact measure_preimage_add_right volume (Real.log g.1) _

local instance instIsFiniteMeasureOnCompactsHaarPosReal :
    IsFiniteMeasureOnCompacts haarPosReal := by
  constructor
  intro K hK
  rw [haarPosReal, Measure.map_apply measurableEmbedding_expPosReal.measurable hK.measurableSet]
  let h : ℝ ≃ₜ PosReal :=
    { toFun := fun t ↦ ⟨Real.exp t, Real.exp_pos t⟩
      invFun := fun x ↦ Real.log x.1
      left_inv := fun t ↦ Real.log_exp t
      right_inv := fun x ↦ by ext; exact Real.exp_log x.2
      continuous_toFun := Real.continuous_exp.subtype_mk _
      continuous_invFun := continuous_log_posReal }
  exact (h.isCompact_preimage.mpr hK).measure_lt_top

/-- **Counterexample to initial-draft Example 2.7 with unbounded weight $\omega(x) = \exp(x)$**
(removed in `arXiv:2506.04730v2`):
On $G = (\mathbb{R}^+, \times)$ with Haar measure $dx / x$ and $a = 1/2$, the function
$f(x) = \exp(-x / 2) \mathbf{1}_{(1, \infty)}(x)$ lies in $L^p(\mathbb{R}^+, dx / x)$ for every
$1 \le p < \infty$, whereas $x \mapsto \exp(x) f(x a^{-1}) = \mathbf{1}_{(1/2, \infty)}(x)$ is not
in $L^p(\mathbb{R}^+, dx / x)$. -/
theorem example27_unbounded_exp_not_memLp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    let a : PosReal := ⟨1 / 2, by norm_num⟩
    let f : PosReal → ℂ := fun x ↦
      if 1 < x.1 then (Real.exp (-x.1 / 2) : ℂ) else 0
    MemLp f p haarPosReal ∧
      ¬ MemLp (fun x : PosReal ↦ (Real.exp x.1 : ℂ) * f (x * a⁻¹)) p haarPosReal := by
  intro a f
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  constructor
  · have hf_meas : AEStronglyMeasurable f haarPosReal := by
      refine (Measurable.ite (measurableSet_Ioi.preimage measurable_subtype_coe) ?_
        measurable_const).aestronglyMeasurable
      exact Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_subtype_coe.neg.div_const 2))
    have hlt_top : eLpNorm f p haarPosReal < ∞ := by
      rw [haarPosReal,
        eLpNorm_map_measure hf_meas measurableEmbedding_expPosReal.measurable.aemeasurable]
      have hcomp_fn : (f ∘ fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) =
          fun t : ℝ ↦ if 0 < t then (Real.exp (-Real.exp t / 2) : ℂ) else 0 := by
        funext t
        simp [f, Real.one_lt_exp_iff]
      rw [hcomp_fn]
      let g_dom : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator
        fun t : ℝ ↦ ((Real.exp (-(p.toReal / 2) * t) ^ (1 / p.toReal) : ℝ) : ℂ)
      have hg_meas : AEStronglyMeasurable g_dom volume := by
        refine Measurable.aestronglyMeasurable (Measurable.indicator ?_ measurableSet_Ioi)
        exact Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).pow_const _)
      have hf_dom_meas :
          AEStronglyMeasurable (fun t : ℝ ↦ if 0 < t then (Real.exp (-Real.exp t / 2) : ℂ) else 0)
            volume :=
        (Measurable.ite measurableSet_Ioi
          (Complex.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp
              (Real.continuous_exp.measurable.neg.div_const 2)))
          measurable_const).aestronglyMeasurable
      have hdom : eLpNorm (fun t : ℝ ↦ if 0 < t then (Real.exp (-Real.exp t / 2) : ℂ) else 0)
          p volume ≤ eLpNorm g_dom p volume := by
        refine eLpNorm_mono_eNorm hf_dom_meas fun t ↦ ?_
        by_cases ht : 0 < t
        · simp only [g_dom, ht, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem,
            ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp_ge : t ≤ Real.exp t := (Real.add_one_le_exp t).trans' (by linarith)
          have h1 : Real.exp (-Real.exp t / 2) ≤ Real.exp (-t / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-t / 2) = Real.exp (-(p.toReal / 2) * t) ^ (1 / p.toReal) := by
            rw [← Real.exp_mul]
            congr 1
            field_simp [hp_pos.ne']
          exact h1.trans_eq h2
        · simp [g_dom, ht]
      refine hdom.trans_lt ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hg_meas]
      have hlint : ∫⁻ t : ℝ, ‖g_dom t‖ₑ ^ p.toReal ∂volume < ∞ := by
        have hcongr : (fun t : ℝ ↦ ‖g_dom t‖ₑ ^ p.toReal) =
            (Set.Ioi (0 : ℝ)).indicator
              fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(p.toReal / 2) * t)) := by
          funext t
          by_cases ht : 0 < t
          · simp only [g_dom, ht, Set.mem_Ioi, Set.indicator_of_mem,
              ← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _),
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) hp_pos.le,
              ← Real.rpow_mul (Real.exp_pos _).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          · simp [g_dom, ht, ENNReal.zero_rpow_of_pos hp_pos]
        rw [hcongr, lintegral_indicator measurableSet_Ioi]
        have hfin := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hp_pos)) 0).2
        simpa only [HasFiniteIntegral, ← ofReal_norm,
          Real.norm_of_nonneg (Real.exp_pos _).le] using hfin
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint.ne
    rw [MemLp]
    exact hlt_top
  · intro hmem
    have hcomp_mem :
        MemLp ((fun x : PosReal ↦ (Real.exp x.1 : ℂ) * f (x * a⁻¹)) ∘
          fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) p volume :=
      (measurableEmbedding_expPosReal.memLp_map_measure_iff).mp hmem
    have hcomp_eq :
        ((fun x : PosReal ↦ (Real.exp x.1 : ℂ) * f (x * a⁻¹)) ∘
          fun t : ℝ ↦ (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) =
        (Set.Ioi (-Real.log 2)).indicator fun _ ↦ (1 : ℂ) := by
      funext t
      have ha_inv : a⁻¹ = ⟨2, by norm_num⟩ := by ext; norm_num [a]
      have hmul : ((⟨Real.exp t, Real.exp_pos t⟩ * (⟨2, by norm_num⟩ : PosReal) : PosReal) : ℝ) =
          Real.exp t * 2 := rfl
      simp only [Function.comp_apply, ha_inv, f, hmul]
      have hcond : (1 : ℝ) < Real.exp t * 2 ↔ -Real.log 2 < t := by
        calc
          (1 : ℝ) < Real.exp t * 2 ↔
              Real.exp 0 < Real.exp t * Real.exp (Real.log 2) := by
            rw [Real.exp_zero, Real.exp_log (by norm_num)]
          _ ↔ Real.exp 0 < Real.exp (t + Real.log 2) := by rw [← Real.exp_add]
          _ ↔ 0 < t + Real.log 2 := Real.exp_lt_exp
          _ ↔ -Real.log 2 < t := by constructor <;> intro h <;> linarith
      by_cases ht : -Real.log 2 < t
      · have hcond' : (1 : ℝ) < Real.exp t * 2 := hcond.mpr ht
        simp only [hcond', ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
          ← Complex.ofReal_mul, ← Real.exp_add]
        have hexp0 : Real.exp (Real.exp t + -(Real.exp t * 2) / 2) = 1 := by
          have : Real.exp t + -(Real.exp t * 2) / 2 = 0 := by ring
          rw [this, Real.exp_zero]
        rw [hexp0, Complex.ofReal_one]
      · have hcond' : ¬ ((1 : ℝ) < Real.exp t * 2) := fun h ↦ ht (hcond.mp h)
        simp only [hcond', ↓reduceIte, mul_zero,
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht)]
    rw [hcomp_eq] at hcomp_mem
    have hlt : eLpNorm ((Set.Ioi (-Real.log 2)).indicator fun _ ↦ (1 : ℂ)) p volume < ∞ :=
      MemLp.eLpNorm_lt_top hcomp_mem
    rw [eLpNorm_indicator_const measurableSet_Ioi.nullMeasurableSet hp_ne_zero hp_top] at hlt
    simp only [Real.volume_Ioi, eNorm_one, one_mul] at hlt
    rw [one_div, ENNReal.top_rpow_of_pos (inv_pos.mpr hp_pos)] at hlt
    exact lt_irrefl ∞ hlt

/-- Sharp bounded continuous weight $\omega(x) = 1 + x / (1 + x)$ on $\mathbb{R}^+$ repairing
Example 2.7. -/
noncomputable def example27RepairedWeight (x : PosReal) : ℝ :=
  1 + x.1 / (1 + x.1)

theorem example27RepairedWeight_continuous : Continuous example27RepairedWeight :=
  continuous_const.add (continuous_subtype_val.div
    (continuous_const.add continuous_subtype_val) fun x ↦ by linarith [x.2])

theorem example27RepairedWeight_ge_one (x : PosReal) : 1 ≤ example27RepairedWeight x := by
  unfold example27RepairedWeight
  have : 0 ≤ x.1 / (1 + x.1) := div_nonneg x.2.le (by linarith [x.2])
  linarith

theorem example27RepairedWeight_pos (x : PosReal) : 0 < example27RepairedWeight x :=
  zero_lt_one.trans_le (example27RepairedWeight_ge_one x)

theorem example27RepairedWeight_bddAbove : BddAbove (Set.range example27RepairedWeight) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold example27RepairedWeight
  have h1 : x.1 / (1 + x.1) ≤ 1 := (div_le_one (by linarith [x.2])).mpr (by linarith)
  linarith

theorem example27RepairedWeight_memLp : MemLp example27RepairedWeight ∞ haarPosReal := by
  refine memLp_top_of_bound example27RepairedWeight_continuous.measurable.aestronglyMeasurable
    2 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (example27RepairedWeight_pos x).le]
  unfold example27RepairedWeight
  have h1 : x.1 / (1 + x.1) ≤ 1 := (div_le_one (by linarith [x.2])).mpr (by linarith)
  linarith

/-- **Bounded-weight realization for initial-draft Example 2.7**
(removed in `arXiv:2506.04730v2`):
On $G = (\mathbb{R}^+, \times)$ with Haar measure $dx / x$, $a = 1/2$, and the bounded continuous
weight $\omega(x) = 1 + x / (1 + x)$, we have $J_{T_{1/2, \omega}}(0) = L^p(\mathbb{R}^+, dx / x)$
while $T_{1/2, \omega}$ is not hypercyclic. -/
theorem example27Repaired_extendedLimitSet_zero_eq_univ_and_not_isHypercyclic {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    let a : PosReal := ⟨1 / 2, by norm_num⟩
    let T := weightedTranslation haarPosReal (p := p) a example27RepairedWeight
      example27RepairedWeight_continuous.measurable example27RepairedWeight_pos
      example27RepairedWeight_memLp
    Dynamics.extendedLimitSet T 0 = Set.univ ∧ ¬ Dynamics.IsHypercyclic T := by
  intro a T
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have : Nontrivial (Lp ℂ p haarPosReal) := by
    let φ : ℝ → PosReal := fun t ↦ ⟨Real.exp t, Real.exp_pos t⟩
    let K₀ : Set PosReal := φ '' Set.Icc (0 : ℝ) (Real.log 2)
    have hK₀ : IsCompact K₀ := isCompact_Icc.image (Real.continuous_exp.subtype_mk _)
    let g₀ : Lp ℂ p haarPosReal :=
      indicatorConstLp p hK₀.measurableSet (IsCompact.measure_lt_top hK₀).ne (1 : ℂ)
    have hg₀_pos : 0 < ‖g₀‖ := by
      rw [norm_indicatorConstLp hp_ne_zero hp_top]
      have hμK₀ : 0 < haarPosReal K₀ := by
        rw [haarPosReal,
          Measure.map_apply measurableEmbedding_expPosReal.measurable hK₀.measurableSet]
        have hpre : φ ⁻¹' K₀ = Set.Icc (0 : ℝ) (Real.log 2) := by
          ext t
          simp only [K₀, Set.mem_preimage, Set.mem_image]
          refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
          have : s = t := Real.exp_injective (congrArg Subtype.val hst)
          rwa [← this]
        rw [hpre, Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
        exact Real.log_pos (by norm_num)
      exact mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (ENNReal.toReal_pos hμK₀.ne' (IsCompact.measure_lt_top hK₀).ne) _)
    exact ⟨⟨g₀, 0, fun h0 ↦ by simp [h0] at hg₀_pos⟩⟩
  have h_reg : haarPosReal.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_of_secondCountable haarPosReal
  have ha_pass : PassesThroughCompacts a := by
    intro K hK
    obtain ⟨N, hN⟩ := passesThroughCompacts_real_of_ne_zero
      (a := Real.log (1 / 2 : ℝ)) (by norm_num) (expPosRealHomeomorph ⁻¹' K)
      (expPosRealHomeomorph.isCompact_preimage.mpr hK)
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := hN m hm
    constructor
    · rw [Set.disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      have hx' : Multiplicative.ofAdd (Real.log (y * a ^ m).1) ∈
          expPosRealHomeomorph ⁻¹' K := by
        change expPosRealHomeomorph (Multiplicative.ofAdd (Real.log (y * a ^ m).1)) ∈ K
        have heq : expPosRealHomeomorph (Multiplicative.ofAdd (Real.log (y * a ^ m).1)) =
            y * a ^ m := by
          ext; exact Real.exp_log (y * a ^ m).2
        rwa [heq]
      have hy' : Multiplicative.ofAdd (Real.log (y * a ^ m).1) ∈
          (fun z ↦ z * Multiplicative.ofAdd (Real.log (1 / 2 : ℝ)) ^ m) ''
            (expPosRealHomeomorph ⁻¹' K) := by
        refine ⟨Multiplicative.ofAdd (Real.log y.1), ?_, ?_⟩
        · change expPosRealHomeomorph (Multiplicative.ofAdd (Real.log y.1)) ∈ K
          have heq : expPosRealHomeomorph (Multiplicative.ofAdd (Real.log y.1)) = y := by
            ext; exact Real.exp_log y.2
          rwa [heq]
        · ext
          have hcoe : (y * a ^ m).1 = y.1 * (1 / 2 : ℝ) ^ m := rfl
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, hcoe]
          rw [Real.log_mul y.2.ne' (pow_ne_zero m (by norm_num)), Real.log_pow]
      exact Set.disjoint_left.mp hd1 hx' hy'
    · rw [Set.disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      have hx' : Multiplicative.ofAdd (Real.log (y * a ^ (-(m : ℤ))).1) ∈
          expPosRealHomeomorph ⁻¹' K := by
        change expPosRealHomeomorph (Multiplicative.ofAdd (Real.log (y * a ^ (-(m : ℤ))).1)) ∈ K
        have heq : expPosRealHomeomorph (Multiplicative.ofAdd (Real.log (y * a ^ (-(m : ℤ))).1)) =
            y * a ^ (-(m : ℤ)) := by
          ext; exact Real.exp_log (y * a ^ (-(m : ℤ))).2
        rwa [heq]
      have hy' : Multiplicative.ofAdd (Real.log (y * a ^ (-(m : ℤ))).1) ∈
          (fun z ↦ z * Multiplicative.ofAdd (Real.log (1 / 2 : ℝ)) ^ (-(m : ℤ))) ''
            (expPosRealHomeomorph ⁻¹' K) := by
        refine ⟨Multiplicative.ofAdd (Real.log y.1), ?_, ?_⟩
        · change expPosRealHomeomorph (Multiplicative.ofAdd (Real.log y.1)) ∈ K
          have heq : expPosRealHomeomorph (Multiplicative.ofAdd (Real.log y.1)) = y := by
            ext; exact Real.exp_log y.2
          rwa [heq]
        · ext
          have hcoe : (y * a ^ (-(m : ℤ))).1 = y.1 * (1 / 2 : ℝ) ^ (-(m : ℤ)) := rfl
          simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hcoe]
          rw [Real.log_mul y.2.ne' (zpow_ne_zero (-(m : ℤ)) (by norm_num)), Real.log_zpow]
      exact Set.disjoint_left.mp hd2 hx' hy'
  refine ⟨?_, not_isHypercyclic_of_one_le_weight haarPosReal a example27RepairedWeight
    example27RepairedWeight_continuous.measurable example27RepairedWeight_pos
    example27RepairedWeight_memLp example27RepairedWeight_ge_one⟩
  rw [extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts haarPosReal hp_top a ha_pass
    example27RepairedWeight example27RepairedWeight_continuous.measurable
    example27RepairedWeight_pos example27RepairedWeight_memLp]
  intro Δ hΔ _
  refine ⟨fun _ ↦ Δ, fun k ↦ k, strictMono_id, fun _ ↦ Subset.rfl, fun _ ↦ hΔ.measurableSet,
    tendsto_const_nhds, ?_⟩
  rcases Δ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    simp
  have hΔ_img : IsCompact (Subtype.val '' Δ) := hΔ.image continuous_subtype_val
  obtain ⟨R, hR⟩ := hΔ_img.isBounded.subset_closedBall 0
  have hR_pos : 0 < R := by
    have h1 := Metric.mem_closedBall.mp (hR (Set.mem_image_of_mem _ hx₀))
    rw [Real.dist_eq, sub_zero, abs_of_pos x₀.2] at h1
    exact x₀.2.trans_le h1
  have hΔ_log : IsCompact (expPosRealHomeomorph ⁻¹' Δ) :=
    expPosRealHomeomorph.isCompact_preimage.mpr hΔ
  obtain ⟨R₀, hR₀⟩ := hΔ_log.isBounded.subset_closedBall (1 : Multiplicative ℝ)
  let δ : ℝ := Real.exp (-max R₀ 0)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : ∀ x ∈ Δ, δ ≤ x.1 := by
    intro x hx
    have hlog : |Real.log x.1| ≤ max R₀ 0 := by
      have hmem : Multiplicative.ofAdd (Real.log x.1) ∈ expPosRealHomeomorph ⁻¹' Δ := by
        simpa [expPosRealHomeomorph, Real.exp_log x.2] using hx
      have h1 : dist (Multiplicative.toAdd (Multiplicative.ofAdd (Real.log x.1)))
          (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
      rw [Real.dist_eq, toAdd_one, sub_zero, toAdd_ofAdd] at h1
      exact h1.trans (le_max_left _ _)
    have hneg : -max R₀ 0 ≤ Real.log x.1 := (abs_le.mp hlog).1
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log x.2)
  let N : ℕ := Nat.ceil (R / δ) + 1
  have h2N_ge : R / δ ≤ (2 : ℝ) ^ N := by
    have h1 : R / δ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    exact h1.trans h2
  let c : ℝ := 1 + R / (1 + R)
  have hc_gt_one : 1 < c := by
    have : 0 < R / (1 + R) := div_pos hR_pos (by linarith)
    linarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  have ha_inv : a⁻¹ = ⟨2, by norm_num⟩ := by ext; norm_num [a]
  have h_large : ∀ (i : ℕ) (x : PosReal), N ≤ i → x ∈ Δ →
      c ≤ example27RepairedWeight (x * a ^ (-(i : ℤ))) := by
    intro i x hi hx
    have hx_ge : R ≤ (x * a ^ (-(i : ℤ))).1 := by
      have hpow : (x * a ^ (-(i : ℤ))).1 = x.1 * (2 : ℝ) ^ i := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ha_inv]
        simp
      rw [hpow]
      have h2i : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi
      calc
        R = δ * (R / δ) := (mul_div_cancel₀ R hδ_pos.ne').symm
        _ ≤ x.1 * (2 : ℝ) ^ i :=
          mul_le_mul (hδ_le x hx) (h2N_ge.trans h2i) (by positivity) x.2.le
    unfold example27RepairedWeight
    have hfrac : R / (1 + R) ≤ (x * a ^ (-(i : ℤ))).1 / (1 + (x * a ^ (-(i : ℤ))).1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [(x * a ^ (-(i : ℤ))).2])]
      nlinarith
    linarith
  have h_bound : ∀ (k : ℕ) (x : PosReal), x ∈ Δ →
      invBackwardWeightProd a example27RepairedWeight k x ≤ (c⁻¹) ^ (k - N) := by
    intro k x hx
    rw [invBackwardWeightProd_apply, inv_pow,
      inv_le_inv₀ (Finset.prod_pos fun _ _ ↦ example27RepairedWeight_pos _) (pow_pos hc_pos _)]
    by_cases hkN : k ≤ N
    · rw [Nat.sub_eq_zero_of_le hkN, pow_zero]
      exact one_le_prod_of_one_le _ fun _ _ ↦ example27RepairedWeight_ge_one _
    · push Not at hkN
      have hsplit : Finset.range k = Finset.Ico 0 N ∪ Finset.Ico N k := by
        rw [Finset.range_eq_Ico]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hkN.le).symm
      rw [hsplit, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 N k)]
      have h1 : 1 ≤ ∏ i ∈ Finset.Ico 0 N, example27RepairedWeight (x * a ^ (-(i : ℤ))) :=
        one_le_prod_of_one_le _ fun _ _ ↦ example27RepairedWeight_ge_one _
      have h2 : c ^ (k - N) ≤
          ∏ i ∈ Finset.Ico N k, example27RepairedWeight (x * a ^ (-(i : ℤ))) := by
        calc
          c ^ (k - N) = ∏ _i ∈ Finset.Ico N k, c := by
            simp [Finset.prod_const, Nat.card_Ico]
          _ ≤ ∏ i ∈ Finset.Ico N k, example27RepairedWeight (x * a ^ (-(i : ℤ))) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ hc_pos.le) fun i hi ↦
              h_large i x (Finset.mem_Ico.mp hi).1 hx
      calc
        c ^ (k - N) = 1 * c ^ (k - N) := (one_mul _).symm
        _ ≤ (∏ i ∈ Finset.Ico 0 N, example27RepairedWeight (x * a ^ (-(i : ℤ)))) *
            (∏ i ∈ Finset.Ico N k, example27RepairedWeight (x * a ^ (-(i : ℤ)))) :=
          mul_le_mul h1 h2 (pow_nonneg hc_pos.le _)
            (Finset.prod_nonneg fun _ _ ↦ (example27RepairedWeight_pos _).le)
  have hb_tendsto : Filter.Tendsto (fun k : ℕ ↦ (c⁻¹) ^ (k - N)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hc_pos.le)
      (inv_lt_one_of_one_lt₀ hc_gt_one)).comp (tendsto_sub_atTop_nat N)
  have hofReal : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((c⁻¹) ^ (k - N)))
      Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
    fun k ↦ essSup_ofReal_restrict_le haarPosReal hΔ.measurableSet fun x hx ↦ h_bound k x hx

end Example27

/-! ### Remark 2.7 (non-separable $L^p(G)$) and Section 3 torsion realization -/

section Remark25AndTorsion

/-- Discrete topological space on `Multiplicative (ℝ →₀ ℤ)`. -/
local instance instTopologicalSpaceMultFinsuppRealInt :
    TopologicalSpace (Multiplicative (ℝ →₀ ℤ)) := ⊥

/-- Discrete topology instance on `Multiplicative (ℝ →₀ ℤ)`. -/
local instance instDiscreteTopologyMultFinsuppRealInt :
    DiscreteTopology (Multiplicative (ℝ →₀ ℤ)) := ⟨rfl⟩

/-- Borel measurable space on `Multiplicative (ℝ →₀ ℤ)`. -/
local instance instMeasurableSpaceMultFinsuppRealInt :
    MeasurableSpace (Multiplicative (ℝ →₀ ℤ)) :=
  borel (Multiplicative (ℝ →₀ ℤ))

/-- Borel space instance on `Multiplicative (ℝ →₀ ℤ)`. -/
local instance instBorelSpaceMultFinsuppRealInt :
    BorelSpace (Multiplicative (ℝ →₀ ℤ)) := ⟨rfl⟩

/-- Discrete topological space on `Multiplicative (ZMod 2)`. -/
local instance instTopologicalSpaceMultZMod2 : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥

/-- Discrete topology instance on `Multiplicative (ZMod 2)`. -/
local instance instDiscreteTopologyMultZMod2 : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩

/-- Borel measurable space on `Multiplicative (ZMod 2)`. -/
local instance instMeasurableSpaceMultZMod2 : MeasurableSpace (Multiplicative (ZMod 2)) :=
  borel (Multiplicative (ZMod 2))

/-- Borel space instance on `Multiplicative (ZMod 2)`. -/
local instance instBorelSpaceMultZMod2 : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩

/-- **Remark 2.7 & Conclusions (non-separable $L^p(G)$ realization)**
(`jvectoronLCG-77-arxiv.tex`, Sections 2–3):
On the uncountable discrete group $G = \mathrm{Multiplicative}\,(\mathbb{R} \to_0 \mathbb{Z})$ with
counting measure, the space $L^p(G)$ ($1 \le p < \infty$) is not separable (hence admits no
hypercyclic operators), yet $J_{T_{a,\omega}}(0) = L^p(G)$ holds for $a = e_0$ and
$\omega(x) = 2$ if $x_0 \le 0$ and $1$ otherwise. -/
theorem nonseparable_extendedLimitSet_zero_eq_univ {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    let G := Multiplicative (ℝ →₀ ℤ)
    let a : G := Multiplicative.ofAdd (Finsupp.single 0 1)
    let ω : G → ℝ := fun x ↦ if Multiplicative.toAdd x 0 ≤ 0 then 2 else 1
    have hω_meas : Measurable ω := fun s _ ↦ (isOpen_discrete _).measurableSet
    have hω_pos : ∀ x, 0 < ω x := fun x ↦ by dsimp [ω]; split_ifs <;> norm_num
    have hω_bdd : MemLp ω ∞ (Measure.count : Measure G) :=
      memLp_top_of_bound hω_meas.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ by
        dsimp [ω]; split_ifs <;> norm_num)
    ¬ TopologicalSpace.SeparableSpace (Lp ℂ p (Measure.count : Measure G)) ∧
      Dynamics.extendedLimitSet
        (weightedTranslation (Measure.count : Measure G) (p := p) a ω hω_meas hω_pos hω_bdd) 0 =
        Set.univ := by
  intro G a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have : (Measure.count : Measure G).IsMulRightInvariant := by
    constructor
    intro g
    refine Measure.ext fun s _ ↦ ?_
    have hpre : (· * g) ⁻¹' s = (Equiv.mulRight g).symm '' s := by
      ext x
      simp [Equiv.mulRight]
    rw [Measure.map_apply (measurable_mul_const g) (isOpen_discrete _).measurableSet,
      Measure.count_apply (isOpen_discrete _).measurableSet,
      Measure.count_apply (isOpen_discrete _).measurableSet, hpre]
    exact congrArg ENat.toENNReal ((Equiv.mulRight g).symm.injective.encard_image s)
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure G) := by
    constructor
    intro K hK
    rw [Measure.count_apply (isOpen_discrete _).measurableSet]
    exact ENat.toENNReal_lt.mpr (hK.finite_of_discrete.encard_lt_top)
  have : (Measure.count : Measure G).InnerRegularCompactLTTop := by
    refine ⟨fun A _ r hr ↦ ?_⟩
    by_cases hAfin : A.Finite
    · exact ⟨A, Subset.rfl, hAfin.isCompact, hr⟩
    · have hr_ne_top : r ≠ ∞ := (lt_of_lt_of_le hr le_top).ne
      let k : ℕ := Nat.floor r.toReal + 1
      obtain ⟨F, hFA, hF_card⟩ := Set.Infinite.exists_subset_card_eq hAfin k
      refine ⟨F, hFA, F.finite_toSet.isCompact, ?_⟩
      rw [Measure.count_apply_finset, hF_card]
      calc
        r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_ne_top).symm
        _ < ENNReal.ofReal (k : ℝ) :=
            (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
              (by dsimp [k]; push_cast; exact Nat.lt_floor_add_one r.toReal)
        _ = (k : ℝ≥0∞) := ENNReal.ofReal_natCast k
  constructor
  · intro hsep
    obtain ⟨D, hD_cnt, hD_dense⟩ := hsep.exists_countable_dense
    let emb : ℝ → Lp ℂ p (Measure.count : Measure G) := fun r ↦
      indicatorConstLp p (MeasurableSet.singleton (Multiplicative.ofAdd (Finsupp.single r 1)))
        (by simp) (1 : ℂ)
    have hdist : ∀ r₁ r₂ : ℝ, r₁ ≠ r₂ → (1 : ℝ) ≤ dist (emb r₁) (emb r₂) := by
      intro r₁ r₂ hne
      let x₁ : G := Multiplicative.ofAdd (Finsupp.single r₁ 1)
      let x₂ : G := Multiplicative.ofAdd (Finsupp.single r₂ 1)
      have hx_ne : x₁ ≠ x₂ := by
        intro heq
        have h1 : (Finsupp.single r₁ (1 : ℤ)) r₁ = (Finsupp.single r₂ (1 : ℤ)) r₁ :=
          congrArg (fun g : G ↦ Multiplicative.toAdd g r₁) heq
        simp [Finsupp.single_eq_same, hne.symm] at h1
      rw [dist_eq_norm, Lp.norm_def]
      have hge1 : (1 : ℝ≥0∞) ≤
          eLpNorm ((emb r₁ - emb r₂ : Lp ℂ p Measure.count) : G → ℂ) p Measure.count := by
        have hx₁_not : x₁ ∉ ({x₂} : Set G) := hx_ne
        have hae : ∀ᵐ x ∂(Measure.count : Measure G),
            ((emb r₁ - emb r₂ : Lp ℂ p Measure.count) : G → ℂ) x =
              ({x₁} : Set G).indicator (fun _ ↦ (1 : ℂ)) x -
                ({x₂} : Set G).indicator (fun _ ↦ (1 : ℂ)) x := by
          filter_upwards [Lp.coeFn_sub (emb r₁) (emb r₂),
            (indicatorConstLp_coeFn :
              (emb r₁ : G → ℂ) =ᵐ[Measure.count] ({x₁} : Set G).indicator _),
            (indicatorConstLp_coeFn :
              (emb r₂ : G → ℂ) =ᵐ[Measure.count] ({x₂} : Set G).indicator _)]
            with x hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
        rw [eLpNorm_congr_ae hae]
        have hpt : (1 : ℝ≥0∞) ≤
            eLpNorm (({x₁} : Set G).indicator fun _ ↦ (1 : ℂ)) p Measure.count := by
          rw [eLpNorm_indicator_const (MeasurableSet.singleton x₁).nullMeasurableSet
            hp_ne_zero hp_top]
          simp
        refine hpt.trans (eLpNorm_mono_eNorm ?_ fun x ↦ ?_)
        · exact ((measurable_const (a := (1 : ℂ))).indicator
            (MeasurableSet.singleton x₁)).aestronglyMeasurable
        · by_cases hx : x = x₁
          · subst hx
            simp [hx₁_not]
          · simp [hx]
      have hne_top :
          eLpNorm ((emb r₁ - emb r₂ : Lp ℂ p Measure.count) : G → ℂ) p Measure.count ≠ ∞ :=
        Lp.eLpNorm_ne_top _
      have := ENNReal.toReal_mono hne_top hge1
      simpa using this
    let pick : ℝ → D := fun r ↦
      ⟨Classical.choose (hD_dense.inter_open_nonempty (Metric.ball (emb r) (1 / 2))
        Metric.isOpen_ball ⟨emb r, Metric.mem_ball_self (by norm_num)⟩),
       (Classical.choose_spec (hD_dense.inter_open_nonempty (Metric.ball (emb r) (1 / 2))
        Metric.isOpen_ball ⟨emb r, Metric.mem_ball_self (by norm_num)⟩)).2⟩
    have hpick_inj : Function.Injective pick := by
      intro r₁ r₂ heq
      by_contra hne
      have hb1 : (pick r₁ : Lp ℂ p Measure.count) ∈ Metric.ball (emb r₁) (1 / 2) :=
        (Classical.choose_spec (hD_dense.inter_open_nonempty (Metric.ball (emb r₁) (1 / 2))
          Metric.isOpen_ball ⟨emb r₁, Metric.mem_ball_self (by norm_num)⟩)).1
      have hb2 : (pick r₂ : Lp ℂ p Measure.count) ∈ Metric.ball (emb r₂) (1 / 2) :=
        (Classical.choose_spec (hD_dense.inter_open_nonempty (Metric.ball (emb r₂) (1 / 2))
          Metric.isOpen_ball ⟨emb r₂, Metric.mem_ball_self (by norm_num)⟩)).1
      rw [heq] at hb1
      have hd1 := Metric.mem_ball.mp hb1
      have hd2 := Metric.mem_ball.mp hb2
      have htri : dist (emb r₁) (emb r₂) ≤
          dist (emb r₁) (pick r₂ : Lp ℂ p Measure.count) +
            dist (pick r₂ : Lp ℂ p Measure.count) (emb r₂) := dist_triangle _ _ _
      rw [dist_comm (emb r₁) (pick r₂ : Lp ℂ p Measure.count)] at htri
      have := hdist r₁ r₂ hne
      linarith
    have : Countable D := hD_cnt.to_subtype
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hpick_inj.countable)
  · have ha_pass : PassesThroughCompacts a := by
      intro K hK
      have hK_fin : K.Finite := hK.finite_of_discrete
      rcases Set.eq_empty_or_nonempty K with rfl | hKne
      · exact ⟨0, fun m _ ↦ ⟨by simp, by simp⟩⟩
      let S : Finset ℤ := hK_fin.toFinset.image fun x : G ↦ Multiplicative.toAdd x 0
      let M : ℤ := S.sup' ((hK_fin.toFinset_nonempty.mpr hKne).image _) fun z ↦ |z|
      refine ⟨(2 * M + 1).toNat, fun m hm ↦ ?_⟩
      have hm_gt : 2 * M < (m : ℤ) := by
        have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _)
          (Finset.le_sup' (fun z : ℤ ↦ |z|)
            (Finset.mem_image_of_mem _ (hK_fin.mem_toFinset.mpr hKne.some_mem)))
        omega
      constructor
      · rw [Set.disjoint_left]
        rintro _ hx ⟨y, hy, rfl⟩
        have hxM : |Multiplicative.toAdd (y * a ^ m) 0| ≤ M := Finset.le_sup' (fun z : ℤ ↦ |z|)
          (Finset.mem_image_of_mem _ (hK_fin.mem_toFinset.mpr hx))
        have hyM : |Multiplicative.toAdd y 0| ≤ M := Finset.le_sup' (fun z : ℤ ↦ |z|)
          (Finset.mem_image_of_mem _ (hK_fin.mem_toFinset.mpr hy))
        have h0 : Multiplicative.toAdd (y * a ^ m) 0 = Multiplicative.toAdd y 0 + (m : ℤ) := by
          dsimp [a]
          rw [toAdd_mul, toAdd_pow, toAdd_ofAdd]
          simp
        rw [h0] at hxM
        have := (abs_le.mp hxM).2
        have := (abs_le.mp hyM).1
        omega
      · rw [Set.disjoint_left]
        rintro _ hx ⟨y, hy, rfl⟩
        have hxM : |Multiplicative.toAdd (y * a ^ (-(m : ℤ))) 0| ≤ M :=
          Finset.le_sup' (fun z : ℤ ↦ |z|) (Finset.mem_image_of_mem _ (hK_fin.mem_toFinset.mpr hx))
        have hyM : |Multiplicative.toAdd y 0| ≤ M := Finset.le_sup' (fun z : ℤ ↦ |z|)
          (Finset.mem_image_of_mem _ (hK_fin.mem_toFinset.mpr hy))
        have h0 : Multiplicative.toAdd (y * a ^ (-(m : ℤ))) 0 =
            Multiplicative.toAdd y 0 - (m : ℤ) := by
          dsimp [a]
          rw [zpow_neg, zpow_natCast, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd]
          simp [sub_eq_add_neg]
        rw [h0] at hxM
        have := (abs_le.mp hxM).1
        have := (abs_le.mp hyM).2
        omega
    rw [extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts Measure.count hp_top a ha_pass
      ω hω_meas hω_pos hω_bdd]
    intro Δ hΔ _
    refine ⟨fun _ ↦ Δ, fun k ↦ k, strictMono_id, fun _ ↦ Subset.rfl, fun _ ↦ hΔ.measurableSet,
      tendsto_const_nhds, ?_⟩
    have hΔ_fin : Δ.Finite := hΔ.finite_of_discrete
    rcases Set.eq_empty_or_nonempty Δ with rfl | hΔne
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      simp
    let S : Finset ℤ := hΔ_fin.toFinset.image fun x : G ↦ Multiplicative.toAdd x 0
    let M : ℤ := S.sup' ((hΔ_fin.toFinset_nonempty.mpr hΔne).image _) fun z ↦ |z|
    let N : ℕ := M.toNat
    have h_large : ∀ (i : ℕ) (x : G), N ≤ i → x ∈ Δ →
        2 ≤ ω (x * a ^ (-(i : ℤ))) := by
      intro i x hi hx
      have hxM : |Multiplicative.toAdd x 0| ≤ M := Finset.le_sup' (fun z : ℤ ↦ |z|)
        (Finset.mem_image_of_mem _ (hΔ_fin.mem_toFinset.mpr hx))
      have h0 : Multiplicative.toAdd (x * a ^ (-(i : ℤ))) 0 =
          Multiplicative.toAdd x 0 - (i : ℤ) := by
        dsimp [a]
        rw [zpow_neg, zpow_natCast, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd]
        simp [sub_eq_add_neg]
      have hle0 : Multiplicative.toAdd (x * a ^ (-(i : ℤ))) 0 ≤ 0 := by
        rw [h0]
        have := (abs_le.mp hxM).2
        omega
      dsimp [ω]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle0 hnot]
    have h_bound : ∀ (k : ℕ) (x : G), x ∈ Δ →
        invBackwardWeightProd a ω k x ≤ ((2 : ℝ)⁻¹) ^ (k - N) := by
      intro k x hx
      rw [invBackwardWeightProd_apply, inv_pow,
        inv_le_inv₀ (Finset.prod_pos fun _ _ ↦ hω_pos _) (pow_pos (by norm_num) _)]
      by_cases hkN : k ≤ N
      · rw [Nat.sub_eq_zero_of_le hkN, pow_zero]
        exact one_le_prod_of_one_le _ fun i _ ↦ by dsimp [ω]; split_ifs <;> norm_num
      · push Not at hkN
        have hsplit : Finset.range k = Finset.Ico 0 N ∪ Finset.Ico N k := by
          rw [Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hkN.le).symm
        rw [hsplit, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 N k)]
        have h1 : 1 ≤ ∏ i ∈ Finset.Ico 0 N, ω (x * a ^ (-(i : ℤ))) :=
          one_le_prod_of_one_le _ fun i _ ↦ by dsimp [ω]; split_ifs <;> norm_num
        have h2 : (2 : ℝ) ^ (k - N) ≤ ∏ i ∈ Finset.Ico N k, ω (x * a ^ (-(i : ℤ))) := by
          calc
            (2 : ℝ) ^ (k - N) = ∏ _i ∈ Finset.Ico N k, (2 : ℝ) := by
              simp [Finset.prod_const, Nat.card_Ico]
            _ ≤ ∏ i ∈ Finset.Ico N k, ω (x * a ^ (-(i : ℤ))) :=
              prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i hi ↦
                h_large i x (Finset.mem_Ico.mp hi).1 hx
        calc
          (2 : ℝ) ^ (k - N) = 1 * (2 : ℝ) ^ (k - N) := (one_mul _).symm
          _ ≤ (∏ i ∈ Finset.Ico 0 N, ω (x * a ^ (-(i : ℤ)))) *
              (∏ i ∈ Finset.Ico N k, ω (x * a ^ (-(i : ℤ)))) :=
            mul_le_mul h1 h2 (pow_nonneg (by norm_num) _)
              (Finset.prod_nonneg fun _ _ ↦ (hω_pos _).le)
    have hb_tendsto : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k - N)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat N)
    have hofReal : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k - N)))
        Filter.atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
      fun k ↦ essSup_ofReal_restrict_le Measure.count hΔ.measurableSet fun x hx ↦ h_bound k x hx

/-- **Conclusions (torsion realization on $\mathbb{Z}/2\mathbb{Z}$)**
(`jvectoronLCG-77-arxiv.tex`, Section 3):
On $G = \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$ with counting measure, the torsion
element $a = 1$ (of order $2$) and constant weight $\omega(x) = 2$ satisfy
$J_{T_{a,\omega}}(0) = L^p(G)$ while $T_{a,\omega}$ is not hypercyclic. -/
theorem torsion_zmod2_extendedLimitSet_zero_eq_univ {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    let G := Multiplicative (ZMod 2)
    let a : G := Multiplicative.ofAdd 1
    let ω : G → ℝ := fun _ ↦ 2
    have hω_meas : Measurable ω := measurable_const
    have hω_pos : ∀ x, 0 < ω x := fun _ ↦ by norm_num
    have hω_bdd : MemLp ω ∞ (Measure.count : Measure G) :=
      memLp_top_of_bound hω_meas.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun _ ↦ by
        dsimp [ω]; norm_num)
    Dynamics.extendedLimitSet
        (weightedTranslation (Measure.count : Measure G) (p := p) a ω hω_meas hω_pos hω_bdd) 0 =
        Set.univ ∧
      ¬ Dynamics.IsHypercyclic
        (weightedTranslation (Measure.count : Measure G) (p := p) a ω hω_meas hω_pos hω_bdd) := by
  intro G a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have : Nontrivial (Lp ℂ p (Measure.count : Measure G)) := by
    let g₀ : Lp ℂ p (Measure.count : Measure G) :=
      indicatorConstLp p (MeasurableSet.singleton (1 : G)) (by simp) (1 : ℂ)
    have hg₀_pos : 0 < ‖g₀‖ := by
      rw [norm_indicatorConstLp hp_ne_zero hp_top]
      simp
    exact ⟨⟨g₀, 0, fun h0 ↦ by simp [h0] at hg₀_pos⟩⟩
  have : (Measure.count : Measure G).IsMulRightInvariant := by
    constructor
    intro g
    refine Measure.ext fun s _ ↦ ?_
    have hpre : (· * g) ⁻¹' s = (Equiv.mulRight g).symm '' s := by
      ext x
      simp [Equiv.mulRight]
    rw [Measure.map_apply (measurable_mul_const g) (isOpen_discrete _).measurableSet,
      Measure.count_apply (isOpen_discrete _).measurableSet,
      Measure.count_apply (isOpen_discrete _).measurableSet, hpre]
    exact congrArg ENat.toENNReal ((Equiv.mulRight g).symm.injective.encard_image s)
  have ha_fin : IsOfFinOrder a := isOfFinOrder_of_finite a
  have hω_inv_bdd : MemLp (fun x ↦ (ω x)⁻¹) ∞ (Measure.count : Measure G) :=
    memLp_top_of_bound hω_meas.inv.aestronglyMeasurable (1 / 2)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [ω]; norm_num)
  refine ⟨?_, not_isHypercyclic_of_one_le_weight Measure.count a ω hω_meas hω_pos
    hω_bdd fun _ ↦ by norm_num⟩
  rw [extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder Measure.count hp_top a ha_fin ω
    continuous_const hω_pos hω_bdd hω_inv_bdd]
  intro F _ _ ε δ hε _
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).eventually
      (eventually_le_nhds hε)).exists
  refine ⟨n, F, Subset.rfl, (isOpen_discrete _).measurableSet,
    by simp [ENNReal.ofReal_pos.mpr ‹0 < δ›],
    essSup_ofReal_restrict_le Measure.count (isOpen_discrete _).measurableSet fun x _ ↦ ?_⟩
  have hfw : forwardWeightProd a ω n x = (2 : ℝ) ^ n := by
    simp [forwardWeightProd_apply, ω]
  rw [hfw, ← inv_pow]
  exact hn

end Remark25AndTorsion

end Papers.arxiv_2506_04730
