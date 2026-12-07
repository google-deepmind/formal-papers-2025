module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Slow convergence of ergodic averages for actions of amenable groups",
arXiv:2505.16987 (v2), https://arxiv.org/abs/2505.16987. Original paper copyright (c) 2025
Valery V. Ryzhikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Dynamics.Amenable.OrnsteinWeiss
public import Mathlib.Dynamics.Ergodic.Action.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.GroupTheory.Amenable.Int

/-!
# Slow Convergence of Weighted Ergodic Averages for Actions of Countable Amenable Groups

This module formalizes the countable amenable group section of Valery V. Ryzhikov,
*Slow convergence of ergodic averages for actions of amenable groups* (`arXiv:2505.16987v2`,
`main.tex` lines 56--86 and parallel Russian text lines 151--183)
under standard Lean axioms:

1. **Weighted and uniform finite-set group averages and Følner $L^1$ mean ergodic theorem**:
   for a left group action `MulAction G X`, the Koopman-weighted average
   `weightedGroupAverage F w f x = ∑ g ∈ F, w g * f (g⁻¹ • x)` satisfies
   `weightedGroupAverage F w (A.indicator 1) x = ∑ g ∈ F, w g * (g • A).indicator 1 x`, contracts
   `L¹(m)`, and in the uniform Følner case converges in `L¹(m)` to `∫ f ∂m` for any ergodic
   probability-preserving action (`ErgodicSMul G X m`).
2. **Perturbation Lemma (`main.tex` lines 63--73 / 159--169)**: given `c ∈ (0, 1)` and measurable
   `(F k, c)`-invariant sets `V k` (`MeasureTheory.IsFolnerInvariantSet`) with
   `Summable (fun k ↦ m.real (V k))`, for every `ε > 0` and measurable `A'` with `0 < m A'` there
   exist a measurable set `A` with `m.real (A' ∆ A) < ε` and a threshold `N : ℕ` such that for all
   `k ≥ N` and all nonnegative normalized weights `w k` on `F k`,
   `c * m.real (V k) * m.real A <`
   `∫ x, |weightedGroupAverage (F k) (w k) (A.indicator 1) x - m.real A| ∂m`
   (together with the global `∀ k` form when `∑' k, m.real (V k) < min ε (m.real A')`).
3. **Theorem 2 (`main.tex` lines 80--86 / 177--183)**: combining the Ornstein--Weiss
   `(c, ε)`-property (`MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq`) with the
   Perturbation Lemma yields arbitrarily slow `L¹(m)` convergence along any sequence
   `F : ℕ → Finset G` uniformly over all normalized nonnegative weight arrays `w`, and in
   particular for uniform Følner averages.
4. **Sharpness counterexample and irrational circle-rotation witness**: an explicit summable
   sequence with `V 0 = Set.univ` on `(AddCircle (1 : ℝ), volume)` refuting the `∀ k` form without
   a tail threshold `N`, and a joint non-vacuity witness for Theorem 2 under the irrational
   rotation of `Multiplicative ℤ` by `√2`.

## Main declarations

- Weighted and uniform averages: `weightedGroupAverage`, `weightedGroupAverage_def`,
  `weightedGroupAverage_apply`, `weightedGroupAverage_indicator_one`, `uniformGroupAverage`,
  `uniformGroupAverage_def`, `uniformGroupAverage_apply`,
  `uniformGroupAverage_eq_weightedGroupAverage`, `IsRightFolnerSeq`, `isRightFolnerSeq_def`,
  `isRightFolnerSeq_iff`, `IsRightFolnerSeq.of_forall_isFolnerInvariant`,
  `integrable_weightedGroupAverage`, `integral_abs_weightedGroupAverage_le`,
  `tendsto_l1_uniformGroupAverage_sub_integral`.
- Perturbation Lemma: `exists_measurableSet_symmDiff_lt_eventually_weightedGroupAverage_gt`,
  `exists_measurableSet_symmDiff_lt_forall_weightedGroupAverage_gt`.
- Slow amenable convergence (Theorem 2):
  `exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage`,
  `exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage_of_ergodicSMul`,
  `exists_measurableSet_symmDiff_lt_infinite_uniformGroupAverage_of_ergodicSMul`.
- Sharpness counterexample and witness:
  `exists_counterexample_lemma_all_k_without_tail_threshold`,
  `exists_slow_weightedGroupAverage_addCircle_sqrt_two`.

## Source correspondence

Corresponds to `arXiv:2505.16987v2` (`main.tex` lines 56--86 /
151--183):
- Measurable `(F, c)`-invariance (`main.tex` lines 57--58 / 152--153):
  `MeasureTheory.IsFolnerInvariantSet` (`PaperLib.Dynamics.Amenable.OrnsteinWeiss`).
- Følner `L¹` mean ergodic theorem (`main.tex` lines 59--60 / 154--156):
  `IsRightFolnerSeq`, `tendsto_l1_uniformGroupAverage_sub_integral`.
- Lemma (`main.tex` lines 63--73 / 159--169):
  `exists_measurableSet_symmDiff_lt_eventually_weightedGroupAverage_gt`,
  `exists_measurableSet_symmDiff_lt_forall_weightedGroupAverage_gt`,
  `exists_counterexample_lemma_all_k_without_tail_threshold`.
- `(c, ε)`-property (`main.tex` lines 75--76 / 172--174):
  `MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq`
  (`PaperLib.Dynamics.Amenable.OrnsteinWeiss`).
- Theorem 2 (`main.tex` lines 80--86 / 177--183):
  `exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage`,
  `exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage_of_ergodicSMul`,
  `exists_measurableSet_symmDiff_lt_infinite_uniformGroupAverage_of_ergodicSMul`,
  `exists_slow_weightedGroupAverage_addCircle_sqrt_two`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Pointwise Topology symmDiff

namespace Papers.arxiv_2505_16987

/-! ### 1. Weighted and Uniform Finite-Set Group Averages -/

section WeightedGroupDefs

variable {G X : Type*} [Group G] [MulAction G X]

/-- Finite-set weighted Koopman group average
`(∑_{g ∈ F} w_g T_g f)(x) = ∑_{g ∈ F} w_g f(g⁻¹ • x)` for a left action `MulAction G X`. -/
noncomputable def weightedGroupAverage (F : Finset G) (w : G → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ g ∈ F, w g * f (g⁻¹ • x)

/-- Operator-level definitional expansion of `weightedGroupAverage`. -/
theorem weightedGroupAverage_def (F : Finset G) (w : G → ℝ) (f : X → ℝ) :
    weightedGroupAverage F w f = fun x ↦ ∑ g ∈ F, w g * f (g⁻¹ • x) := rfl

@[simp, grind =]
theorem weightedGroupAverage_apply (F : Finset G) (w : G → ℝ) (f : X → ℝ) (x : X) :
    weightedGroupAverage F w f x = ∑ g ∈ F, w g * f (g⁻¹ • x) := rfl

/-- On indicator functions `A.indicator 1`, `weightedGroupAverage F w (A.indicator 1) x` equals
`∑ g ∈ F, w g * (g • A).indicator 1 x`, matching `∑_{g ∈ F} w_g T_g 𝟏_A` with
`T_g 𝟏_A = 𝟏_{g • A}`. -/
theorem weightedGroupAverage_indicator_one (F : Finset G) (w : G → ℝ) (A : Set X) (x : X) :
    weightedGroupAverage F w (A.indicator 1) x = ∑ g ∈ F, w g * (g • A).indicator 1 x := by
  simp only [weightedGroupAverage_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hx : x ∈ g • A
  · have hgx : g⁻¹ • x ∈ A := Set.mem_smul_set_iff_inv_smul_mem.mp hx
    simp [hx, hgx]
  · have hgx : g⁻¹ • x ∉ A := fun h ↦ hx (Set.mem_smul_set_iff_inv_smul_mem.mpr h)
    simp [hx, hgx]

/-- Uniform finite-set group average `(|F|)⁻¹ ∑_{g ∈ F} f(g⁻¹ • x)`. -/
noncomputable def uniformGroupAverage (F : Finset G) (f : X → ℝ) (x : X) : ℝ :=
  (F.card : ℝ)⁻¹ * ∑ g ∈ F, f (g⁻¹ • x)

/-- Operator-level definitional expansion of `uniformGroupAverage`. -/
theorem uniformGroupAverage_def (F : Finset G) (f : X → ℝ) :
    uniformGroupAverage F f = fun x ↦ (F.card : ℝ)⁻¹ * ∑ g ∈ F, f (g⁻¹ • x) := rfl

@[simp, grind =]
theorem uniformGroupAverage_apply (F : Finset G) (f : X → ℝ) (x : X) :
    uniformGroupAverage F f x = (F.card : ℝ)⁻¹ * ∑ g ∈ F, f (g⁻¹ • x) := rfl

/-- Uniform group average is `weightedGroupAverage` with constant weights `g ↦ (F.card : ℝ)⁻¹`. -/
theorem uniformGroupAverage_eq_weightedGroupAverage (F : Finset G) (f : X → ℝ) :
    uniformGroupAverage F f = weightedGroupAverage F (fun _ ↦ (F.card : ℝ)⁻¹) f := by
  ext x
  simp [uniformGroupAverage_apply, weightedGroupAverage_apply, Finset.mul_sum]

end WeightedGroupDefs

/-! ### 2. Følner Sequences, $L^1$ Contraction, and Mean Ergodic Convergence -/

section RightFolnerDefs

variable {G : Type*} [Group G]

/-- A sequence `F : ℕ → Finset G` of finite subsets of a group `G` is a *right Følner sequence*
(asymptotically invariant under right group shifts `F j * g`) if each `F j` is nonempty and
`|(F j * g) ∆ F j| / |F j| → 0` as `j → ∞` for every `g : G`. -/
def IsRightFolnerSeq [DecidableEq G] (F : ℕ → Finset G) : Prop :=
  (∀ j, (F j).Nonempty) ∧
    ∀ g : G, Tendsto
      (fun j ↦ ((((F j).image (· * g)) ∆ (F j)).card : ℝ) / ((F j).card : ℝ))
      atTop (𝓝 0)

/-- Definitional expansion of `IsRightFolnerSeq`. -/
theorem isRightFolnerSeq_def [DecidableEq G] (F : ℕ → Finset G) :
    IsRightFolnerSeq F =
      ((∀ j, (F j).Nonempty) ∧
        ∀ g : G, Tendsto
          (fun j ↦ ((((F j).image (· * g)) ∆ (F j)).card : ℝ) / ((F j).card : ℝ))
          atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isRightFolnerSeq_iff [DecidableEq G] {F : ℕ → Finset G} :
    IsRightFolnerSeq F ↔
      (∀ j, (F j).Nonempty) ∧
        ∀ g : G, Tendsto
          (fun j ↦ ((((F j).image (· * g)) ∆ (F j)).card : ℝ) / ((F j).card : ℝ))
          atTop (𝓝 0) := Iff.rfl

/-- Bridge from `Group.IsFolnerInvariant` (`PaperLib.Dynamics.Amenable.BanachDensity`): any
sequence of nonempty finite subsets whose inverses `F_j⁻¹` eventually become
`Group.IsFolnerInvariant K ε` for every finite `K` and `ε > 0` is a right Følner sequence. -/
theorem IsRightFolnerSeq.of_forall_isFolnerInvariant_inv [DecidableEq G] {F : ℕ → Finset G}
    (hne : ∀ j, (F j).Nonempty)
    (h : ∀ (K : Finset G) {ε : ℝ}, 0 < ε →
      ∀ᶠ j in atTop, Group.IsFolnerInvariant K ε ((F j).image (·⁻¹))) :
    IsRightFolnerSeq F := by
  refine ⟨hne, fun g ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h {1, g⁻¹} (by positivity : 0 < δ / 2))
  refine ⟨N, fun j hj ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (F j).card := Nat.cast_pos.mpr (hne j).card_pos
  have hK_ne : ({1, g⁻¹} : Finset G).Nonempty := ⟨1, by simp⟩
  have hinv := (Group.isFolnerInvariant_iff_card_inf'.mp (hN j hj)).2 hK_ne
  set Sinv : Finset G := (F j).image (·⁻¹)
  have hSinv_card : Sinv.card = (F j).card := Finset.card_image_of_injective _ inv_injective
  let I : Finset G := ({1, g⁻¹} : Finset G).inf' hK_ne (fun k ↦ k • Sinv)
  have hI_sub : I ⊆ Sinv ∩ (g⁻¹ • Sinv) := by
    intro x hx
    rw [Finset.mem_inf'] at hx
    refine Finset.mem_inter.mpr ⟨?_, hx g⁻¹ (by simp)⟩
    have hx1 := hx 1 (by simp)
    simpa [one_smul] using hx1
  have hI_le : I.card ≤ (Sinv ∩ (g⁻¹ • Sinv)).card := Finset.card_le_card hI_sub
  have hsymm_eq : ((F j).image (· * g)) ∆ (F j) =
      ((g⁻¹ • Sinv) ∆ Sinv).image (·⁻¹) := by
    have hmem1 (x : G) : x⁻¹ ∈ Sinv ↔ x ∈ F j := by
      simp only [Sinv, Finset.mem_image]
      exact ⟨fun ⟨s, hs, hsq⟩ ↦ inv_injective hsq ▸ hs, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hmem2 (x : G) : x⁻¹ ∈ g⁻¹ • Sinv ↔ x ∈ (F j).image (· * g) := by
      simp only [Sinv, Finset.mem_smul_finset, Finset.mem_image, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, heq⟩
        exact ⟨s, hs, (inv_injective (heq.symm.trans (mul_inv_rev s g).symm)).symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s⁻¹, ⟨s, hs, rfl⟩, (mul_inv_rev s g).symm⟩
    ext x
    have hiff_inv : x ∈ ((g⁻¹ • Sinv) ∆ Sinv).image (·⁻¹) ↔ x⁻¹ ∈ (g⁻¹ • Sinv) ∆ Sinv := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ (inv_injective (hyx.trans (inv_inv x).symm)) ▸ hy,
        fun hx ↦ ⟨x⁻¹, hx, inv_inv x⟩⟩
    rw [hiff_inv, Finset.mem_symmDiff, Finset.mem_symmDiff, hmem1 x, hmem2 x]
  have hcard_symm : (((F j).image (· * g)) ∆ (F j)).card = ((g⁻¹ • Sinv) ∆ Sinv).card := by
    rw [hsymm_eq, Finset.card_image_of_injective _ inv_injective]
  have hcard_union : ((g⁻¹ • Sinv) ∆ Sinv).card + 2 * ((g⁻¹ • Sinv) ∩ Sinv).card =
      2 * (F j).card := by
    have h1 := Finset.card_sdiff_add_card_inter (g⁻¹ • Sinv) Sinv
    have h2 := Finset.card_sdiff_add_card_inter Sinv (g⁻¹ • Sinv)
    have hgs : (g⁻¹ • Sinv).card = (F j).card := by
      rw [Finset.card_smul_finset, hSinv_card]
    have hinter_eq : (Sinv ∩ (g⁻¹ • Sinv)).card = ((g⁻¹ • Sinv) ∩ Sinv).card := by
      rw [Finset.inter_comm]
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  have hinter_comm : (Sinv ∩ (g⁻¹ • Sinv)).card = ((g⁻¹ • Sinv) ∩ Sinv).card := by
    rw [Finset.inter_comm]
  have hI_real : (1 - δ / 2) * (F j).card < (I.card : ℝ) := by
    rwa [hSinv_card] at hinv
  have hI_le_real : (I.card : ℝ) ≤ (((g⁻¹ • Sinv) ∩ Sinv).card : ℝ) := by
    exact_mod_cast (hI_le.trans_eq hinter_comm)
  have hsymm_lt : ((((F j).image (· * g)) ∆ (F j)).card : ℝ) < δ * (F j).card := by
    have hcast : ((((g⁻¹ • Sinv) ∆ Sinv).card : ℝ)) +
        2 * (((g⁻¹ • Sinv) ∩ Sinv).card : ℝ) = 2 * ((F j).card : ℝ) := by
      exact_mod_cast hcard_union
    rw [hcard_symm]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hcard_pos).mpr hsymm_lt

end RightFolnerDefs

section WeightedGroupContraction

variable {G X : Type*} [Group G] [MeasurableSpace X] {m : Measure X}
  [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X m]

/-- **Integrability of `weightedGroupAverage`**: for a measurably acting measure-preserving
group action on `(X, m)` and `f ∈ L¹(m)`, `weightedGroupAverage F w f` is `m`-integrable. -/
theorem integrable_weightedGroupAverage (F : Finset G) (w : G → ℝ) {f : X → ℝ}
    (hf : Integrable f m) : Integrable (weightedGroupAverage F w f) m := by
  rw [weightedGroupAverage_def]
  exact integrable_finsetSum F fun g _ ↦
    ((measurePreserving_smul g⁻¹ m).integrable_comp_of_integrable hf).const_mul (w g)

/-- **$L^1$ contraction of `weightedGroupAverage`**: for nonnegative normalized weights on `F`,
`∫ x, |weightedGroupAverage F w f x| ∂m ≤ ∫ x, |f x| ∂m`. -/
theorem integral_abs_weightedGroupAverage_le {F : Finset G} {w : G → ℝ}
    (hw_nn : ∀ g ∈ F, 0 ≤ w g) (hw_sum : ∑ g ∈ F, w g = 1) {f : X → ℝ} (hf : Integrable f m) :
    ∫ x, |weightedGroupAverage F w f x| ∂m ≤ ∫ x, |f x| ∂m := by
  have hint_rhs : Integrable (fun x ↦ ∑ g ∈ F, w g * |f (g⁻¹ • x)|) m :=
    integrable_finsetSum F fun g _ ↦
      ((measurePreserving_smul g⁻¹ m).integrable_comp_of_integrable hf.abs).const_mul (w g)
  calc ∫ x, |weightedGroupAverage F w f x| ∂m
      ≤ ∫ x, (∑ g ∈ F, w g * |f (g⁻¹ • x)|) ∂m := by
        refine integral_mono (integrable_weightedGroupAverage F w hf).abs hint_rhs fun x ↦ ?_
        rw [weightedGroupAverage_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw_nn g hg)]
    _ = ∑ g ∈ F, ∫ x, w g * |f (g⁻¹ • x)| ∂m :=
        integral_finsetSum F fun g _ ↦
          ((measurePreserving_smul g⁻¹ m).integrable_comp_of_integrable hf.abs).const_mul (w g)
    _ = ∑ g ∈ F, w g * ∫ x, |f x| ∂m := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hmp := measurePreserving_smul g⁻¹ m
        have hfm : AEStronglyMeasurable (fun y ↦ |f y|) (Measure.map (g⁻¹ • ·) m) := by
          rw [hmp.map_eq]; exact hf.abs.aestronglyMeasurable
        rw [integral_const_mul]
        congr 1
        simpa only [Function.comp_apply, hmp.map_eq] using
          (integral_map hmp.measurable.aemeasurable hfm).symm
    _ = ∫ x, |f x| ∂m := by rw [← Finset.sum_mul, hw_sum, one_mul]

end WeightedGroupContraction

section FolnerMeanErgodic

private noncomputable def groupKoopmanOp {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (m : Measure X) [SMulInvariantMeasure G X m]
    (g : G) : Lp ℝ 2 m →ₗᵢ[ℝ] Lp ℝ 2 m :=
  Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • ·) (measurePreserving_smul g⁻¹ m)

private lemma groupKoopmanOp_coeFn {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {m : Measure X} [SMulInvariantMeasure G X m]
    (g : G) (v : Lp ℝ 2 m) :
    (groupKoopmanOp m g v : X → ℝ) =ᵐ[m] fun x ↦ (v : X → ℝ) (g⁻¹ • x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g⁻¹ m)

private lemma groupKoopmanOp_comp {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {m : Measure X} [SMulInvariantMeasure G X m]
    (g₁ g₂ : G) (v : Lp ℝ 2 m) :
    groupKoopmanOp m g₁ (groupKoopmanOp m g₂ v) = groupKoopmanOp m (g₁ * g₂) v := by
  apply Lp.ext
  have h1 := groupKoopmanOp_coeFn g₁ (groupKoopmanOp m g₂ v)
  have h2 : (fun x ↦ (groupKoopmanOp m g₂ v : X → ℝ) (g₁⁻¹ • x)) =ᵐ[m]
      fun x ↦ (v : X → ℝ) (g₂⁻¹ • (g₁⁻¹ • x)) :=
    (measurePreserving_smul g₁⁻¹ m).quasiMeasurePreserving.ae_eq_comp (groupKoopmanOp_coeFn g₂ v)
  have h3 : (fun x ↦ (v : X → ℝ) (g₂⁻¹ • (g₁⁻¹ • x))) =ᵐ[m]
      fun x ↦ (v : X → ℝ) ((g₁ * g₂)⁻¹ • x) :=
    ae_of_all _ fun x ↦ by dsimp only; rw [← mul_smul, mul_inv_rev]
  exact h1.trans (h2.trans (h3.trans (groupKoopmanOp_coeFn (g₁ * g₂) v).symm))

private lemma groupKoopmanOp_one {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {m : Measure X} [SMulInvariantMeasure G X m]
    (v : Lp ℝ 2 m) : groupKoopmanOp m (1 : G) v = v :=
  Lp.ext ((groupKoopmanOp_coeFn (1 : G) v).trans (ae_of_all _ fun _ ↦ by simp))

private def groupSimpleCoboundarySet (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (m : Measure X) [IsFiniteMeasure m]
    [SMulInvariantMeasure G X m] : Set (Lp ℝ 2 m) :=
  {z : Lp ℝ 2 m | ∃ (g : G) (u : SimpleFunc X ℝ),
    z = (u.memLp_of_isFiniteMeasure 2 m).toLp u -
      groupKoopmanOp m g ((u.memLp_of_isFiniteMeasure 2 m).toLp u)}

private noncomputable def groupCoboundarySubmodule (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (m : Measure X) [IsFiniteMeasure m]
    [SMulInvariantMeasure G X m] : ClosedSubmodule ℝ (Lp ℝ 2 m) :=
  ⟨(Submodule.span ℝ (groupSimpleCoboundarySet G X m)).topologicalClosure, isClosed_closure⟩

private lemma groupKoopmanOp_eq_self_of_mem_orthogonal {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {m : Measure X}
    [IsFiniteMeasure m] [SMulInvariantMeasure G X m]
    {f₀ : Lp ℝ 2 m} (hf₀ : f₀ ∈ (groupCoboundarySubmodule G X m : Submodule ℝ (Lp ℝ 2 m))ᗮ)
    (g : G) : groupKoopmanOp m g f₀ = f₀ := by
  let ψ : Lp ℝ 2 m := groupKoopmanOp m g f₀ - f₀
  have horth_ψ : ⟪f₀, ψ - groupKoopmanOp m g⁻¹ ψ⟫_ℝ = 0 := by
    by_contra hne
    let ε : ℝ := |⟪f₀, ψ - groupKoopmanOp m g⁻¹ ψ⟫_ℝ|
    have hε : 0 < ε := abs_pos.mpr hne
    have hdense : Dense (Lp.simpleFunc ℝ 2 m : Set (Lp ℝ 2 m)) := Lp.simpleFunc.dense (by norm_num)
    let denom : ℝ := 2 * (‖f₀‖ + 1)
    have hdenom_pos : 0 < denom := by positivity
    obtain ⟨y, hdist_y, ⟨u, hu⟩⟩ :=
      Metric.dense_iff.mp hdense ψ (ε / denom) (div_pos hε hdenom_pos)
    have hy_eq : y = (u.memLp_of_isFiniteMeasure 2 m).toLp u := Lp.ext <| by
      rw [← hu]
      exact (AEEqFun.coeFn_mk u u.aestronglyMeasurable).trans
        (u.memLp_of_isFiniteMeasure 2 m).coeFn_toLp.symm
    have hy_mem : y - groupKoopmanOp m g⁻¹ y ∈
        (groupCoboundarySubmodule G X m : Submodule ℝ (Lp ℝ 2 m)) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g⁻¹, u, by rw [hy_eq]⟩)
    have horth_y : ⟪f₀, y - groupKoopmanOp m g⁻¹ y⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (hf₀ _ hy_mem)
    have hlt_y : ‖ψ - y‖ < ε / denom := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist_y; exact hdist_y
    have hsplit : ψ - groupKoopmanOp m g⁻¹ ψ =
        (y - groupKoopmanOp m g⁻¹ y) + ((ψ - y) - groupKoopmanOp m g⁻¹ (ψ - y)) := by
      rw [map_sub (groupKoopmanOp m g⁻¹) ψ y]; abel
    have hlt_self : ε < ε := by
      calc ε = |⟪f₀, (ψ - y) - groupKoopmanOp m g⁻¹ (ψ - y)⟫_ℝ| := by
            dsimp only [ε]; rw [hsplit, inner_add_right, horth_y, zero_add]
        _ ≤ ‖f₀‖ * ‖(ψ - y) - groupKoopmanOp m g⁻¹ (ψ - y)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖f₀‖ + 1) * (2 * ‖ψ - y‖) := mul_le_mul (by linarith)
            ((norm_sub_le _ _).trans_eq (by rw [(groupKoopmanOp m g⁻¹).norm_map]; ring))
            (norm_nonneg _) (by positivity)
        _ < denom * (ε / denom) := by
            rw [show (‖f₀‖ + 1) * (2 * ‖ψ - y‖) = denom * ‖ψ - y‖ by dsimp [denom]; ring]
            exact mul_lt_mul_of_pos_left hlt_y hdenom_pos
        _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
    exact lt_irrefl _ hlt_self
  have hadj : ⟪groupKoopmanOp m g f₀, ψ⟫_ℝ = ⟪f₀, groupKoopmanOp m g⁻¹ ψ⟫_ℝ := by
    rw [← (groupKoopmanOp m g).inner_map_map f₀ (groupKoopmanOp m g⁻¹ ψ), groupKoopmanOp_comp,
      mul_inv_cancel, groupKoopmanOp_one]
  have hzero : ⟪ψ, ψ⟫_ℝ = 0 := by
    rw [inner_sub_left, hadj, ← inner_sub_right,
      show groupKoopmanOp m g⁻¹ ψ - ψ = -(ψ - groupKoopmanOp m g⁻¹ ψ) by abel,
      inner_neg_right, horth_ψ, neg_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma abs_uniformGroupAverage_coboundary_le {G X : Type*} [Group G] [DecidableEq G]
    [MulAction G X] (F : Finset G) (hF : F.Nonempty) (g : G) {u : X → ℝ} {M : ℝ}
    (hu_bd : ∀ y, |u y| ≤ M) (x : X) :
    |uniformGroupAverage F (fun y ↦ u y - u (g⁻¹ • y)) x| ≤
      M * ((((F.image (· * g)) ∆ F).card : ℝ) / (F.card : ℝ)) := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hinj : Function.Injective (· * g : G → G) := mul_left_injective g
  have hsum_shift : ∑ s ∈ F, u (g⁻¹ • (s⁻¹ • x)) = ∑ t ∈ F.image (· * g), u (t⁻¹ • x) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_smul, mul_inv_rev]
  have hdiff : ∑ s ∈ F, (u (s⁻¹ • x) - u (g⁻¹ • (s⁻¹ • x))) =
      ∑ t ∈ F \ F.image (· * g), u (t⁻¹ • x) - ∑ t ∈ F.image (· * g) \ F, u (t⁻¹ • x) := by
    have hs1 : F \ (F ∩ F.image (· * g)) = F \ F.image (· * g) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hs2 : F.image (· * g) \ (F.image (· * g) ∩ F) = F.image (· * g) \ F := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h1 := Finset.sum_sdiff (s₁ := F ∩ F.image (· * g)) (s₂ := F) Finset.inter_subset_left
      (f := fun t ↦ u (t⁻¹ • x))
    have h2 := Finset.sum_sdiff (s₁ := F.image (· * g) ∩ F) (s₂ := F.image (· * g))
      Finset.inter_subset_left (f := fun t ↦ u (t⁻¹ • x))
    rw [hs1] at h1; rw [hs2] at h2
    have hinter : ∑ t ∈ F ∩ F.image (· * g), u (t⁻¹ • x) =
        ∑ t ∈ F.image (· * g) ∩ F, u (t⁻¹ • x) := by
      rw [Finset.inter_comm]
    rw [Finset.sum_sub_distrib, hsum_shift, ← h1, ← h2, hinter]
    ring
  have habs_sum : |∑ s ∈ F, (u (s⁻¹ • x) - u (g⁻¹ • (s⁻¹ • x)))| ≤
      M * (((F.image (· * g)) ∆ F).card : ℝ) := by
    rw [hdiff]
    calc |∑ t ∈ F \ F.image (· * g), u (t⁻¹ • x) - ∑ t ∈ F.image (· * g) \ F, u (t⁻¹ • x)|
        ≤ |∑ t ∈ F \ F.image (· * g), u (t⁻¹ • x)| +
            |∑ t ∈ F.image (· * g) \ F, u (t⁻¹ • x)| := abs_sub _ _
      _ ≤ (∑ _t ∈ F \ F.image (· * g), M) + (∑ _t ∈ F.image (· * g) \ F, M) :=
          add_le_add
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ hu_bd _))
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ hu_bd _))
      _ = M * (((F \ F.image (· * g)).card + (F.image (· * g) \ F).card : ℕ) : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]; ring
      _ = M * (((F.image (· * g)) ∆ F).card : ℝ) := by
          rw [Finset.symmDiff_def,
            Finset.card_union_of_disjoint disjoint_sdiff_sdiff, add_comm]
  rw [uniformGroupAverage_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hF_pos.le)]
  calc (F.card : ℝ)⁻¹ * |∑ s ∈ F, (u (s⁻¹ • x) - u (g⁻¹ • (s⁻¹ • x)))|
      ≤ (F.card : ℝ)⁻¹ * (M * (((F.image (· * g)) ∆ F).card : ℝ)) :=
        mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hF_pos.le)
    _ = M * ((((F.image (· * g)) ∆ F).card : ℝ) / (F.card : ℝ)) := by ring

private lemma exists_rep_uniformGroupAverage_span {G X : Type*} [Group G] [DecidableEq G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {m : Measure X}
    [IsFiniteMeasure m] [SMulInvariantMeasure G X m] {F : ℕ → Finset G}
    (hF : IsRightFolnerSeq F) {v : Lp ℝ 2 m}
    (hv : v ∈ Submodule.span ℝ (groupSimpleCoboundarySet G X m)) :
    ∃ (φ : X → ℝ) (M : ℝ) (B : ℕ → ℝ),
      Measurable φ ∧ 0 ≤ M ∧ (∀ x, |φ x| ≤ M) ∧
      ((v : X → ℝ) =ᵐ[m] φ) ∧ (∫ x, φ x ∂m = 0) ∧
      Tendsto B atTop (𝓝 0) ∧ ∀ (j : ℕ) (x : X),
        |uniformGroupAverage (F j) φ x| ≤ B j := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
      rcases hz with ⟨g, u, rfl⟩
      obtain ⟨M₁, hM₁⟩ := u.exists_forall_norm_le
      let M₀ : ℝ := max M₁ 0
      have hu_le : ∀ y, |u y| ≤ M₀ := fun y ↦
        (by simpa [Real.norm_eq_abs] using hM₁ y : |u y| ≤ M₁).trans (le_max_left _ _)
      let φ : X → ℝ := fun x ↦ u x - u (g⁻¹ • x)
      have hφm : Measurable φ := u.measurable.sub (u.measurable.comp (measurable_const_smul g⁻¹))
      have hφ_ae : (((u.memLp_of_isFiniteMeasure 2 m).toLp u -
          groupKoopmanOp m g ((u.memLp_of_isFiniteMeasure 2 m).toLp u) : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
          φ := by
        have hu2 := u.memLp_of_isFiniteMeasure 2 m
        filter_upwards [Lp.coeFn_sub (hu2.toLp u) (groupKoopmanOp m g (hu2.toLp u)),
          hu2.coeFn_toLp, groupKoopmanOp_coeFn g (hu2.toLp u),
          (measurePreserving_smul g⁻¹ m).quasiMeasurePreserving.ae_eq_comp hu2.coeFn_toLp]
          with x hx1 hx2 hx3 hx4
        dsimp only [Function.comp_apply] at hx4
        rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
      have hφ_int0 : ∫ x, φ x ∂m = 0 := by
        have hmp := measurePreserving_smul g⁻¹ m
        have hug_int : Integrable (fun x ↦ u (g⁻¹ • x)) m :=
          hmp.integrable_comp_of_integrable u.integrable_of_isFiniteMeasure
        have hum : AEStronglyMeasurable (u : X → ℝ) (Measure.map (g⁻¹ • ·) m) := by
          rw [hmp.map_eq]; exact u.aestronglyMeasurable
        have hcomp : ∫ x, u (g⁻¹ • x) ∂m = ∫ x, u x ∂m := by
          simpa only [Function.comp_apply, hmp.map_eq] using
            (integral_map hmp.measurable.aemeasurable hum).symm
        dsimp only [φ]
        rw [integral_sub u.integrable_of_isFiniteMeasure hug_int, hcomp, sub_self]
      let B : ℕ → ℝ := fun j ↦ M₀ * ((((F j).image (· * g)) ∆ (F j)).card : ℝ) / ((F j).card : ℝ)
      have hB_tend : Tendsto B atTop (𝓝 0) := by
        simpa [B, mul_div_assoc, mul_zero] using (hF.2 g).const_mul M₀
      refine ⟨φ, M₀ + M₀, B, hφm, by positivity,
        fun x ↦ (abs_sub _ _).trans (add_le_add (hu_le x) (hu_le (g⁻¹ • x))),
        hφ_ae, hφ_int0, hB_tend, fun j x ↦ ?_⟩
      dsimp only [φ]
      simpa [B, mul_div_assoc] using
        abs_uniformGroupAverage_coboundary_le (F j) (hF.1 j) g hu_le x
  | zero =>
      exact ⟨fun _ ↦ 0, 0, fun _ ↦ 0, measurable_const, le_rfl, fun _ ↦ by simp,
        Lp.coeFn_zero ℝ 2 m, by simp, tendsto_const_nhds,
        fun _ _ ↦ by simp [uniformGroupAverage_apply]⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, M₁, B₁, hφ₁m, hM₁_nn, hφ₁_bd, hφ₁_ae, hφ₁_int0, hB₁_tend, hB₁⟩ := ih₁
      obtain ⟨φ₂, M₂, B₂, hφ₂m, hM₂_nn, hφ₂_bd, hφ₂_ae, hφ₂_int0, hB₂_tend, hB₂⟩ := ih₂
      have hφ₁_int : Integrable φ₁ m := (MemLp.of_bound hφ₁m.aestronglyMeasurable M₁
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ₁_bd x)).integrable one_le_two
      have hφ₂_int : Integrable φ₂ m := (MemLp.of_bound hφ₂m.aestronglyMeasurable M₂
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ₂_bd x)).integrable one_le_two
      refine ⟨fun x ↦ φ₁ x + φ₂ x, M₁ + M₂, fun j ↦ B₁ j + B₂ j, hφ₁m.add hφ₂m,
        add_nonneg hM₁_nn hM₂_nn, fun x ↦ (abs_add_le _ _).trans (add_le_add (hφ₁_bd x) (hφ₂_bd x)),
        ?_, by rw [integral_add hφ₁_int hφ₂_int, hφ₁_int0, hφ₂_int0, add_zero],
        by simpa using hB₁_tend.add hB₂_tend, fun j x ↦ ?_⟩
      · filter_upwards [Lp.coeFn_add x₁ x₂, hφ₁_ae, hφ₂_ae] with x hx h1 h2
        rw [hx, Pi.add_apply, h1, h2]
      · have hsplit : uniformGroupAverage (F j) (fun y ↦ φ₁ y + φ₂ y) x =
            uniformGroupAverage (F j) φ₁ x + uniformGroupAverage (F j) φ₂ x := by
          simp only [uniformGroupAverage_apply, Finset.sum_add_distrib, mul_add]
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (hB₁ j x) (hB₂ j x))
  | smul c x₁ _ ih₁ =>
      obtain ⟨φ₁, M₁, B₁, hφ₁m, hM₁_nn, hφ₁_bd, hφ₁_ae, hφ₁_int0, hB₁_tend, hB₁⟩ := ih₁
      refine ⟨fun x ↦ c * φ₁ x, |c| * M₁, fun j ↦ |c| * B₁ j, hφ₁m.const_mul c, by positivity,
        fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ₁_bd x) (abs_nonneg c),
        ?_, by rw [integral_const_mul, hφ₁_int0, mul_zero],
        by simpa [mul_zero] using hB₁_tend.const_mul |c|, fun j x ↦ ?_⟩
      · filter_upwards [Lp.coeFn_smul c x₁, hφ₁_ae] with x hx h1
        rw [hx, Pi.smul_apply, smul_eq_mul, h1]
      · have hsm : uniformGroupAverage (F j) (fun y ↦ c * φ₁ y) x =
            c * uniformGroupAverage (F j) φ₁ x := by
          simp only [uniformGroupAverage_apply, ← Finset.mul_sum]; ring
        rw [hsm, abs_mul]
        exact mul_le_mul_of_nonneg_left (hB₁ j x) (abs_nonneg c)

private lemma integral_abs_coeFn_le_L2_prob {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (z : Lp ℝ 2 m) :
    ∫ x, |(z : X → ℝ) x| ∂m ≤ ‖z‖ := by
  have hz1 : Integrable (z : X → ℝ) m := (Lp.memLp z).integrable one_le_two
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    (Lp.aestronglyMeasurable z)
  rw [measure_univ, ENNReal.one_rpow, mul_one] at hle
  have htoReal := ENNReal.toReal_mono (Lp.memLp z).eLpNorm_ne_top hle
  have hnorm1 : ∫ x, |(z : X → ℝ) x| ∂m = (eLpNorm (z : X → ℝ) 1 m).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hz1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hz1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  rwa [← hnorm1, ← Lp.norm_def] at htoReal

private lemma ae_eq_const_of_forall_smul_ae_eq {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] {m : Measure X} [ErgodicSMul G X m] {f₀ : X → ℝ} (hf₀m : Measurable f₀)
    (hinv : ∀ g : G, (fun x ↦ f₀ (g⁻¹ • x)) =ᵐ[m] f₀) :
    ∃ c : ℝ, f₀ =ᵐ[m] Function.const X c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have hpre_inv : ∀ g : G, ((g • ·) ⁻¹' (f₀ ⁻¹' U)) =ᵐ[m] (f₀ ⁻¹' U) := fun g ↦
    (hinv g⁻¹).mono fun x hx ↦ by
      simp only [mem_preimage, inv_inv] at hx ⊢
      rw [hx]
  simpa only [eventuallyEmptyOrUniv_iff, mem_preimage] using
    ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (hf₀m hU) hpre_inv

/-- **$L^1$ mean ergodic theorem along Følner sequences**: for an ergodic probability-preserving
action of a group `G` on `(X, m)`, a right Følner sequence `F : ℕ → Finset G`, and `f ∈ L¹(m)`,
the uniform averages `uniformGroupAverage (F j) f` converge in `L¹(m)` to `∫ y, f y ∂m`. -/
theorem tendsto_l1_uniformGroupAverage_sub_integral {G X : Type*} [Group G] [DecidableEq G]
    [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [ErgodicSMul G X m] {F : ℕ → Finset G}
    (hF : IsRightFolnerSeq F) {f : X → ℝ} (hf : Integrable f m) :
    Tendsto (fun j ↦ ∫ x, |uniformGroupAverage (F j) f x - ∫ y, f y ∂m| ∂m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  have hdense1 : Dense (Lp.simpleFunc ℝ 1 m : Set (Lp ℝ 1 m)) := Lp.simpleFunc.dense (by norm_num)
  obtain ⟨y₁, hy₁_dist, ⟨u, hu_eq⟩⟩ :=
    Metric.dense_iff.mp hdense1 (hf.toL1 f) (δ / 2) (by positivity)
  have hy₁_toL1 : y₁ = (u.integrable_of_isFiniteMeasure).toL1 u := Lp.ext <| by
    rw [← hu_eq]
    exact (AEEqFun.coeFn_mk u u.aestronglyMeasurable).trans
      (u.integrable_of_isFiniteMeasure).coeFn_toL1.symm
  have hL1_fu : ∫ x, |f x - u x| ∂m < δ / 2 := by
    have hsub := hf.sub u.integrable_of_isFiniteMeasure
    have hnorm : ∫ x, |f x - u x| ∂m = ‖hf.toL1 f - y₁‖ := by
      rw [hy₁_toL1, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy₁_dist
    exact hnorm ▸ hy₁_dist
  let u₂ : Lp ℝ 2 m := (u.memLp_of_isFiniteMeasure 2 m).toLp u
  let S := groupCoboundarySubmodule G X m
  let w₂ : Lp ℝ 2 m := (S : Submodule ℝ (Lp ℝ 2 m)).starProjection u₂
  let f₀₂ : Lp ℝ 2 m := u₂ - w₂
  have hf₀₂_orth : f₀₂ ∈ (S : Submodule ℝ (Lp ℝ 2 m))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u₂
  have hw₂_mem : w₂ ∈
      closure (Submodule.span ℝ (groupSimpleCoboundarySet G X m) : Set (Lp ℝ 2 m)) :=
    Submodule.starProjection_apply_mem (S : Submodule ℝ (Lp ℝ 2 m)) u₂
  let f₀ : X → ℝ := (Lp.aestronglyMeasurable f₀₂).mk f₀₂
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f₀₂).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f₀₂ : X → ℝ) =ᵐ[m] f₀ := (Lp.aestronglyMeasurable f₀₂).ae_eq_mk
  have hf₀_inv : ∀ g : G, (fun x ↦ f₀ (g⁻¹ • x)) =ᵐ[m] f₀ := fun g ↦ by
    have hkp := groupKoopmanOp_eq_self_of_mem_orthogonal hf₀₂_orth g
    have h1 : (fun x ↦ (f₀₂ : X → ℝ) (g⁻¹ • x)) =ᵐ[m] (f₀₂ : X → ℝ) :=
      (groupKoopmanOp_coeFn g f₀₂).symm.trans (by rw [hkp])
    exact ((measurePreserving_smul g⁻¹ m).quasiMeasurePreserving.ae_eq_comp hf₀_ae.symm).trans
      (h1.trans hf₀_ae)
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_forall_smul_ae_eq hf₀_meas hf₀_inv
  obtain ⟨v, hv_span, hdist_v⟩ := Metric.mem_closure_iff.mp hw₂_mem (δ / 2) (by positivity)
  obtain ⟨φ, M, B, hφm, hM_nn, hφ_bd, hφ_ae, hφ_int0, hB_tend, hB_bd⟩ :=
    exists_rep_uniformGroupAverage_span hF hv_span
  have hφ_int : Integrable φ m := (MemLp.of_bound hφm.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bd x)).integrable one_le_two
  have hw_L1 : ∫ x, |(w₂ : X → ℝ) x - φ x| ∂m < δ / 2 := by
    have hdiff_ae : ((w₂ - v : Lp ℝ 2 m) : X → ℝ) =ᵐ[m] fun x ↦ (w₂ : X → ℝ) x - φ x := by
      filter_upwards [Lp.coeFn_sub w₂ v, hφ_ae] with x hx1 hx2; rw [hx1, Pi.sub_apply, hx2]
    have hint_eq : ∫ x, |(w₂ : X → ℝ) x - φ x| ∂m = ∫ x, |((w₂ - v : Lp ℝ 2 m) : X → ℝ) x| ∂m :=
      integral_congr_ae (hdiff_ae.symm.mono fun _ h ↦ by simp [h])
    have hdv : ‖w₂ - v‖ < δ / 2 := by simpa [dist_eq_norm] using hdist_v
    exact hint_eq ▸ (integral_abs_coeFn_le_L2_prob (w₂ - v)).trans_lt hdv
  have hrem_ae : (fun x ↦ |f x - (c + φ x)|) =ᵐ[m]
      fun x ↦ |(f x - u x) + ((w₂ : X → ℝ) x - φ x)| := by
    filter_upwards [hf₀_ae, hc_ae, (u.memLp_of_isFiniteMeasure 2 m).coeFn_toLp,
      Lp.coeFn_sub u₂ w₂] with x hfx hcx hux hsubx
    have hc_eq : c = u x - (w₂ : X → ℝ) x := by
      have : (f₀₂ : X → ℝ) x = c := hfx.trans hcx
      rw [← this, hsubx, Pi.sub_apply, hux]
    rw [hc_eq]; congr 1; ring
  have hw_sub_int : Integrable (fun x ↦ (w₂ : X → ℝ) x - φ x) m :=
    ((Lp.memLp w₂).integrable one_le_two).sub hφ_int
  have hfu_int : Integrable (fun x ↦ f x - u x) m := hf.sub u.integrable_of_isFiniteMeasure
  have hf_approx : ∫ x, |f x - (c + φ x)| ∂m < δ :=
    ((integral_congr_ae hrem_ae).trans_le (integral_mono (hfu_int.add hw_sub_int).abs
      (hfu_int.abs.add hw_sub_int.abs) fun _ ↦ abs_add_le _ _)).trans_lt
      ((integral_add hfu_int.abs hw_sub_int.abs).trans_lt
        ((add_lt_add hL1_fu hw_L1).trans_eq (add_halves δ)))
  have hc_approx : |c - ∫ y, f y ∂m| < δ := by
    have hint_cφ : ∫ x, (c + φ x) ∂m = c := by
      rw [integral_add (integrable_const c) hφ_int, integral_const, probReal_univ, one_smul,
        hφ_int0, add_zero]
    have hint_g : ∫ x, (f x - (c + φ x)) ∂m = (∫ x, f x ∂m) - ∫ x, (c + φ x) ∂m :=
      integral_sub hf ((integrable_const c).add hφ_int)
    rw [hint_cφ] at hint_g
    rw [abs_sub_comm, ← hint_g]
    exact abs_integral_le_integral_abs.trans_lt hf_approx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB_tend δ hδ
  refine ⟨N, fun j hj ↦ ?_⟩
  have hB_lt : B j < δ := by
    have h := hN j hj
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hF_pos : (0 : ℝ) < (F j).card := Nat.cast_pos.mpr (hF.1 j).card_pos
  have hunif_f : Integrable (uniformGroupAverage (F j) f) m := by
    rw [uniformGroupAverage_eq_weightedGroupAverage]
    exact integrable_weightedGroupAverage (F j) (fun _ ↦ ((F j).card : ℝ)⁻¹) hf
  have hunif_cφ : Integrable (uniformGroupAverage (F j) (fun y ↦ c + φ y)) m := by
    rw [uniformGroupAverage_eq_weightedGroupAverage]
    exact integrable_weightedGroupAverage (F j) (fun _ ↦ ((F j).card : ℝ)⁻¹)
      ((integrable_const c).add hφ_int)
  have hcontr : ∫ x, |uniformGroupAverage (F j) f x -
      uniformGroupAverage (F j) (fun y ↦ c + φ y) x| ∂m < δ := by
    have hdiff_eq (x : X) : uniformGroupAverage (F j) f x -
        uniformGroupAverage (F j) (fun y ↦ c + φ y) x =
        uniformGroupAverage (F j) (fun y ↦ f y - (c + φ y)) x := by
      simp only [uniformGroupAverage_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hdiff_eq]
    rw [uniformGroupAverage_eq_weightedGroupAverage]
    exact (integral_abs_weightedGroupAverage_le
      (fun _ _ ↦ inv_nonneg.mpr hF_pos.le)
      (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hF_pos.ne')
      (hf.sub ((integrable_const c).add hφ_int))).trans_lt hf_approx
  have havg_cφ : ∀ x, uniformGroupAverage (F j) (fun y ↦ c + φ y) x =
      c + uniformGroupAverage (F j) φ x := fun x ↦ by
    simp only [uniformGroupAverage_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_add, ← mul_assoc, inv_mul_cancel₀ hF_pos.ne', one_mul]
  have hint_cφ_lt : ∫ x, |uniformGroupAverage (F j) (fun y ↦ c + φ y) x - ∫ y, f y ∂m| ∂m <
      2 * δ := by
    have h1 : Integrable (fun x ↦ |uniformGroupAverage (F j) (fun y ↦ c + φ y) x -
        ∫ y, f y ∂m|) m :=
      (hunif_cφ.sub (integrable_const _)).abs
    have h2 : Integrable (fun _ : X ↦ |c - ∫ y, f y ∂m| + B j) m := integrable_const _
    calc ∫ x, |uniformGroupAverage (F j) (fun y ↦ c + φ y) x - ∫ y, f y ∂m| ∂m
        ≤ ∫ _x : X, (|c - ∫ y, f y ∂m| + B j) ∂m := by
          refine integral_mono h1 h2 fun x ↦ ?_
          rw [havg_cφ, show c + uniformGroupAverage (F j) φ x - ∫ y, f y ∂m =
            (c - ∫ y, f y ∂m) + uniformGroupAverage (F j) φ x by ring]
          exact (abs_add_le _ _).trans (add_le_add_right (hB_bd j x) _)
      _ = |c - ∫ y, f y ∂m| + B j := by rw [integral_const, probReal_univ, one_smul]
      _ < 2 * δ := by linarith [hc_approx, hB_lt]
  have hint_total : ∫ x, |uniformGroupAverage (F j) f x - ∫ y, f y ∂m| ∂m < 3 * δ := by
    have hi0 : Integrable (fun x ↦ |uniformGroupAverage (F j) f x - ∫ y, f y ∂m|) m :=
      (hunif_f.sub (integrable_const _)).abs
    have hi1 : Integrable (fun x ↦ |uniformGroupAverage (F j) f x -
        uniformGroupAverage (F j) (fun y ↦ c + φ y) x|) m :=
      (hunif_f.sub hunif_cφ).abs
    have hi2 : Integrable (fun x ↦ |uniformGroupAverage (F j) (fun y ↦ c + φ y) x -
        ∫ y, f y ∂m|) m :=
      (hunif_cφ.sub (integrable_const _)).abs
    have htri : ∫ x, |uniformGroupAverage (F j) f x - ∫ y, f y ∂m| ∂m ≤
        (∫ x, |uniformGroupAverage (F j) f x -
            uniformGroupAverage (F j) (fun y ↦ c + φ y) x| ∂m) +
          (∫ x, |uniformGroupAverage (F j) (fun y ↦ c + φ y) x - ∫ y, f y ∂m| ∂m) :=
      (integral_mono hi0 (hi1.add hi2) fun x ↦
        abs_sub_le (uniformGroupAverage (F j) f x)
          (uniformGroupAverage (F j) (fun y ↦ c + φ y) x) (∫ y, f y ∂m)).trans_eq
        (integral_add hi1 hi2)
    linarith [htri, hcontr, hint_cφ_lt]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  dsimp only [δ] at hint_total
  linarith

end FolnerMeanErgodic

/-! ### 3. Perturbation Lemma for Summable $(F_k, c)$-Invariant Sequences -/

section PerturbationLemma

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X]

private lemma integrable_weightedGroupAverage_indicator_sub_const
    (m : Measure X) [IsProbabilityMeasure m] [SMulInvariantMeasure G X m]
    (F : Finset G) (w : G → ℝ) {A : Set X} (hAm : MeasurableSet A) :
    Integrable (fun x ↦ weightedGroupAverage F w (A.indicator 1) x - m.real A) m :=
  (integrable_weightedGroupAverage F w ((integrable_const (1 : ℝ)).indicator hAm)).sub
    (integrable_const _)

private lemma lower_bound_weightedGroupAverage_of_disjoint
    (m : Measure X) [IsProbabilityMeasure m] [SMulInvariantMeasure G X m]
    {c : ℝ} (hc : 0 < c) {F : Finset G} {V A : Set X}
    (hV_inv : MeasureTheory.IsFolnerInvariantSet m F c V)
    (hAm : MeasurableSet A) (hA_pos : 0 < m A) (hdisj : Disjoint A V)
    {w : G → ℝ} (hw_sum : ∑ g ∈ F, w g = 1) :
    c * m.real V * m.real A <
      ∫ x, |weightedGroupAverage F w (A.indicator 1) x - m.real A| ∂m := by
  let I : Set X := ⋂ g ∈ F, g • V
  have hIm : MeasurableSet I :=
    MeasurableSet.biInter F.countable_toSet fun g _ ↦ hV_inv.1.const_smul g
  have hI_zero : ∀ x ∈ I, weightedGroupAverage F w (A.indicator 1) x = 0 := fun x hx ↦ by
    rw [weightedGroupAverage_apply]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hxgV : x ∈ g • V := mem_iInter₂.mp hx g hg
    have hginvxV : g⁻¹ • x ∈ V := Set.mem_smul_set_iff_inv_smul_mem.mp hxgV
    have hginvxA : g⁻¹ • x ∉ A := Set.disjoint_right.mp hdisj hginvxV
    simp [hginvxA]
  have hA_real_pos : 0 < m.real A :=
    ENNReal.toReal_pos hA_pos.ne' (measure_ne_top m A)
  have hint_I : ∫ x in I, |weightedGroupAverage F w (A.indicator 1) x - m.real A| ∂m =
      m.real I * m.real A := by
    have hcongr : ∀ x ∈ I, |weightedGroupAverage F w (A.indicator 1) x - m.real A| = m.real A :=
      fun x hx ↦ by rw [hI_zero x hx, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
    rw [setIntegral_congr_fun hIm hcongr, setIntegral_const, smul_eq_mul]
  have hle_total : ∫ x in I, |weightedGroupAverage F w (A.indicator 1) x - m.real A| ∂m ≤
      ∫ x, |weightedGroupAverage F w (A.indicator 1) x - m.real A| ∂m :=
    setIntegral_le_integral
      (integrable_weightedGroupAverage_indicator_sub_const m F w hAm).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hstrict : c * m.real V * m.real A < m.real I * m.real A :=
    mul_lt_mul_of_pos_right hV_inv.2 hA_real_pos
  have _ := hc; have _ := hw_sum
  linarith [hint_I, hle_total, hstrict]

/-- **Perturbation Lemma (`main.tex` lines 63--73 / 159--169, small-sum global form)**:
if `V : ℕ → Set X` is a sequence of measurable `(F k, c)`-invariant subsets with
`∑' k, m.real (V k) < min ε (m.real A')`, then `A := A' \ ⋃ k, V k` satisfies `m.real (A' ∆ A) < ε`
and the strict `L¹` lower bound holds for **all** `k : ℕ` and all nonnegative normalized weights
`w k` on `F k`. -/
theorem exists_measurableSet_symmDiff_lt_forall_weightedGroupAverage_gt
    (m : Measure X) [IsProbabilityMeasure m] [SMulInvariantMeasure G X m]
    {c : ℝ} (hc : 0 < c) (F : ℕ → Finset G) {V : ℕ → Set X}
    (hV_inv : ∀ k, MeasureTheory.IsFolnerInvariantSet m (F k) c (V k))
    (hV_sum : Summable (fun k ↦ m.real (V k)))
    {ε : ℝ} (hε : 0 < ε) {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A')
    (hV_small : ∑' k, m.real (V k) < min ε (m.real A')) :
    ∃ A : Set X, MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧ 0 < m A ∧
      ∀ (w : ℕ → G → ℝ),
        (∀ k, ∀ g ∈ F k, 0 ≤ w k g) →
        (∀ k, ∑ g ∈ F k, w k g = 1) →
        ∀ k : ℕ, c * m.real (V k) * m.real A <
          ∫ x, |weightedGroupAverage (F k) (w k) (A.indicator 1) x - m.real A| ∂m := by
  let U : Set X := ⋃ k : ℕ, V k
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun k ↦ (hV_inv k).1
  have hU_le : m.real U ≤ ∑' k, m.real (V k) := by
    have hterm : ∀ k : ℕ, m (V k) ≤ ENNReal.ofReal (m.real (V k)) := fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top m (V k)), ← measureReal_def]
    have hmU : m U ≤ ENNReal.ofReal (∑' k, m.real (V k)) :=
      (measure_iUnion_le V).trans ((tsum_le_tsum hterm).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hV_sum).symm)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmU
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg), ← measureReal_def] at htr
  let A : Set X := A' \ U
  have hAm : MeasurableSet A := hA'm.diff hUm
  have hsymm_sub : A' ∆ A ⊆ U := by
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨_, hxA⟩ | ⟨hxA, hxA'⟩
    · by_contra hxU; exact hxA ⟨‹x ∈ A'›, hxU⟩
    · exact absurd hxA.1 hxA'
  have hsymm_lt : m.real (A' ∆ A) < ε :=
    (measureReal_mono hsymm_sub (measure_ne_top m U)).trans_lt
      (hU_le.trans_lt (hV_small.trans_le (min_le_left _ _)))
  have hA_real_pos : 0 < m.real A := by
    have hle : m.real A' ≤ m.real A + m.real U := by
      have hsub : A' ⊆ A ∪ U := fun x hx ↦ by
        by_cases hxU : x ∈ U
        · exact Or.inr hxU
        · exact Or.inl ⟨hx, hxU⟩
      exact (measureReal_mono hsub (measure_ne_top m (A ∪ U))).trans (measureReal_union_le A U)
    have hU_lt_A' : m.real U < m.real A' :=
      hU_le.trans_lt (hV_small.trans_le (min_le_right _ _))
    linarith
  have hA_pos : 0 < m A := (ENNReal.toReal_pos_iff.mp hA_real_pos).1
  have _ := hε; have _ := hA'pos
  refine ⟨A, hAm, hsymm_lt, hA_pos, fun w _ hw_sum k ↦ ?_⟩
  have hdisj_k : Disjoint A (V k) :=
    Set.disjoint_left.mpr fun _ hxA hxVk ↦ hxA.2 (mem_iUnion.mpr ⟨k, hxVk⟩)
  exact lower_bound_weightedGroupAverage_of_disjoint m hc (hV_inv k) hAm hA_pos hdisj_k
    (hw_sum k)

/-- **Perturbation Lemma (`main.tex` lines 63--73 / 159--169, eventual tail form)**:
given `c ∈ (0, 1)` (in fact `0 < c`), measurable `(F k, c)`-invariant sets `V k` with
`Summable (fun k ↦ m.real (V k))`, `ε > 0`, and measurable `A'` with `0 < m A'`, there exist
a measurable set `A` with `m.real (A' ∆ A) < ε` and a threshold `N : ℕ` such that for all `k ≥ N`
and all nonnegative normalized weights `w k` on `F k`,
`c * m.real (V k) * m.real A <`
`∫ x, |weightedGroupAverage (F k) (w k) (A.indicator 1) x - m.real A| ∂m`. -/
theorem exists_measurableSet_symmDiff_lt_eventually_weightedGroupAverage_gt
    (m : Measure X) [IsProbabilityMeasure m] [SMulInvariantMeasure G X m]
    {c : ℝ} (hc : 0 < c) (F : ℕ → Finset G) {V : ℕ → Set X}
    (hV_inv : ∀ k, MeasureTheory.IsFolnerInvariantSet m (F k) c (V k))
    (hV_sum : Summable (fun k ↦ m.real (V k)))
    {ε : ℝ} (hε : 0 < ε) {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A') :
    ∃ (A : Set X) (N : ℕ), MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧ 0 < m A ∧
      ∀ (w : ℕ → G → ℝ),
        (∀ k, ∀ g ∈ F k, 0 ≤ w k g) →
        (∀ k, ∑ g ∈ F k, w k g = 1) →
        ∀ k : ℕ, N ≤ k → c * m.real (V k) * m.real A <
          ∫ x, |weightedGroupAverage (F k) (w k) (A.indicator 1) x - m.real A| ∂m := by
  have hA'_real_pos : 0 < m.real A' := ENNReal.toReal_pos hA'pos.ne' (measure_ne_top m A')
  let δ : ℝ := min ε (m.real A')
  have hδ : 0 < δ := lt_min hε hA'_real_pos
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, m.real (V (k + N))) atTop (𝓝 0) := by
    have hsub : (fun N : ℕ ↦ ∑' k : ℕ, m.real (V (k + N))) =
        fun N : ℕ ↦ (∑' k : ℕ, m.real (V k)) - ∑ i ∈ Finset.range N, m.real (V i) := by
      ext N
      exact eq_sub_of_add_eq' (Summable.sum_add_tsum_nat_add N hV_sum)
    have hconst : Tendsto (fun _ : ℕ ↦ ∑' k : ℕ, m.real (V k)) atTop
        (𝓝 (∑' k : ℕ, m.real (V k))) := tendsto_const_nhds
    rw [hsub]
    simpa only [sub_self] using hconst.sub hV_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN_lt⟩ := Metric.tendsto_atTop.mp htail δ hδ
  have hN_tail : ∑' k : ℕ, m.real (V (k + N)) < δ := by
    have h := hN_lt N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h
    exact h
  obtain ⟨A, hAm, hsymm_lt, hA_pos, hbound⟩ :=
    exists_measurableSet_symmDiff_lt_forall_weightedGroupAverage_gt m hc
      (fun k ↦ F (k + N)) (fun k ↦ hV_inv (k + N))
      ((summable_nat_add_iff N).mpr hV_sum) hε hA'm hA'pos hN_tail
  refine ⟨A, N, hAm, hsymm_lt, hA_pos, fun w hw_nn hw_sum k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm N d]
  exact hbound (fun i ↦ w (i + N)) (fun i ↦ hw_nn (i + N)) (fun i ↦ hw_sum (i + N)) d

end PerturbationLemma

/-! ### 4. Theorem 2: Slow Convergence of Weighted Averages for Amenable Group Actions -/

section SlowAmenableConvergence

/-- **Theorem 2 (`main.tex` lines 80--86 / 177--183, general essentially free form)**:
for an infinite countable discrete amenable group `G` acting measurably, probability-preservingly,
and essentially freely on a countably separated probability space `(X, m)`, any sequence
`a : ℕ → ℝ` tending to `0`, any sequence `F : ℕ → Finset G`, any measurable `A'` with `0 < m A'`,
and any `ε > 0`, there exists a measurable subset `A ⊆ X` with `m.real (A' ∆ A) < ε` such that
for **every** normalized nonnegative weight array `w`, the set of indices `j` where
`‖∑_{g ∈ F j} w_{j,g} T_g 𝟏_A - m(A)‖_{L¹(m)} > a j` is infinite. -/
theorem exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage
    {G X : Type*} [Group G] [Countable G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X m]
    [MulAction.IsEssentiallyFree G X m]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (F : ℕ → Finset G)
    {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set X, MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧
      ∀ (w : ℕ → G → ℝ),
        (∀ j, ∀ g ∈ F j, 0 ≤ w j g) →
        (∀ j, ∑ g ∈ F j, w j g = 1) →
        {j : ℕ | a j <
          ∫ x, |weightedGroupAverage (F j) (w j) (A.indicator 1) x - m.real A| ∂m}.Infinite := by
  have hA'_real_pos : 0 < m.real A' := ENNReal.toReal_pos hA'pos.ne' (measure_ne_top m A')
  have hA'_real_le : m.real A' ≤ 1 := by
    have hle := measureReal_mono (subset_univ A') (measure_ne_top m Set.univ)
    rwa [probReal_univ] at hle
  let δ : ℝ := min ε (m.real A') / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    have hmin_le : min ε (m.real A') ≤ 1 := (min_le_right _ _).trans hA'_real_le
    dsimp only [δ]
    linarith
  let η : ℕ → ℝ := fun k ↦ δ * (1 / 2 : ℝ) ^ (k + 2)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by positivity
  have hη_lt_one : ∀ k, η k < 1 := fun k ↦ by
    have hp : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hmul : δ * (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2) * (1 / 2) :=
      mul_le_mul hδ_le_half hp (by positivity) (by norm_num)
    linarith
  have hη_summable : Summable η :=
    (summable_geometric_two.comp_injective (add_left_injective 2)).mul_left δ
  have hη_tsum : ∑' k, η k = δ / 2 := by
    have hrew : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) =
        fun k : ℕ ↦ ((1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
      ext k; ring
    rw [tsum_mul_left, hrew, tsum_mul_left, tsum_geometric_two]
    ring
  have hsubseq_step : ∀ (k : ℕ) (n₀ : ℕ), ∃ n : ℕ, n₀ ≤ n ∧ a n < (1 / 2) * η k * δ := by
    intro k n₀
    have htol : 0 < (1 / 2) * η k * δ := by have := hη_pos k; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ((1 / 2) * η k * δ) htol
    refine ⟨max N n₀, le_max_right _ _, ?_⟩
    have h := hN (max N n₀) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hsubseq_step 0 0))
    (fun k prev ↦ Classical.choose (hsubseq_step (k + 1) (prev + 1)))
  have hidx_succ (k : ℕ) :
      idx (k + 1) = Classical.choose (hsubseq_step (k + 1) (idx k + 1)) := rfl
  have hidx_strict : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hspec := (Classical.choose_spec (hsubseq_step (k + 1) (idx k + 1))).1
    rw [hidx_succ]
    omega
  have hidx_bound : ∀ k : ℕ, a (idx k) < (1 / 2) * η k * δ := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hsubseq_step 0 0)).2
    | succ k => exact (Classical.choose_spec (hsubseq_step (k + 1) (idx k + 1))).2
  have hV_ex : ∀ k : ℕ, ∃ V : Set X,
      MeasureTheory.IsFolnerInvariantSet m (F (idx k)) (1 / 2) V ∧ m.real V = η k := fun k ↦
    MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq m (F (idx k))
      (by norm_num) (by norm_num) (hη_pos k) (hη_lt_one k)
  let V : ℕ → Set X := fun k ↦ Classical.choose (hV_ex k)
  have hV_inv : ∀ k, MeasureTheory.IsFolnerInvariantSet m (F (idx k)) (1 / 2) (V k) :=
    fun k ↦ (Classical.choose_spec (hV_ex k)).1
  have hV_meas : ∀ k, m.real (V k) = η k :=
    fun k ↦ (Classical.choose_spec (hV_ex k)).2
  have hV_sum : Summable (fun k ↦ m.real (V k)) := by
    simpa only [hV_meas] using hη_summable
  let ε₁ : ℝ := min ε (m.real A' / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by positivity)
  have hV_small : ∑' k, m.real (V k) < min ε₁ (m.real A') := by
    simp_rw [hV_meas]
    rw [hη_tsum]
    have h1 : δ / 2 < ε₁ := by
      dsimp only [ε₁, δ]
      exact lt_min (by linarith [min_le_left ε (m.real A')])
        (by linarith [min_le_right ε (m.real A')])
    have h2 : δ / 2 < m.real A' := by
      dsimp only [δ]
      linarith [min_le_right ε (m.real A')]
    exact lt_min h1 h2
  obtain ⟨A, hAm, hsymm_lt, _, hbound⟩ :=
    exists_measurableSet_symmDiff_lt_forall_weightedGroupAverage_gt m
      (by norm_num : (0 : ℝ) < 1 / 2)
      (fun k ↦ F (idx k)) hV_inv hV_sum hε₁_pos hA'm hA'pos hV_small
  have hA_ge_δ : δ ≤ m.real A := by
    have hsub : A' ⊆ A ∪ (A' ∆ A) := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxA⟩))
    have hle : m.real A' ≤ m.real A + m.real (A' ∆ A) :=
      (measureReal_mono hsub (measure_ne_top m (A ∪ (A' ∆ A)))).trans (measureReal_union_le _ _)
    have hsymm_half : m.real (A' ∆ A) < m.real A' / 2 :=
      hsymm_lt.trans_le (min_le_right _ _)
    have hδ_half : δ ≤ m.real A' / 2 := by
      dsimp only [δ]
      linarith [min_le_right ε (m.real A')]
    linarith
  refine ⟨A, hAm, hsymm_lt.trans_le (min_le_left _ _), fun w hw_nn hw_sum ↦ ?_⟩
  refine (Set.infinite_range_of_injective hidx_strict.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hk_bd := hbound (fun i ↦ w (idx i)) (fun i ↦ hw_nn (idx i)) (fun i ↦ hw_sum (idx i)) k
  rw [hV_meas] at hk_bd
  have hmul_le : (1 / 2) * η k * δ ≤ (1 / 2) * η k * m.real A :=
    mul_le_mul_of_nonneg_left hA_ge_δ (by have := hη_pos k; positivity)
  linarith [hidx_bound k]

/-- **Theorem 2 (`main.tex` lines 80--86 / 177--183, ergodic strictly free specialization)**:
for a strictly free ergodic probability-preserving action (`[ErgodicSMul G X m]`,
`[IsCancelSMul G X]`) of an infinite countable discrete amenable group `G` on a countably
separated probability space `(X, m)`, every `a : ℕ → ℝ` tending to `0`, every `F : ℕ → Finset G`,
every measurable `A'` with `0 < m A'`, and every `ε > 0` admit a measurable `A ⊆ X` with
`m.real (A' ∆ A) < ε` such that `‖∑_{g ∈ F j} w_{j,g} T_g 𝟏_A - m(A)‖_{L¹(m)} > a j` for
infinitely many `j` uniformly across all normalized nonnegative weight arrays `w`. -/
theorem exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage_of_ergodicSMul
    {G X : Type*} [Group G] [Countable G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [ErgodicSMul G X m] [IsCancelSMul G X]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (F : ℕ → Finset G)
    {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set X, MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧
      ∀ (w : ℕ → G → ℝ),
        (∀ j, ∀ g ∈ F j, 0 ≤ w j g) →
        (∀ j, ∑ g ∈ F j, w j g = 1) →
        {j : ℕ | a j <
          ∫ x, |weightedGroupAverage (F j) (w j) (A.indicator 1) x - m.real A| ∂m}.Infinite := by
  have : MulAction.IsEssentiallyFree G X m := MulAction.IsEssentiallyFree.of_isCancelSMul m
  exact exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage m ha F hA'm hA'pos hε

/-- **Slow convergence of uniform Følner averages (`main.tex` line 86 / 183)**: under the
hypotheses of Theorem 2 and a right Følner sequence `F : ℕ → Finset G`, there exists a measurable
set `A ⊆ X` arbitrarily close to `A'` whose uniform averages
`uniformGroupAverage (F j) (A.indicator 1)` converge to `m.real A` in `L¹(m)` yet exceed `a j`
in `L¹(m)` infinitely often. -/
theorem exists_measurableSet_symmDiff_lt_infinite_uniformGroupAverage_of_ergodicSMul
    {G X : Type*} [Group G] [DecidableEq G] [Countable G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [ErgodicSMul G X m] [IsCancelSMul G X]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {F : ℕ → Finset G} (hF : IsRightFolnerSeq F)
    {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set X, MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧
      Tendsto (fun j ↦ ∫ x, |uniformGroupAverage (F j) (A.indicator 1) x - m.real A| ∂m)
        atTop (𝓝 0) ∧
      {j : ℕ | a j <
        ∫ x, |uniformGroupAverage (F j) (A.indicator 1) x - m.real A| ∂m}.Infinite := by
  obtain ⟨A, hAm, hsymm_lt, hinf⟩ :=
    exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage_of_ergodicSMul
      m ha F hA'm hA'pos hε
  have hint_eq : ∫ y, A.indicator (1 : X → ℝ) y ∂m = m.real A := integral_indicator_one hAm
  have htend : Tendsto (fun j ↦ ∫ x, |uniformGroupAverage (F j) (A.indicator 1) x - m.real A| ∂m)
      atTop (𝓝 0) := by
    have ht0 := tendsto_l1_uniformGroupAverage_sub_integral (m := m) hF
      ((integrable_const (1 : ℝ)).indicator hAm)
    have h1eq : (A.indicator fun _ : X ↦ (1 : ℝ)) = A.indicator (1 : X → ℝ) := rfl
    rw [h1eq] at ht0
    simpa only [hint_eq] using ht0
  have hinf' : {j : ℕ | a j <
      ∫ x, |uniformGroupAverage (F j) (A.indicator 1) x - m.real A| ∂m}.Infinite := by
    have hfun : (fun j ↦ ∫ x, |uniformGroupAverage (F j) (A.indicator 1) x - m.real A| ∂m) =
        fun j ↦ ∫ x, |weightedGroupAverage (F j) (fun _ ↦ ((F j).card : ℝ)⁻¹)
          (A.indicator 1) x - m.real A| ∂m := by
      ext j
      rw [uniformGroupAverage_eq_weightedGroupAverage]
    have hset_eq :
        {j : ℕ | a j < ∫ x, |uniformGroupAverage (F j) (A.indicator 1) x - m.real A| ∂m} =
        {j : ℕ | a j < ∫ x, |weightedGroupAverage (F j) (fun _ ↦ ((F j).card : ℝ)⁻¹)
          (A.indicator 1) x - m.real A| ∂m} := by
      ext j
      simp only [Set.mem_ofPred_eq]
      rw [congrFun hfun j]
    rw [hset_eq]
    refine hinf (fun j _ ↦ ((F j).card : ℝ)⁻¹)
      (fun j _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun j ↦ ?_)
    have hpos : (0 : ℝ) < (F j).card := Nat.cast_pos.mpr (hF.1 j).card_pos
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact ⟨A, hAm, hsymm_lt, htend, hinf'⟩

end SlowAmenableConvergence

/-! ### 5. Sharpness Counterexample and Irrational Circle-Rotation Witness -/

section CounterexampleAndWitness

attribute [local instance] AddCircle.sqrtTwoMulAction

/-- **Counterexample to the Lemma (`main.tex` lines 63--68) without an index threshold `k ≥ N`**:
on `(AddCircle (1 : ℝ), volume)` under the strictly free ergodic irrational rotation
`AddCircle.sqrtTwoMulAction` of `Multiplicative ℤ` by `√2`, taking `c = 1 / 2`,
`F k = (Finset.range (k + 1)).image (fun i : ℕ ↦ Multiplicative.ofAdd (i : ℤ))`,
`V 0 = Set.univ`, and `V (k + 1)` of measure `(1 / 2) ^ (k + 2)` gives a summable sequence of
measurable `(F k, 1 / 2)`-invariant sets (`∑' k, volume.real (V k) = 3 / 2 < ∞`) for which
`A' = Set.univ` and `ε = 1 / 10` admit **no** measurable `A` with
`volume.real (Set.univ ∆ A) < 1 / 10` satisfying the Lemma inequality at `k = 0`. -/
theorem exists_counterexample_lemma_all_k_without_tail_threshold :
    ∃ (F : ℕ → Finset (Multiplicative ℤ)) (V : ℕ → Set (AddCircle (1 : ℝ))),
      (∀ k, MeasureTheory.IsFolnerInvariantSet (G := Multiplicative ℤ) volume (F k) (1 / 2) (V k)) ∧
      Summable (fun k ↦ (volume : Measure (AddCircle (1 : ℝ))).real (V k)) ∧
      ¬ ∃ A : Set (AddCircle (1 : ℝ)), MeasurableSet A ∧
        (volume : Measure (AddCircle (1 : ℝ))).real (Set.univ ∆ A) < 1 / 10 ∧
        ∀ (w : ℕ → Multiplicative ℤ → ℝ),
          (∀ k, ∀ g ∈ F k, 0 ≤ w k g) →
          (∀ k, ∑ g ∈ F k, w k g = 1) →
          ∀ k : ℕ, (1 / 2) * (volume : Measure (AddCircle (1 : ℝ))).real (V k) *
              (volume : Measure (AddCircle (1 : ℝ))).real A <
            ∫ x, |weightedGroupAverage (F k) (w k) (A.indicator 1) x -
              (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by simp⟩
  have := AddCircle.smulInvariantMeasure_sqrtTwoMulAction
  have hmc : MeasurableConstSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) := ⟨fun g ↦ by
    let r : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2
    change Measurable ((r : AddCircle (1 : ℝ)) + ·)
    refine QuotientAddGroup.measurable_from_quotient.mpr ?_
    have heq : (((r : AddCircle (1 : ℝ)) + ·) ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =
        ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (r + ·) := by ext x; simp [QuotientAddGroup.mk_add]
    rw [heq]; exact AddCircle.measurable_mk'.comp (measurable_const_add r)⟩
  let F : ℕ → Finset (Multiplicative ℤ) := fun k ↦
    (Finset.range (k + 1)).image (fun i : ℕ ↦ Multiplicative.ofAdd (i : ℤ))
  have hW_ex : ∀ k : ℕ, ∃ W : Set (AddCircle (1 : ℝ)),
      MeasureTheory.IsFolnerInvariantSet (G := Multiplicative ℤ) volume (F (k + 1)) (1 / 2) W ∧
        (volume : Measure (AddCircle (1 : ℝ))).real W = (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hlt : (1 / 2 : ℝ) ^ (k + 2) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
    have : MeasurableSpace.CountablySeparated (AddCircle (1 : ℝ)) := by
      let e := AddCircle.measurableEquivIco (1 : ℝ) 0
      let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ (e x).1
      have hf_meas : Measurable f := measurable_subtype_coe.comp e.measurable
      refine ⟨⟨Set.range (fun q : ℚ ↦ f ⁻¹' Set.Iio (q : ℝ)), Set.countable_range _,
        fun _ ⟨_, hq⟩ ↦ hq ▸ hf_meas measurableSet_Iio, fun x _ y _ hsep ↦
          Subtype.val_injective.comp e.injective ?_⟩⟩
      refine le_antisymm (le_of_not_gt fun hlt' ↦ ?_) (le_of_not_gt fun hlt' ↦ ?_)
      · obtain ⟨q, hfq, hqx⟩ := exists_rat_btwn hlt'
        exact (not_lt_of_ge hqx.le) ((hsep (f ⁻¹' Set.Iio (q : ℝ)) ⟨q, rfl⟩).mpr hfq)
      · obtain ⟨q, hfq, hqy⟩ := exists_rat_btwn hlt'
        exact (not_lt_of_ge hqy.le) ((hsep (f ⁻¹' Set.Iio (q : ℝ)) ⟨q, rfl⟩).mp hfq)
    have := AddCircle.isCancelSMul_sqrtTwoMulAction
    have := AddCircle.smulInvariantMeasure_sqrtTwoMulAction
    exact MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq_of_isCancelSMul
      (G := Multiplicative ℤ) (volume : Measure (AddCircle (1 : ℝ))) (F (k + 1))
      (by norm_num) (by norm_num) hpos hlt
  let V : ℕ → Set (AddCircle (1 : ℝ)) := Nat.rec Set.univ (fun k _ ↦ Classical.choose (hW_ex k))
  have hV0_inv : MeasureTheory.IsFolnerInvariantSet (G := Multiplicative ℤ) volume (F 0) (1 / 2)
      (V 0) := by
    refine ⟨MeasurableSet.univ, ?_⟩
    have hinter : (⋂ g ∈ F 0, g • (Set.univ : Set (AddCircle (1 : ℝ)))) = Set.univ := by
      ext x; simp [F]
    rw [show V 0 = Set.univ from rfl, hinter]
    simp only [probReal_univ]
    norm_num
  have hV_inv : ∀ k, MeasureTheory.IsFolnerInvariantSet (G := Multiplicative ℤ) volume (F k)
      (1 / 2) (V k) := fun k ↦ by
    cases k with
    | zero => exact hV0_inv
    | succ k => exact (Classical.choose_spec (hW_ex k)).1
  have hV_sum : Summable (fun k ↦ (volume : Measure (AddCircle (1 : ℝ))).real (V k)) := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
      summable_geometric_two.comp_injective (add_left_injective 2)
    refine hgeom.congr fun k ↦ ?_
    dsimp only [V]
    exact ((Classical.choose_spec (hW_ex k)).2).symm
  refine ⟨F, V, hV_inv, hV_sum, ?_⟩
  rintro ⟨A, hAm, hsymm_lt, hall⟩
  have h0 := hall (fun k g ↦ if g = 1 then 1 else 0)
    (fun k g _ ↦ by split_ifs <;> norm_num)
    (fun k ↦ by
      have h1_mem : (1 : Multiplicative ℤ) ∈ F k :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      simp [Finset.sum_ite_eq', h1_mem]) 0
  have hV0_real : (volume : Measure (AddCircle (1 : ℝ))).real (V 0) = 1 := by simp [V]
  have hw0_eq : ∀ x : AddCircle (1 : ℝ),
      weightedGroupAverage (F 0) (fun g ↦ if g = 1 then 1 else 0) (A.indicator 1) x =
        A.indicator 1 x := fun x ↦ by
    have h1_mem : (1 : Multiplicative ℤ) ∈ F 0 :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    rw [weightedGroupAverage_apply]
    simp [Finset.sum_ite_eq', h1_mem]
  have hcompl_eq : (volume : Measure (AddCircle (1 : ℝ))).real Aᶜ =
      1 - (volume : Measure (AddCircle (1 : ℝ))).real A := by
    have hun := measureReal_union disjoint_compl_right hAm.compl
      (measure_ne_top volume A) (measure_ne_top volume Aᶜ)
    rw [union_compl_self, probReal_univ] at hun
    linarith
  have hA_le1 : (volume : Measure (AddCircle (1 : ℝ))).real A ≤ 1 := by
    have hle := measureReal_mono (subset_univ A) (measure_ne_top volume Set.univ)
    rwa [probReal_univ] at hle
  have hint_A : ∫ x, |A.indicator (1 : AddCircle (1 : ℝ) → ℝ) x -
      (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume =
      2 * (volume : Measure (AddCircle (1 : ℝ))).real A *
        (1 - (volume : Measure (AddCircle (1 : ℝ))).real A) := by
    have hcompl : ∫ x in Aᶜ, |A.indicator (1 : AddCircle (1 : ℝ) → ℝ) x -
        (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume =
        (volume : Measure (AddCircle (1 : ℝ))).real Aᶜ *
          (volume : Measure (AddCircle (1 : ℝ))).real A := by
      have hc : ∀ x ∈ Aᶜ, |A.indicator (1 : AddCircle (1 : ℝ) → ℝ) x -
          (volume : Measure (AddCircle (1 : ℝ))).real A| =
          (volume : Measure (AddCircle (1 : ℝ))).real A := fun x hx ↦ by
        simp [Set.indicator_of_notMem hx, abs_of_nonneg measureReal_nonneg]
      rw [setIntegral_congr_fun hAm.compl hc, setIntegral_const, smul_eq_mul]
    have hset : ∫ x in A, |A.indicator (1 : AddCircle (1 : ℝ) → ℝ) x -
        (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume =
        (volume : Measure (AddCircle (1 : ℝ))).real A *
          (1 - (volume : Measure (AddCircle (1 : ℝ))).real A) := by
      have hc : ∀ x ∈ A, |A.indicator (1 : AddCircle (1 : ℝ) → ℝ) x -
          (volume : Measure (AddCircle (1 : ℝ))).real A| =
          1 - (volume : Measure (AddCircle (1 : ℝ))).real A := fun x hx ↦ by
        simp [Set.indicator_of_mem hx, abs_of_nonneg (sub_nonneg.mpr hA_le1)]
      rw [setIntegral_congr_fun hAm hc, setIntegral_const, smul_eq_mul]
    rw [← integral_add_compl hAm
      ((integrable_weightedGroupAverage_indicator_sub_const volume (F 0)
        (fun g ↦ if g = 1 then 1 else 0) hAm).abs.congr
          (ae_of_all _ fun x ↦ by simp_rw [hw0_eq])),
      hset, hcompl, hcompl_eq]
    ring
  have hAc_lt : (volume : Measure (AddCircle (1 : ℝ))).real Aᶜ < 1 / 10 := by
    have heq : (Set.univ : Set (AddCircle (1 : ℝ))) ∆ A = Aᶜ := by
      ext x; simp [Set.mem_symmDiff]
    rwa [heq] at hsymm_lt
  have hA_gt : 9 / 10 < (volume : Measure (AddCircle (1 : ℝ))).real A := by
    linarith [hcompl_eq, hAc_lt]
  have hint_eq : ∫ x, |weightedGroupAverage (F 0) (fun g ↦ if g = 1 then 1 else 0)
      (A.indicator 1) x - (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume =
      ∫ x, |A.indicator (1 : AddCircle (1 : ℝ) → ℝ) x -
        (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp_rw [hw0_eq])
  rw [hV0_real, hint_eq, hint_A] at h0
  nlinarith

/-- **Intended-domain witness for Theorem 2 on `(AddCircle (1 : ℝ), volume)`**: under the strictly
free ergodic irrational rotation `AddCircle.sqrtTwoMulAction` of `Multiplicative ℤ` by `√2`, every
sequence `a : ℕ → ℝ` tending to `0`, every `F : ℕ → Finset (Multiplicative ℤ)`, every measurable
`A'` of positive volume, and every `ε > 0` admit a measurable perturbation `A` with
`volume.real (A' ∆ A) < ε` whose weighted group averages exceed `a j` in `L¹(volume)` infinitely
often for every normalized nonnegative weight array `w`. -/
theorem exists_slow_weightedGroupAverage_addCircle_sqrt_two
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (F : ℕ → Finset (Multiplicative ℤ))
    {A' : Set (AddCircle (1 : ℝ))} (hA'm : MeasurableSet A') (hA'pos : 0 < volume A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set (AddCircle (1 : ℝ)), MeasurableSet A ∧
      (volume : Measure (AddCircle (1 : ℝ))).real (A' ∆ A) < ε ∧
      ∀ (w : ℕ → Multiplicative ℤ → ℝ),
        (∀ j, ∀ g ∈ F j, 0 ≤ w j g) →
        (∀ j, ∑ g ∈ F j, w j g = 1) →
        {j : ℕ | a j <
          ∫ x, |weightedGroupAverage (F j) (w j) (A.indicator 1) x -
            (volume : Measure (AddCircle (1 : ℝ))).real A| ∂volume}.Infinite := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by simp⟩
  have : MeasurableSpace.CountablySeparated (AddCircle (1 : ℝ)) := by
    let e := AddCircle.measurableEquivIco (1 : ℝ) 0
    let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ (e x).1
    have hf_meas : Measurable f := measurable_subtype_coe.comp e.measurable
    refine ⟨⟨Set.range (fun q : ℚ ↦ f ⁻¹' Set.Iio (q : ℝ)), Set.countable_range _,
      fun _ ⟨_, hq⟩ ↦ hq ▸ hf_meas measurableSet_Iio, fun x _ y _ hsep ↦
        Subtype.val_injective.comp e.injective ?_⟩⟩
    refine le_antisymm (le_of_not_gt fun hlt' ↦ ?_) (le_of_not_gt fun hlt' ↦ ?_)
    · obtain ⟨q, hfq, hqx⟩ := exists_rat_btwn hlt'
      exact (not_lt_of_ge hqx.le) ((hsep (f ⁻¹' Set.Iio (q : ℝ)) ⟨q, rfl⟩).mpr hfq)
    · obtain ⟨q, hfq, hqy⟩ := exists_rat_btwn hlt'
      exact (not_lt_of_ge hqy.le) ((hsep (f ⁻¹' Set.Iio (q : ℝ)) ⟨q, rfl⟩).mp hfq)
  have : MeasurableConstSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) := ⟨fun g ↦ by
    let r : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2
    change Measurable ((r : AddCircle (1 : ℝ)) + ·)
    refine QuotientAddGroup.measurable_from_quotient.mpr ?_
    have heq : (((r : AddCircle (1 : ℝ)) + ·) ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =
        ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (r + ·) := by ext x; simp [QuotientAddGroup.mk_add]
    rw [heq]; exact AddCircle.measurable_mk'.comp (measurable_const_add r)⟩
  have := AddCircle.isCancelSMul_sqrtTwoMulAction
  have := AddCircle.smulInvariantMeasure_sqrtTwoMulAction
  have := AddCircle.ergodicSMul_sqrtTwoMulAction
  exact exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage_of_ergodicSMul
    (G := Multiplicative ℤ) (volume : Measure (AddCircle (1 : ℝ))) ha F hA'm hA'pos hε

end CounterexampleAndWitness

end Papers.arxiv_2505_16987
