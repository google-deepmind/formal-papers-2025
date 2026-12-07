module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.Defs
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Ergodicity, Mixing, and Sensitive Dependence on Initial Conditions

This module formalizes Appendix A (`\label{app_ergodicTheory}`) of Karve, Rose, and Campbell,
establishing the measure-theoretic foundations connecting ergodicity, strong and weak mixing,
Devaney sensitive dependence on initial conditions (SDIC), global SDIC on the support of an
invariant measure, and the non-SDIC behavior of irrational circle rotations:

1. **Support invariance and simultaneous neighborhood visits under weak mixing**:
   forward invariance of `μ.support` under continuous measure-preserving maps and simultaneous
   hitting of two open neighborhoods of support points by iterates of a nonempty relatively open
   subset of `μ.support`.
2. **Weak and strong mixing imply global SDIC**:
   - `Papers.arxiv_2507_18617.isWeaklyMixing_hasGlobalSDIC` (Appendix A, Proposition 1): every
     continuous weakly mixing transformation on a bounded second-countable Borel metric space
     exhibits `HasGlobalSDIC`.
   - `Papers.arxiv_2507_18617.isStronglyMixing_hasGlobalSDIC`: immediate corollary for strongly
     mixing systems.
3. **Relationship between global SDIC, Devaney SDIC, and ergodicity**:
   - `Papers.arxiv_2507_18617.hasGlobalSDIC_hasDevaneySDIC`,
     `Papers.arxiv_2507_18617.isWeaklyMixing_hasDevaneySDIC`,
     `Papers.arxiv_2507_18617.isStronglyMixing_hasDevaneySDIC`,
     `Papers.arxiv_2507_18617.isWeaklyMixing_ergodic`, and
     `Papers.arxiv_2507_18617.isStronglyMixing_ergodic`.
4. **Contrast with irrational circle rotations**:
   - `Papers.arxiv_2507_18617.circleRotation`, `Papers.arxiv_2507_18617.circleRotation_def`,
     `Papers.arxiv_2507_18617.circleRotation_apply`,
     `Papers.arxiv_2507_18617.circleRotation_iterate`,
     `Papers.arxiv_2507_18617.isometry_circleRotation`,
     `Papers.arxiv_2507_18617.circleRotation_diam_iterate_image`,
     `Papers.arxiv_2507_18617.circleRotation_not_hasDevaneySDIC`,
     `Papers.arxiv_2507_18617.circleRotation_not_hasGlobalSDIC`,
     `Papers.arxiv_2507_18617.irrationalRotation_ergodic_and_not_hasDevaneySDIC`,
     `Papers.arxiv_2507_18617.irrationalRotation_ergodic_and_not_hasGlobalSDIC`, and
     `Papers.arxiv_2507_18617.circleRotation_not_isWeaklyMixing`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex`, Section 2 (`\label{sec_weakMixing}`) and Appendix A
  (`\label{app_ergodicTheory}`, `main.tex:488–535`, Definitions 1–2, Figure 6, and Proposition 1).
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2507_18617

public section

/-! ### 1. Support invariance and simultaneous neighborhood visits under weak mixing -/

section WeakMixingSupport

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

private lemma mapsTo_support_of_continuous_measurePreserving [OpensMeasurableSpace M]
    {μ : Measure M} {f : M → M} (hf_cont : Continuous f) (hmp : MeasurePreserving f μ μ) :
    MapsTo f μ.support μ.support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen] at hx ⊢
  intro U hfxU hU
  have hpre_open : IsOpen (f ⁻¹' U) := hf_cont.isOpen_preimage U hU
  have hpre_pos : 0 < μ (f ⁻¹' U) := hx (f ⁻¹' U) hfxU hpre_open
  rwa [hmp.measure_preimage hU.measurableSet.nullMeasurableSet] at hpre_pos

private lemma mapsTo_iterate_support [OpensMeasurableSpace M] {μ : Measure M} {f : M → M}
    (hf_cont : Continuous f) (hmp : MeasurePreserving f μ μ) (n : ℕ) :
    MapsTo (f^[n]) μ.support μ.support :=
  (mapsTo_support_of_continuous_measurePreserving hf_cont hmp).iterate n

private lemma measureReal_pos_of_open_inter_support_nonempty {μ : Measure M} [IsFiniteMeasure μ]
    {U : Set M} (hU_open : IsOpen U) (hU_supp : (U ∩ μ.support).Nonempty) :
    0 < μ.real U := by
  obtain ⟨x, hxU, hx_supp⟩ := hU_supp
  rw [Measure.mem_support_iff_forall] at hx_supp
  have hpos : 0 < μ U := hx_supp U (hU_open.mem_nhds hxU)
  exact ENNReal.toReal_pos (pos_iff_ne_zero.mp hpos) (measure_ne_top μ U)

private lemma inter_support_nonempty_of_measureReal_pos [SecondCountableTopology M]
    {μ : Measure M} {S : Set M} (hS : 0 < μ.real S) :
    (S ∩ μ.support).Nonempty := by
  have hS_pos : 0 < μ S := by
    by_contra h0
    have hμS0 : μ S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [Measure.real, hμS0] at hS
  have hle : μ S ≤ μ (S ∩ μ.support) := by
    calc
      μ S ≤ μ ((S ∩ μ.support) ∪ μ.supportᶜ) :=
        measure_mono fun x hx ↦ by
          by_cases hxm : x ∈ μ.support
          · exact Or.inl ⟨hx, hxm⟩
          · exact Or.inr hxm
      _ ≤ μ (S ∩ μ.support) + μ μ.supportᶜ := measure_union_le _ _
      _ = μ (S ∩ μ.support) := by simp [Measure.measure_compl_support]
  exact nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [hemp, measure_empty] at hle
    exact (not_lt_of_ge hle) hS_pos

private lemma exists_iterate_inter_nonempty_of_isWeaklyMixing
    [SecondCountableTopology M] [BorelSpace M] {μ : Measure M} {f : M → M}
    (h_mix : IsWeaklyMixing f μ) {B B₁ B₂ : Set M}
    (hB_sub : B ⊆ μ.support) (hB_ne : B.Nonempty)
    (hB_open_sub : IsOpen (Subtype.val ⁻¹' B : Set μ.support))
    (hB₁_open : IsOpen B₁) (hB₁_supp : (B₁ ∩ μ.support).Nonempty)
    (hB₂_open : IsOpen B₂) (hB₂_supp : (B₂ ∩ μ.support).Nonempty) :
    ∃ k : ℕ, (f^[k] ⁻¹' B₁ ∩ B).Nonempty ∧ (f^[k] ⁻¹' B₂ ∩ B).Nonempty := by
  have : IsFiniteMeasure μ := h_mix.isFiniteMeasure
  rw [isOpen_induced_iff] at hB_open_sub
  obtain ⟨U, hU_open, hUB_pre⟩ := hB_open_sub
  have hUB_eq : U ∩ μ.support = B := by
    ext z
    constructor
    · rintro ⟨hzU, hz_supp⟩
      have hz_pre : (⟨z, hz_supp⟩ : μ.support) ∈ Subtype.val ⁻¹' U := hzU
      rw [hUB_pre] at hz_pre
      exact hz_pre
    · intro hzB
      have hz_supp : z ∈ μ.support := hB_sub hzB
      have hz_pre : (⟨z, hz_supp⟩ : μ.support) ∈ Subtype.val ⁻¹' B := hzB
      rw [← hUB_pre] at hz_pre
      exact ⟨hz_pre, hz_supp⟩
  obtain ⟨b₀, hb₀B⟩ := hB_ne
  have hb₀_U_supp : b₀ ∈ U ∩ μ.support := hUB_eq.symm ▸ hb₀B
  have hU_real_pos : 0 < μ.real U :=
    measureReal_pos_of_open_inter_support_nonempty hU_open ⟨b₀, hb₀_U_supp⟩
  have hB₁_real_pos : 0 < μ.real B₁ :=
    measureReal_pos_of_open_inter_support_nonempty hB₁_open hB₁_supp
  have hB₂_real_pos : 0 < μ.real B₂ :=
    measureReal_pos_of_open_inter_support_nonempty hB₂_open hB₂_supp
  have huniv_real_pos : 0 < μ.real Set.univ :=
    lt_of_lt_of_le hU_real_pos (measureReal_mono (subset_univ U))
  let M_univ : ℝ := μ.real Set.univ
  let L₁ : ℝ := μ.real B₁ * μ.real U
  let L₂ : ℝ := μ.real B₂ * μ.real U
  have hL₁_pos : 0 < L₁ := mul_pos hB₁_real_pos hU_real_pos
  have hL₂_pos : 0 < L₂ := mul_pos hB₂_real_pos hU_real_pos
  have hL₁L₂_pos : 0 < L₁ * L₂ := mul_pos hL₁_pos hL₂_pos
  let a₁ : ℕ → ℝ := fun k ↦ μ.real (f^[k] ⁻¹' B₁ ∩ U) * M_univ
  let a₂ : ℕ → ℝ := fun k ↦ μ.real (f^[k] ⁻¹' B₂ ∩ U) * M_univ
  have ha₁_nonneg (k : ℕ) : 0 ≤ a₁ k := mul_nonneg measureReal_nonneg measureReal_nonneg
  have ha₂_nonneg (k : ℕ) : 0 ≤ a₂ k := mul_nonneg measureReal_nonneg measureReal_nonneg
  have ha₂_le (k : ℕ) : a₂ k ≤ M_univ ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) measureReal_nonneg
  have hces₁ := h_mix.tendsto_cesaro_abs_sub hB₁_open.measurableSet hU_open.measurableSet
  have hces₂ := h_mix.tendsto_cesaro_abs_sub hB₂_open.measurableSet hU_open.measurableSet
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦
        L₁ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a₂ k - L₂|) +
          M_univ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a₁ k - L₁|))
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hces₂.const_mul L₁).add (hces₁.const_mul (M_univ ^ 2))
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      L₁ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a₂ k - L₂|) +
        M_univ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a₁ k - L₁|) < L₁ * L₂ :=
    (tendsto_order.mp hrhs_tendsto).2 (L₁ * L₂) hL₁L₂_pos
  obtain ⟨n, hn_ge, hn_lt⟩ := (eventually_ge_atTop 1 |>.and hev_lt).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn_ge)
  have hterm_bound (k : ℕ) :
      L₁ * L₂ - a₁ k * a₂ k ≤ L₁ * |a₂ k - L₂| + M_univ ^ 2 * |a₁ k - L₁| := by
    have hdecomp : L₁ * L₂ - a₁ k * a₂ k = L₁ * (L₂ - a₂ k) + (L₁ - a₁ k) * a₂ k := by ring
    have h1 : L₁ * (L₂ - a₂ k) ≤ L₁ * |a₂ k - L₂| := by
      refine mul_le_mul_of_nonneg_left ?_ hL₁_pos.le
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : (L₁ - a₁ k) * a₂ k ≤ M_univ ^ 2 * |a₁ k - L₁| := by
      calc
        (L₁ - a₁ k) * a₂ k ≤ |a₁ k - L₁| * a₂ k := by
          refine mul_le_mul_of_nonneg_right ?_ (ha₂_nonneg k)
          rw [abs_sub_comm]
          exact le_abs_self _
        _ ≤ |a₁ k - L₁| * M_univ ^ 2 :=
          mul_le_mul_of_nonneg_left (ha₂_le k) (abs_nonneg _)
        _ = M_univ ^ 2 * |a₁ k - L₁| := mul_comm _ _
    linarith
  have hsum_bound :
      L₁ * L₂ - (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a₁ k * a₂ k ≤
        L₁ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a₂ k - L₂|) +
          M_univ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a₁ k - L₁|) := by
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range n) fun k _ ↦ hterm_bound k)
      (inv_nonneg.mpr hn_pos.le)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * (L₁ * L₂)) = L₁ * L₂ := by
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    linarith
  have havg_pos : 0 < (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a₁ k * a₂ k := by linarith
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, a₁ k * a₂ k := by
    by_contra hle0
    push Not at hle0
    have havg_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a₁ k * a₂ k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hle0
    linarith
  have hex_k : ∃ k ∈ Finset.range n, 0 < a₁ k * a₂ k := by
    by_contra hall
    push Not at hall
    have hle : ∑ k ∈ Finset.range n, a₁ k * a₂ k ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ hall k hk
    linarith
  obtain ⟨k, _, hk_pos⟩ := hex_k
  have ha₁_k_pos : 0 < a₁ k := by
    by_contra hle0
    have ha₁_zero : a₁ k = 0 := le_antisymm (not_lt.mp hle0) (ha₁_nonneg k)
    simp [ha₁_zero] at hk_pos
  have ha₂_k_pos : 0 < a₂ k := by
    by_contra hle0
    have ha₂_zero : a₂ k = 0 := le_antisymm (not_lt.mp hle0) (ha₂_nonneg k)
    simp [ha₂_zero] at hk_pos
  have hμ₁_pos : 0 < μ.real (f^[k] ⁻¹' B₁ ∩ U) :=
    pos_of_mul_pos_left ha₁_k_pos huniv_real_pos.le
  have hμ₂_pos : 0 < μ.real (f^[k] ⁻¹' B₂ ∩ U) :=
    pos_of_mul_pos_left ha₂_k_pos huniv_real_pos.le
  have hne₁ : (f^[k] ⁻¹' B₁ ∩ B).Nonempty := by
    have h := inter_support_nonempty_of_measureReal_pos hμ₁_pos
    rwa [inter_assoc, hUB_eq] at h
  have hne₂ : (f^[k] ⁻¹' B₂ ∩ B).Nonempty := by
    have h := inter_support_nonempty_of_measureReal_pos hμ₂_pos
    rwa [inter_assoc, hUB_eq] at h
  exact ⟨k, hne₁, hne₂⟩

/-! ### 2. Weak mixing and strong mixing imply global SDIC -/

/-- **Weak mixing implies global SDIC (Appendix A, Proposition 1).**
For a continuous transformation $f$ on a bounded second-countable Borel metric space $(M, \mu)$,
if $f$ is weakly mixing with respect to $\mu$, then every nonempty relatively open subset
$B \subseteq \mathrm{supp}(\mu)$ eventually spans the full diameter of $\mathrm{supp}(\mu)$:
$\sup_{n \ge 0} \mathrm{diam}(f^n(B)) = \mathrm{diam}(\mathrm{supp}(\mu))$. -/
theorem isWeaklyMixing_hasGlobalSDIC [BoundedSpace M] [SecondCountableTopology M] [BorelSpace M]
    {μ : Measure M} {f : M → M} (hf_cont : Continuous f) (h_mix : IsWeaklyMixing f μ) :
    HasGlobalSDIC μ f := by
  rw [hasGlobalSDIC_iff]
  intro B hB_sub hB_ne hB_open_sub
  have hsupp_bdd : Bornology.IsBounded μ.support :=
    (Bornology.isBounded_univ.mpr ‹BoundedSpace M›).subset (subset_univ _)
  have hub_n (n : ℕ) : Metric.diam (f^[n] '' B) ≤ Metric.diam μ.support := by
    refine Metric.diam_mono ?_ hsupp_bdd
    exact (image_mono hB_sub).trans
      ((mapsTo_iterate_support hf_cont h_mix.measurePreserving n).image_subset)
  have hbdd_range : BddAbove (Set.range fun n : ℕ ↦ Metric.diam (f^[n] '' B)) :=
    ⟨Metric.diam μ.support, by rintro _ ⟨n, rfl⟩; exact hub_n n⟩
  have hle_supp : ⨆ n : ℕ, Metric.diam (f^[n] '' B) ≤ Metric.diam μ.support :=
    ciSup_le hub_n
  refine le_antisymm hle_supp ?_
  rcases μ.support.eq_empty_or_nonempty with hemp | hsupp_ne
  · simp only [hemp, Metric.diam_empty]
    exact le_ciSup_of_le hbdd_range 0 Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le_of_nonempty hsupp_ne fun x hx y hy ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, ⟨x₀, hx₀_B₁, hx₀_B⟩, ⟨y₀, hy₀_B₂, hy₀_B⟩⟩ :=
    exists_iterate_inter_nonempty_of_isWeaklyMixing h_mix hB_sub hB_ne hB_open_sub
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self (half_pos hε), hx⟩
      Metric.isOpen_ball ⟨y, Metric.mem_ball_self (half_pos hε), hy⟩
  have hx₀_dist : dist (f^[k] x₀) x < ε / 2 := Metric.mem_ball.mp hx₀_B₁
  have hy₀_dist : dist (f^[k] y₀) y < ε / 2 := Metric.mem_ball.mp hy₀_B₂
  have hk_bdd : Bornology.IsBounded (f^[k] '' B) :=
    (Bornology.isBounded_univ.mpr ‹BoundedSpace M›).subset (subset_univ _)
  have hfk_dist : dist (f^[k] x₀) (f^[k] y₀) ≤ Metric.diam (f^[k] '' B) :=
    Metric.dist_le_diam_of_mem hk_bdd ⟨x₀, hx₀_B, rfl⟩ ⟨y₀, hy₀_B, rfl⟩
  have htri : dist x y ≤ dist (f^[k] x₀) (f^[k] y₀) + ε := by
    calc
      dist x y ≤ dist x (f^[k] x₀) + dist (f^[k] x₀) y := dist_triangle _ _ _
      _ ≤ dist x (f^[k] x₀) + (dist (f^[k] x₀) (f^[k] y₀) + dist (f^[k] y₀) y) := by
            gcongr; exact dist_triangle _ _ _
      _ = dist (f^[k] x₀) x + dist (f^[k] x₀) (f^[k] y₀) + dist (f^[k] y₀) y := by
            rw [dist_comm x (f^[k] x₀)]; ring
      _ ≤ ε / 2 + dist (f^[k] x₀) (f^[k] y₀) + ε / 2 := by gcongr
      _ = dist (f^[k] x₀) (f^[k] y₀) + ε := by ring
  have hk_le_sup : Metric.diam (f^[k] '' B) ≤ ⨆ n : ℕ, Metric.diam (f^[n] '' B) :=
    le_ciSup hbdd_range k
  linarith

/-- **Strong mixing implies global SDIC.**
Since every strongly mixing transformation is weakly mixing, continuous strongly mixing
transformations on bounded second-countable Borel metric spaces exhibit global SDIC. -/
theorem isStronglyMixing_hasGlobalSDIC [BoundedSpace M] [SecondCountableTopology M] [BorelSpace M]
    {μ : Measure M} {f : M → M} (hf_cont : Continuous f) (h_smix : IsStronglyMixing f μ) :
    HasGlobalSDIC μ f :=
  isWeaklyMixing_hasGlobalSDIC hf_cont h_smix.isWeaklyMixing

/-! ### 3. Global SDIC, Devaney SDIC, and ergodicity -/

/-- When the support of $\mu$ has positive diameter, global SDIC implies measure-weighted
Devaney SDIC (with sensitivity threshold $\epsilon = \mathrm{diam}(\mathrm{supp}(\mu)) / 2$). -/
theorem hasGlobalSDIC_hasDevaneySDIC [BoundedSpace M] [SecondCountableTopology M]
    {μ : Measure M} {f : M → M} (hdiam : 0 < Metric.diam μ.support) (hglob : HasGlobalSDIC μ f) :
    HasDevaneySDIC μ f := by
  rw [hasDevaneySDIC_iff]
  refine ⟨Metric.diam μ.support / 2, half_pos hdiam, fun B hB_open hB_pos ↦ ?_⟩
  let B' : Set M := B ∩ μ.support
  have hB'_ne : B'.Nonempty := Measure.nonempty_inter_support_of_pos hB_pos
  have hB'_open_sub : IsOpen (Subtype.val ⁻¹' B' : Set μ.support) := by
    have hpre : (Subtype.val ⁻¹' B' : Set μ.support) = Subtype.val ⁻¹' B := by
      ext ⟨x, _⟩
      simp [B']
    rw [hpre]
    exact hB_open.preimage continuous_subtype_val
  have hsup := (hasGlobalSDIC_iff μ f).mp hglob B' inter_subset_right hB'_ne hB'_open_sub
  by_contra hno
  push Not at hno
  have hle_half : ⨆ n : ℕ, Metric.diam (f^[n] '' B') ≤ Metric.diam μ.support / 2 := by
    refine ciSup_le fun n ↦ ?_
    have hk_bdd : Bornology.IsBounded (f^[n] '' B) :=
      (Bornology.isBounded_univ.mpr ‹BoundedSpace M›).subset (subset_univ _)
    exact (Metric.diam_mono (image_mono inter_subset_left) hk_bdd).trans (hno n).le
  linarith

/-- Weak mixing on a space whose measure support has positive diameter implies Devaney SDIC. -/
theorem isWeaklyMixing_hasDevaneySDIC [BoundedSpace M] [SecondCountableTopology M] [BorelSpace M]
    {μ : Measure M} {f : M → M} (hdiam : 0 < Metric.diam μ.support) (hf_cont : Continuous f)
    (h_mix : IsWeaklyMixing f μ) :
    HasDevaneySDIC μ f :=
  hasGlobalSDIC_hasDevaneySDIC hdiam (isWeaklyMixing_hasGlobalSDIC hf_cont h_mix)

/-- Strong mixing on a space whose measure support has positive diameter implies Devaney SDIC. -/
theorem isStronglyMixing_hasDevaneySDIC [BoundedSpace M] [SecondCountableTopology M] [BorelSpace M]
    {μ : Measure M} {f : M → M} (hdiam : 0 < Metric.diam μ.support) (hf_cont : Continuous f)
    (h_smix : IsStronglyMixing f μ) :
    HasDevaneySDIC μ f :=
  hasGlobalSDIC_hasDevaneySDIC hdiam (isStronglyMixing_hasGlobalSDIC hf_cont h_smix)

end WeakMixingSupport

section MixingErgodic

variable {M : Type*} [MeasurableSpace M]

/-- Every weakly mixing transformation is ergodic (Appendix A, Eq. (44)). -/
theorem isWeaklyMixing_ergodic {μ : Measure M} {f : M → M} (h_mix : IsWeaklyMixing f μ) :
    Ergodic f μ :=
  h_mix.ergodic

/-- Every strongly mixing transformation is ergodic. -/
theorem isStronglyMixing_ergodic {μ : Measure M} {f : M → M} (h_smix : IsStronglyMixing f μ) :
    Ergodic f μ :=
  h_smix.ergodic

end MixingErgodic

/-! ### 4. Contrast with irrational circle rotations -/

section CircleRotation

local instance instFactTwoPiPosMixingSDIC : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Circle rotation $\theta \mapsto \theta + 2\pi\alpha \pmod{2\pi}$ on
`AddCircle (2 * Real.pi)` (Appendix A, Eq. (46)). -/
noncomputable def circleRotation (α : ℝ) (θ : AddCircle (2 * Real.pi)) :
    AddCircle (2 * Real.pi) :=
  θ + ↑(2 * Real.pi * α)

theorem circleRotation_def (α : ℝ) :
    circleRotation α = fun θ : AddCircle (2 * Real.pi) ↦ θ + ↑(2 * Real.pi * α) := by
  rfl

@[simp]
theorem circleRotation_apply (α : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circleRotation α θ = θ + ↑(2 * Real.pi * α) := by
  rfl

/-- Iterates of `circleRotation α` shift angles by $2\pi n \alpha \pmod{2\pi}$. -/
theorem circleRotation_iterate (α : ℝ) (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    (circleRotation α)^[n] θ = θ + ↑((n : ℝ) * (2 * Real.pi * α)) := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, circleRotation_apply, add_assoc, ← AddCircle.coe_add]
      push_cast
      ring_nf

/-- Circle rotation by any angle $2\pi\alpha$ is an isometry of `AddCircle (2 * Real.pi)`. -/
theorem isometry_circleRotation (α : ℝ) : Isometry (circleRotation α) := by
  intro θ₁ θ₂
  simp [edist_dist, dist_eq_norm, circleRotation]

private lemma isometry_circleRotation_iterate (α : ℝ) (n : ℕ) :
    Isometry ((circleRotation α)^[n]) := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
      rw [Function.iterate_succ']
      exact (isometry_circleRotation α).comp ih

/-- Every iterate of `circleRotation α` preserves the diameter of any subset of the circle. -/
theorem circleRotation_diam_iterate_image (α : ℝ) (n : ℕ)
    (B : Set (AddCircle (2 * Real.pi))) :
    Metric.diam ((circleRotation α)^[n] '' B) = Metric.diam B :=
  (isometry_circleRotation_iterate α n).diam_image B

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by
  positivity

private lemma diam_univ_addCircle_two_pi_pos :
    0 < Metric.diam (Set.univ : Set (AddCircle (2 * Real.pi))) := by
  have hpi_half : (Real.pi : ℝ) = (2 * Real.pi) / 2 := by ring
  have hnorm : ‖(↑Real.pi : AddCircle (2 * Real.pi))‖ = Real.pi := by
    calc
      ‖(↑Real.pi : AddCircle (2 * Real.pi))‖
          = ‖(↑((2 * Real.pi) / 2) : AddCircle (2 * Real.pi))‖ := by rw [hpi_half]; ring_nf
      _ = |2 * Real.pi| / 2 := AddCircle.norm_half_period_eq (2 * Real.pi)
      _ = Real.pi := by rw [abs_of_pos Real.two_pi_pos]; ring
  have hdist : dist (0 : AddCircle (2 * Real.pi)) (↑Real.pi) = Real.pi := by
    rw [dist_eq_norm, zero_sub, norm_neg, hnorm]
  calc
    (0 : ℝ) < Real.pi := Real.pi_pos
    _ = dist (0 : AddCircle (2 * Real.pi)) (↑Real.pi) := hdist.symm
    _ ≤ Metric.diam (Set.univ : Set (AddCircle (2 * Real.pi))) :=
      Metric.dist_le_diam_of_mem (Metric.isBounded_of_compactSpace) (mem_univ _) (mem_univ _)

private lemma addOrderOf_coe_two_pi_mul_eq_zero {α : ℝ} (hα : Irrational α) :
    addOrderOf (↑(2 * Real.pi * α) : AddCircle (2 * Real.pi)) = 0 := by
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q
  rw [mul_div_cancel_left₀ α two_pi_ne_zero]
  exact (hα.ne_rat q).symm

/-- Circle rotation by $2\pi\alpha$ fails Devaney SDIC for every nontrivial finite Borel measure
on `AddCircle (2 * Real.pi)`. -/
theorem circleRotation_not_hasDevaneySDIC (α : ℝ)
    {μ : Measure (AddCircle (2 * Real.pi))} (hμ : 0 < μ.real Set.univ) :
    ¬ HasDevaneySDIC μ (circleRotation α) := by
  have hμ_ne : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support hμ_ne
  rw [hasDevaneySDIC_iff]
  rintro ⟨ε, hε, hdev⟩
  have hball_pos : 0 < μ (Metric.ball x₀ (ε / 3)) :=
    (Measure.mem_support_iff_forall x₀).mp hx₀ _ (Metric.ball_mem_nhds x₀ (by positivity))
  obtain ⟨n, hn⟩ := hdev (Metric.ball x₀ (ε / 3)) Metric.isOpen_ball hball_pos
  rw [circleRotation_diam_iterate_image] at hn
  have hdiam_le : Metric.diam (Metric.ball x₀ (ε / 3)) ≤ 2 * (ε / 3) :=
    Metric.diam_ball (by positivity)
  linarith

/-- Circle rotation by $2\pi\alpha$ fails global SDIC for every Borel measure on
`AddCircle (2 * Real.pi)` whose support has positive diameter. -/
theorem circleRotation_not_hasGlobalSDIC (α : ℝ)
    {μ : Measure (AddCircle (2 * Real.pi))} (hμ : 0 < Metric.diam μ.support) :
    ¬ HasGlobalSDIC μ (circleRotation α) := by
  have hsupp_ne : μ.support.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro hemp
    simp [hemp] at hμ
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  let d : ℝ := Metric.diam μ.support
  let B : Set (AddCircle (2 * Real.pi)) := Metric.ball x₀ (d / 3) ∩ μ.support
  have hB_ne : B.Nonempty := ⟨x₀, Metric.mem_ball_self (by positivity), hx₀⟩
  have hB_open_sub : IsOpen (Subtype.val ⁻¹' B : Set μ.support) := by
    have hpre : (Subtype.val ⁻¹' B : Set μ.support) = Subtype.val ⁻¹' Metric.ball x₀ (d / 3) := by
      ext ⟨x, _⟩
      simp [B]
    rw [hpre]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  rw [hasGlobalSDIC_iff]
  intro hglob
  have hsup := hglob B inter_subset_right hB_ne hB_open_sub
  have hle : ⨆ n : ℕ, Metric.diam ((circleRotation α)^[n] '' B) ≤ 2 * (d / 3) := by
    refine ciSup_le fun n ↦ ?_
    have hk_bdd : Bornology.IsBounded ((circleRotation α)^[n] '' Metric.ball x₀ (d / 3)) :=
      Metric.isBounded_of_compactSpace
    calc
      Metric.diam ((circleRotation α)^[n] '' B)
          ≤ Metric.diam ((circleRotation α)^[n] '' Metric.ball x₀ (d / 3)) :=
            Metric.diam_mono (image_mono inter_subset_left) hk_bdd
      _ = Metric.diam (Metric.ball x₀ (d / 3)) := circleRotation_diam_iterate_image α n _
      _ ≤ 2 * (d / 3) := Metric.diam_ball (by positivity)
  linarith

private lemma ergodic_circleRotation_haar {α : ℝ} (hα : Irrational α) :
    Ergodic (circleRotation α) AddCircle.haarAddCircle := by
  have hvol : (volume : Measure (AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
    AddCircle.volume_eq_smul_haarAddCircle
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume := by
    rw [hvol, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  exact hhaar ▸
    (AddCircle.ergodic_add_right.mpr (addOrderOf_coe_two_pi_mul_eq_zero hα)).smul_measure _

/-- For irrational $\alpha$, `circleRotation α` is ergodic with respect to normalized Haar
measure on `AddCircle (2 * Real.pi)` while failing Devaney SDIC (Appendix A, Eq. (46)). -/
theorem irrationalRotation_ergodic_and_not_hasDevaneySDIC {α : ℝ} (hα : Irrational α) :
    Ergodic (circleRotation α) AddCircle.haarAddCircle ∧
      ¬ HasDevaneySDIC AddCircle.haarAddCircle (circleRotation α) := by
  refine ⟨ergodic_circleRotation_haar hα, ?_⟩
  refine circleRotation_not_hasDevaneySDIC α ?_
  simp

/-- For irrational $\alpha$, `circleRotation α` is ergodic with respect to normalized Haar
measure on `AddCircle (2 * Real.pi)` while failing global SDIC (Appendix A, Eq. (46)). -/
theorem irrationalRotation_ergodic_and_not_hasGlobalSDIC {α : ℝ} (hα : Irrational α) :
    Ergodic (circleRotation α) AddCircle.haarAddCircle ∧
      ¬ HasGlobalSDIC AddCircle.haarAddCircle (circleRotation α) := by
  refine ⟨ergodic_circleRotation_haar hα, ?_⟩
  refine circleRotation_not_hasGlobalSDIC α ?_
  rw [Measure.support_eq_univ]
  exact diam_univ_addCircle_two_pi_pos

/-- Circle rotation by $2\pi\alpha$ is never weakly mixing with respect to normalized Haar
measure on `AddCircle (2 * Real.pi)`. -/
theorem circleRotation_not_isWeaklyMixing (α : ℝ) :
    ¬ IsWeaklyMixing (circleRotation α) AddCircle.haarAddCircle := by
  intro h_mix
  have hglob := isWeaklyMixing_hasGlobalSDIC
    ((isometry_circleRotation α).continuous) h_mix
  refine circleRotation_not_hasGlobalSDIC α ?_ hglob
  rw [Measure.support_eq_univ]
  exact diam_univ_addCircle_two_pi_pos

end CircleRotation

end

end Papers.arxiv_2507_18617
