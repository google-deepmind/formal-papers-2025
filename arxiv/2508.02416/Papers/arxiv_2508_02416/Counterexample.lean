module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02416.CounterexampleDefs
public import Papers.arxiv_2508_02416.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2508_02416.Preliminary

/-!
# Counterexample to `(R_+) ⟹ (D)` (Theorem `\label{conter}`)

Formalizes Lemma `\label{soussolution}` (`conter_soussolution`), Lemma `\label{mainlemma}`
(`conter_mainlemma`), and Theorem `\label{conter}`
(`exists_measure_hasRepPlus_of_snd_diracSet_eq_zero`) from Section 2.6 of `arXiv:2508.02416v2`,
showing that `conterLaw` satisfies `ν(D) = 0`, `¬ HasDiracCond conterLaw`, `μ ≪ λ`, `ν ≪ λ`,
and `HasRepPlus conterLaw`.

## Main declarations

* `Papers.arxiv_2508_02416.conter_soussolution`: Lemma `\label{soussolution}`, pairing points in
  dyadic intervals `I_m^k` via the half-shift involution `R`.
* `Papers.arxiv_2508_02416.conter_mainlemma`: Lemma `\label{mainlemma}`, extracting a
  representable Borel subset `Â ⊆ A` with `λ(Â) ≥ (1 / 80) λ(A)` via Lebesgue density and Vitali
  covering.
* `Papers.arxiv_2508_02416.hasRepPlus_conterLaw`: property `(R_+)` for `conterLaw`.
* `Papers.arxiv_2508_02416.exists_measure_hasRepPlus_of_snd_diracSet_eq_zero`: Theorem
  `\label{conter}`, existence of a probability measure `π` on `ℝ × ℝ` with `ν(D) = 0`,
  `¬ HasDiracCond π`, `μ ≪ λ`, `ν ≪ λ`, and `HasRepPlus π`.

## Source correspondence

Corresponds to Theorem `\label{conter}` (Section 2.2) and its proof in Section 2.6 (Lemmas
`\label{soussolution}` and `\label{mainlemma}`) of `arXiv:2508.02416v2`.

## Formalization Notes

See `Papers/arxiv_2508_02416/CounterexampleDefs.lean` (`eq_pi_conditional_printed_mass_ne_one`) for
the errata in eq. `\label{eq:pi-conditional}` (`arXiv:2508.02416v2`, Section 2.6).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section Soussolution

private lemma half_four_pow_mul_alpha {m : ℕ} (hm : 1 ≤ m) :
    ((4 ^ m / 2 : ℕ) : ℝ) * (2 * (4 : ℝ)⁻¹ ^ m) = 1 := by
  have h4m_even : 2 * (4 ^ m / 2) = 4 ^ m :=
    Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega)))
  have hcast : (2 : ℝ) * ((4 ^ m / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m := by exact_mod_cast h4m_even
  calc ((4 ^ m / 2 : ℕ) : ℝ) * (2 * (4 : ℝ)⁻¹ ^ m)
      = (2 * ((4 ^ m / 2 : ℕ) : ℝ)) * (4 : ℝ)⁻¹ ^ m := by ring
    _ = (4 : ℝ) ^ m * (4 : ℝ)⁻¹ ^ m := by rw [hcast]
    _ = 1 := by rw [← mul_pow]; simp

private lemma conterMuSumDensity_const_on_Ioo {m k : ℕ} (hm : 3 ≤ m) (hk_lo : 2 ≤ k)
    (hk_hi : k + 3 ≤ 4 ^ m / 2) {x y : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * (2 * (4 : ℝ)⁻¹ ^ m)) (((k : ℝ) + 1) * (2 * (4 : ℝ)⁻¹ ^ m)))
    (hy : y ∈ Ioo ((k : ℝ) * (2 * (4 : ℝ)⁻¹ ^ m)) (((k : ℝ) + 1) * (2 * (4 : ℝ)⁻¹ ^ m))) :
    conterMuSumDensity x = conterMuSumDensity y := by
  set α : ℝ := 2 * (4 : ℝ)⁻¹ ^ m
  have hα_pos : 0 < α := by positivity
  have hhalf_mul : ((4 ^ m / 2 : ℕ) : ℝ) * α = 1 := half_four_pow_mul_alpha (by omega)
  have hbound : ∀ t ∈ Ioo ((k : ℝ) * α) (((k : ℝ) + 1) * α),
      2 * α < t ∧ t < 1 - 2 * α := by
    intro t ht
    have h1 : 2 * α ≤ (k : ℝ) * α := by
      have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      nlinarith
    have h2 : ((k : ℝ) + 1) * α ≤ 1 - 2 * α := by
      have hk' : (k : ℝ) + 3 ≤ ((4 ^ m / 2 : ℕ) : ℝ) := by exact_mod_cast hk_hi
      nlinarith
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hnat_le : ∀ (q : ℕ) (t : ℝ), t ∈ Ioo ((k : ℝ) * α) (((k : ℝ) + 1) * α) →
      ((q : ℝ) * α ≤ t ↔ q ≤ k) := by
    intro q t ht
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      have hq : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hgt
      have : ((k : ℝ) + 1) * α ≤ (q : ℝ) * α := by nlinarith
      linarith [ht.2]
    · intro hle
      have hq : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
      have : (q : ℝ) * α ≤ (k : ℝ) * α := by nlinarith
      linarith [ht.1]
  have hle_nat : ∀ (q : ℕ) (t : ℝ), t ∈ Ioo ((k : ℝ) * α) (((k : ℝ) + 1) * α) →
      (t ≤ (q : ℝ) * α ↔ k + 1 ≤ q) := by
    intro q t ht
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      have hq : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      have : (q : ℝ) * α ≤ (k : ℝ) * α := by nlinarith
      linarith [ht.1]
    · intro hle
      have hq : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hle
      have : ((k : ℝ) + 1) * α ≤ (q : ℝ) * α := by nlinarith
      linarith [ht.2]
  rw [conterMuSumDensity_def, conterMuSumDensity_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have h2α_eq : 2 * α = (4 : ℝ)⁻¹ ^ (m - 1) := by
    have h4 : (4 : ℝ) * (4 : ℝ)⁻¹ ^ m = (4 : ℝ)⁻¹ ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, pow_succ]
      ring
    change 2 * (2 * (4 : ℝ)⁻¹ ^ m) = _
    linarith
  have hmem_iff : ∀ (S : Set ℝ), (x ∈ S ↔ y ∈ S) →
      S.indicator (1 : ℝ → ℝ≥0∞) x = S.indicator (1 : ℝ → ℝ≥0∞) y := by
    intro S hiff
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
  by_cases hn : m - 1 ≤ n + 1
  · have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 2 * α := by
      rw [h2α_eq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hbx := hbound x hx
    have hby := hbound y hy
    congr 1
    · exact hmem_iff _ ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · exact hmem_iff _ ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · push Not at hn
    set N : ℕ := 2 * 4 ^ (m - 2 - n)
    have hN_mul : (N : ℝ) * α = (4 : ℝ)⁻¹ ^ (n + 1) := by
      have hcast : (N : ℝ) = 2 * (4 : ℝ) ^ (m - 2 - n) := by simp [N]
      rw [hcast]
      have hexp : m = (m - 1 - n) + (n + 1) := by omega
      have hsub : m - 2 - n + 1 = m - 1 - n := by omega
      calc 2 * (4 : ℝ) ^ (m - 2 - n) * (2 * (4 : ℝ)⁻¹ ^ m)
          = (4 : ℝ) ^ (m - 2 - n + 1) * (4 : ℝ)⁻¹ ^ m := by rw [pow_succ]; ring
        _ = (4 : ℝ) ^ (m - 1 - n) * ((4 : ℝ)⁻¹ ^ (m - 1 - n) * (4 : ℝ)⁻¹ ^ (n + 1)) := by
            rw [hsub, ← pow_add, ← hexp]
        _ = ((4 : ℝ) ^ (m - 1 - n) * (4 : ℝ)⁻¹ ^ (m - 1 - n)) * (4 : ℝ)⁻¹ ^ (n + 1) := by ring
        _ = (4 : ℝ)⁻¹ ^ (n + 1) := by rw [← mul_pow]; simp
    have hN_le : N ≤ 4 ^ m / 2 := by
      have h1 : 2 * N = 4 ^ (m - 1 - n) := by
        have hsub : m - 2 - n + 1 = m - 1 - n := by omega
        calc 2 * (2 * 4 ^ (m - 2 - n)) = 4 ^ (m - 2 - n) * 4 := by ring
          _ = 4 ^ (m - 2 - n + 1) := (pow_succ _ _).symm
          _ = 4 ^ (m - 1 - n) := by rw [hsub]
      have h2 : 4 ^ (m - 1 - n) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set M : ℕ := 4 ^ m / 2 - N
    have hM_mul : (M : ℝ) * α = 1 - (4 : ℝ)⁻¹ ^ (n + 1) := by
      have hcast : (M : ℝ) = ((4 ^ m / 2 : ℕ) : ℝ) - (N : ℝ) := by
        rw [Nat.cast_sub hN_le]
      rw [hcast, sub_mul, hhalf_mul, hN_mul]
    have hbx := hbound x hx
    have hby := hbound y hy
    congr 1
    · refine hmem_iff _ ?_
      rw [← hM_mul]
      simp only [mem_Icc]
      have hx0 : 0 ≤ x := by linarith
      have hy0 : 0 ≤ y := by linarith
      simp only [hx0, hy0, true_and]
      rw [hle_nat M x hx, hle_nat M y hy]
    · refine hmem_iff _ ?_
      rw [← hN_mul]
      simp only [mem_Icc]
      have hx1 : x ≤ 1 := by linarith
      have hy1 : y ≤ 1 := by linarith
      simp only [hx1, hy1, and_true]
      rw [hnat_le N x hx, hnat_le N y hy]

/-- Lemma `\label{soussolution}` (Section 2.6 of `arXiv:2508.02416v2`): on each interior dyadic
interval `I_m^k = [k α_m, (k + 1) α_m)` with `α_m = 2 · 4⁻ᵐ`, `m ≥ 3`, `2 ≤ k`, `k + 3 ≤ 4ᵐ/2`,
for any measurable `A : Set ℝ` (in particular `A ∈ B([0, 1])`, since `I_m^k ⊆ [0, 1]`),
there exists a Borel set `A_m^k ⊆ A ∩ I_m^k` and a non-negative measurable `g ∈ L¹(ν)` supported in
`conterInterval m` representing `1_{A_m^k}` `μ`-a.e. with `λ(A_m^k) ≥ 2 λ(A ∩ I_m^k) - α_m`. -/
theorem conter_soussolution {A : Set ℝ} (hA_meas : MeasurableSet A)
    {m k : ℕ} (hm : 3 ≤ m) (hk_lo : 2 ≤ k) (hk_hi : k + 3 ≤ 4 ^ m / 2) :
    let α : ℝ := 2 * (4 : ℝ)⁻¹ ^ m
    ∃ A_mk ⊆ A ∩ Ico ((k : ℝ) * α) (((k : ℝ) + 1) * α), MeasurableSet A_mk ∧
      ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g conterLaw.snd ∧
        (∀ᵐ x ∂conterLaw.fst, ∫ y, g y ∂condX conterLaw x = A_mk.indicator 1 x) ∧
        {y | 0 < g y} ⊆ conterInterval m ∧
        2 * volume.real (A ∩ Ico ((k : ℝ) * α) (((k : ℝ) + 1) * α)) - α ≤ volume.real A_mk := by
  intro α
  set half : ℝ := (4 : ℝ)⁻¹ ^ m
  have hα_eq : α = 2 * half := rfl
  have hhalf_pos : 0 < half := by positivity
  have hα_pos : 0 < α := by positivity
  have hhalf_mul : ((4 ^ m / 2 : ℕ) : ℝ) * α = 1 := half_four_pow_mul_alpha (by omega)
  set I : Set ℝ := Ico ((k : ℝ) * α) (((k : ℝ) + 1) * α)
  set mid : ℝ := (k : ℝ) * α + half
  set I_L : Set ℝ := Ico ((k : ℝ) * α) mid
  set I_R : Set ℝ := Ico mid (((k : ℝ) + 1) * α)
  have hI_sub : I ⊆ Icc (2 * α) (1 - 2 * α) := by
    intro x hx
    have h1 : 2 * α ≤ (k : ℝ) * α := by
      have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      nlinarith
    have h2 : ((k : ℝ) + 1) * α ≤ 1 - 2 * α := by
      have hk' : (k : ℝ) + 3 ≤ ((4 ^ m / 2 : ℕ) : ℝ) := by exact_mod_cast hk_hi
      nlinarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hI_sub_inner : I ⊆ Icc half (1 - half) := fun x hx ↦
    ⟨by linarith [(hI_sub hx).1], by linarith [(hI_sub hx).2]⟩
  have hI_split : I_L ∪ I_R = I := by
    ext x; simp only [I_L, I_R, I, mem_union, mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x < mid
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨not_lt.mp hx, h2⟩
  have hI_disj : Disjoint I_L I_R := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  set R : ℝ → ℝ := fun x ↦ if x < mid then x + half else x - half
  have hR_meas : Measurable R :=
    Measurable.ite measurableSet_Iio (measurable_id.add_const half) (measurable_id.sub_const half)
  set B : Set ℝ := A ∩ I
  have hB_meas : MeasurableSet B := hA_meas.inter measurableSet_Ico
  set A_mk : Set ℝ := B ∩ R ⁻¹' B
  have hAmk_sub : A_mk ⊆ B := inter_subset_left
  have hAmk_meas : MeasurableSet A_mk := hB_meas.inter (hR_meas hB_meas)
  have hAmk_pair : ∀ x, x ∈ A_mk ∩ I_L ↔ x + half ∈ A_mk ∩ I_R := by
    intro x
    simp only [A_mk, B, I_L, I_R, I, mem_inter_iff, mem_preimage, mem_Ico, R]
    constructor
    · rintro ⟨⟨⟨hxA, h1, h2⟩, hRx⟩, _, hlt⟩
      rw [ite_eq_left hlt] at hRx
      have hge : ¬ (x + half < mid) := by linarith
      rw [ite_eq_right hge, add_sub_cancel_right]
      exact ⟨⟨hRx, ⟨hxA, h1, h2⟩⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨⟨hxhA, h1, h2⟩, hRxh⟩, hge, hlt2⟩
      have hnge : ¬ (x + half < mid) := by linarith
      rw [ite_eq_right hnge, add_sub_cancel_right] at hRxh
      have hlt : x < mid := by linarith
      rw [ite_eq_left hlt]
      exact ⟨⟨hRxh, ⟨hxhA, h1, h2⟩⟩, ⟨by linarith, hlt⟩⟩
  set S : Set ℝ := conterA m ⁻¹' (A_mk ∩ I_L)
  have hS_meas : MeasurableSet S := (measurable_conterA m) (hAmk_meas.inter measurableSet_Ico)
  have hS_eq_B : S = conterB m ⁻¹' (A_mk ∩ I_R) := by
    ext y
    simp only [S, mem_preimage]
    have hba : conterB m y = conterA m y + half := by
      change conterB m y = conterA m y + (4 : ℝ)⁻¹ ^ m
      linarith [conterB_sub_conterA m y]
    rw [hba]
    exact hAmk_pair (conterA m y)
  have hS_sub : S ⊆ conterInterval m := by
    intro y hy
    have ha_mem : conterA m y ∈ Icc (0 : ℝ) (1 - half) := by
      have hi : conterA m y ∈ I := (hAmk_sub hy.1).2
      exact ⟨by linarith [(hI_sub_inner hi).1], (hI_sub_inner hi).2⟩
    rwa [← conterAInv_conterA m y, conterAInv_mem_conterInterval_iff]
  have hmid_oo : mid ∈ Ioo ((k : ℝ) * α) (((k : ℝ) + 1) * α) := ⟨by linarith, by linarith⟩
  have hmid_Icc : mid ∈ Icc (0 : ℝ) 1 := by
    have h := hI_sub (show mid ∈ I from ⟨by linarith, by linarith⟩)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set w_m : ℝ := (15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (m + 1)
  have hwm_pos : 0 < w_m := by positivity
  set f0 : ℝ := (conterMuSumDensity mid).toReal
  have hf0_pos : 0 < f0 :=
    ENNReal.toReal_pos (conterMuSumDensity_pos_of_mem hmid_Icc).ne' (conterMuSumDensity_ne_top mid)
  set c : ℝ := f0 / w_m
  have hc_pos : 0 < c := div_pos hf0_pos hwm_pos
  set g : ℝ → ℝ := S.indicator (fun _ ↦ c)
  have hg_meas : Measurable g := measurable_const.indicator hS_meas
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    simp only [g]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact hc_pos.le
    · rw [indicator_of_notMem hy]
  have hg_int : Integrable g conterLaw.snd := (integrable_const c).indicator hS_meas
  have hg_supp : {y | 0 < g y} ⊆ conterInterval m := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact hS_sub hyS
    · simp [g, indicator_of_notMem hyS] at hy
  -- Evaluate `∫ g d(conterKernelX x)` for `x ∈ [0, 1] \ {k α}`
  have hkernel_S : ∀ x ∈ Icc (0 : ℝ) 1,
      conterKernelX x S =
        (conterMuSumDensity x)⁻¹ * ENNReal.ofReal w_m *
          ((Icc (0 : ℝ) (1 - half)).indicator (1 : ℝ → ℝ≥0∞) x *
              S.indicator 1 (conterAInv m x) +
            (Icc half 1).indicator (1 : ℝ → ℝ≥0∞) x *
              S.indicator 1 (conterBInv m x)) := by
    intro x hx
    rw [conterKernelX_apply_of_mem hx hS_meas, mul_assoc]
    congr 1
    rw [tsum_eq_single (m - 1)]
    · have hm1 : m - 1 + 1 = m := by omega
      have hm2 : m - 1 + 2 = m + 1 := by omega
      rw [hm1, hm2]
    · intro n hnm
      have hdisj : Disjoint (conterInterval (n + 1)) (conterInterval m) := by
        have hne : n ≠ m - 1 := hnm
        have := pairwise_disjoint_conterInterval hne
        rwa [Function.onFun, show m - 1 + 1 = m by omega] at this
      have hA0 : (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x *
          S.indicator 1 (conterAInv (n + 1) x) = 0 := by
        by_cases hx1 : x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))
        · have hmem : conterAInv (n + 1) x ∈ conterInterval (n + 1) :=
            (conterAInv_mem_conterInterval_iff (n + 1) x).mpr hx1
          have hnotS : conterAInv (n + 1) x ∉ S := fun h ↦
            Set.disjoint_left.mp hdisj hmem (hS_sub h)
          rw [indicator_of_notMem hnotS, mul_zero]
        · rw [indicator_of_notMem hx1, zero_mul]
      have hB0 : (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x *
          S.indicator 1 (conterBInv (n + 1) x) = 0 := by
        by_cases hx2 : x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1
        · have hmem : conterBInv (n + 1) x ∈ conterInterval (n + 1) :=
            (conterBInv_mem_conterInterval_iff (n + 1) x).mpr hx2
          have hnotS : conterBInv (n + 1) x ∉ S := fun h ↦
            Set.disjoint_left.mp hdisj hmem (hS_sub h)
          rw [indicator_of_notMem hnotS, mul_zero]
        · rw [indicator_of_notMem hx2, zero_mul]
      rw [hA0, hB0, add_zero, mul_zero]
  have hrep_pt : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ (k : ℝ) * α →
      ∫ y, g y ∂conterKernelX x = A_mk.indicator 1 x := by
    intro x hx hxk
    rw [integral_indicator_const c hS_meas, smul_eq_mul, Measure.real, hkernel_S x hx]
    by_cases hxA : x ∈ A_mk
    · have hxI : x ∈ I := (hAmk_sub hxA).2
      have hx_oo : x ∈ Ioo ((k : ℝ) * α) (((k : ℝ) + 1) * α) :=
        ⟨lt_of_le_of_ne hxI.1 hxk.symm, hxI.2⟩
      have hfd : conterMuSumDensity x = conterMuSumDensity mid :=
        conterMuSumDensity_const_on_Ioo hm hk_lo hk_hi hx_oo hmid_oo
      have hinner : x ∈ Icc half (1 - half) := hI_sub_inner hxI
      have hA_in : x ∈ Icc (0 : ℝ) (1 - half) := ⟨by linarith [hinner.1], hinner.2⟩
      have hB_in : x ∈ Icc half 1 := ⟨hinner.1, by linarith [hinner.2]⟩
      have hsum1 :
          (Icc (0 : ℝ) (1 - half)).indicator (1 : ℝ → ℝ≥0∞) x * S.indicator 1 (conterAInv m x) +
            (Icc half 1).indicator (1 : ℝ → ℝ≥0∞) x * S.indicator 1 (conterBInv m x) = 1 := by
        rw [indicator_of_mem hA_in, indicator_of_mem hB_in, Pi.one_apply, one_mul, one_mul]
        have hxU : x ∈ I_L ∪ I_R := hI_split.symm ▸ hxI
        rcases hxU with hxL | hxR
        · have hma : conterAInv m x ∈ S := by
            change conterA m (conterAInv m x) ∈ A_mk ∩ I_L
            rw [conterA_conterAInv]; exact ⟨hxA, hxL⟩
          have hmb : conterBInv m x ∉ S := by
            rw [hS_eq_B]; change conterB m (conterBInv m x) ∉ A_mk ∩ I_R
            rw [conterB_conterBInv]; exact fun h ↦ Set.disjoint_left.mp hI_disj hxL h.2
          rw [indicator_of_mem hma, indicator_of_notMem hmb, Pi.one_apply, add_zero]
        · have hma : conterAInv m x ∉ S := by
            change conterA m (conterAInv m x) ∉ A_mk ∩ I_L
            rw [conterA_conterAInv]; exact fun h ↦ Set.disjoint_right.mp hI_disj hxR h.2
          have hmb : conterBInv m x ∈ S := by
            rw [hS_eq_B]; change conterB m (conterBInv m x) ∈ A_mk ∩ I_R
            rw [conterB_conterBInv]; exact ⟨hxA, hxR⟩
          rw [indicator_of_notMem hma, indicator_of_mem hmb, Pi.one_apply, zero_add]
      rw [hfd, hsum1, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hwm_pos.le, indicator_of_mem hxA, Pi.one_apply]
      change f0⁻¹ * w_m * (f0 / w_m) = 1
      field_simp [hf0_pos.ne', hwm_pos.ne']
    · have hma : conterAInv m x ∉ S := by
        change conterA m (conterAInv m x) ∉ A_mk ∩ I_L
        rw [conterA_conterAInv]; exact fun h ↦ hxA h.1
      have hmb : conterBInv m x ∉ S := by
        rw [hS_eq_B]; change conterB m (conterBInv m x) ∉ A_mk ∩ I_R
        rw [conterB_conterBInv]; exact fun h ↦ hxA h.1
      rw [indicator_of_notMem hma, indicator_of_notMem hmb, mul_zero, mul_zero, add_zero,
        mul_zero, ENNReal.toReal_zero, zero_mul, indicator_of_notMem hxA]
  have hrep : ∀ᵐ x ∂conterLaw.fst, ∫ y, g y ∂condX conterLaw x = A_mk.indicator 1 x := by
    have hmemIcc : ∀ᵐ x ∂conterLaw.fst, x ∈ Icc (0 : ℝ) 1 :=
      mem_ae_iff.mpr conterLaw_fst_compl_Icc_eq_zero
    have hne_pt : ∀ᵐ x ∂conterLaw.fst, x ≠ (k : ℝ) * α := by
      have hnull : conterLaw.fst {(k : ℝ) * α} = 0 :=
        conterLaw_fst_absolutelyContinuous_volume (measure_singleton _)
      exact compl_mem_ae_iff.mpr hnull
    filter_upwards [condX_conterLaw_ae, hmemIcc, hne_pt] with x hcx hxI hxk
    rw [hcx]
    exact hrep_pt x hxI hxk
  -- Measure lower bound `2 * volume.real B - α ≤ volume.real A_mk`
  have hvol_bound : 2 * volume.real B - α ≤ volume.real A_mk := by
    set B_L : Set ℝ := A ∩ I_L
    set B_R : Set ℝ := A ∩ I_R
    have hB_eq : B = B_L ∪ B_R := by
      rw [← inter_union_distrib_left, hI_split]
    have hB_disj : Disjoint B_L B_R := hI_disj.mono inter_subset_right inter_subset_right
    have hRB_eq : R ⁻¹' B ∩ I = ((· + half) ⁻¹' B_R) ∪ ((· - half) ⁻¹' B_L) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_union, B, B_L, B_R, I, I_L, I_R, mem_Ico, R]
      constructor
      · rintro ⟨hRx, h1, h2⟩
        by_cases hlt : x < mid
        · rw [ite_eq_left hlt] at hRx
          exact Or.inl ⟨hRx.1, by linarith, by linarith⟩
        · rw [ite_eq_right hlt] at hRx
          exact Or.inr ⟨hRx.1, by linarith, by linarith⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · have hlt : x < mid := by linarith
          rw [ite_eq_left hlt]
          exact ⟨⟨h1, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · have hnge : ¬ (x < mid) := by linarith
          rw [ite_eq_right hnge]
          exact ⟨⟨h1, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hRB_disj : Disjoint ((· + half) ⁻¹' B_R) ((· - half) ⁻¹' B_L) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      simp only [mem_preimage, B_L, B_R, I_L, I_R, mem_inter_iff, mem_Ico] at h1 h2
      linarith [h1.2.1, h2.2.2]
    have hvol_RB : volume (R ⁻¹' B ∩ I) = volume B := by
      have hsub_eq : (fun x : ℝ ↦ x - half) = (fun x : ℝ ↦ x + (-half)) := by ext x; ring
      rw [hRB_eq, measure_union hRB_disj
          ((measurable_id.sub_const half) (hA_meas.inter measurableSet_Ico)),
        hB_eq, measure_union hB_disj (hA_meas.inter measurableSet_Ico),
        hsub_eq, measure_preimage_add_right, measure_preimage_add_right, add_comm]
    have hAmk_eq : B ∩ (R ⁻¹' B ∩ I) = A_mk := by
      ext x; simp only [A_mk, B, mem_inter_iff]; tauto
    have hvol_I : volume I = ENNReal.ofReal α := by
      rw [Real.volume_Ico]; congr 1; ring
    have hB_fin : volume B ≠ ⊤ :=
      ne_top_of_le_ne_top (hvol_I ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
    have hRB_fin : volume (R ⁻¹' B ∩ I) ≠ ⊤ := hvol_RB.symm ▸ hB_fin
    have hU_sub : B ∪ (R ⁻¹' B ∩ I) ⊆ I := union_subset inter_subset_right inter_subset_right
    have hU_fin : volume (B ∪ (R ⁻¹' B ∩ I)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hvol_I ▸ ENNReal.ofReal_ne_top) (measure_mono hU_sub)
    have hAmk_fin : volume A_mk ≠ ⊤ :=
      ne_top_of_le_ne_top hB_fin (measure_mono hAmk_sub)
    have hadd := measure_union_add_inter B (t := R ⁻¹' B ∩ I)
      ((hR_meas hB_meas).inter measurableSet_Ico) (μ := volume)
    rw [hAmk_eq, hvol_RB] at hadd
    have hreal : volume.real (B ∪ (R ⁻¹' B ∩ I)) + volume.real A_mk =
        volume.real B + volume.real B := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_add hU_fin hAmk_fin, ← ENNReal.toReal_add hB_fin hB_fin, hadd]
    have hU_le : volume.real (B ∪ (R ⁻¹' B ∩ I)) ≤ α := by
      calc volume.real (B ∪ (R ⁻¹' B ∩ I))
          ≤ volume.real I := ENNReal.toReal_mono (hvol_I ▸ ENNReal.ofReal_ne_top)
            (measure_mono hU_sub)
        _ = α := by rw [Measure.real, hvol_I, ENNReal.toReal_ofReal hα_pos.le]
    linarith
  exact ⟨A_mk, hAmk_sub, hAmk_meas, g, hg_meas, hg_nn, hg_int, hrep, hg_supp, hvol_bound⟩

end Soussolution

section MainLemma

private lemma ae_one_sided_density_real {A : Set ℝ} :
    ∀ᵐ x ∂volume.restrict A,
      Tendsto (fun ε : ℝ ↦ volume.real (A ∩ Icc (x - ε) x) / ε) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ volume.real (A ∩ Icc x (x + ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
  have hd := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure ℝ)) A 1
  filter_upwards [hd] with x hx
  have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ half_pos hε⟩
    have h := ((continuous_id (X := ℝ)).div_const 2).tendsto 0
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hleft_enn :
      Tendsto (fun ε : ℝ ↦ volume (A ∩ Icc (x - ε) x) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 1) := by
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ∈ closedBall (x - ε / 2) (1 * (ε / 2)) :=
      eventually_nhdsWithin_of_forall fun ε hε ↦ by
        rw [mem_closedBall, Real.dist_eq, one_mul]
        have : x - (x - ε / 2) = ε / 2 := by ring
        rw [this, abs_of_pos (half_pos hε)]
    have hlim := hx (fun ε ↦ x - ε / 2) (fun ε ↦ ε / 2) hhalf hmem
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hcb : closedBall (x - ε / 2) (ε / 2) = Icc (x - ε) x := by
      rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
    rw [hcb, Real.volume_Icc, show x - (x - ε) = ε by ring]
  have hright_enn :
      Tendsto (fun ε : ℝ ↦ volume (A ∩ Icc x (x + ε)) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 1) := by
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ∈ closedBall (x + ε / 2) (1 * (ε / 2)) :=
      eventually_nhdsWithin_of_forall fun ε hε ↦ by
        rw [mem_closedBall, Real.dist_eq, one_mul]
        have : x - (x + ε / 2) = -(ε / 2) := by ring
        rw [this, abs_neg, abs_of_pos (half_pos hε)]
    have hlim := hx (fun ε ↦ x + ε / 2) (fun ε ↦ ε / 2) hhalf hmem
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hcb : closedBall (x + ε / 2) (ε / 2) = Icc x (x + ε) := by
      rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
    rw [hcb, Real.volume_Icc, show x + ε - x = ε by ring]
  have toReal_lim : ∀ (f : ℝ → ℝ≥0∞),
      Tendsto (fun ε : ℝ ↦ f ε / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 1) →
      Tendsto (fun ε : ℝ ↦ (f ε).toReal / ε) (𝓝[>] 0) (𝓝 1) := by
    intro f hf
    have h1 : Tendsto (fun ε : ℝ ↦ (f ε / ENNReal.ofReal ε).toReal) (𝓝[>] 0)
        (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hf
    rw [ENNReal.toReal_one] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (le_of_lt hε)]
  exact ⟨toReal_lim _ hleft_enn, toReal_lim _ hright_enn⟩

/-- Lemma `\label{mainlemma}` (Section 2.6 of `arXiv:2508.02416v2`): for every Borel `A ⊆ [0, 1]`,
there exist a Borel subset `Â ⊆ A`, a non-negative measurable `g ∈ L¹(ν)`, and `m ≥ 3` such that
`λ(Â) ≥ (1 / 80) λ(A)`, `∫ g dπ_{X=x} = 1_Â(x)` `μ`-a.e., and `{g > 0} ⊆ conterInterval m`. -/
theorem conter_mainlemma {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Icc (0 : ℝ) 1) :
    ∃ Ahat ⊆ A, MeasurableSet Ahat ∧
      ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g conterLaw.snd ∧
        ∃ m : ℕ, 3 ≤ m ∧ (1 / 80 : ℝ) * volume.real A ≤ volume.real Ahat ∧
          (∀ᵐ x ∂conterLaw.fst, ∫ y, g y ∂condX conterLaw x = Ahat.indicator 1 x) ∧
          {y | 0 < g y} ⊆ conterInterval m := by
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hA_sub)
  by_cases hA0 : volume A = 0
  · refine ⟨∅, empty_subset A, MeasurableSet.empty, fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl,
      integrable_zero _ _ _, 3, le_rfl, ?_, ?_, ?_⟩
    · simp [Measure.real, hA0]
    · exact ae_of_all _ fun x ↦ by simp
    · intro y hy; simp at hy
  have hA_pos : 0 < volume.real A := ENNReal.toReal_pos hA0 hA_fin
  set ρ : ℝ := 63 / 64
  -- Step 1: Choose `η₀ ∈ (0, 1/4)` with `λ(A ∩ [2 η₀, 1 - 2 η₀]) ≥ (1/2) λ(A)`
  have hη₀_ex : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 / 4 ∧
      (1 / 2 : ℝ) * volume.real A ≤ volume.real (A ∩ Icc (2 * η₀) (1 - 2 * η₀)) := by
    set s : ℕ → Set ℝ := fun n ↦ A ∩ Icc (2 / ((n : ℝ) + 9)) (1 - 2 / ((n : ℝ) + 9))
    have hs_mono : Monotone s := by
      intro i j hij x ⟨hxA, h1, h2⟩
      have hdiv : 2 / ((j : ℝ) + 9) ≤ 2 / ((i : ℝ) + 9) := by
        gcongr
      exact ⟨hxA, by linarith, by linarith⟩
    have hs_union : (⋃ n : ℕ, s n) = A ∩ Ioo (0 : ℝ) 1 := by
      ext x
      simp only [s, mem_iUnion, mem_inter_iff, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨n, hxA, h1, h2⟩
        have hpos : (0 : ℝ) < 2 / ((n : ℝ) + 9) := by positivity
        exact ⟨hxA, by linarith, by linarith⟩
      · rintro ⟨hxA, h1, h2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (half_pos h1) (half_pos (sub_pos.mpr h2)))
        have hlt1 : 1 / ((n : ℝ) + 1) < x / 2 := lt_of_lt_of_le hn (min_le_left _ _)
        have hlt2 : 1 / ((n : ℝ) + 1) < (1 - x) / 2 := lt_of_lt_of_le hn (min_le_right _ _)
        have h2mul : 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
        have hdiv : 2 / ((n : ℝ) + 9) ≤ 2 / ((n : ℝ) + 1) := by
          gcongr; linarith
        refine ⟨n, hxA, ?_, ?_⟩
        · linarith
        · linarith
    have hvol_oo : volume (A ∩ Ioo (0 : ℝ) 1) = volume A := by
      have hdiff : A \ (A ∩ Ioo (0 : ℝ) 1) ⊆ ({0, 1} : Set ℝ) := by
        intro x ⟨hxA, hxno⟩
        have hIcc := hA_sub hxA
        by_contra hne
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        exact hxno ⟨hxA, lt_of_le_of_ne hIcc.1 (Ne.symm hne.1), lt_of_le_of_ne hIcc.2 hne.2⟩
      have hnull : volume (A \ (A ∩ Ioo (0 : ℝ) 1)) = 0 :=
        measure_mono_null hdiff ((to_countable _).measure_zero volume)
      have hsplit := measure_inter_add_sdiff A (t := Ioo (0 : ℝ) 1) measurableSet_Ioo (μ := volume)
      have hdiff_eq : A \ Ioo (0 : ℝ) 1 = A \ (A ∩ Ioo (0 : ℝ) 1) := by ext x; simp
      rw [hdiff_eq, hnull, add_zero] at hsplit
      exact hsplit
    have hlim_enn : Tendsto (fun n : ℕ ↦ volume (s n)) atTop (𝓝 (volume A)) := by
      have h := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hs_mono
      rwa [hs_union, hvol_oo] at h
    have hlim_real : Tendsto (fun n : ℕ ↦ volume.real (s n)) atTop (𝓝 (volume.real A)) :=
      (ENNReal.continuousAt_toReal hA_fin).tendsto.comp hlim_enn
    have hhalf_lt : (1 / 2 : ℝ) * volume.real A < volume.real A := by linarith
    obtain ⟨n, hn⟩ := (hlim_real.eventually (lt_mem_nhds hhalf_lt)).exists
    refine ⟨1 / ((n : ℝ) + 9), by positivity, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    · have heq : 2 * (1 / ((n : ℝ) + 9)) = 2 / ((n : ℝ) + 9) := by ring
      rw [heq]; exact hn.le
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hη₀_vol⟩ := hη₀_ex
  -- Step 2: Choose `η₁ > 0` using Lebesgue density
  set A₀ : Set ℝ := A ∩ Icc (2 * η₀) (1 - 2 * η₀)
  have hA₀_fin : volume A₀ ≠ ⊤ := ne_top_of_le_ne_top hA_fin (measure_mono inter_subset_left)
  have hA₀_pos : 0 < volume.real A₀ := lt_of_lt_of_le (by linarith) hη₀_vol
  set Good : ℝ → Set ℝ := fun r ↦
    {x ∈ A₀ | ∀ ε' ∈ Ioc (0 : ℝ) r,
      ρ < volume.real (A ∩ Icc (x - ε') x) / ε' ∧
      ρ < volume.real (A ∩ Icc x (x + ε')) / ε'}
  have hη₁_ex : ∃ η₁ : ℝ, 0 < η₁ ∧ (1 / 2 : ℝ) * volume.real A₀ ≤ volume.real (Good η₁) := by
    set G : ℕ → Set ℝ := fun n ↦ Good (1 / ((n : ℝ) + 1))
    have hG_mono : Monotone G := by
      intro i j hij x ⟨hx0, hε⟩
      refine ⟨hx0, fun ε' hε' ↦ hε ε' ⟨hε'.1, hε'.2.trans ?_⟩⟩
      gcongr
    have hU_vol : volume (⋃ n : ℕ, G n) = volume A₀ := by
      refine le_antisymm (measure_mono (iUnion_subset fun _ x hx ↦ hx.1)) ?_
      have hdiff0 : volume (A₀ \ ⋃ n : ℕ, G n) = 0 := by
        have hsub : A₀ \ ⋃ n : ℕ, G n ⊆
            A ∩ {x | ¬ (Tendsto (fun ε : ℝ ↦ volume.real (A ∩ Icc (x - ε) x) / ε) (𝓝[>] 0) (𝓝 1) ∧
              Tendsto (fun ε : ℝ ↦ volume.real (A ∩ Icc x (x + ε)) / ε) (𝓝[>] 0) (𝓝 1))} := by
          intro x ⟨hxA₀, hxno⟩
          refine ⟨hxA₀.1, fun hlim ↦ hxno ?_⟩
          have hev1 := hlim.1.eventually (lt_mem_nhds (by norm_num : ρ < 1))
          have hev2 := hlim.2.eventually (lt_mem_nhds (by norm_num : ρ < 1))
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
          refine mem_iUnion.mpr ⟨n, hxA₀, fun ε' hε' ↦ ?_⟩
          exact hδ ⟨by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε'.1]
            exact lt_of_le_of_lt hε'.2 hn, hε'.1⟩
        have hae := ae_one_sided_density_real (A := A)
        rw [ae_iff] at hae
        have hrest : (volume.restrict A)
            {x | ¬ (Tendsto (fun ε : ℝ ↦ volume.real (A ∩ Icc (x - ε) x) / ε) (𝓝[>] 0) (𝓝 1) ∧
              Tendsto (fun ε : ℝ ↦ volume.real (A ∩ Icc x (x + ε)) / ε) (𝓝[>] 0) (𝓝 1))} = 0 :=
          hae
        rw [Measure.restrict_apply' hA_meas, inter_comm] at hrest
        exact measure_mono_null hsub hrest
      have hle : volume A₀ ≤ volume (⋃ n : ℕ, G n) + volume (A₀ \ ⋃ n : ℕ, G n) := by
        have hsub : A₀ ⊆ (⋃ n : ℕ, G n) ∪ (A₀ \ ⋃ n : ℕ, G n) := fun x hx ↦ by
          by_cases h : x ∈ ⋃ n : ℕ, G n
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        exact (measure_mono hsub).trans (measure_union_le _ _)
      rwa [hdiff0, add_zero] at hle
    have hlim_enn : Tendsto (fun n : ℕ ↦ volume (G n)) atTop (𝓝 (volume A₀)) := by
      have h := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hG_mono
      rwa [hU_vol] at h
    have hlim_real : Tendsto (fun n : ℕ ↦ volume.real (G n)) atTop (𝓝 (volume.real A₀)) :=
      (ENNReal.continuousAt_toReal hA₀_fin).tendsto.comp hlim_enn
    have hhalf_lt : (1 / 2 : ℝ) * volume.real A₀ < volume.real A₀ := by linarith
    obtain ⟨n, hn⟩ := (hlim_real.eventually (lt_mem_nhds hhalf_lt)).exists
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩
  obtain ⟨η₁, hη₁_pos, hη₁_vol⟩ := hη₁_ex
  -- Step 3: Set `η = min η₀ η₁` and apply Vitali covering
  set η : ℝ := min η₀ η₁
  have hη_pos : 0 < η := lt_min hη₀_pos hη₁_pos
  have hη_le0 : η ≤ η₀ := min_le_left _ _
  have hη_le1 : η ≤ η₁ := min_le_right _ _
  have hη_lt : η < 1 / 4 := lt_of_le_of_lt hη_le0 hη₀_lt
  set T : Set ℝ :=
    {x ∈ A ∩ Icc (2 * η) (1 - 2 * η) | ∀ ε' ∈ Ioc (0 : ℝ) η,
      ρ < volume.real (A ∩ Icc (x - ε') x) / ε' ∧
      ρ < volume.real (A ∩ Icc x (x + ε')) / ε'}
  have hGood_sub_T : Good η₁ ⊆ T := fun x ⟨⟨hxA, h1, h2⟩, hε⟩ ↦
    ⟨⟨hxA, by linarith, by linarith⟩, fun ε' hε' ↦ hε ε' ⟨hε'.1, hε'.2.trans hη_le1⟩⟩
  have hT_sub_U : T ⊆ ⋃ x ∈ T, ball x η := fun x hx ↦
    mem_biUnion hx (mem_ball_self hη_pos)
  have hU_sub_Icc : (⋃ x ∈ T, ball x η) ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp hz
    rw [Real.ball_eq_Ioo] at hzx
    exact ⟨by linarith [hxT.1.2.1, hzx.1], by linarith [hxT.1.2.2, hzx.2]⟩
  have hU_fin : volume (⋃ x ∈ T, ball x η) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hU_sub_Icc)
  have hU_vol : (1 / 4 : ℝ) * volume.real A ≤ volume.real (⋃ x ∈ T, ball x η) := by
    calc (1 / 4 : ℝ) * volume.real A
        ≤ (1 / 2 : ℝ) * volume.real A₀ := by linarith
      _ ≤ volume.real (Good η₁) := hη₁_vol
      _ ≤ volume.real (⋃ x ∈ T, ball x η) :=
          ENNReal.toReal_mono hU_fin (measure_mono (hGood_sub_T.trans hT_sub_U))
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T id (fun _ ↦ η) η
      (fun _ _ ↦ le_rfl) 5 (by norm_num)
  -- `u` is finite since disjoint `η`-balls inside `[0, 1]` have measure `2 η`
  have hu_fin : u.Finite := by
    by_contra hinf
    obtain ⟨F, hFu, hFcard⟩ :=
      (Set.Infinite.exists_subset_card_eq hinf (Nat.floor (1 / (2 * η)) + 1))
    have hdisjF : (F : Set ℝ).PairwiseDisjoint (fun x ↦ ball x η) :=
      hu_disj.subset hFu
    have hsubF : (⋃ x ∈ F, ball x η) ⊆ Icc (0 : ℝ) 1 := by
      intro z hz
      obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp hz
      exact hU_sub_Icc (mem_biUnion (hu_sub (hFu hxF)) hzx)
    have hsum_le : ∑ x ∈ F, volume (ball x η) ≤ volume (Icc (0 : ℝ) 1) := by
      rw [← measure_biUnion_finset hdisjF (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono hsubF
    have hball_vol : ∀ x : ℝ, volume (ball x η) = ENNReal.ofReal (2 * η) := fun x ↦ by
      rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
    simp_rw [hball_vol, Finset.sum_const, nsmul_eq_mul] at hsum_le
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hsum_le
    have hreal_le : (F.card : ℝ) * (2 * η) ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_one] at h1
    have hgt : 1 < (F.card : ℝ) * (2 * η) := by
      rw [hFcard, Nat.cast_add, Nat.cast_one]
      have hfl := Nat.lt_floor_add_one (1 / (2 * η))
      have h2η : 0 < 2 * η := by positivity
      calc (1 : ℝ) = (1 / (2 * η)) * (2 * η) := by field_simp [h2η.ne']
        _ < ((Nat.floor (1 / (2 * η)) : ℝ) + 1) * (2 * η) := mul_lt_mul_of_pos_right hfl h2η
    linarith
  set L : Finset ℝ := hu_fin.toFinset
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ u := fun x ↦ hu_fin.mem_toFinset
  -- Step 4: Choose `m ≥ 3` with `η / 8 < α_m ≤ η / 2`
  have hm_ex : ∃ n : ℕ, 2 * (4 : ℝ)⁻¹ ^ (n + 3) ≤ η / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * (4 : ℝ)⁻¹ ^ (n + 3)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 3)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 3)
      simpa using h0.const_mul 2
    exact (ht.eventually (eventually_le_nhds (half_pos hη_pos))).exists
  classical
  set n₀ : ℕ := Nat.find hm_ex
  set m : ℕ := n₀ + 3
  have hm_ge : 3 ≤ m := by omega
  set α : ℝ := 2 * (4 : ℝ)⁻¹ ^ m
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ η / 2 := Nat.find_spec hm_ex
  have hα_gt : η / 8 < α := by
    cases hn₀ : n₀ with
    | zero =>
      have : α = 1 / 32 := by simp [α, m, hn₀]; norm_num
      linarith
    | succ n' =>
      have hlt : n' < Nat.find hm_ex := by omega
      have hprev : η / 2 < 2 * (4 : ℝ)⁻¹ ^ (n' + 3) := not_le.mp (Nat.find_min hm_ex hlt)
      have h4 : 4 * α = 2 * (4 : ℝ)⁻¹ ^ (n' + 3) := by
        have hmeq : m = (n' + 3) + 1 := by omega
        change 4 * (2 * (4 : ℝ)⁻¹ ^ m) = _
        rw [hmeq, pow_succ]
        ring
      linarith
  have hhalf_mul : ((4 ^ m / 2 : ℕ) : ℝ) * α = 1 := half_four_pow_mul_alpha (by omega)
  -- Step 5: For each `x ∈ L`, collect dyadic intervals `I_m^k ⊆ ball x η`
  set I_mk : ℕ → Set ℝ := fun k ↦ Ico ((k : ℝ) * α) (((k : ℝ) + 1) * α)
  set K : ℝ → Finset ℕ := fun x ↦
    (Finset.range (4 ^ m / 2)).filter (fun k ↦ I_mk k ⊆ ball x η)
  have hK_bounds : ∀ x ∈ L, ∀ k ∈ K x, 2 ≤ k ∧ k + 3 ≤ 4 ^ m / 2 := by
    intro x hxL k hk
    have hxT : x ∈ T := hu_sub ((hL_mem x).mp hxL)
    have hsub : I_mk k ⊆ Ioo (x - η) (x + η) := by
      rw [← Real.ball_eq_Ioo]; exact (Finset.mem_filter.mp hk).2
    have hleft : (k : ℝ) * α ∈ Ioo (x - η) (x + η) :=
      hsub ⟨le_rfl, by linarith⟩
    have hlo_real : 2 * α < (k : ℝ) * α := by
      linarith [hxT.1.2.1, hleft.1]
    have hk_lo : 2 ≤ k := by
      have : (2 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hlo_real hα_pos.le
      exact le_of_lt (by exact_mod_cast this)
    have hhi_real : ((k : ℝ) + 1) * α ≤ x + η := by
      by_contra hgt; push Not at hgt
      have hmid_in : max ((k : ℝ) * α) (x + η) ∈ I_mk k :=
        ⟨le_max_left _ _, max_lt (by linarith) hgt⟩
      have := (hsub hmid_in).2
      linarith [le_max_right ((k : ℝ) * α) (x + η)]
    have hk_hi : k + 3 ≤ 4 ^ m / 2 := by
      have : ((k : ℝ) + 3) * α ≤ ((4 ^ m / 2 : ℕ) : ℝ) * α := by
        rw [hhalf_mul]; linarith [hxT.1.2.2]
      have hle : (k : ℝ) + 3 ≤ ((4 ^ m / 2 : ℕ) : ℝ) := le_of_mul_le_mul_right this hα_pos
      exact_mod_cast hle
    exact ⟨hk_lo, hk_hi⟩
  -- Apply `conter_soussolution` to every `(x, k)` with `x ∈ L`, `k ∈ K x`
  have hsous : ∀ k : ℕ, 2 ≤ k → k + 3 ≤ 4 ^ m / 2 →
      ∃ A_mk ⊆ A ∩ I_mk k, MeasurableSet A_mk ∧
        ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g conterLaw.snd ∧
          (∀ᵐ z ∂conterLaw.fst, ∫ y, g y ∂condX conterLaw z = A_mk.indicator 1 z) ∧
          {y | 0 < g y} ⊆ conterInterval m ∧
          2 * volume.real (A ∩ I_mk k) - α ≤ volume.real A_mk := fun k hlo hhi ↦
    conter_soussolution hA_meas hm_ge hlo hhi
  set A_sub : ℕ → Set ℝ := fun k ↦
    if h : 2 ≤ k ∧ k + 3 ≤ 4 ^ m / 2 then (hsous k h.1 h.2).choose else ∅
  set g_sub : ℕ → ℝ → ℝ := fun k ↦
    if h : 2 ≤ k ∧ k + 3 ≤ 4 ^ m / 2 then (hsous k h.1 h.2).choose_spec.2.2.choose else fun _ ↦ 0
  have hA_spec : ∀ k, (h : 2 ≤ k ∧ k + 3 ≤ 4 ^ m / 2) →
      A_sub k ⊆ A ∩ I_mk k ∧ MeasurableSet (A_sub k) ∧
      Measurable (g_sub k) ∧ (∀ y, 0 ≤ g_sub k y) ∧ Integrable (g_sub k) conterLaw.snd ∧
      (∀ᵐ z ∂conterLaw.fst, ∫ y, g_sub k y ∂condX conterLaw z = (A_sub k).indicator 1 z) ∧
      {y | 0 < g_sub k y} ⊆ conterInterval m ∧
      2 * volume.real (A ∩ I_mk k) - α ≤ volume.real (A_sub k) := by
    intro k h
    simp only [A_sub, g_sub, dite_eq_left h]
    obtain ⟨h1, h2, h3⟩ := (hsous k h.1 h.2).choose_spec
    obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h3.choose_spec
    exact ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩
  -- Pairwise disjointness across `L` and `K x`
  have hK_disj_L : (L : Set ℝ).PairwiseDisjoint K := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun k hkx hky ↦ ?_
    have h1 : I_mk k ⊆ ball x η := (Finset.mem_filter.mp hkx).2
    have h2 : I_mk k ⊆ ball y η := (Finset.mem_filter.mp hky).2
    have hne : (I_mk k).Nonempty := ⟨(k : ℝ) * α, le_rfl, by linarith⟩
    obtain ⟨z, hz⟩ := hne
    exact Set.disjoint_left.mp (hu_disj ((hL_mem x).mp hx) ((hL_mem y).mp hy) hxy) (h1 hz) (h2 hz)
  have hImk_disj : Pairwise (Function.onFun Disjoint I_mk) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    have : ((k₁ : ℝ) + 1) * α ≤ (k₂ : ℝ) * α := by nlinarith
    linarith [h1.2, h2.1]
  set K_all : Finset ℕ := L.biUnion K
  have hKall_bounds : ∀ k ∈ K_all, 2 ≤ k ∧ k + 3 ≤ 4 ^ m / 2 := by
    intro k hk
    obtain ⟨x, hxL, hkx⟩ := Finset.mem_biUnion.mp hk
    exact hK_bounds x hxL k hkx
  set Ahat : Set ℝ := ⋃ k ∈ K_all, A_sub k
  set g : ℝ → ℝ := fun y ↦ ∑ k ∈ K_all, g_sub k y
  have hAhat_sub : Ahat ⊆ A := iUnion₂_subset fun k hk ↦
    ((hA_spec k (hKall_bounds k hk)).1).trans inter_subset_left
  have hAhat_meas : MeasurableSet Ahat :=
    MeasurableSet.biUnion K_all.countable_toSet fun k hk ↦ (hA_spec k (hKall_bounds k hk)).2.1
  have hg_meas : Measurable g :=
    Finset.measurable_sum K_all fun k hk ↦ (hA_spec k (hKall_bounds k hk)).2.2.1
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
    Finset.sum_nonneg fun k hk ↦ (hA_spec k (hKall_bounds k hk)).2.2.2.1 y
  have hfin_int : ∀ (F : Finset ℕ) (ρm : Measure ℝ),
      (∀ k ∈ F, Integrable (g_sub k) ρm) → Integrable (fun y ↦ ∑ k ∈ F, g_sub k y) ρm := by
    intro F ρm
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      have h1 : (fun y ↦ ∑ k ∈ insert a s, g_sub k y) =
          fun y ↦ g_sub a y + ∑ k ∈ s, g_sub k y := by
        ext y; exact Finset.sum_insert ha
      rw [h1]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
  have hfin_integral : ∀ (F : Finset ℕ) (ρm : Measure ℝ),
      (∀ k ∈ F, Integrable (g_sub k) ρm) →
      ∫ y, (∑ k ∈ F, g_sub k y) ∂ρm = ∑ k ∈ F, ∫ y, g_sub k y ∂ρm := by
    intro F ρm
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      have h1 : (fun y ↦ ∑ k ∈ insert a s, g_sub k y) =
          fun y ↦ g_sub a y + ∑ k ∈ s, g_sub k y := by
        ext y; exact Finset.sum_insert ha
      rw [h1, integral_add (h a (Finset.mem_insert_self a s))
          (hfin_int s ρm fun k hk ↦ h k (Finset.mem_insert_of_mem hk)),
        ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk), Finset.sum_insert ha]
  have hg_int : Integrable g conterLaw.snd :=
    hfin_int K_all conterLaw.snd fun k hk ↦ (hA_spec k (hKall_bounds k hk)).2.2.2.2.1
  have hg_supp : {y | 0 < g y} ⊆ conterInterval m := by
    intro y hy
    by_contra hnot
    have h0 : g y = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hnn := (hA_spec k (hKall_bounds k hk)).2.2.2.1 y
      have hnotpos : ¬ (0 < g_sub k y) := fun hpos ↦
        hnot ((hA_spec k (hKall_bounds k hk)).2.2.2.2.2.2.1 hpos)
      linarith
    linarith [show 0 < g y from hy]
  have hAsub_disj : (K_all : Set ℕ).PairwiseDisjoint A_sub := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact (hImk_disj hne).mono
      (((hA_spec k₁ (hKall_bounds k₁ hk₁)).1).trans inter_subset_right)
      (((hA_spec k₂ (hKall_bounds k₂ hk₂)).1).trans inter_subset_right)
  have hrep : ∀ᵐ z ∂conterLaw.fst, ∫ y, g y ∂condX conterLaw z = Ahat.indicator 1 z := by
    have hall_rep : ∀ᵐ z ∂conterLaw.fst, ∀ k ∈ K_all,
        ∫ y, g_sub k y ∂condX conterLaw z = (A_sub k).indicator 1 z := by
      have h := (ae_ball_iff K_all.countable_toSet).mpr
        (fun k hk ↦ (hA_spec k (hKall_bounds k hk)).2.2.2.2.2.1)
      simpa only [Finset.mem_coe] using h
    have hall_int : ∀ᵐ z ∂conterLaw.fst, ∀ k ∈ K_all,
        Integrable (g_sub k) (condX conterLaw z) := by
      have h := (ae_ball_iff K_all.countable_toSet).mpr
        (fun k hk ↦ ae_integrable_condX conterLaw (hA_spec k (hKall_bounds k hk)).2.2.2.2.1)
      simpa only [Finset.mem_coe] using h
    filter_upwards [hall_rep, hall_int] with z hz_rep hz_int
    rw [hfin_integral K_all (condX conterLaw z) hz_int]
    have hsum : (∑ k ∈ K_all, ∫ y, g_sub k y ∂condX conterLaw z) =
        ∑ k ∈ K_all, (A_sub k).indicator (1 : ℝ → ℝ) z :=
      Finset.sum_congr rfl fun k hk ↦ hz_rep k hk
    rw [hsum]
    by_cases hz : z ∈ Ahat
    · obtain ⟨k₀, hk₀, hzk₀⟩ := mem_iUnion₂.mp hz
      rw [indicator_of_mem hz, Pi.one_apply, Finset.sum_eq_single k₀]
      · rw [indicator_of_mem hzk₀]; rfl
      · intro k hk hkne
        have hnot : z ∉ A_sub k := Set.disjoint_right.mp (hAsub_disj hk hk₀ hkne) hzk₀
        exact indicator_of_notMem hnot _
      · intro hnot; exact absurd hk₀ hnot
    · rw [indicator_of_notMem hz]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact indicator_of_notMem (fun h ↦ hz (mem_biUnion hk h)) _
  -- Step 6: Measure lower bound `(1 / 80) * volume.real A ≤ volume.real Ahat`
  have hAmk_ge : ∀ x ∈ L, ∀ k ∈ K x, α / 2 ≤ volume.real (A_sub k) := by
    intro x hxL k hk
    have hxT : x ∈ T := hu_sub ((hL_mem x).mp hxL)
    have hsub_ball : I_mk k ⊆ Icc (x - η) (x + η) :=
      ((Finset.mem_filter.mp hk).2).trans (by rw [Real.ball_eq_Ioo]; exact Ioo_subset_Icc_self)
    have hvol_ball : volume (Icc (x - η) (x + η)) = ENNReal.ofReal (2 * η) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hvol_Imk : volume (I_mk k) = ENNReal.ofReal α := by
      rw [Real.volume_Ico]; congr 1; ring
    have hAI_ge : 2 * ρ * η - (2 * η - α) ≤ volume.real (A ∩ I_mk k) := by
      have hsplit : A ∩ Icc (x - η) (x + η) ⊆
          (A ∩ I_mk k) ∪ (Icc (x - η) (x + η) \ I_mk k) := fun z ⟨hzA, hzI⟩ ↦ by
        by_cases h : z ∈ I_mk k
        · exact Or.inl ⟨hzA, h⟩
        · exact Or.inr ⟨hzI, h⟩
      have hle_enn : volume (A ∩ Icc (x - η) (x + η)) ≤
          volume (A ∩ I_mk k) + volume (Icc (x - η) (x + η) \ I_mk k) :=
        (measure_mono hsplit).trans (measure_union_le _ _)
      have hsdiff_vol : volume (Icc (x - η) (x + η) \ I_mk k) = ENNReal.ofReal (2 * η - α) := by
        rw [measure_sdiff hsub_ball measurableSet_Ico.nullMeasurableSet
            (hvol_Imk ▸ ENNReal.ofReal_ne_top),
          hvol_ball, hvol_Imk, ← ENNReal.ofReal_sub _ hα_pos.le]
      have hle_real : volume.real (A ∩ Icc (x - η) (x + η)) ≤
          volume.real (A ∩ I_mk k) + (2 * η - α) := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hA_fin (measure_mono inter_subset_left),
            hsdiff_vol ▸ ENNReal.ofReal_ne_top⟩) hle_enn
        rw [ENNReal.toReal_add (ne_top_of_le_ne_top hA_fin (measure_mono inter_subset_left))
            (hsdiff_vol ▸ ENNReal.ofReal_ne_top), hsdiff_vol,
          ENNReal.toReal_ofReal (by linarith)] at h1
        exact h1
      -- Combine left and right density at `x ∈ T`
      have hdens := hxT.2 η ⟨hη_pos, le_rfl⟩
      have hleft_gt : ρ * η < volume.real (A ∩ Icc (x - η) x) :=
        (lt_div_iff₀ hη_pos).mp hdens.1
      have hright_gt : ρ * η < volume.real (A ∩ Icc x (x + η)) :=
        (lt_div_iff₀ hη_pos).mp hdens.2
      have hlr_union : (A ∩ Icc (x - η) x) ∪ (A ∩ Icc x (x + η)) = A ∩ Icc (x - η) (x + η) := by
        ext z; simp only [mem_union, mem_inter_iff, mem_Icc]
        constructor
        · rintro (⟨hA, h1, h2⟩ | ⟨hA, h1, h2⟩) <;> exact ⟨hA, by linarith, by linarith⟩
        · rintro ⟨hA, h1, h2⟩
          by_cases hz : z ≤ x
          · exact Or.inl ⟨hA, h1, hz⟩
          · exact Or.inr ⟨hA, (not_le.mp hz).le, h2⟩
      have hlr_inter0 : volume ((A ∩ Icc (x - η) x) ∩ (A ∩ Icc x (x + η))) = 0 :=
        measure_mono_null (fun z ⟨⟨_, _, h1⟩, ⟨_, h2, _⟩⟩ ↦ by
          change z = x; linarith) (measure_singleton x)
      have hlr_add := measure_union_add_inter (A ∩ Icc (x - η) x) (t := A ∩ Icc x (x + η))
        (hA_meas.inter measurableSet_Icc) (μ := volume)
      rw [hlr_union, hlr_inter0, add_zero] at hlr_add
      have hlr_real : volume.real (A ∩ Icc (x - η) (x + η)) =
          volume.real (A ∩ Icc (x - η) x) + volume.real (A ∩ Icc x (x + η)) := by
        simp only [Measure.real]
        rw [hlr_add, ENNReal.toReal_add
          (ne_top_of_le_ne_top hA_fin (measure_mono inter_subset_left))
          (ne_top_of_le_ne_top hA_fin (measure_mono inter_subset_left))]
      linarith
    have hsous_bd := (hA_spec k (hK_bounds x hxL k hk)).2.2.2.2.2.2.2
    have hρ_eq : ρ = 63 / 64 := rfl
    rw [hρ_eq] at hAI_ge
    linarith
  have hK_card : ∀ x ∈ L, (1 / 4 : ℝ) * (2 * η) ≤ ((K x).card : ℝ) * (α / 2) := by
    intro x hxL
    have hxT : x ∈ T := hu_sub ((hL_mem x).mp hxL)
    have hxlo : 0 < x - η := by linarith [hxT.1.2.1]
    have hxhi : x + η < 1 := by linarith [hxT.1.2.2]
    set k₀ : ℕ := Nat.floor ((x - η) / α) + 1
    set k₁ : ℕ := Nat.floor ((x + η) / α)
    have hIco_sub : Finset.Ico k₀ k₁ ⊆ K x := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      have hk_lo_r : x - η < (k : ℝ) * α := by
        have hfl := Nat.lt_floor_add_one ((x - η) / α)
        have hle : (Nat.floor ((x - η) / α) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hlt : (x - η) / α < (k : ℝ) := lt_of_lt_of_le hfl hle
        exact (div_lt_iff₀ hα_pos).mp hlt
      have hk_hi_r : ((k : ℝ) + 1) * α ≤ x + η := by
        have hfl : (k₁ : ℝ) ≤ (x + η) / α :=
          Nat.floor_le (div_nonneg (show 0 ≤ x + η by linarith) hα_pos.le)
        have hle : (k : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hk.2
        have hle2 : (k : ℝ) + 1 ≤ (x + η) / α := hle.trans hfl
        exact (le_div_iff₀ hα_pos).mp hle2
      refine ⟨?_, ?_⟩
      · have hlt1 : (k : ℝ) * α < ((4 ^ m / 2 : ℕ) : ℝ) * α := by
          rw [hhalf_mul]; linarith
        exact_mod_cast lt_of_mul_lt_mul_right hlt1 hα_pos.le
      · intro z hz
        rw [Real.ball_eq_Ioo]
        exact ⟨lt_of_lt_of_le hk_lo_r hz.1, lt_of_lt_of_le hz.2 hk_hi_r⟩
    have hk₀_le : (k₀ : ℝ) ≤ (x - η) / α + 1 := by
      rw [show (k₀ : ℝ) = (Nat.floor ((x - η) / α) : ℝ) + 1 by simp [k₀]]
      linarith [Nat.floor_le (div_nonneg hxlo.le hα_pos.le)]
    have hk₁_gt : (x + η) / α - 1 < (k₁ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((x + η) / α)]
    have hdiff_gt : 2 * η / α - 2 < (k₁ : ℝ) - (k₀ : ℝ) := by
      have : (x + η) / α - (x - η) / α = 2 * η / α := by ring
      linarith
    have hk₀_lt_k₁ : k₀ ≤ k₁ := by
      have h2η : 2 ≤ 2 * η / α := by rw [le_div_iff₀ hα_pos]; linarith
      have : (0 : ℝ) < (k₁ : ℝ) - (k₀ : ℝ) := by linarith
      exact le_of_lt (by exact_mod_cast (sub_pos.mp this))
    have hcard_ge : 2 * η / α - 2 ≤ ((K x).card : ℝ) := by
      have h1 : (k₁ - k₀ : ℕ) ≤ (K x).card := by
        rw [← Nat.card_Ico]; exact Finset.card_le_card hIco_sub
      have h2 : ((k₁ - k₀ : ℕ) : ℝ) ≤ ((K x).card : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hk₀_lt_k₁] at h2
      linarith
    have hmul : (2 * η / α - 2) * (α / 2) ≤ ((K x).card : ℝ) * (α / 2) :=
      mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    have hsimp : (2 * η / α - 2) * (α / 2) = η - α := by field_simp [hα_pos.ne']
    linarith
  have hvol_Ahat : (1 / 80 : ℝ) * volume.real A ≤ volume.real Ahat := by
    have hAhat_vol_eq : volume.real Ahat = ∑ k ∈ K_all, volume.real (A_sub k) := by
      have h1 : volume Ahat = ∑ k ∈ K_all, volume (A_sub k) :=
        measure_biUnion_finset hAsub_disj fun k hk ↦ (hA_spec k (hKall_bounds k hk)).2.1
      rw [Measure.real, h1, ENNReal.toReal_sum fun k hk ↦ ne_top_of_le_ne_top hA_fin
        (measure_mono (((hA_spec k (hKall_bounds k hk)).1).trans inter_subset_left))]
      rfl
    rw [hAhat_vol_eq, Finset.sum_biUnion hK_disj_L]
    have hsum_L : ∑ x ∈ L, (1 / 4 : ℝ) * (2 * η) ≤
        ∑ x ∈ L, ∑ k ∈ K x, volume.real (A_sub k) := by
      refine Finset.sum_le_sum fun x hxL ↦ ?_
      calc (1 / 4 : ℝ) * (2 * η)
          ≤ ((K x).card : ℝ) * (α / 2) := hK_card x hxL
        _ = ∑ _k ∈ K x, (α / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ K x, volume.real (A_sub k) :=
            Finset.sum_le_sum fun k hk ↦ hAmk_ge x hxL k hk
    have hcov_sub : (⋃ x ∈ T, ball x η) ⊆ ⋃ x ∈ L, ball x (5 * η) := by
      intro z hz
      obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp hz
      obtain ⟨y, hyu, hsub⟩ := hu_cov x hxT
      exact mem_biUnion ((hL_mem y).mpr hyu) (hsub hzx)
    have h5_vol : volume.real (⋃ x ∈ T, ball x η) ≤ ∑ x ∈ L, (10 * η) := by
      have hle1 : volume (⋃ x ∈ T, ball x η) ≤ ∑ x ∈ L, volume (ball x (5 * η)) :=
        (measure_mono hcov_sub).trans (measure_biUnion_finset_le L fun x ↦ ball x (5 * η))
      have hball5 : ∀ x : ℝ, volume (ball x (5 * η)) = ENNReal.ofReal (10 * η) := fun x ↦ by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
      simp_rw [hball5] at hle1
      have h2 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top) hle1
      rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at h2
      simp_rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 10 * η)] at h2
      exact h2
    have hscale : (1 / 20 : ℝ) * (∑ x ∈ L, (10 * η)) = ∑ x ∈ L, (1 / 4 : ℝ) * (2 * η) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  exact ⟨Ahat, hAhat_sub, hAhat_meas, g, hg_meas, hg_nn, hg_int, m, hm_ge, hvol_Ahat, hrep, hg_supp⟩

end MainLemma

section CounterexampleTheorem

/-- Representation of Borel indicators for `conterLaw` (iteration of Lemma `\label{mainlemma}`). -/
private theorem conterLaw_indicator_rep {B : Set ℝ} (hB_meas : MeasurableSet B) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g conterLaw.snd ∧
      ∀ᵐ x ∂conterLaw.fst, B.indicator (1 : ℝ → ℝ) x = ∫ y, g y ∂condX conterLaw x := by
  set A : Set ℝ := B ∩ Icc (0 : ℝ) 1
  have hA_meas : MeasurableSet A := hB_meas.inter measurableSet_Icc
  have hA_sub : A ⊆ Icc (0 : ℝ) 1 := inter_subset_right
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hA_sub)
  -- Inductive extraction `(R_n, Ahat_n, g_n)` with `R_{n+1} = R_n \ Ahat_n`
  classical
  let step : {S : Set ℝ // MeasurableSet S ∧ S ⊆ Icc (0 : ℝ) 1} →
      {S : Set ℝ // MeasurableSet S ∧ S ⊆ Icc (0 : ℝ) 1} × Set ℝ × (ℝ → ℝ) := fun ⟨S, hSm, hSs⟩ ↦
    let h := conter_mainlemma hSm hSs
    let Ahat := h.choose
    let hAhat := h.choose_spec
    let g := hAhat.2.2.choose
    (⟨S \ Ahat, hSm.diff hAhat.2.1, sdiff_subset.trans hSs⟩, Ahat, g)
  let seq : ℕ → {S : Set ℝ // MeasurableSet S ∧ S ⊆ Icc (0 : ℝ) 1} :=
    Nat.rec ⟨A, hA_meas, hA_sub⟩ (fun _ acc ↦ (step acc).1)
  set R : ℕ → Set ℝ := fun n ↦ (seq n).1
  set Ahat : ℕ → Set ℝ := fun n ↦ (step (seq n)).2.1
  set g_n : ℕ → ℝ → ℝ := fun n ↦ (step (seq n)).2.2
  have hR_zero : R 0 = A := rfl
  have hR_succ : ∀ n, R (n + 1) = R n \ Ahat n := fun _ ↦ rfl
  have hR_meas : ∀ n, MeasurableSet (R n) := fun n ↦ (seq n).2.1
  have hR_sub : ∀ n, R n ⊆ A := by
    intro n; induction n with
    | zero => exact Subset.rfl
    | succ k ih => rw [hR_succ]; exact sdiff_subset.trans ih
  have hstep_spec : ∀ n,
      Ahat n ⊆ R n ∧ MeasurableSet (Ahat n) ∧
      Measurable (g_n n) ∧ (∀ y, 0 ≤ g_n n y) ∧ Integrable (g_n n) conterLaw.snd ∧
      (1 / 80 : ℝ) * volume.real (R n) ≤ volume.real (Ahat n) ∧
      ∀ᵐ x ∂conterLaw.fst, ∫ y, g_n n y ∂condX conterLaw x = (Ahat n).indicator 1 x := by
    intro n
    dsimp only [Ahat, g_n, step]
    have h1 := (conter_mainlemma (seq n).2.1 (seq n).2.2).choose_spec
    have h2 := h1.2.2.choose_spec
    obtain ⟨_, hvol, hrep, _⟩ := h2.2.2.2.choose_spec
    exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1, hvol, hrep⟩
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun n ↦ by rw [hR_succ]; exact sdiff_subset
  have hAhat_disj : Pairwise (Function.onFun Disjoint Ahat) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have h1 : x ∈ R j := (hstep_spec j).1 hxj
    have h2 : x ∈ R (i + 1) := hR_anti hlt h1
    rw [hR_succ] at h2
    exact h2.2 hxi
  have hR_vol : ∀ n, volume.real (R n) ≤ (79 / 80 : ℝ) ^ n * volume.real A := by
    intro n; induction n with
    | zero => simp [hR_zero]
    | succ k ih =>
      have hRk_fin : volume (R k) ≠ ⊤ := ne_top_of_le_ne_top hA_fin (measure_mono (hR_sub k))
      have hAk_fin : volume (Ahat k) ≠ ⊤ :=
        ne_top_of_le_ne_top hRk_fin (measure_mono (hstep_spec k).1)
      have hsdiff : volume.real (R (k + 1)) = volume.real (R k) - volume.real (Ahat k) := by
        rw [hR_succ, Measure.real,
          measure_sdiff (hstep_spec k).1 (hstep_spec k).2.1.nullMeasurableSet hAk_fin,
          ENNReal.toReal_sub_of_le (measure_mono (hstep_spec k).1) hRk_fin]
        rfl
      have h1 : volume.real (R (k + 1)) ≤ (79 / 80 : ℝ) * volume.real (R k) := by
        linarith [(hstep_spec k).2.2.2.2.2.1]
      calc volume.real (R (k + 1))
          ≤ (79 / 80 : ℝ) * volume.real (R k) := h1
        _ ≤ (79 / 80 : ℝ) * ((79 / 80 : ℝ) ^ k * volume.real A) := by
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (79 / 80 : ℝ) ^ (k + 1) * volume.real A := by rw [pow_succ]; ring
  have hA_diff_sub : ∀ n, A \ (⋃ k, Ahat k) ⊆ R n := by
    intro n; induction n with
    | zero => rw [hR_zero]; exact sdiff_subset
    | succ k ih =>
      intro x hx
      rw [hR_succ]
      exact ⟨ih hx, fun h ↦ hx.2 (mem_iUnion.mpr ⟨k, h⟩)⟩
  have hdiff_vol0 : volume (A \ (⋃ k, Ahat k)) = 0 := by
    have hfin : volume (A \ (⋃ k, Ahat k)) ≠ ⊤ :=
      ne_top_of_le_ne_top hA_fin (measure_mono sdiff_subset)
    have hle : ∀ n, volume.real (A \ (⋃ k, Ahat k)) ≤ (79 / 80 : ℝ) ^ n * volume.real A := fun n ↦
      (ENNReal.toReal_mono (ne_top_of_le_ne_top hA_fin (measure_mono (hR_sub n)))
        (measure_mono (hA_diff_sub n))).trans (hR_vol n)
    have ht : Tendsto (fun n : ℕ ↦ (79 / 80 : ℝ) ^ n * volume.real A) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (volume.real A)
    have hle0 : volume.real (A \ (⋃ k, Ahat k)) ≤ 0 := ge_of_tendsto' ht hle
    have hreal0 : volume.real (A \ (⋃ k, Ahat k)) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hfin
  have hU_sub_A : (⋃ k, Ahat k) ⊆ A := iUnion_subset fun k ↦ (hstep_spec k).1.trans (hR_sub k)
  -- Sum via `ℝ≥0∞` monotone convergence
  set G_enn : ℝ → ℝ≥0∞ := fun y ↦ ∑' n : ℕ, ENNReal.ofReal (g_n n y)
  have hG_meas : Measurable G_enn :=
    Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp (hstep_spec n).2.2.1
  have hlint_ae : ∀ᵐ x ∂conterLaw.fst,
      ∫⁻ y, G_enn y ∂condX conterLaw x = ENNReal.ofReal (B.indicator (1 : ℝ → ℝ) x) := by
    have hall_rep : ∀ᵐ x ∂conterLaw.fst, ∀ n : ℕ,
        ∫ y, g_n n y ∂condX conterLaw x = (Ahat n).indicator 1 x :=
      ae_all_iff.mpr fun n ↦ (hstep_spec n).2.2.2.2.2.2
    have hall_int : ∀ᵐ x ∂conterLaw.fst, ∀ n : ℕ,
        Integrable (g_n n) (condX conterLaw x) :=
      ae_all_iff.mpr fun n ↦ ae_integrable_condX conterLaw (hstep_spec n).2.2.2.2.1
    have hdiff_mu0 : conterLaw.fst (A \ (⋃ k, Ahat k)) = 0 :=
      conterLaw_fst_absolutelyContinuous_volume hdiff_vol0
    have hmemIcc : ∀ᵐ x ∂conterLaw.fst, x ∈ Icc (0 : ℝ) 1 :=
      mem_ae_iff.mpr conterLaw_fst_compl_Icc_eq_zero
    filter_upwards [hall_rep, hall_int, compl_mem_ae_iff.mpr hdiff_mu0, hmemIcc] with
      x hx_rep hx_int hx_nodiff hx_Icc
    change ∫⁻ y, ∑' n : ℕ, ENNReal.ofReal (g_n n y) ∂condX conterLaw x = _
    rw [lintegral_tsum (f := fun n y ↦ ENNReal.ofReal (g_n n y)) fun n ↦
      (ENNReal.measurable_ofReal.comp (hstep_spec n).2.2.1).aemeasurable]
    have hterm : ∀ n, ∫⁻ y, ENNReal.ofReal (g_n n y) ∂condX conterLaw x =
        ENNReal.ofReal ((Ahat n).indicator 1 x) := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hx_int n) (ae_of_all _ (hstep_spec n).2.2.2.1),
        hx_rep n]
    simp_rw [hterm]
    by_cases hxB : x ∈ B
    · have hxA : x ∈ A := ⟨hxB, hx_Icc⟩
      have hxU : x ∈ ⋃ k, Ahat k := by
        by_contra hnot; exact hx_nodiff ⟨hxA, hnot⟩
      obtain ⟨k₀, hxk₀⟩ := mem_iUnion.mp hxU
      rw [tsum_eq_single k₀, indicator_of_mem hxk₀, indicator_of_mem hxB]
      intro k hkne
      have hnot : x ∉ Ahat k := Set.disjoint_right.mp (hAhat_disj hkne) hxk₀
      rw [indicator_of_notMem hnot, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hxB, ENNReal.ofReal_zero]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      have hnot : x ∉ Ahat n := fun h ↦ hxB ((hU_sub_A (mem_iUnion.mpr ⟨n, h⟩)).1)
      rw [indicator_of_notMem hnot, ENNReal.ofReal_zero]
  have hG_lint_fin : ∫⁻ y, G_enn y ∂conterLaw.snd < ⊤ := by
    have h1 : ∫⁻ y, G_enn y ∂conterLaw.snd =
        ∫⁻ x, ∫⁻ y, G_enn y ∂condX conterLaw x ∂conterLaw.fst := by
      rw [Measure.snd, lintegral_map hG_meas measurable_snd]
      exact lintegral_condX conterLaw (hG_meas.comp measurable_snd)
    rw [h1, lintegral_congr_ae hlint_ae]
    have hle : ∫⁻ x, ENNReal.ofReal (B.indicator (1 : ℝ → ℝ) x) ∂conterLaw.fst ≤ 1 := by
      calc ∫⁻ x, ENNReal.ofReal (B.indicator (1 : ℝ → ℝ) x) ∂conterLaw.fst
          ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂conterLaw.fst := lintegral_mono fun x ↦ by
            by_cases hx : x ∈ B <;> simp [hx]
        _ = 1 := by simp
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have hG_ae_fin : ∀ᵐ y ∂conterLaw.snd, G_enn y ≠ ⊤ := ae_lt_top hG_meas hG_lint_fin.ne |>.mono
    fun _ hy ↦ hy.ne
  set g : ℝ → ℝ := fun y ↦ (G_enn y).toReal
  have hg_meas : Measurable g := hG_meas.ennreal_toReal
  have hg_nn : ∀ y, 0 ≤ g y := fun _ ↦ ENNReal.toReal_nonneg
  have hg_ofReal : ∀ᵐ y ∂conterLaw.snd, ENNReal.ofReal (g y) = G_enn y :=
    hG_ae_fin.mono fun y hy ↦ ENNReal.ofReal_toReal hy
  have hg_int : Integrable g conterLaw.snd := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y ↦ ‖g y‖ₑ) =ᵐ[conterLaw.snd] G_enn :=
      hg_ofReal.mono fun y hy ↦ by change ‖g y‖ₑ = G_enn y; rw [Real.eNorm_eq_ofReal (hg_nn y), hy]
    rwa [lintegral_congr_ae heq]
  refine ⟨g, hg_meas, hg_nn, hg_int, ?_⟩
  filter_upwards [hlint_ae, ae_condX_ae_of_ae_snd conterLaw hg_ofReal,
    ae_integrable_condX conterLaw hg_int] with x hx_lint hx_eq hx_int
  have h1 : ENNReal.ofReal (B.indicator (1 : ℝ → ℝ) x) =
      ENNReal.ofReal (∫ y, g y ∂condX conterLaw x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hx_int (ae_of_all _ hg_nn),
      lintegral_congr_ae hx_eq, hx_lint]
  have hBnn : 0 ≤ B.indicator (1 : ℝ → ℝ) x := by by_cases hx : x ∈ B <;> simp [hx]
  exact (ENNReal.ofReal_eq_ofReal_iff hBnn (integral_nonneg hg_nn)).mp h1

/-- Property `(R_+)` holds for `conterLaw`. -/
theorem hasRepPlus_conterLaw : HasRepPlus conterLaw :=
  hasRepPlus_of_forall_indicator conterLaw fun _ hB ↦ conterLaw_indicator_rep hB

/-- Theorem `\label{conter}` (`arXiv:2508.02416v2`, Section 2.2 & Section 2.6): there exists a
probability measure `π` on `ℝ × ℝ` such that `ν(D) = 0` (in particular condition `(D)` fails),
both marginals `μ` and `ν` are absolutely continuous with respect to Lebesgue measure, and
condition `(R_+)` holds. -/
theorem exists_measure_hasRepPlus_of_snd_diracSet_eq_zero :
    ∃ π : Measure (ℝ × ℝ), ∃ _ : IsProbabilityMeasure π,
      π.snd (diracSet π) = 0 ∧ ¬ HasDiracCond π ∧
        π.fst ≪ volume ∧ π.snd ≪ volume ∧ HasRepPlus π :=
  ⟨conterLaw, instIsProbabilityMeasureConterLaw,
    conterLaw_snd_diracSet_eq_zero, not_hasDiracCond_conterLaw,
    conterLaw_fst_absolutelyContinuous_volume, conterLaw_snd_absolutelyContinuous_volume,
    hasRepPlus_conterLaw⟩

end CounterexampleTheorem

end Papers.arxiv_2508_02416
