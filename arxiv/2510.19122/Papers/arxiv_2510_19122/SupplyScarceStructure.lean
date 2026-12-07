module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.PerformanceBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supply-Scarce (`|S| < |D|`) Structure of Remark 2 `[ECA-SP]_ε`

Structural properties of Remark 2's `ε`-shifted exponential cone reformulation `[ECA-SP]_ε` in
the supply-scarce regime `|S| < |D|` (`⌊γ⌋ = 0`) of Liu, Liu, and Qi (`arXiv:2510.19122v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unshifted infeasibility (`not_exists_isFeasibleASPEps_zero_of_card_lt`,
  `not_exists_isFeasibleECASP_of_card_lt`)**: `[ECA-SP]` with `ε = 0` is infeasible whenever
  `|S| < |D|`.
- **Saturation and single-edge structure (`sum_card_activeSupSet_eq_card_S_of_isOptimalASPShift`,
  `card_activeSupSet_le_one_of_isOptimalASPShift`)**: for `|S| < |D|` and `0 < ε ≤ pLo / θ`,
  every `[A-SP]_ε` optimal matrix assigns all `|S|` suppliers across `|S|` distinct demands (`≤ 1`
  supplier per demand).
- **Representative-injection and padding (`exists_isFeasibleRec_one_rep_pad_of_card_lt`)** and
  shifted objective bounds (`objAShift_ge_of_activeCard_eq`,
  `objAShift_le_of_card_le_one_activeCard_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory unitInterval

namespace Papers.arxiv_2510_19122

section SupplyScarceStructure

variable {D S : Type*}

/-- Unshifted `[A-SP]` (`ε = 0`) is infeasible whenever `|S| < |D|`. -/
theorem not_exists_isFeasibleASPEps_zero_of_card_lt [Fintype D] [Fintype S] {θ : ℕ}
    (hcard : Fintype.card S < Fintype.card D) (u p : D → S → ℝ) (τ : ℝ) :
    ¬ ∃ x : D → S → ℝ, IsFeasibleASPEps 0 θ u p x τ := by
  rintro ⟨x, hx_rec, hpos⟩
  have hnonempty : ∀ i : D, 1 ≤ (activeSupSet x i).card := fun i ↦ by
    rw [Nat.succ_le_iff, Finset.card_pos]
    by_contra hemp
    have hemp' : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hx0 : ∀ j : S, x i j = 0 := fun j ↦ (hx_rec.1 i j).resolve_right fun h1 ↦ by
      have hm : j ∈ activeSupSet x i := mem_activeSupSet_iff.mpr h1
      rw [hemp'] at hm
      exact Finset.notMem_empty j hm
    have hpi := hpos i
    simp [hx0] at hpi
  have hsum_ge : Fintype.card D ≤ ∑ i : D, (activeSupSet x i).card := by
    calc
      Fintype.card D = ∑ _i : D, 1 := by simp
      _ ≤ ∑ i : D, (activeSupSet x i).card := Finset.sum_le_sum fun i _ ↦ hnonempty i
  have hsum_le := sum_card_activeSupSet_le hx_rec
  omega

/-- Unshifted `[ECA-SP]` is infeasible whenever `|S| < |D|`. -/
theorem not_exists_isFeasibleECASP_of_card_lt [Fintype D] [Fintype S] {θ : ℕ}
    (hcard : Fintype.card S < Fintype.card D) (u p : D → S → ℝ) (τ : ℝ) :
    ¬ ∃ x : D → S → ℝ, ∃ Y Z : D → ℝ, IsFeasibleECASP τ θ u p x Y Z := by
  rintro ⟨x, Y, Z, hfeas⟩
  exact not_exists_isFeasibleASPEps_zero_of_card_lt hcard u p τ
    ⟨x, isFeasibleASPEps_zero_iff_exists_isFeasibleECASP.mpr ⟨Y, Z, hfeas⟩⟩

/-- Shifted per-demand objective value equals `τ * log ε` when demand `i` has no active
suppliers. -/
lemma valAShift_eq_tau_mul_log_eps_of_empty [Fintype S] (ε τ : ℝ) (u p : D → S → ℝ)
    {x : D → S → ℝ} {i : D} (hx : ∀ j, x i j = 0 ∨ x i j = 1) (hemp : activeSupSet x i = ∅) :
    valAShift ε τ u p x i = τ * Real.log ε := by
  have hx0 : ∀ j : S, x i j = 0 := fun j ↦ (hx j).resolve_right fun h1 ↦ by
    have hm : j ∈ activeSupSet x i := mem_activeSupSet_iff.mpr h1
    rw [hemp] at hm
    exact Finset.notMem_empty j hm
  rw [valAShift_def]
  simp [hx0]

private lemma sum_exp_mul_p_eq_activeSupSet [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) (i : D)
    (hx : ∀ j, x i j = 0 ∨ x i j = 1) :
    ∑ j : S, Real.exp (u i j / τ) * p i j * x i j =
      ∑ j ∈ activeSupSet x i, Real.exp (u i j / τ) * p i j := by
  classical
  have hzero : ∑ j ∈ Finset.univ \ activeSupSet x i,
      Real.exp (u i j / τ) * p i j * x i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not : j ∉ activeSupSet x i := (Finset.mem_sdiff.mp hj).2
    have hxj : x i j = 0 := (hx j).resolve_right fun h1 ↦ hj_not (mem_activeSupSet_iff.mpr h1)
    simp [hxj]
  rw [← Finset.sum_sdiff (Finset.subset_univ (activeSupSet x i)), hzero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_activeSupSet_iff.mp hj, mul_one]

/-- Every `[A-SP]_ε` optimal matrix uses all `|S|` supplies whenever `|S| ≤ θ * |D|`. -/
theorem sum_card_activeSupSet_eq_card_S_of_isOptimalASPShift [Fintype D] [Fintype S] {θ : ℕ}
    (hS : Fintype.card S ≤ θ * Fintype.card D) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    {u p : D → S → ℝ} (hp : ∀ i j, 0 < p i j)
    {xA : D → S → ℝ} (hxA : IsOptimalASPShift ε τ θ u p xA) :
    ∑ i : D, (activeSupSet xA i).card = Fintype.card S := by
  classical
  refine le_antisymm (sum_card_activeSupSet_le hxA.1) ?_
  by_contra hlt
  push Not at hlt
  have hex_i₀ : ∃ i₀ : D, (activeSupSet xA i₀).card < θ := by
    by_contra hge
    push Not at hge
    have hsum_ge : θ * Fintype.card D ≤ ∑ i : D, (activeSupSet xA i).card := by
      calc
        θ * Fintype.card D = ∑ _i : D, θ := by simp [Finset.sum_const, Nat.mul_comm]
        _ ≤ ∑ i : D, (activeSupSet xA i).card := Finset.sum_le_sum fun i _ ↦ hge i
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  obtain ⟨j₀, hj₀⟩ := exists_unused_supply_of_sum_card_lt hxA.1 hlt
  let x' : D → S → ℝ := fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else xA i j
  have hx'_rec : IsFeasibleRec θ x' :=
    addEdge_isFeasibleRec hxA.1 hi₀ hj₀ (by simp [x']) fun i j hij ↦ by simp [x', hij]
  have hsum_i₀ : ∑ j : S, Real.exp (u i₀ j / τ) * p i₀ j * x' i₀ j =
      (∑ j : S, Real.exp (u i₀ j / τ) * p i₀ j * xA i₀ j) +
        Real.exp (u i₀ j₀ / τ) * p i₀ j₀ := by
    have hterm : ∀ j : S, Real.exp (u i₀ j / τ) * p i₀ j * x' i₀ j =
        Real.exp (u i₀ j / τ) * p i₀ j * xA i₀ j +
          (if j = j₀ then Real.exp (u i₀ j₀ / τ) * p i₀ j₀ else 0) := fun j ↦ by
      dsimp only [x']
      by_cases hj : j = j₀
      · simp [hj, hj₀ i₀]
      · simp [hj]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hS_nn : ∀ i : D, 0 ≤ ∑ j : S, Real.exp (u i j / τ) * p i j * xA i j := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hp i j).le) (hxA.1.nonneg i j)
  have hobj_lt : objAShift ε τ u p xA < objAShift ε τ u p x' := by
    rw [objAShift_def, objAShift_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i = i₀
      · rw [hi, valAShift_def, valAShift_def, hsum_i₀]
        have hpos_i₀ : 0 < ∑ j : S, Real.exp (u i₀ j / τ) * p i₀ j * xA i₀ j + ε :=
          add_pos_of_nonneg_of_pos (hS_nn i₀) hε
        have hadd_pos : 0 < Real.exp (u i₀ j₀ / τ) * p i₀ j₀ :=
          mul_pos (Real.exp_pos _) (hp i₀ j₀)
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log hpos_i₀ (by linarith)) hτ.le
      · have hsum : ∑ j : S, Real.exp (u i j / τ) * p i j * x' i j =
            ∑ j : S, Real.exp (u i j / τ) * p i j * xA i j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [x', hi]
        rw [valAShift_def, valAShift_def, hsum]
    · rw [valAShift_def, valAShift_def, hsum_i₀]
      have hpos_i₀ : 0 < ∑ j : S, Real.exp (u i₀ j / τ) * p i₀ j * xA i₀ j + ε :=
        add_pos_of_nonneg_of_pos (hS_nn i₀) hε
      have hadd_pos : 0 < Real.exp (u i₀ j₀ / τ) * p i₀ j₀ :=
        mul_pos (Real.exp_pos _) (hp i₀ j₀)
      exact mul_lt_mul_of_pos_left (Real.log_lt_log hpos_i₀ (by linarith)) hτ
  linarith [hxA.2 x' hx'_rec]

/-- When `|S| < |D|`, `0 ≤ u`, `pLo ≤ p`, and `0 < ε ≤ pLo / θ`, every `[A-SP]_ε` optimal matrix
assigns at most one supplier to each demand and distributes all `|S|` suppliers across `|S|`
distinct demands. -/
theorem card_activeSupSet_le_one_of_isOptimalASPShift [Fintype D] [Fintype S] {θ : ℕ}
    (hθ : 1 ≤ θ) (hcard : Fintype.card S < Fintype.card D) {ε τ pLo : ℝ}
    (hε : 0 < ε) (hpLo : 0 < pLo) (hε_le : ε ≤ pLo / (θ : ℝ)) (hτ : 0 < τ)
    {u p : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j) (hp : ∀ i j, pLo ≤ p i j)
    {xA : D → S → ℝ} (hxA : IsOptimalASPShift ε τ θ u p xA) :
    (∀ i : D, (activeSupSet xA i).card ≤ 1) ∧
      (Finset.univ.filter fun i : D ↦ (activeSupSet xA i).Nonempty).card = Fintype.card S := by
  classical
  have hp_pos : ∀ i j, 0 < p i j := fun i j ↦ hpLo.trans_le (hp i j)
  have hS_le : Fintype.card S ≤ θ * Fintype.card D := by nlinarith
  have hsum_eq := sum_card_activeSupSet_eq_card_S_of_isOptimalASPShift hS_le hε hτ hp_pos hxA
  have hle_one : ∀ i : D, (activeSupSet xA i).card ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₁, hi₁⟩ := hnot
    have hex_i₀ : ∃ i₀ : D, (activeSupSet xA i₀).card = 0 := by
      by_contra hpos_all
      push Not at hpos_all
      have hge1 : ∀ i : D, 1 ≤ (activeSupSet xA i).card := fun i ↦ Nat.pos_of_ne_zero (hpos_all i)
      have hsum_ge : Fintype.card D ≤ ∑ i : D, (activeSupSet xA i).card := by
        calc
          Fintype.card D = ∑ _i : D, 1 := by simp
          _ ≤ ∑ i : D, (activeSupSet xA i).card := Finset.sum_le_sum fun i _ ↦ hge1 i
      omega
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    have hemp₀ : activeSupSet xA i₀ = ∅ := Finset.card_eq_zero.mp hi₀
    have hne10 : i₀ ≠ i₁ := fun h ↦ by rw [h] at hi₀; omega
    have hT₁_ne : (activeSupSet xA i₁).Nonempty := Finset.card_pos.mp (by omega)
    let w : S → ℝ := fun j ↦ Real.exp (u i₁ j / τ) * p i₁ j
    obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := (activeSupSet xA i₁).exists_max_image w hT₁_ne
    have her_ne : ((activeSupSet xA i₁).erase jstar).Nonempty := by
      have hcard_er : ((activeSupSet xA i₁).erase jstar).card =
          (activeSupSet xA i₁).card - 1 := Finset.card_erase_of_mem hjstar_mem
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j₁, hj₁_er⟩ := her_ne
    have hj₁_ne : j₁ ≠ jstar := (Finset.mem_erase.mp hj₁_er).1
    have hj₁_mem : j₁ ∈ activeSupSet xA i₁ := (Finset.mem_erase.mp hj₁_er).2
    have hxA_i₁j₁ : xA i₁ j₁ = 1 := mem_activeSupSet_iff.mp hj₁_mem
    let x' : D → S → ℝ := fun i j ↦
      if i = i₀ ∧ j = j₁ then 1 else if i = i₁ ∧ j = j₁ then 0 else xA i j
    have hx'_rec : IsFeasibleRec θ x' := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [x']; split_ifs <;> simp [hxA.1.1 i j]
      · by_cases hi : i = i₀
        · have hrow0 : ∀ j : S, x' i j = if j = j₁ then 1 else 0 := fun j ↦ by
            by_cases hj : j = j₁
            · simp [x', hi, hj]
            · have hxA0 : xA i₀ j = 0 := (hxA.1.1 i₀ j).resolve_right fun h1 ↦ by
                have hm := mem_activeSupSet_iff.mpr h1
                rw [hemp₀] at hm
                exact Finset.notMem_empty j hm
              simp [x', hi, hj, hxA0]
          simp_rw [hrow0]
          simpa using (by exact_mod_cast hθ : (1 : ℝ) ≤ (θ : ℝ))
        · by_cases hi' : i = i₁
          · have hle_row : ∑ j : S, x' i j ≤ ∑ j : S, xA i j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              dsimp only [x']
              split_ifs with h1 h2
              · exact False.elim (hi h1.1)
              · rw [h2.1, h2.2, hxA_i₁j₁]; exact zero_le_one
              · exact le_rfl
            exact hle_row.trans (hxA.1.2.1 i)
          · have hrow : ∑ j : S, x' i j = ∑ j : S, xA i j :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp only [x']
                split_ifs with h1 h2
                · exact False.elim (hi h1.1)
                · exact False.elim (hi' h2.1)
                · rfl
            rw [hrow]; exact hxA.1.2.1 i
      · by_cases hj : j = j₁
        · have hother0 : ∀ i : D, i ≠ i₀ → i ≠ i₁ → xA i j₁ = 0 := fun i _ hni1 ↦ by
            by_contra hnz
            have hi_eq1 : xA i j₁ = 1 := (hxA.1.1 i j₁).resolve_left hnz
            have hge2 : xA i j₁ + xA i₁ j₁ ≤ ∑ k : D, xA k j₁ := by
              have hsub : ({i, i₁} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
              calc
                xA i j₁ + xA i₁ j₁ = ∑ k ∈ ({i, i₁} : Finset D), xA k j₁ := by
                  rw [Finset.sum_pair hni1]
                _ ≤ ∑ k : D, xA k j₁ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hxA.1.nonneg k j₁
            have hcol := hxA.1.2.2 j₁
            linarith
          have hcol : ∑ i : D, x' i j₁ = 1 := by
            have hterm : ∀ i : D, x' i j₁ = if i = i₀ then 1 else 0 := fun i ↦ by
              dsimp only [x']
              by_cases hi : i = i₀
              · simp [hi]
              · by_cases hi' : i = i₁
                · simp [hi']
                · simp [hi, hi', hother0 i hi hi']
            simp_rw [hterm]
            simp
          rw [hj]; exact hcol.le
        · have hcol : ∑ i : D, x' i j = ∑ i : D, xA i j :=
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [x']
              split_ifs with h1 h2
              · exact False.elim (hj h1.2)
              · exact False.elim (hj h2.2)
              · rfl
          rw [hcol]; exact hxA.1.2.2 j
    have hact₀ : activeSupSet x' i₀ = {j₁} := by
      ext j
      simp only [mem_activeSupSet_iff, Finset.mem_singleton, x']
      by_cases hj : j = j₁
      · simp [hj]
      · simp only [hj, and_false, ↓reduceIte, iff_false]
        intro h1
        have hm := mem_activeSupSet_iff.mpr h1
        rw [hemp₀] at hm
        exact Finset.notMem_empty j hm
    have hact₁ : activeSupSet x' i₁ = (activeSupSet xA i₁).erase j₁ := by
      ext j
      simp only [mem_activeSupSet_iff, Finset.mem_erase, x']
      by_cases hj : j = j₁
      · simp [hj, hne10.symm]
      · simp [hj]
    let S₁ : ℝ := ∑ j ∈ activeSupSet xA i₁, w j
    let S₁' : ℝ := ∑ j ∈ activeSupSet x' i₁, w j
    have hS₁_pos : 0 < S₁ :=
      Finset.sum_pos (fun j _ ↦ mul_pos (Real.exp_pos _) (hp_pos i₁ j)) hT₁_ne
    have hS₁'_pos : 0 < S₁' := by
      have hjstar_mem' : jstar ∈ activeSupSet x' i₁ := by
        rw [hact₁]; exact Finset.mem_erase.mpr ⟨hj₁_ne.symm, hjstar_mem⟩
      exact (mul_pos (Real.exp_pos _) (hp_pos i₁ jstar)).trans_le
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Real.exp_nonneg _) (hp_pos i₁ j).le)
          hjstar_mem')
    have hS₁_le : S₁ ≤ (θ : ℝ) * S₁' := by
      have hjstar_mem' : jstar ∈ activeSupSet x' i₁ := by
        rw [hact₁]; exact Finset.mem_erase.mpr ⟨hj₁_ne.symm, hjstar_mem⟩
      have hw_le_S₁' : w jstar ≤ S₁' :=
        Finset.single_le_sum (f := w)
          (fun j _ ↦ mul_nonneg (Real.exp_nonneg _) (hp_pos i₁ j).le) hjstar_mem'
      calc
        S₁ ≤ ∑ _j ∈ activeSupSet xA i₁, w jstar :=
          Finset.sum_le_sum fun j hj ↦ hjstar_max j hj
        _ = ((activeSupSet xA i₁).card : ℝ) * w jstar := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (θ : ℝ) * w jstar :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_activeSupSet_le hxA.1 i₁)
            (mul_nonneg (Real.exp_nonneg _) (hp_pos i₁ jstar).le)
        _ ≤ (θ : ℝ) * S₁' := mul_le_mul_of_nonneg_left hw_le_S₁' (by positivity)
    have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
    have hθ_ge1 : (1 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ
    have hS₁_eps : S₁ + ε ≤ (θ : ℝ) * (S₁' + ε) := by nlinarith
    have hval₁_lb : valAShift ε τ u p xA i₁ ≤ τ * Real.log (θ : ℝ) + valAShift ε τ u p x' i₁ := by
      rw [valAShift_def, valAShift_def,
        sum_exp_mul_p_eq_activeSupSet τ u p xA i₁ (hxA.1.1 i₁),
        sum_exp_mul_p_eq_activeSupSet τ u p x' i₁ (hx'_rec.1 i₁)]
      change τ * Real.log (S₁ + ε) ≤ τ * Real.log (θ : ℝ) + τ * Real.log (S₁' + ε)
      have hlog : Real.log (S₁ + ε) ≤ Real.log (θ : ℝ) + Real.log (S₁' + ε) := by
        rw [← Real.log_mul hθ_pos.ne' (add_pos hS₁'_pos hε).ne']
        exact Real.log_le_log (add_pos hS₁_pos hε) hS₁_eps
      calc
        τ * Real.log (S₁ + ε) ≤ τ * (Real.log (θ : ℝ) + Real.log (S₁' + ε)) :=
          mul_le_mul_of_nonneg_left hlog hτ.le
        _ = τ * Real.log (θ : ℝ) + τ * Real.log (S₁' + ε) := by ring
    have hval₀_gt : valAShift ε τ u p xA i₀ + τ * Real.log (θ : ℝ) < valAShift ε τ u p x' i₀ := by
      rw [valAShift_eq_tau_mul_log_eps_of_empty ε τ u p (hxA.1.1 i₀) hemp₀,
        valAShift_def, sum_exp_mul_p_eq_activeSupSet τ u p x' i₀ (hx'_rec.1 i₀), hact₀,
        Finset.sum_singleton]
      have hexp1 : 1 ≤ Real.exp (u i₀ j₁ / τ) :=
        Real.one_le_exp (div_nonneg (hu i₀ j₁) hτ.le)
      have hterm_ge : pLo ≤ Real.exp (u i₀ j₁ / τ) * p i₀ j₁ := by
        calc
          pLo = 1 * pLo := (one_mul pLo).symm
          _ ≤ Real.exp (u i₀ j₁ / τ) * p i₀ j₁ :=
            mul_le_mul hexp1 (hp i₀ j₁) hpLo.le (Real.exp_nonneg _)
      have hθε_le : (θ : ℝ) * ε ≤ pLo := (le_div_iff₀' hθ_pos).mp hε_le
      have hstrict : (θ : ℝ) * ε < Real.exp (u i₀ j₁ / τ) * p i₀ j₁ + ε := by linarith
      have hlog : Real.log ε + Real.log (θ : ℝ) <
          Real.log (Real.exp (u i₀ j₁ / τ) * p i₀ j₁ + ε) := by
        rw [add_comm (Real.log ε), ← Real.log_mul hθ_pos.ne' hε.ne']
        exact Real.log_lt_log (mul_pos hθ_pos hε) hstrict
      calc
        τ * Real.log ε + τ * Real.log (θ : ℝ)
            = τ * (Real.log ε + Real.log (θ : ℝ)) := by ring
        _ < τ * Real.log (Real.exp (u i₀ j₁ / τ) * p i₀ j₁ + ε) :=
          mul_lt_mul_of_pos_left hlog hτ
    have hother : ∀ i : D, i ∉ ({i₀, i₁} : Finset D) →
        valAShift ε τ u p x' i = valAShift ε τ u p xA i := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hsum : ∑ j : S, Real.exp (u i j / τ) * p i j * x' i j =
          ∑ j : S, Real.exp (u i j / τ) * p i j * xA i j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [x', hi.1, hi.2]
      rw [valAShift_def, valAShift_def, hsum]
    have hobj_lt : objAShift ε τ u p xA < objAShift ε τ u p x' := by
      rw [objAShift_def, objAShift_def]
      let R : Finset D := Finset.univ \ {i₀, i₁}
      have hpair_sub : ({i₀, i₁} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hpair_sub, ← Finset.sum_sdiff hpair_sub]
      have hR_eq : ∑ i ∈ R, valAShift ε τ u p xA i = ∑ i ∈ R, valAShift ε τ u p x' i :=
        Finset.sum_congr rfl fun i hi ↦ (hother i (Finset.mem_sdiff.mp hi).2).symm
      rw [Finset.sum_pair hne10, Finset.sum_pair hne10]
      change ∑ i ∈ R, valAShift ε τ u p xA i + (valAShift ε τ u p xA i₀ + valAShift ε τ u p xA i₁) <
        ∑ i ∈ R, valAShift ε τ u p x' i + (valAShift ε τ u p x' i₀ + valAShift ε τ u p x' i₁)
      linarith
    linarith [hxA.2 x' hx'_rec]
  refine ⟨hle_one, ?_⟩
  let A : Finset D := Finset.univ.filter fun i : D ↦ (activeSupSet xA i).Nonempty
  have hsum_A : ∑ i : D, (activeSupSet xA i).card = A.card := by
    have hzero : ∑ i ∈ Finset.univ \ A, (activeSupSet xA i).card = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_not : i ∉ A := (Finset.mem_sdiff.mp hi).2
      have hemp : ¬ (activeSupSet xA i).Nonempty := by simpa [A] using hi_not
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hones : ∑ i ∈ A, (activeSupSet xA i).card = A.card := by
      calc
        ∑ i ∈ A, (activeSupSet xA i).card = ∑ _i ∈ A, 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hpos : 0 < (activeSupSet xA i).card :=
            Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
          exact le_antisymm (hle_one i) hpos
        _ = A.card := by simp
    rw [← Finset.sum_sdiff (Finset.subset_univ A), hzero, zero_add, hones]
  exact hsum_A.symm.trans hsum_eq

/-- Representative-injection and padding construction for `|S| < |D|`: given any feasible
`x : IsFeasibleRec θ x` (`1 ≤ θ`, `0 ≤ u`), produces `x_tilde : IsFeasibleRec 1 x_tilde` with
every row having at most `1` supplier, exactly `|S|` nonempty demand rows, and
`demandMaxRec u x i ≤ demandMaxRec u x_tilde i` for every `i`. -/
theorem exists_isFeasibleRec_one_rep_pad_of_card_lt [Fintype D] [Fintype S]
    (hcard : Fintype.card S < Fintype.card D) {θ : ℕ} (hθ : 1 ≤ θ)
    {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j) {x : D → S → ℝ} (hx : IsFeasibleRec θ x) :
    ∃ x_tilde : D → S → ℝ,
      IsFeasibleRec 1 x_tilde ∧
      IsFeasibleRec θ x_tilde ∧
      (∀ i : D, (activeSupSet x_tilde i).card ≤ 1) ∧
      (Finset.univ.filter fun i : D ↦ (activeSupSet x_tilde i).Nonempty).card = Fintype.card S ∧
      (∀ i : D, demandMaxRec u x i ≤ demandMaxRec u x_tilde i) := by
  classical
  by_cases hSe : Nonempty S
  swap
  · have hEmpty : IsEmpty S := not_nonempty_iff.mp hSe
    have hemp : ∀ x' : D → S → ℝ, ∀ i : D, activeSupSet x' i = ∅ := fun x' i ↦
      Finset.eq_empty_of_forall_notMem fun j _ ↦ hEmpty.elim j
    refine ⟨fun _ _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun j ↦ hEmpty.elim j⟩
    · exact ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun j ↦ hEmpty.elim j⟩
    · intro i; simp [hemp]
    · simp [hemp, Fintype.card_eq_zero]
    · intro i
      rw [demandMaxRec_eq_zero_of_empty (hx.1 i) (hemp x i),
        demandMaxRec_eq_zero_of_empty (fun _ ↦ Or.inl rfl) (hemp _ i)]
  obtain ⟨j₀⟩ := hSe
  let D₁ : Finset D := Finset.univ.filter (fun i ↦ (activeSupSet x i).Nonempty)
  have hrep_ex : ∀ i : D, ∃ j : S, i ∈ D₁ →
      j ∈ activeSupSet x i ∧ u i j = demandMaxRec u x i := by
    intro i
    by_cases hi : i ∈ D₁
    · have hne : (activeSupSet x i).Nonempty := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj, hju⟩ := exists_max_activeSupSet_of_nonneg (hx.1 i) hne (fun j _ ↦ hu i j)
      exact ⟨j, fun _ ↦ ⟨hj, hju⟩⟩
    · exact ⟨j₀, fun hmem ↦ False.elim (hi hmem)⟩
  choose rep hrep using hrep_ex
  have hrep_inj : Set.InjOn rep (D₁ : Set D) := by
    intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    have hdisj := activeSupSet_disjoint hx hne
    have hm₁ := (hrep i₁ hi₁).1
    have hm₂ := (hrep i₂ hi₂).1
    rw [heq] at hm₁
    exact Finset.disjoint_left.mp hdisj hm₁ hm₂
  let usedS : Finset S := D₁.image rep
  have hused_card : usedS.card = D₁.card := Finset.card_image_of_injOn hrep_inj
  let D₀ : Finset D := Finset.univ \ D₁
  let S₀ : Finset S := Finset.univ \ usedS
  have hD_split : D₁.card + D₀.card = Fintype.card D := by
    simpa [D₀, Finset.card_univ, Nat.add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D₁)
  have hS_split : usedS.card + S₀.card = Fintype.card S := by
    simpa [S₀, Finset.card_univ, Nat.add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedS)
  have hS₀_le : S₀.card ≤ D₀.card := by omega
  let eD₀ : Fin D₀.card ≃ D₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe D₀)).symm
  let eS₀ : S₀ ≃ Fin S₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₀)
  let pad : S₀ → D := fun j ↦ (eD₀ (Fin.castLE hS₀_le (eS₀ j))).1
  have hpad_inj : Function.Injective pad := fun j₁ j₂ heq ↦
    eS₀.injective (Fin.castLE_injective hS₀_le (eD₀.injective (Subtype.ext heq)))
  have hpad_not_mem : ∀ j : S₀, pad j ∉ D₁ := fun j ↦
    (Finset.mem_sdiff.mp (eD₀ (Fin.castLE hS₀_le (eS₀ j))).2).2
  let x_tilde : D → S → ℝ := fun i j ↦
    if hi : i ∈ D₁ then (if j = rep i then 1 else 0)
    else if hj : j ∈ S₀ then (if pad ⟨j, hj⟩ = i then 1 else 0)
    else 0
  have hrow_D₁ : ∀ i : D, i ∈ D₁ → activeSupSet x_tilde i = {rep i} := fun i hi ↦ by
    ext j
    simp [mem_activeSupSet_iff, x_tilde, hi]
  have hrow_pad : ∀ k : S₀, activeSupSet x_tilde (pad k) = {k.1} := fun k ↦ by
    ext j
    simp only [mem_activeSupSet_iff, Finset.mem_singleton, x_tilde, hpad_not_mem k, ↓reduceDIte]
    by_cases hj : j ∈ S₀
    · simp only [hj, ↓reduceDIte]
      constructor
      · intro h1
        have hpad_eq : pad ⟨j, hj⟩ = pad k := by
          by_contra hne
          simp [hne] at h1
        exact congrArg Subtype.val (hpad_inj hpad_eq)
      · intro hjk
        subst hjk
        simp
    · simpa [hj] using fun (heq : j = k.1) ↦ hj (heq ▸ k.2)
  have hrow_unpad : ∀ i : D, i ∉ D₁ → (∀ k : S₀, pad k ≠ i) →
      activeSupSet x_tilde i = ∅ := fun i hi hnopad ↦ by
    ext j
    simp only [mem_activeSupSet_iff, Finset.notMem_empty, iff_false, x_tilde, hi, ↓reduceDIte]
    by_cases hj : j ∈ S₀
    · simp [hj, hnopad ⟨j, hj⟩]
    · simp [hj]
  have hx1 : IsFeasibleRec 1 x_tilde := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [x_tilde]
      split_ifs <;> simp
    · have hsum_le : ∑ j : S, x_tilde i j ≤ 1 := by
        by_cases hi : i ∈ D₁
        · have hterm : ∀ j : S, x_tilde i j = if j = rep i then 1 else 0 := fun j ↦ by
            simp [x_tilde, hi]
          simp [hterm]
        · by_cases hex : ∃ k : S₀, pad k = i
          · obtain ⟨k, rfl⟩ := hex
            have hterm : ∀ j : S, x_tilde (pad k) j = if j = k.1 then 1 else 0 := fun j ↦ by
              by_cases hj : j = k.1
              · simp [x_tilde, hpad_not_mem k, hj, k.2]
              · have hne : ∀ hjS : j ∈ S₀, pad ⟨j, hjS⟩ ≠ pad k := fun hjS heq ↦
                  hj (congrArg Subtype.val (hpad_inj heq))
                by_cases hjS : j ∈ S₀
                · simp [x_tilde, hpad_not_mem k, hj, hjS, hne hjS]
                · simp [x_tilde, hpad_not_mem k, hj, hjS]
            simp [hterm]
          · push Not at hex
            have hterm : ∀ j : S, x_tilde i j = 0 := fun j ↦ by
              by_cases hj : j ∈ S₀
              · simp [x_tilde, hi, hj, hex ⟨j, hj⟩]
              · simp [x_tilde, hi, hj]
            simp [hterm]
      simpa using hsum_le
    · by_cases hj : j ∈ usedS
      · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.mem_image.mp hj
        have hterm : ∀ i : D, x_tilde i j = if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · simp [x_tilde, hi, hi₀_mem, hi₀_eq]
          · by_cases h1 : i ∈ D₁
            · have h2 : j ≠ rep i := fun heq ↦
                hi (hrep_inj h1 hi₀_mem (heq.symm.trans hi₀_eq.symm))
              simp [x_tilde, hi, h1, h2]
            · have h2 : j ∉ S₀ := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hj
              simp [x_tilde, hi, h1, h2]
        simp [hterm]
      · have hjS₀ : j ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        have hterm : ∀ i : D, x_tilde i j = if i = pad ⟨j, hjS₀⟩ then 1 else 0 := fun i ↦ by
          by_cases hi : i ∈ D₁
          · have hne_rep : j ≠ rep i := fun heq ↦ hj (heq ▸ Finset.mem_image_of_mem rep hi)
            have hne_i : i ≠ pad ⟨j, hjS₀⟩ := fun heq ↦
              hpad_not_mem ⟨j, hjS₀⟩ (heq ▸ hi)
            simp [x_tilde, hi, hne_rep, hne_i]
          · simp [x_tilde, hi, hjS₀, eq_comm]
        simp [hterm]
  have hxθ : IsFeasibleRec θ x_tilde :=
    ⟨hx1.1, fun i ↦ (hx1.2.1 i).trans (by exact_mod_cast hθ), hx1.2.2⟩
  have hact_le1 : ∀ i : D, (activeSupSet x_tilde i).card ≤ 1 :=
    fun i ↦ card_activeSupSet_le hx1 i
  have hA_eq : (Finset.univ.filter fun i : D ↦ (activeSupSet x_tilde i).Nonempty) =
      D₁ ∪ Finset.univ.image pad := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hne
      by_cases hi : i ∈ D₁
      · exact Or.inl hi
      · right
        by_contra hnopad
        push Not at hnopad
        have hemp := hrow_unpad i hi hnopad
        rw [hemp] at hne
        exact hne.ne_empty rfl
    · rintro (hi | ⟨k, _, rfl⟩)
      · rw [hrow_D₁ i hi]; exact Finset.singleton_nonempty _
      · rw [hrow_pad k]; exact Finset.singleton_nonempty _
  have hA_card : (Finset.univ.filter fun i : D ↦ (activeSupSet x_tilde i).Nonempty).card =
      Fintype.card S := by
    rw [hA_eq, Finset.card_union_of_disjoint]
    · have himg : (Finset.univ.image pad).card = S₀.card := by
        rw [Finset.card_image_of_injective _ hpad_inj]
        exact Fintype.card_coe S₀
      rw [himg, ← hused_card, hS_split]
    · rw [Finset.disjoint_right]
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact hpad_not_mem k
  refine ⟨x_tilde, hx1, hxθ, hact_le1, hA_card, fun i ↦ ?_⟩
  by_cases hi : i ∈ D₁
  · have hxj : x_tilde i (rep i) = 1 := by simp [x_tilde, hi]
    have hle := le_demandMaxRec u x_tilde i (rep i)
    rw [hxj, mul_one, (hrep i hi).2] at hle
    exact hle
  · have hemp : activeSupSet x i = ∅ := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    rw [demandMaxRec_eq_zero_of_empty (hx.1 i) hemp]
    exact demandMaxRec_nonneg u x_tilde i

/-- Lower bound on `objAShift ε` for any matrix `x` having `|S|` active demand rows and `0 ≤ u`,
`0 < pLo ≤ p`. -/
theorem objAShift_ge_of_activeCard_eq [Fintype D] [Fintype S] {ε τ pLo : ℝ} (hε : 0 < ε)
    (hτ : 0 < τ) (hpLo : 0 < pLo) {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j)
    {p : D → S → unitInterval} (hp : ∀ i j, pLo ≤ (p i j : ℝ)) {x : D → S → ℝ}
    (hx_bin : ∀ i j, x i j = 0 ∨ x i j = 1)
    (hA_card : (Finset.univ.filter fun i : D ↦ (activeSupSet x i).Nonempty).card =
      Fintype.card S) :
    (Fintype.card S : ℝ) * (τ * Real.log pLo) + ∑ i : D, demandMaxRec u x i +
        ((Fintype.card D - Fintype.card S : ℕ) : ℝ) * (τ * Real.log ε) ≤
      objAShift ε τ u (fun i j ↦ (p i j : ℝ)) x := by
  classical
  let A : Finset D := Finset.univ.filter fun i : D ↦ (activeSupSet x i).Nonempty
  have hA : A.card = Fintype.card S := hA_card
  have hcomp_card : (Finset.univ \ A).card = Fintype.card D - Fintype.card S := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [Finset.card_univ, hA] at h
    omega
  have hcomp_val : ∑ i ∈ Finset.univ \ A,
      valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i =
        ((Fintype.card D - Fintype.card S : ℕ) : ℝ) * (τ * Real.log ε) := by
    have hterm : ∀ i ∈ Finset.univ \ A,
        valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i = τ * Real.log ε := fun i hi ↦ by
      have hemp : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp
        (by simpa [A] using (Finset.mem_sdiff.mp hi).2)
      exact valAShift_eq_tau_mul_log_eps_of_empty ε τ _ _ (hx_bin i) hemp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcomp_card]
  have hcomp_U : ∑ i ∈ Finset.univ \ A, demandMaxRec u x i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hemp : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (by simpa [A] using (Finset.mem_sdiff.mp hi).2)
    exact demandMaxRec_eq_zero_of_empty (hx_bin i) hemp
  have hact_val : (Fintype.card S : ℝ) * (τ * Real.log pLo) +
      ∑ i ∈ A, demandMaxRec u x i ≤
      ∑ i ∈ A, valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i := by
    calc
      (Fintype.card S : ℝ) * (τ * Real.log pLo) + ∑ i ∈ A, demandMaxRec u x i
          = ∑ i ∈ A, (τ * Real.log pLo + demandMaxRec u x i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hA]
      _ ≤ ∑ i ∈ A, valA τ u (fun k l ↦ (p k l : ℝ)) x i :=
            Finset.sum_le_sum fun i hi ↦
              tau_log_add_demandMaxRec_le_valA hτ hpLo (Finset.mem_filter.mp hi).2
                (fun j _ ↦ hu i j) (hx_bin i) fun j _ ↦ hp i j
      _ ≤ ∑ i ∈ A, valAShift ε τ u (fun k l ↦ (p k l : ℝ)) x i :=
            Finset.sum_le_sum fun i hi ↦
              valA_le_valAShift hε.le hτ (Finset.mem_filter.mp hi).2 (hx_bin i)
                fun j _ ↦ hpLo.trans_le (hp i j)
  have hU_split : ∑ i : D, demandMaxRec u x i = ∑ i ∈ A, demandMaxRec u x i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A), hcomp_U, zero_add]
  rw [objAShift_def,
    ← Finset.sum_sdiff (Finset.subset_univ A) (f := valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x),
    hcomp_val, hU_split]
  linarith

/-- Upper bound on `objAShift ε` for any matrix `x` with `≤ 1` supplier per demand, `|S|` active
demand rows, `0 ≤ u`, and `0 < pLo ≤ p ≤ pHi`. -/
theorem objAShift_le_of_card_le_one_activeCard_eq [Fintype D] [Fintype S] {ε τ pLo pHi : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hpLo : 0 < pLo) (hpHi : 0 < pHi) {u : D → S → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) {p : D → S → unitInterval}
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi) {x : D → S → ℝ}
    (hx_bin : ∀ i j, x i j = 0 ∨ x i j = 1) (hx_le1 : ∀ i : D, (activeSupSet x i).card ≤ 1)
    (hA_card : (Finset.univ.filter fun i : D ↦ (activeSupSet x i).Nonempty).card =
      Fintype.card S) :
    objAShift ε τ u (fun i j ↦ (p i j : ℝ)) x ≤
      (Fintype.card S : ℝ) * (τ * Real.log pHi + τ * Real.log (1 + ε / pLo)) +
        ∑ i : D, demandMaxRec u x i +
        ((Fintype.card D - Fintype.card S : ℕ) : ℝ) * (τ * Real.log ε) := by
  classical
  let A : Finset D := Finset.univ.filter fun i : D ↦ (activeSupSet x i).Nonempty
  have hA : A.card = Fintype.card S := hA_card
  have hcomp_card : (Finset.univ \ A).card = Fintype.card D - Fintype.card S := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [Finset.card_univ, hA] at h
    omega
  have hcomp_val : ∑ i ∈ Finset.univ \ A,
      valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i =
        ((Fintype.card D - Fintype.card S : ℕ) : ℝ) * (τ * Real.log ε) := by
    have hterm : ∀ i ∈ Finset.univ \ A,
        valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i = τ * Real.log ε := fun i hi ↦ by
      have hemp : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp
        (by simpa [A] using (Finset.mem_sdiff.mp hi).2)
      exact valAShift_eq_tau_mul_log_eps_of_empty ε τ _ _ (hx_bin i) hemp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcomp_card]
  have hcomp_U : ∑ i ∈ Finset.univ \ A, demandMaxRec u x i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hemp : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (by simpa [A] using (Finset.mem_sdiff.mp hi).2)
    exact demandMaxRec_eq_zero_of_empty (hx_bin i) hemp
  have hact_val : ∑ i ∈ A, valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i ≤
      (Fintype.card S : ℝ) * (τ * Real.log pHi + τ * Real.log (1 + ε / pLo)) +
        ∑ i ∈ A, demandMaxRec u x i := by
    calc
      ∑ i ∈ A, valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x i
          ≤ ∑ i ∈ A, (valA τ u (fun i j ↦ (p i j : ℝ)) x i +
              τ * Real.log (1 + ε / pLo)) :=
            Finset.sum_le_sum fun i hi ↦
              valAShift_le_valA_add hε.le hτ hpLo (Finset.mem_filter.mp hi).2 (hx_bin i)
                (fun j _ ↦ hu i j) fun j _ ↦ (hp i j).1
      _ ≤ ∑ i ∈ A, ((τ * Real.log pHi + demandMaxRec u x i + τ * Real.log ((1 : ℕ) : ℝ)) +
              τ * Real.log (1 + ε / pLo)) :=
            Finset.sum_le_sum fun i hi ↦ add_le_add
              (valA_le_tau_log_add_demandMaxRec_add_tau_log_theta hτ hpHi
                (Finset.mem_filter.mp hi).2 (hx_le1 i) (fun j _ ↦ hu i j) (hx_bin i)
                fun j _ ↦ ⟨hpLo.trans_le (hp i j).1, (hp i j).2⟩) le_rfl
      _ = (Fintype.card S : ℝ) * (τ * Real.log pHi + τ * Real.log (1 + ε / pLo)) +
            ∑ i ∈ A, demandMaxRec u x i := by
            simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul, hA]
            ring
  have hU_split : ∑ i : D, demandMaxRec u x i = ∑ i ∈ A, demandMaxRec u x i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A), hcomp_U, zero_add]
  rw [objAShift_def,
    ← Finset.sum_sdiff (Finset.subset_univ A) (f := valAShift ε τ u (fun i j ↦ (p i j : ℝ)) x),
    hcomp_val, hU_split]
  linarith

end SupplyScarceStructure

end Papers.arxiv_2510_19122
