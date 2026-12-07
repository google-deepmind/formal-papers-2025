module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.ClassicalAchievability
public import Papers.arxiv_2501_10152.ClassicalConverse
public import Papers.arxiv_2501_10152.SICMechanism

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact Classical PUTs and Small-`ε` Asymptotic Quantum Advantage

Exact characterization of the classical symmetric (at `η = 1`) and asymmetric (for all `η ∈ (0, 1]`)
privacy-utility trade-offs (PUTs), small-`ε` quadratic asymptotic expansions of both classical PUTs
and the proposed SIC-based quantum mechanism `Q^*`, and strict asymptotic utility advantage ratios
for `3 ≤ v ≤ 9` (symmetric) and `v ∈ {4, 9}` (asymmetric), corresponding to Section VI
(`Proposition 4`) and Section VII (`Corollary 1`) of Nam, Park, Lee, and Bae (`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.classicalSymmPUT_one_eq_upperBound`,
  `Papers.arxiv_2501_10152.classicalAsymmPUT_eq_formula`: exact characterization of `S^1_C(v, ε)`
  and `A^η_C(v, ε)`.
- `Papers.arxiv_2501_10152.asymptoticsApprox_classicalSymmPUT_one`,
  `Papers.arxiv_2501_10152.asymptoticsApprox_classicalAsymmPUT_one`,
  `Papers.arxiv_2501_10152.asymptoticsApprox_quantumSymmUtility_proposedQLDPMech_one`,
  `Papers.arxiv_2501_10152.asymptoticsApprox_quantumAsymmUtility_proposedQLDPMech_one`:
  small-`ε` quadratic asymptotic equivalents of classical and quantum utilities at `η = 1`.
- `Papers.arxiv_2501_10152.tendsto_quantumSymmUtility_proposedQLDPMech_div_classicalPUT_one`,
  `Papers.arxiv_2501_10152.tendsto_quantumAsymmUtility_proposedQLDPMech_div_classicalPUT_one`,
  `Papers.arxiv_2501_10152.corollary_one_symm`,
  `Papers.arxiv_2501_10152.corollary_one_asymm`:
  small-`ε` utility ratios and strict quantum advantage bounds for `3 ≤ v ≤ 9` and `v ∈ {4, 9}`.

## Source correspondence

- `draft.tex`, Section `\label{sec:CPUT}`
  and Section `\label{sec:Q_adv_pf}` (Corollary 1) (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

/-! ### Section 1: Exact Classical PUT Equalities -/

section ClassicalPUTExact

/-- Exact characterization of the classical symmetric PUT at `η = 1`:
`S^1_C(v, ε) = \overline{S^1_C}(v, ε)` for all `v ≥ 2` and `ε > 0`. -/
theorem classicalSymmPUT_one_eq_upperBound {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    classicalSymmPUT v 1 ε = classicalSymmUpperBound v 1 ε :=
  le_antisymm (classicalSymmPUT_le_upperBound hv zero_lt_one le_rfl hε)
    (classicalSymmUpperBound_le_PUT_one hv hε)

/-- Exact characterization of the classical asymmetric PUT:
`A^η_C(v, ε) = max_{k ∈ [0:v]} F(v, k, η, ε) / (v f(v, k, ε))` for all `v ≥ 2`, `η ∈ (0, 1]`,
and `ε > 0`. -/
theorem classicalAsymmPUT_eq_formula {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) :
    classicalAsymmPUT v η ε = classicalAsymmFormula v η ε :=
  le_antisymm (classicalAsymmPUT_le_formula hv hη0 hη1 hε)
    (classicalAsymmFormula_le_PUT hv hη0 hη1 hε)

end ClassicalPUTExact

/-! ### Section 2: Elementary Analytic Helpers and Small-`ε` Asymptotics -/

section Asymptotics

/-- Normalized symmetric objective term `K_S(k) = k (v - k) / (k e^ε + v - k)`. -/
def ksTerm (v k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * ((v : ℝ) - k) / ((k : ℝ) * Real.exp ε + ((v : ℝ) - k))

/-- Definitional unfolding of `ksTerm`. -/
theorem ksTerm_def (v k : ℕ) (ε : ℝ) :
    ksTerm v k ε = (k : ℝ) * ((v : ℝ) - k) / ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) := rfl

/-- Nonnegativity of `ksTerm v k ε` for `k ≤ v`. -/
theorem ksTerm_nonneg {v k : ℕ} (hk : k ≤ v) (ε : ℝ) : 0 ≤ ksTerm v k ε := by
  by_cases hk0 : k = 0
  · subst hk0; simp [ksTerm_def]
  · rw [ksTerm_def]
    have hk_le : (k : ℝ) ≤ v := by exact_mod_cast hk
    have hden : 0 < (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
      rcases hk.eq_or_lt with rfl | hlt
      · simp only [sub_self, add_zero]
        exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (Real.exp_pos ε)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) (Real.exp_pos ε).le)
          (sub_pos.mpr (by exact_mod_cast hlt))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk_le)) hden.le

private lemma ksTerm_pos {v k : ℕ} (hk0 : 0 < k) (hkv : k < v) (ε : ℝ) :
    0 < ksTerm v k ε := by
  rw [ksTerm_def]
  have hden : 0 < (k : ℝ) * Real.exp ε + ((v : ℝ) - k) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) (Real.exp_pos ε).le)
      (sub_pos.mpr (by exact_mod_cast hkv))
  exact div_pos (mul_pos (Nat.cast_pos.mpr hk0) (sub_pos.mpr (by exact_mod_cast hkv))) hden

/-- Reformulation of `classicalSymmUpperBound` in terms of `ksTerm`. -/
theorem classicalSymmUpperBound_eq_ksTerm {v : ℕ} (hv : 2 ≤ v) (η ε : ℝ) :
    classicalSymmUpperBound v η ε =
      -Real.log (1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
        ((v : ℝ) * ((v : ℝ) - 1))) *
        ((Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
          fun k ↦ ksTerm v k ε)) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  let hs : (Finset.range (v + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
  have hterm : ∀ k : ℕ, ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε =
      (v : ℝ) * ksTerm v k ε := fun k ↦ by
    rw [cputDenom_def, ksTerm_def, div_div_eq_mul_div]; ring
  have hsup : (Finset.range (v + 1)).sup' hs
      (fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε) =
      (v : ℝ) * (Finset.range (v + 1)).sup' hs (fun k ↦ ksTerm v k ε) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hs _ fun k hk ↦ ?_
      rw [hterm k]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ksTerm v j ε) hk) hv_pos.le
    · rw [← le_div_iff₀' hv_pos]
      refine Finset.sup'_le hs _ fun k hk ↦ ?_
      rw [le_div_iff₀' hv_pos, ← hterm k]
      exact Finset.le_sup' (fun j : ℕ ↦ ((j : ℝ) * ((v : ℝ) - j)) / cputDenom v j ε) hk
  rw [classicalSymmUpperBound_def]
  change -Real.log (1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
    ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) *
    (Finset.range (v + 1)).sup' hs (fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε)) = _
  rw [hsup]
  congr 2
  field_simp [hv_ne, hv1_ne]

private lemma ksTerm_le_half {v k : ℕ} (hv : 2 ≤ v) (hk : k ≤ v) {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : Real.exp ε - 1 ≤ 1 / (v : ℝ)) :
    ksTerm v k ε ≤ ksTerm v (v / 2) ε := by
  set m := v / 2
  set u := Real.exp ε - 1
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)
  have hm_le : m ≤ v := Nat.div_le_self v 2
  have hden_k : 0 < (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
    have hk_le : (k : ℝ) ≤ v := by exact_mod_cast hk
    have heq : (k : ℝ) * Real.exp ε + ((v : ℝ) - k) = (v : ℝ) + (k : ℝ) * u := by
      dsimp only [u]; ring
    rw [heq]; positivity
  have hden_m : 0 < (m : ℝ) * Real.exp ε + ((v : ℝ) - m) := by
    have heq : (m : ℝ) * Real.exp ε + ((v : ℝ) - m) = (v : ℝ) + (m : ℝ) * u := by
      dsimp only [u]; ring
    rw [heq]; positivity
  rw [ksTerm_def, ksTerm_def, div_le_div_iff₀ hden_k hden_m]
  have hident : (m : ℝ) * ((v : ℝ) - m) * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) -
      (k : ℝ) * ((v : ℝ) - k) * ((m : ℝ) * Real.exp ε + ((v : ℝ) - m)) =
      ((k : ℝ) - m) * ((v : ℝ) * ((k : ℝ) + m - v) + u * m * k) := by
    dsimp only [u]; ring
  have huk_le : u * (k : ℝ) ≤ 1 := by
    have hk_le : (k : ℝ) ≤ v := by exact_mod_cast hk
    calc u * (k : ℝ) ≤ (1 / (v : ℝ)) * (v : ℝ) :=
          mul_le_mul hε_hi hk_le (Nat.cast_nonneg k) (by positivity)
      _ = 1 := one_div_mul_cancel hv_pos.ne'
  have hnum_nn : 0 ≤ ((k : ℝ) - m) * ((v : ℝ) * ((k : ℝ) + m - v) + u * m * k) := by
    rcases Nat.even_or_odd v with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm_eq : m = r := by dsimp only [m]; omega
      have hv_cast : (v : ℝ) = 2 * (m : ℝ) := by
        have : v = 2 * m := by omega
        exact_mod_cast this
      have hm_pos : (1 : ℝ) ≤ m := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      have hfac : (v : ℝ) * ((k : ℝ) + m - v) + u * m * k =
          (m : ℝ) * (2 * ((k : ℝ) - m) + u * k) := by
        rw [hv_cast]; ring
      rw [hfac]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · have hkm : (k : ℝ) - m ≤ -1 := by
          have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          linarith
        have h2 : 2 * ((k : ℝ) - m) + u * k ≤ -1 := by linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith))
      · simp
      · have hkm : 1 ≤ (k : ℝ) - m := by
          have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hgt
          linarith
        have h2 : 0 ≤ 2 * ((k : ℝ) - m) + u * k := by positivity
        exact mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg m) h2)
    · have hm_eq : m = r := by dsimp only [m]; omega
      have hv_cast : (v : ℝ) = 2 * (m : ℝ) + 1 := by
        have : v = 2 * m + 1 := by omega
        exact_mod_cast this
      have hm_pos : (1 : ℝ) ≤ m := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      have hfac : (v : ℝ) * ((k : ℝ) + m - v) + u * m * k =
          (2 * (m : ℝ) + 1) * ((k : ℝ) - m - 1) + u * m * k := by
        rw [hv_cast]; ring
      rw [hfac]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · have hkm : (k : ℝ) - m ≤ -1 := by
          have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          linarith
        have humk : u * (m : ℝ) * k ≤ m := by
          calc u * (m : ℝ) * k = (m : ℝ) * (u * k) := by ring
            _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left huk_le (Nat.cast_nonneg m)
            _ = m := mul_one _
        have h2 : (2 * (m : ℝ) + 1) * ((k : ℝ) - m - 1) + u * m * k ≤ -3 * m - 2 := by
          nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · simp
      · have hkm : 1 ≤ (k : ℝ) - m := by
          have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hgt
          linarith
        have h2 : 0 ≤ (2 * (m : ℝ) + 1) * ((k : ℝ) - m - 1) + u * m * k := by positivity
        exact mul_nonneg (by linarith) h2
  linarith

private lemma sup'_ksTerm_eq_half {v : ℕ} (hv : 2 ≤ v) {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : Real.exp ε - 1 ≤ 1 / (v : ℝ)) :
    (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
      (fun k ↦ ksTerm v k ε) = ksTerm v (v / 2) ε := by
  let hs : (Finset.range (v + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
  have hm_mem : v / 2 ∈ Finset.range (v + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self v 2))
  refine le_antisymm ?_ (Finset.le_sup' (fun k ↦ ksTerm v k ε) hm_mem)
  exact Finset.sup'_le hs _ fun k hk ↦
    ksTerm_le_half hv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hε0 hε_hi

private lemma neg_log_one_sub_sandwiches {x : ℝ} (hx1 : x < 1) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1x_pos], ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  rw [Real.log_inv] at h
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
  linarith

private lemma tendsto_exp_sub_one_div_id :
    Tendsto (fun ε : ℝ ↦ (Real.exp ε - 1) / ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1))
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 1) := by
    simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hsub : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [mem_compl_iff, mem_singleton_iff]; exact hε.ne'
  refine (hexp.comp hsub).congr fun ε ↦ ?_
  dsimp only [Function.comp_def]
  rw [div_eq_inv_mul]

private lemma tendsto_exp_half_sub_one_div_id :
    Tendsto (fun ε : ℝ ↦ (Real.exp (ε / 2) - 1) / ε) (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) := by
  have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    have hc : Continuous (fun ε : ℝ ↦ ε / 2) := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact half_pos hε
  have hprod := (tendsto_exp_sub_one_div_id.comp hhalf).const_mul (1 / 2 : ℝ)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Function.comp_def]
  field_simp [hε.ne']

/-- Small-`ε` asymptotic equivalence of the classical symmetric PUT at `η = 1`:
`S^1_C(v, ε) ≈ (v / (16(v - 1))) ε^2` for even `v` and `((v + 1) / (16v)) ε^2` for odd `v`. -/
theorem asymptoticsApprox_classicalSymmPUT_one {v : ℕ} (hv : 2 ≤ v) :
    AsymptoticsApprox (fun ε ↦ classicalSymmPUT v 1 ε)
      (fun ε ↦
        (if Even v then (v : ℝ) / (16 * ((v : ℝ) - 1)) else ((v : ℝ) + 1) / (16 * v)) * ε ^ 2) := by
  rw [asymptoticsApprox_iff]
  set m := v / 2
  set C : ℝ := if Even v then (v : ℝ) / (16 * ((v : ℝ) - 1)) else ((v : ℝ) + 1) / (16 * v)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hm_pos : 0 < m := Nat.div_pos hv two_pos
  have hm_lt : m < v := Nat.div_lt_self (by omega) one_lt_two
  have hC_pos : 0 < C := by
    dsimp only [C]; split_ifs <;> positivity
  have hC_eq : C = (m : ℝ) * ((v : ℝ) - m) / (4 * (v : ℝ) * ((v : ℝ) - 1)) := by
    dsimp only [C]
    split_ifs with hev
    · obtain ⟨r, hr⟩ := hev
      have hm_eq : m = r := by dsimp only [m]; omega
      have hv_cast : (v : ℝ) = 2 * (m : ℝ) := by
        have : v = 2 * m := by omega
        exact_mod_cast this
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
      rw [hv_cast]
      field_simp [hm_ne, show 2 * (m : ℝ) - 1 ≠ 0 by linarith]
      ring
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
      have hm_eq : m = r := by dsimp only [m]; omega
      have hv_cast : (v : ℝ) = 2 * (m : ℝ) + 1 := by
        have : v = 2 * m + 1 := by omega
        exact_mod_cast this
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
      rw [hv_cast]
      field_simp [hm_ne, show 2 * (m : ℝ) + 1 ≠ 0 by linarith]
      ring
  let δ : ℝ → ℝ := fun ε ↦
    ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) * ksTerm v m ε
  have hδ_tend : Tendsto δ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.exp (ε / 2) - 1) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (ε / 2) - 1) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun ε : ℝ ↦ (m : ℝ) * Real.exp ε + ((v : ℝ) - m))
        (nhdsWithin 0 (Ioi 0)) (nhds (v : ℝ)) := by
      have hc : Continuous (fun ε : ℝ ↦ (m : ℝ) * Real.exp ε + ((v : ℝ) - m)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hks : Tendsto (fun ε : ℝ ↦ ksTerm v m ε) (nhdsWithin 0 (Ioi 0))
        (nhds ((m : ℝ) * ((v : ℝ) - m) / v)) := by
      simpa [ksTerm_def, div_eq_mul_inv] using tendsto_const_nhds.mul (hden.inv₀ hv_pos.ne')
    have hzero : Tendsto (fun ε : ℝ ↦ ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) *
        ksTerm v m ε) (nhdsWithin 0 (Ioi 0))
        (nhds ((0 ^ 2 / ((v : ℝ) - 1)) * ((m : ℝ) * ((v : ℝ) - m) / v))) :=
      ((h1.pow 2).div_const ((v : ℝ) - 1)).mul hks
    simpa [δ] using hzero
  have hratio_tend : Tendsto (fun ε : ℝ ↦ δ ε / (C * ε ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hden : Tendsto (fun ε : ℝ ↦ (m : ℝ) * Real.exp ε + ((v : ℝ) - m))
        (nhdsWithin 0 (Ioi 0)) (nhds (v : ℝ)) := by
      have hc : Continuous (fun ε : ℝ ↦ (m : ℝ) * Real.exp ε + ((v : ℝ) - m)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_eq : (1 / 2 : ℝ) ^ 2 * (4 * (v : ℝ) * (v : ℝ)⁻¹) = 1 := by
      rw [mul_assoc, mul_inv_cancel₀ hv_pos.ne']; norm_num
    have hprod := (tendsto_exp_half_sub_one_div_id.pow 2).mul
      ((tendsto_const_nhds (x := 4 * (v : ℝ))).mul (hden.inv₀ hv_pos.ne'))
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden_ne : (m : ℝ) * Real.exp ε + ((v : ℝ) - m) ≠ 0 := by
      have : 0 < (v : ℝ) - m := sub_pos.mpr (by exact_mod_cast hm_lt)
      positivity
    dsimp only [δ]
    rw [ksTerm_def, hC_eq]
    field_simp [hε.ne', hv_pos.ne', hv1_pos.ne', hden_ne, (Nat.cast_pos.mpr hm_pos).ne',
      (sub_pos.mpr (by exact_mod_cast hm_lt : (m : ℝ) < v)).ne']
  have hub_tend : Tendsto (fun ε : ℝ ↦ (δ ε / (C * ε ^ 2)) * (1 / (1 - δ ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_tend; rw [sub_zero] at h1
    simpa using hratio_tend.mul (h1.inv₀ one_ne_zero)
  have hev_small : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), Real.exp ε - 1 ≤ 1 / (v : ℝ) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp ε - 1) := by fun_prop
    have ht : Tendsto (fun ε : ℝ ↦ Real.exp ε - 1) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / v))).mono fun _ h ↦ h.le
  have hsand : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      δ ε ≤ classicalSymmPUT v 1 ε ∧ classicalSymmPUT v 1 ε ≤ δ ε / (1 - δ ε) := by
    filter_upwards [self_mem_nhdsWithin, hev_small] with ε (hε : 0 < ε) hsmall
    rw [classicalSymmPUT_one_eq_upperBound hv hε, classicalSymmUpperBound_eq_ksTerm hv 1 ε]
    have hpref : (((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
        ((v : ℝ) * ((v : ℝ) - 1))) = (Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1) := by
      have : (v : ℝ) + (1 : ℝ) ^ 2 - 1 = v := by ring
      rw [this]; field_simp [hv_pos.ne', hv1_pos.ne']
    rw [hpref, sup'_ksTerm_eq_half hv hε hsmall]
    change δ ε ≤ -Real.log (1 - δ ε) ∧ -Real.log (1 - δ ε) ≤ δ ε / (1 - δ ε)
    have hδ_lt1 : δ ε < 1 := by
      dsimp only [δ]; rw [ksTerm_def]
      have hexp_half : Real.exp (ε / 2) - 1 ≤ 1 / (v : ℝ) := by
        have := Real.exp_le_exp.mpr (by linarith : ε / 2 ≤ ε)
        linarith
      have hsq : (Real.exp (ε / 2) - 1) ^ 2 ≤ (1 / (v : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))),
          abs_of_pos (by positivity)]; exact hexp_half)
      have hks_le : (m : ℝ) * ((v : ℝ) - m) / ((m : ℝ) * Real.exp ε + ((v : ℝ) - m)) ≤
          (v : ℝ) / 4 := by
        have hden_ge : (v : ℝ) ≤ (m : ℝ) * Real.exp ε + ((v : ℝ) - m) := by
          nlinarith [Real.one_le_exp hε.le, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have hnum_le : (m : ℝ) * ((v : ℝ) - m) ≤ (v : ℝ) ^ 2 / 4 := by
          nlinarith [sq_nonneg ((m : ℝ) - (v : ℝ) / 2)]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
      have h1 : (Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1) ≤
          (1 / (v : ℝ)) ^ 2 / ((v : ℝ) - 1) :=
        div_le_div_of_nonneg_right hsq hv1_pos.le
      have h2 :=
        mul_le_mul h1 hks_le (by rw [← ksTerm_def]; exact ksTerm_nonneg (Nat.div_le_self v 2) ε)
          (by positivity)
      have h3 : (1 / (v : ℝ)) ^ 2 / ((v : ℝ) - 1) * ((v : ℝ) / 4) =
          1 / (4 * (v : ℝ) * ((v : ℝ) - 1)) := by
        field_simp [hv_pos.ne', hv1_pos.ne']
      have h4 : 1 / (4 * (v : ℝ) * ((v : ℝ) - 1)) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      linarith
    exact neg_log_one_sub_sandwiches hδ_lt1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hratio_tend hub_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hsand] with ε (hε : 0 < ε) hs
    exact div_le_div_of_nonneg_right hs.1 (by positivity)
  · filter_upwards [self_mem_nhdsWithin, hsand] with ε (hε : 0 < ε) hs
    calc classicalSymmPUT v 1 ε / (C * ε ^ 2)
        ≤ (δ ε / (1 - δ ε)) / (C * ε ^ 2) := div_le_div_of_nonneg_right hs.2 (by positivity)
      _ = (δ ε / (C * ε ^ 2)) * (1 / (1 - δ ε)) := by ring

/-- Relative-entropy generator `klAux x = (1 + x) log(1 + x) - x`. -/
def klAux (x : ℝ) : ℝ :=
  (1 + x) * Real.log (1 + x) - x

/-- Definitional unfolding of `klAux`. -/
theorem klAux_def (x : ℝ) : klAux x = (1 + x) * Real.log (1 + x) - x := rfl

private lemma hasDerivAt_klAux_sub_sq (c x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ klAux t - c * t ^ 2) (Real.log (1 + x) - 2 * c * x) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log h1x).comp x h1
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
      (1 * Real.log (1 + x) + (1 + x) * ((1 + x)⁻¹ * 1)) x := h1.mul h2
  have h4 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul c)
  have h5 := (h3.sub (hasDerivAt_id x)).sub h4
  have hfun : (fun t : ℝ ↦ klAux t - c * t ^ 2) =
      ((fun t : ℝ ↦ (1 + t) * Real.log (1 + t)) - id) - (fun t : ℝ ↦ c * t ^ 2) := by
    ext t; simp [klAux_def]
  rw [hfun]
  convert h5 using 1
  field_simp [h1x]
  ring

private lemma continuousOn_klAux_sub_sq (c a b : ℝ) (ha : -1 < a) :
    ContinuousOn (fun t : ℝ ↦ klAux t - c * t ^ 2) (Icc a b) := by
  simp_rw [klAux_def]
  refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.mul ?_ ?_) continuousOn_id) ?_
  · fun_prop
  · refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith [ht.1]
  · fun_prop

private lemma log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

private lemma div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have heq : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [h1.ne']; ring
  linarith

/-- Uniform quadratic sandwich `x^2 / (2(1 + M)) ≤ (1 + x) log(1 + x) - x ≤ x^2 / (2(1 - M))`
for `0 ≤ M < 1` and `x ∈ [-M, M]`. -/
theorem klAux_sandwiches {M x : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hx_lo : -M ≤ x) (hx_hi : x ≤ M) :
    x ^ 2 / (2 * (1 + M)) ≤ klAux x ∧ klAux x ≤ x ^ 2 / (2 * (1 - M)) := by
  have h1M_sub : 0 < 1 - M := sub_pos.mpr hM1
  have h1M_add : 0 < 1 + M := by linarith
  have hkl0 : klAux 0 = 0 := by simp [klAux_def]
  refine ⟨?_, ?_⟩
  · set c := 1 / (2 * (1 + M))
    have hc_eq : 2 * c = 1 / (1 + M) := by dsimp only [c]; field_simp [h1M_add.ne']
    rcases le_or_gt 0 x with hx0 | hx0
    · have hmono : MonotoneOn (fun t : ℝ ↦ klAux t - c * t ^ 2) (Icc 0 M) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 M)
          (continuousOn_klAux_sub_sq c 0 M (by norm_num))
          (fun t ht ↦ (hasDerivAt_klAux_sub_sq c t
            (by rw [interior_Icc] at ht; linarith [ht.1])).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht_gt : -1 < t := by linarith [ht.1]
        have hlog := div_one_add_le_log_one_add ht_gt
        have hdiv : t / (1 + M) ≤ t / (1 + t) :=
          div_le_div_of_nonneg_left ht.1.le (by linarith) (by linarith [ht.2])
        have h2c : 2 * c * t = t / (1 + M) := by rw [hc_eq]; ring
        linarith
      have h0 := hmono ⟨le_rfl, hM0⟩ ⟨hx0, hx_hi⟩ hx0
      simp only [hkl0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_self, sub_nonneg] at h0
      calc x ^ 2 / (2 * (1 + M)) = c * x ^ 2 := by dsimp only [c]; ring
        _ ≤ klAux x := h0
    · have hanti : AntitoneOn (fun t : ℝ ↦ klAux t - c * t ^ 2) (Icc (-M) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-M) 0)
          (continuousOn_klAux_sub_sq c (-M) 0 (by linarith))
          (fun t ht ↦ (hasDerivAt_klAux_sub_sq c t
            (by rw [interior_Icc] at ht; linarith [ht.1])).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht_gt : -1 < t := by linarith [ht.1]
        have hlog := log_one_add_le ht_gt
        have hdiv : t ≤ t / (1 + M) := by
          rw [le_div_iff₀ h1M_add]; nlinarith [ht.2]
        have h2c : 2 * c * t = t / (1 + M) := by rw [hc_eq]; ring
        linarith
      have h0 := hanti ⟨hx_lo, hx0.le⟩ ⟨by linarith, le_rfl⟩ hx0.le
      simp only [hkl0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_self, sub_nonneg] at h0
      calc x ^ 2 / (2 * (1 + M)) = c * x ^ 2 := by dsimp only [c]; ring
        _ ≤ klAux x := h0
  · set c := 1 / (2 * (1 - M))
    have hc_eq : 2 * c = 1 / (1 - M) := by dsimp only [c]; field_simp [h1M_sub.ne']
    rcases le_or_gt 0 x with hx0 | hx0
    · have hanti : AntitoneOn (fun t : ℝ ↦ klAux t - c * t ^ 2) (Icc 0 M) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 M)
          (continuousOn_klAux_sub_sq c 0 M (by norm_num))
          (fun t ht ↦ (hasDerivAt_klAux_sub_sq c t
            (by rw [interior_Icc] at ht; linarith [ht.1])).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht_gt : -1 < t := by linarith [ht.1]
        have hlog := log_one_add_le ht_gt
        have hdiv : t ≤ t / (1 - M) := by
          rw [le_div_iff₀ h1M_sub]; nlinarith [ht.1]
        have h2c : 2 * c * t = t / (1 - M) := by rw [hc_eq]; ring
        linarith
      have h0 := hanti ⟨le_rfl, hM0⟩ ⟨hx0, hx_hi⟩ hx0
      simp only [hkl0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_self, sub_nonpos] at h0
      calc klAux x ≤ c * x ^ 2 := h0
        _ = x ^ 2 / (2 * (1 - M)) := by dsimp only [c]; ring
    · have hmono : MonotoneOn (fun t : ℝ ↦ klAux t - c * t ^ 2) (Icc (-M) 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-M) 0)
          (continuousOn_klAux_sub_sq c (-M) 0 (by linarith))
          (fun t ht ↦ (hasDerivAt_klAux_sub_sq c t
            (by rw [interior_Icc] at ht; linarith [ht.1])).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht_gt : -1 < t := by linarith [ht.1]
        have hlog := div_one_add_le_log_one_add ht_gt
        have hdiv : t / (1 - M) ≤ t / (1 + t) := by
          rw [div_le_div_iff₀ h1M_sub (by linarith)]
          nlinarith [ht.1, ht.2]
        have h2c : 2 * c * t = t / (1 - M) := by rw [hc_eq]; ring
        linarith
      have h0 := hmono ⟨hx_lo, hx0.le⟩ ⟨by linarith, le_rfl⟩ hx0.le
      simp only [hkl0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_self, sub_nonpos] at h0
      calc klAux x ≤ c * x ^ 2 := h0
        _ = x ^ 2 / (2 * (1 - M)) := by dsimp only [c]; ring

private lemma cputNum_div_eq_klAux {v k : ℕ} (hv : 1 ≤ v) (hk : k ≤ v) {η ε : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let u := Real.exp ε - 1
    let x₁ := η * ((v : ℝ) - k) * u / ((v : ℝ) + (k : ℝ) * u)
    let x₂ := -(η * (k : ℝ) * u / ((v : ℝ) + (k : ℝ) * u))
    cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) =
      ((k : ℝ) / v) * klAux x₁ + (((v : ℝ) - k) / v) * klAux x₂ := by
  intro u x₁ x₂
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hf_pos : 0 < cputDenom v k ε := cputDenom_pos hv hk ε
  have hd1_pos : 0 < cputDelta1 v k η ε := cputDelta1_pos hv hk hη0 hη1 ε
  have hd2_pos : 0 < cputDelta2 v k η ε := cputDelta2_pos hv hk hη0 hη1 ε
  have hvf : (v : ℝ) * cputDenom v k ε = (v : ℝ) + (k : ℝ) * u := by
    rw [cputDenom_def]; dsimp only [u]; field_simp [hv_pos.ne']; ring
  have hvf_pos : 0 < (v : ℝ) + (k : ℝ) * u := by rw [← hvf]; positivity
  have hden_eq : (k : ℝ) * Real.exp ε + ((v : ℝ) - k) = (v : ℝ) + (k : ℝ) * u := by
    dsimp only [u]; ring
  have hden_ne : (k : ℝ) * Real.exp ε + ((v : ℝ) - k) ≠ 0 := by
    rw [hden_eq]; exact hvf_pos.ne'
  have h1x1 : 1 + x₁ = cputDelta1 v k η ε / cputDenom v k ε := by
    dsimp only [x₁]; rw [← hvf, cputDelta1_def, cputDenom_def]
    dsimp only [u]; field_simp [hv_pos.ne', hf_pos.ne', hvf_pos.ne', hden_ne]; ring
  have h1x2 : 1 + x₂ = cputDelta2 v k η ε / cputDenom v k ε := by
    dsimp only [x₂]; rw [← hvf, cputDelta2_def, cputDenom_def]
    dsimp only [u]; field_simp [hv_pos.ne', hf_pos.ne', hvf_pos.ne', hden_ne]; ring
  have hlin : (k : ℝ) * cputDelta1 v k η ε + ((v : ℝ) - k) * cputDelta2 v k η ε =
      (v : ℝ) * cputDenom v k ε := by
    rw [cputDelta1_def, cputDelta2_def]
    calc (k : ℝ) * (η * Real.exp ε + (1 - η) * cputDenom v k ε) +
          ((v : ℝ) - k) * (η + (1 - η) * cputDenom v k ε)
        = η * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) +
            (1 - η) * ((v : ℝ) * cputDenom v k ε) := by ring
      _ = (v : ℝ) * cputDenom v k ε := by
            have : (k : ℝ) * Real.exp ε + ((v : ℝ) - k) = (v : ℝ) * cputDenom v k ε := by
              rw [cputDenom_def]; field_simp [hv_pos.ne']
            rw [this]; ring
  have hx_sum : ((k : ℝ) / v) * x₁ + (((v : ℝ) - k) / v) * x₂ = 0 := by
    dsimp only [x₁, x₂]; field_simp [hv_pos.ne', hvf_pos.ne']; ring
  simp_rw [klAux_def]
  rw [h1x1, h1x2, Real.log_div hd1_pos.ne' hf_pos.ne', Real.log_div hd2_pos.ne' hf_pos.ne']
  have hexp : ((k : ℝ) / v) * ((cputDelta1 v k η ε / cputDenom v k ε) *
        (Real.log (cputDelta1 v k η ε) - Real.log (cputDenom v k ε)) - x₁) +
      (((v : ℝ) - k) / v) * ((cputDelta2 v k η ε / cputDenom v k ε) *
        (Real.log (cputDelta2 v k η ε) - Real.log (cputDenom v k ε)) - x₂) =
      ((k : ℝ) * (cputDelta1 v k η ε * Real.log (cputDelta1 v k η ε)) +
        ((v : ℝ) - k) * (cputDelta2 v k η ε * Real.log (cputDelta2 v k η ε)) -
        ((k : ℝ) * cputDelta1 v k η ε + ((v : ℝ) - k) * cputDelta2 v k η ε) *
          Real.log (cputDenom v k ε)) / ((v : ℝ) * cputDenom v k ε) -
        (((k : ℝ) / v) * x₁ + (((v : ℝ) - k) / v) * x₂) := by
    field_simp [hv_pos.ne', hf_pos.ne']; ring
  rw [hexp, hlin, hx_sum, sub_zero, cputNum_def, mul_assoc]

/-- Quadratic sandwich on `cputNum v k η ε / (v * cputDenom v k ε)` for `0 < e^ε - 1 < 1`. -/
theorem cputNum_div_bounds {v k : ℕ} (hv : 2 ≤ v) (hk : k ≤ v) {η ε : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hε0 : 0 < ε) (hε1 : Real.exp ε - 1 < 1) :
    let u := Real.exp ε - 1
    let q := η ^ 2 * (k : ℝ) * ((v : ℝ) - k) * u ^ 2 / ((v : ℝ) + (k : ℝ) * u) ^ 2
    q / (2 * (1 + u)) ≤ cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) ∧
      cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) ≤ q / (2 * (1 - u)) := by
  intro u q
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ v := by exact_mod_cast hk
  have hvk_nn : (0 : ℝ) ≤ (v : ℝ) - k := sub_nonneg.mpr hk_le
  have hden_ge : (v : ℝ) ≤ (v : ℝ) + (k : ℝ) * u := by nlinarith
  have hden_pos : 0 < (v : ℝ) + (k : ℝ) * u := hv_pos.trans_le hden_ge
  set x₁ := η * ((v : ℝ) - k) * u / ((v : ℝ) + (k : ℝ) * u)
  set x₂ := -(η * (k : ℝ) * u / ((v : ℝ) + (k : ℝ) * u))
  have hx1_nn : 0 ≤ x₁ := div_nonneg (mul_nonneg (mul_nonneg hη0.le hvk_nn) hu_pos.le) hden_pos.le
  have hx1_le : x₁ ≤ u := by
    dsimp only [x₁]; rw [div_le_iff₀ hden_pos]
    have h1 : η * ((v : ℝ) - k) ≤ (v : ℝ) + (k : ℝ) * u := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hu_pos.le).trans_eq (mul_comm _ _)
  have hx2_nonpos : x₂ ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (mul_nonneg (mul_nonneg hη0.le hk_nn) hu_pos.le) hden_pos.le)
  have hx2_ge : -u ≤ x₂ := by
    dsimp only [x₂]; rw [neg_le_neg_iff, div_le_iff₀ hden_pos]
    have h1 : η * (k : ℝ) ≤ (v : ℝ) + (k : ℝ) * u := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hu_pos.le).trans_eq (mul_comm _ _)
  have hs1 := klAux_sandwiches hu_pos.le hε1 (by linarith) hx1_le
  have hs2 := klAux_sandwiches hu_pos.le hε1 hx2_ge (by linarith)
  have hquad : ((k : ℝ) / v) * x₁ ^ 2 + (((v : ℝ) - k) / v) * x₂ ^ 2 = q := by
    dsimp only [x₁, x₂, q]; field_simp [hv_pos.ne', hden_pos.ne']; ring
  rw [cputNum_div_eq_klAux (by omega) hk hη0 hη1]
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_sub : 0 < 1 - u := sub_pos.mpr hε1
  refine ⟨?_, ?_⟩
  · calc q / (2 * (1 + u))
        = ((k : ℝ) / v) * (x₁ ^ 2 / (2 * (1 + u))) +
            (((v : ℝ) - k) / v) * (x₂ ^ 2 / (2 * (1 + u))) := by
          rw [← hquad]; field_simp [h1u_pos.ne']
      _ ≤ ((k : ℝ) / v) * klAux x₁ + (((v : ℝ) - k) / v) * klAux x₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hs1.1 (div_nonneg hk_nn hv_pos.le))
            (mul_le_mul_of_nonneg_left hs2.1 (div_nonneg hvk_nn hv_pos.le))
  · calc ((k : ℝ) / v) * klAux x₁ + (((v : ℝ) - k) / v) * klAux x₂
        ≤ ((k : ℝ) / v) * (x₁ ^ 2 / (2 * (1 - u))) +
            (((v : ℝ) - k) / v) * (x₂ ^ 2 / (2 * (1 - u))) :=
          add_le_add (mul_le_mul_of_nonneg_left hs1.2 (div_nonneg hk_nn hv_pos.le))
            (mul_le_mul_of_nonneg_left hs2.2 (div_nonneg hvk_nn hv_pos.le))
      _ = q / (2 * (1 - u)) := by
          rw [← hquad]; field_simp [h1u_sub.ne']

private lemma prod_sub_le_half_prod (v k : ℕ) :
    (k : ℝ) * ((v : ℝ) - k) ≤ ((v / 2 : ℕ) : ℝ) * ((v : ℝ) - (v / 2 : ℕ)) := by
  set m := v / 2
  rcases Nat.even_or_odd v with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm : m = r := by dsimp only [m]; omega
    have hv_cast : (v : ℝ) = 2 * (m : ℝ) := by
      have : v = 2 * m := by omega
      exact_mod_cast this
    rw [hv_cast]
    nlinarith [sq_nonneg ((k : ℝ) - m)]
  · have hm : m = r := by dsimp only [m]; omega
    have hv_cast : (v : ℝ) = 2 * (m : ℝ) + 1 := by
      have : v = 2 * m + 1 := by omega
      exact_mod_cast this
    rw [hv_cast]
    rcases le_or_gt k m with hkm | hkm
    · have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hkm
      nlinarith
    · have hk_ge : (m : ℝ) + 1 ≤ k := by exact_mod_cast hkm
      nlinarith

/-- Small-`ε` asymptotic equivalence of the classical asymmetric PUT at `η = 1`:
`A^1_C(v, ε) ≈ (1 / 8) ε^2` for even `v` and `((v^2 - 1) / (8v^2)) ε^2` for odd `v`. -/
theorem asymptoticsApprox_classicalAsymmPUT_one {v : ℕ} (hv : 2 ≤ v) :
    AsymptoticsApprox (fun ε ↦ classicalAsymmPUT v 1 ε)
      (fun ε ↦
        (if Even v then (1 : ℝ) / 8 else ((v : ℝ) ^ 2 - 1) / (8 * (v : ℝ) ^ 2)) * ε ^ 2) := by
  rw [asymptoticsApprox_iff]
  set m := v / 2
  set C : ℝ := if Even v then (1 : ℝ) / 8 else ((v : ℝ) ^ 2 - 1) / (8 * (v : ℝ) ^ 2)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < m := Nat.div_pos hv two_pos
  have hm_lt : m < v := Nat.div_lt_self (by omega) one_lt_two
  have hC_pos : 0 < C := by
    dsimp only [C]; split_ifs
    · norm_num
    · have : (2 : ℝ) ≤ v := by exact_mod_cast hv
      exact div_pos (by nlinarith) (by positivity)
  have hC_eq : C = (m : ℝ) * ((v : ℝ) - m) / (2 * (v : ℝ) ^ 2) := by
    dsimp only [C]
    split_ifs with hev
    · obtain ⟨r, hr⟩ := hev
      have hm_eq : m = r := by dsimp only [m]; omega
      have hv_cast : (v : ℝ) = 2 * (m : ℝ) := by
        have : v = 2 * m := by omega
        exact_mod_cast this
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
      rw [hv_cast]; field_simp [hm_ne]; ring
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
      have hm_eq : m = r := by dsimp only [m]; omega
      have hv_cast : (v : ℝ) = 2 * (m : ℝ) + 1 := by
        have : v = 2 * m + 1 := by omega
        exact_mod_cast this
      rw [hv_cast]; field_simp [show 2 * (m : ℝ) + 1 ≠ 0 by linarith]; ring
  let lo : ℝ → ℝ := fun ε ↦
    ((Real.exp ε - 1) / ε) ^ 2 * (1 / (1 + (Real.exp ε - 1))) *
      ((v : ℝ) / ((v : ℝ) + (m : ℝ) * (Real.exp ε - 1))) ^ 2
  let hi : ℝ → ℝ := fun ε ↦
    ((Real.exp ε - 1) / ε) ^ 2 * (1 / (1 - (Real.exp ε - 1)))
  have hu_tend : Tendsto (fun ε : ℝ ↦ Real.exp ε - 1) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp ε - 1) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlo_tend : Tendsto lo (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 / (1 + (Real.exp ε - 1)))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add hu_tend).inv₀ (by norm_num)
      simpa using ht
    have h2 : Tendsto (fun ε : ℝ ↦ (v : ℝ) / ((v : ℝ) + (m : ℝ) * (Real.exp ε - 1)))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hden : Tendsto (fun ε : ℝ ↦ (v : ℝ) + (m : ℝ) * (Real.exp ε - 1))
          (nhdsWithin 0 (Ioi 0)) (nhds (v : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (v : ℝ))).add (hu_tend.const_mul (m : ℝ))
      simpa [div_eq_mul_inv, mul_inv_cancel₀ hv_pos.ne'] using
        (tendsto_const_nhds (x := (v : ℝ))).mul (hden.inv₀ hv_pos.ne')
    simpa [lo] using ((tendsto_exp_sub_one_div_id.pow 2).mul h1).mul (h2.pow 2)
  have hhi_tend : Tendsto hi (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 / (1 - (Real.exp ε - 1)))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_tend).inv₀ (by norm_num)
      simpa using ht
    simpa [hi] using (tendsto_exp_sub_one_div_id.pow 2).mul h1
  have hev_u : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), Real.exp ε - 1 < 1 :=
    hu_tend.eventually (Iio_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev_u] with ε (hε : 0 < ε) hu1
    rw [classicalAsymmPUT_eq_formula hv zero_lt_one le_rfl hε, classicalAsymmFormula_def]
    have hm_mem : m ∈ Finset.range (v + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self v 2))
    have hle := Finset.le_sup' (fun k ↦ cputNum v k 1 ε / ((v : ℝ) * cputDenom v k ε)) hm_mem
    have hlb := (cputNum_div_bounds hv (Nat.div_le_self v 2) zero_lt_one le_rfl hε hu1).1
    have hden_pos : 0 < (v : ℝ) + (m : ℝ) * (Real.exp ε - 1) := by
      have : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
      positivity
    have heq : lo ε =
        ((1 ^ 2 * (m : ℝ) * ((v : ℝ) - m) * (Real.exp ε - 1) ^ 2 /
          ((v : ℝ) + (m : ℝ) * (Real.exp ε - 1)) ^ 2) / (2 * (1 + (Real.exp ε - 1)))) /
        (C * ε ^ 2) := by
      dsimp only [lo]
      rw [hC_eq]
      field_simp [hε.ne', hv_pos.ne', hden_pos.ne',
        (by linarith [sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)] : 1 + (Real.exp ε - 1) ≠ 0),
        (Nat.cast_pos.mpr hm_pos).ne',
        (sub_pos.mpr (by exact_mod_cast hm_lt : (m : ℝ) < v)).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (hlb.trans hle) (by positivity)
  · filter_upwards [self_mem_nhdsWithin, hev_u] with ε (hε : 0 < ε) hu1
    rw [classicalAsymmPUT_eq_formula hv zero_lt_one le_rfl hε, classicalAsymmFormula_def]
    let hs : (Finset.range (v + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
    have hu_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hsup_le : (Finset.range (v + 1)).sup' hs
        (fun k ↦ cputNum v k 1 ε / ((v : ℝ) * cputDenom v k ε)) ≤
        hi ε * (C * ε ^ 2) := by
      refine Finset.sup'_le hs _ fun k hk_mem ↦ ?_
      have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      have hub := (cputNum_div_bounds hv hk_le zero_lt_one le_rfl hε hu1).2
      have hden_ge : (v : ℝ) ≤ (v : ℝ) + (k : ℝ) * (Real.exp ε - 1) := by
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hprod_le := prod_sub_le_half_prod v k
      have hm_num_nn : 0 ≤ (m : ℝ) * ((v : ℝ) - m) :=
        mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (by exact_mod_cast hm_lt.le))
      have hfrac_le : (k : ℝ) * ((v : ℝ) - k) / ((v : ℝ) + (k : ℝ) * (Real.exp ε - 1)) ^ 2 ≤
          (m : ℝ) * ((v : ℝ) - m) / (v : ℝ) ^ 2 := by
        refine div_le_div₀ hm_num_nn hprod_le (sq_pos_of_pos hv_pos) ?_
        exact sq_le_sq.mpr
          (by rw [abs_of_pos hv_pos, abs_of_pos (hv_pos.trans_le hden_ge)]; exact hden_ge)
      have h1u_pos : 0 < 1 - (Real.exp ε - 1) := sub_pos.mpr hu1
      have hhi_eq : hi ε * (C * ε ^ 2) =
          ((m : ℝ) * ((v : ℝ) - m) / (v : ℝ) ^ 2) * (Real.exp ε - 1) ^ 2 /
            (2 * (1 - (Real.exp ε - 1))) := by
        dsimp only [hi]; rw [hC_eq]; field_simp [hε.ne', hv_pos.ne', h1u_pos.ne']
      refine hub.trans ?_
      rw [hhi_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc 1 ^ 2 * (k : ℝ) * ((v : ℝ) - k) * (Real.exp ε - 1) ^ 2 /
            ((v : ℝ) + (k : ℝ) * (Real.exp ε - 1)) ^ 2
          = ((k : ℝ) * ((v : ℝ) - k) / ((v : ℝ) + (k : ℝ) * (Real.exp ε - 1)) ^ 2) *
              (Real.exp ε - 1) ^ 2 := by ring
        _ ≤ ((m : ℝ) * ((v : ℝ) - m) / (v : ℝ) ^ 2) * (Real.exp ε - 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)
    exact (div_le_iff₀ (by positivity)).mpr hsup_le

/-- Small-`ε` asymptotic equivalence of the symmetric utility of `proposedQLDPMech ψ ε` at `η = 1`:
`S^1(Q^*) ≈ ε^2 / (4 ⌈√v⌉)` for all `v ≥ 2` and any SIC subset `ψ` in dimension `⌈√v⌉`. -/
theorem asymptoticsApprox_quantumSymmUtility_proposedQLDPMech_one {v : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin (Nat.ceil (Real.sqrt v)))}
    (hψ : IsSICSubset v (Nat.ceil (Real.sqrt v)) ψ) :
    AsymptoticsApprox (fun ε ↦ quantumSymmUtility v 1 (proposedQLDPMech ψ ε))
      (fun ε ↦ (1 / (4 * (Nat.ceil (Real.sqrt v) : ℝ))) * ε ^ 2) := by
  let d := Nat.ceil (Real.sqrt v)
  have hd : 2 ≤ d := two_le_ceil_sqrt hv
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc_lt1 : 1 / ((d : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hcmax_lt1 : maxPureOverlap ψ < 1 := by rwa [hψ.maxPureOverlap_eq hv]
  have hasymp := (asymptoticsApprox_opt_depolarizedPureMech hv hd hψ.norm_eq_one hcmax_lt1).1
  have hcoeff : (1 - 1 / ((d : ℝ) + 1)) / (4 * (d : ℝ) * (1 - 1 / ((d : ℝ) + 1))) =
      1 / (4 * (d : ℝ)) := by
    field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
  rw [asymptoticsApprox_iff] at hasymp ⊢
  refine hasymp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [quantumSymmUtility_proposedQLDPMech_one hv hd hε hψ, hψ.maxPureOverlap_eq hv,
    hψ.minPureOverlap_eq hv]
  dsimp only [d] at hcoeff ⊢
  rw [hcoeff]

/-- Small-`ε` asymptotic equivalence of the asymmetric utility of `proposedQLDPMech ψ ε` at
`η = 1` when `v = d^2` (`d ≥ 2`): `A^1(Q^*) ≈ ((d^2 - 1) / (2 d^3)) ε^2`. -/
theorem asymptoticsApprox_quantumAsymmUtility_proposedQLDPMech_one {d : ℕ} (hd : 2 ≤ d)
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    AsymptoticsApprox (fun ε ↦ quantumAsymmUtility (d ^ 2) 1 (proposedQLDPMech ψ ε))
      (fun ε ↦ (((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 3)) * ε ^ 2) := by
  rw [asymptoticsApprox_iff]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set c := 1 / ((d : ℝ) + 1)
  have hc_lt1 : c < 1 := by dsimp only [c]; rw [div_lt_one (by positivity)]; linarith
  set k := Real.sqrt (1 - c)
  have hk_sq : k ^ 2 = (d : ℝ) / ((d : ℝ) + 1) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hc_lt1.le)]
    dsimp only [c]; field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hc_lt1)
  set C : ℝ := ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 3)
  have hC_pos : 0 < C := div_pos (by nlinarith) (by positivity)
  let δ : ℝ → ℝ := fun ε ↦ 1 - minDepolarizingParam d c ε
  have hδ_repr : ∀ ε : ℝ, 0 < ε →
      δ ε = 2 * Real.sinh (ε / 2) /
        ((d : ℝ) * Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) -
          (d - 2 : ℝ) * Real.sinh (ε / 2)) := by
    intro ε hε
    have hs_pos : 0 < Real.sinh (ε / 2) := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(ε / 2) < ε / 2)]
    set R := Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2)
    have hs_le_R : Real.sinh (ε / 2) ≤ R := by
      calc Real.sinh (ε / 2) = Real.sqrt (Real.sinh (ε / 2) ^ 2) :=
            (Real.sqrt_sq hs_pos.le).symm
        _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg k])
    have hD_pos : 0 < (d : ℝ) * R - (d - 2 : ℝ) * Real.sinh (ε / 2) := by nlinarith
    have hmin_eq : minDepolarizingParam d c ε =
        (d : ℝ) * (R - Real.sinh (ε / 2)) / ((d : ℝ) * R - (d - 2 : ℝ) * Real.sinh (ε / 2)) := by
      rw [minDepolarizingParam_def, qldpRootMinus_def]
      have hsqrt_rad : Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2) = R / Real.sinh (ε / 2) := by
        have heq : 1 + (1 - c) / Real.sinh (ε / 2) ^ 2 =
            (Real.sinh (ε / 2) ^ 2 + k ^ 2) / Real.sinh (ε / 2) ^ 2 := by
          rw [Real.sq_sqrt (sub_nonneg.mpr hc_lt1.le)]; field_simp [hs_pos.ne']
        rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le]
      change (d : ℝ) * ((1 - Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2) /
        ((d : ℝ) * ((1 - Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2) - 1) = _
      rw [hsqrt_rad]
      have hden_ne : (d : ℝ) * ((1 - R / Real.sinh (ε / 2)) / 2) - 1 ≠ 0 := by
        have : (d : ℝ) * ((1 - R / Real.sinh (ε / 2)) / 2) - 1 =
            -((d : ℝ) * R - (d - 2 : ℝ) * Real.sinh (ε / 2)) / (2 * Real.sinh (ε / 2)) := by
          field_simp [hs_pos.ne']; ring
        rw [this]; exact div_ne_zero (neg_ne_zero.mpr hD_pos.ne') (by positivity)
      rw [div_eq_div_iff hden_ne hD_pos.ne']
      field_simp [hs_pos.ne']
      ring
    dsimp only [δ]; rw [hmin_eq, one_sub_div hD_pos.ne']; congr 1; ring
  have hutil_eq : ∀ ε : ℝ, 0 < ε →
      quantumAsymmUtility (d ^ 2) 1 (proposedQLDPMech ψ ε) =
        (1 / (d : ℝ)) * klAux (((d : ℝ) - 1) * δ ε) +
          (((d : ℝ) - 1) / d) * klAux (-δ ε) := by
    intro ε hε
    rw [quantumAsymmUtility_proposedQLDPMech_sq hd hε zero_lt_one le_rfl hψ]
    have hμη : 1 - (1 : ℝ) + minDepolarizingParam d c ε * 1 = 1 - δ ε := by
      dsimp only [δ]; ring
    rw [hμη]
    have h1 : 1 - (1 - δ ε) + (1 - δ ε) / (d : ℝ) = (1 + ((d : ℝ) - 1) * δ ε) / d := by
      field_simp [hd_pos.ne']; ring
    have hδ_lt1 : δ ε < 1 := by
      dsimp only [δ]; linarith [minDepolarizingParam_pos (by omega : 1 ≤ d) hc_lt1 hε]
    have hδ_pos : 0 < δ ε := by
      dsimp only [δ]; linarith [minDepolarizingParam_lt_one d hc_lt1.le ε]
    have ha_pos : 0 < 1 + ((d : ℝ) - 1) * δ ε := by positivity
    have hb_pos : 0 < 1 - δ ε := sub_pos.mpr hδ_lt1
    simp_rw [klAux_def]
    rw [h1, Real.log_div ha_pos.ne' hd_pos.ne', Real.log_div hb_pos.ne' hd_pos.ne']
    have hsub : 1 + -δ ε = 1 - δ ε := by ring
    rw [hsub]
    field_simp [hd_pos.ne']; ring
  have hs_tend : Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.sinh (ε / 2)) :=
      Real.continuous_sinh.comp (continuous_id.div_const 2)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR_tend : Tendsto (fun ε : ℝ ↦ Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds k) := by
    have hrad : Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2) ^ 2 + k ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (k ^ 2)) := by
      simpa using (hs_tend.pow 2).add tendsto_const_nhds
    simpa [Function.comp_def, Real.sqrt_sq hk_pos.le] using
      (Real.continuous_sqrt.tendsto (k ^ 2)).comp hrad
  have hden_tend : Tendsto (fun ε : ℝ ↦
      (d : ℝ) * Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) - (d - 2 : ℝ) * Real.sinh (ε / 2))
      (nhdsWithin 0 (Ioi 0)) (nhds ((d : ℝ) * k)) := by
    have hlim : (d : ℝ) * k - (d - 2 : ℝ) * 0 = (d : ℝ) * k := by ring
    rw [← hlim]
    exact (hR_tend.const_mul (d : ℝ)).sub (hs_tend.const_mul (d - 2 : ℝ))
  have hsinh_div : Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2) / ε)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) := by
    have hneg : Tendsto (fun ε : ℝ ↦ (Real.exp (-(ε / 2)) - 1) / ε)
        (nhdsWithin 0 (Ioi 0)) (nhds (-(1 / 2))) := by
      have hnh : Tendsto (fun ε : ℝ ↦ -(ε / 2))
          (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
        have hc : Continuous (fun ε : ℝ ↦ -(ε / 2)) := by fun_prop
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        simp only [mem_compl_iff, mem_singleton_iff]; linarith
      have hexp : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1))
          (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 1) := by
        simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
      have hp := (hexp.comp hnh).const_mul (-(1 / 2 : ℝ))
      rw [mul_one] at hp
      refine hp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_def]; field_simp [hε.ne']
    have hdiff := (tendsto_exp_half_sub_one_div_id.sub hneg).const_mul (1 / 2 : ℝ)
    have hlim : (1 / 2 : ℝ) * (1 / 2 - -(1 / 2)) = 1 / 2 := by norm_num
    rw [hlim] at hdiff
    refine hdiff.congr fun ε ↦ ?_
    rw [Real.sinh_eq]; ring
  have hδ_div_tend : Tendsto (fun ε : ℝ ↦ δ ε / ε)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / ((d : ℝ) * k))) := by
    have hprod := (hsinh_div.const_mul (2 : ℝ)).mul (hden_tend.inv₀ (by positivity))
    have hlim : 2 * (1 / 2 : ℝ) * ((d : ℝ) * k)⁻¹ = 1 / ((d : ℝ) * k) := by
      field_simp [hd_pos.ne', hk_pos.ne']
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hδ_repr ε hε]; ring
  have hδ_tend : Tendsto δ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hprod := hδ_div_tend.mul h0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  have hquad_tend : Tendsto (fun ε : ℝ ↦ (((d : ℝ) - 1) * δ ε ^ 2 / 2) / (C * ε ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hlim : (((d : ℝ) - 1) / (2 * C)) * (1 / ((d : ℝ) * k)) ^ 2 = 1 := by
      dsimp only [C]
      rw [div_pow, one_pow, mul_pow, hk_sq]
      field_simp [hd_pos.ne', (by nlinarith : (d : ℝ) ^ 2 - 1 ≠ 0),
        (by positivity : (d : ℝ) + 1 ≠ 0)]
      ring
    have hprod := (hδ_div_tend.pow 2).const_mul (((d : ℝ) - 1) / (2 * C))
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne', hC_pos.ne']
  let lo : ℝ → ℝ := fun ε ↦
    ((((d : ℝ) - 1) * δ ε ^ 2 / 2) / (C * ε ^ 2)) * (1 / (1 + ((d : ℝ) - 1) * δ ε))
  let hi : ℝ → ℝ := fun ε ↦
    ((((d : ℝ) - 1) * δ ε ^ 2 / 2) / (C * ε ^ 2)) * (1 / (1 - ((d : ℝ) - 1) * δ ε))
  have hlo_tend : Tendsto lo (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (hδ_tend.const_mul ((d : ℝ) - 1))).inv₀ (by norm_num)
    simpa [lo] using hquad_tend.mul h1
  have hhi_tend : Tendsto hi (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hδ_tend.const_mul ((d : ℝ) - 1))).inv₀ (by norm_num)
    simpa [hi] using hquad_tend.mul h1
  have hev_M : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ((d : ℝ) - 1) * δ ε < 1 := by
    have hM_tend : Tendsto (fun ε : ℝ ↦ ((d : ℝ) - 1) * δ ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hδ_tend.const_mul ((d : ℝ) - 1)
    exact hM_tend.eventually (Iio_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev_M] with ε (hε : 0 < ε) hM1
    have hδ_pos : 0 < δ ε := by
      dsimp only [δ]; linarith [minDepolarizingParam_lt_one d hc_lt1.le ε]
    set M := ((d : ℝ) - 1) * δ ε
    have hM0 : 0 ≤ M := mul_nonneg hd1_pos.le hδ_pos.le
    have hs1 := klAux_sandwiches (x := M) hM0 hM1 (by linarith) le_rfl
    have hs2 := klAux_sandwiches (x := -δ ε) hM0 hM1 (by dsimp only [M]; nlinarith) (by linarith)
    rw [hutil_eq ε hε]
    have h1M_pos : 0 < 1 + M := by linarith
    have hsum : (1 / (d : ℝ)) * (M ^ 2 / (2 * (1 + M))) +
        (((d : ℝ) - 1) / d) * ((-δ ε) ^ 2 / (2 * (1 + M))) =
        (((d : ℝ) - 1) * δ ε ^ 2 / 2) * (1 / (1 + M)) := by
      dsimp only [M]; field_simp [hd_pos.ne', h1M_pos.ne']; ring
    have hlb : (((d : ℝ) - 1) * δ ε ^ 2 / 2) * (1 / (1 + M)) ≤
        (1 / (d : ℝ)) * klAux M + (((d : ℝ) - 1) / d) * klAux (-δ ε) := by
      rw [← hsum]
      exact add_le_add (mul_le_mul_of_nonneg_left hs1.1 (by positivity))
        (mul_le_mul_of_nonneg_left hs2.1 (by positivity))
    calc ((1 / (d : ℝ)) * klAux M + (((d : ℝ) - 1) / d) * klAux (-δ ε)) / (C * ε ^ 2)
        ≥ ((((d : ℝ) - 1) * δ ε ^ 2 / 2) * (1 / (1 + M))) / (C * ε ^ 2) :=
          div_le_div_of_nonneg_right hlb (by positivity)
      _ = lo ε := by dsimp only [lo, M]; ring
  · filter_upwards [self_mem_nhdsWithin, hev_M] with ε (hε : 0 < ε) hM1
    have hδ_pos : 0 < δ ε := by
      dsimp only [δ]; linarith [minDepolarizingParam_lt_one d hc_lt1.le ε]
    set M := ((d : ℝ) - 1) * δ ε
    have hM0 : 0 ≤ M := mul_nonneg hd1_pos.le hδ_pos.le
    have hs1 := klAux_sandwiches (x := M) hM0 hM1 (by linarith) le_rfl
    have hs2 := klAux_sandwiches (x := -δ ε) hM0 hM1 (by dsimp only [M]; nlinarith) (by linarith)
    rw [hutil_eq ε hε]
    have h1M_pos : 0 < 1 - M := sub_pos.mpr hM1
    have hsum : (1 / (d : ℝ)) * (M ^ 2 / (2 * (1 - M))) +
        (((d : ℝ) - 1) / d) * ((-δ ε) ^ 2 / (2 * (1 - M))) =
        (((d : ℝ) - 1) * δ ε ^ 2 / 2) * (1 / (1 - M)) := by
      dsimp only [M]; field_simp [hd_pos.ne', h1M_pos.ne']; ring
    have hub : (1 / (d : ℝ)) * klAux M + (((d : ℝ) - 1) / d) * klAux (-δ ε) ≤
        (((d : ℝ) - 1) * δ ε ^ 2 / 2) * (1 / (1 - M)) := by
      rw [← hsum]
      exact add_le_add (mul_le_mul_of_nonneg_left hs1.2 (by positivity))
        (mul_le_mul_of_nonneg_left hs2.2 (by positivity))
    calc ((1 / (d : ℝ)) * klAux M + (((d : ℝ) - 1) / d) * klAux (-δ ε)) / (C * ε ^ 2)
        ≤ ((((d : ℝ) - 1) * δ ε ^ 2 / 2) * (1 / (1 - M))) / (C * ε ^ 2) :=
          div_le_div_of_nonneg_right hub (by positivity)
      _ = hi ε := by dsimp only [hi, M]; ring

private lemma asymptoticsApprox_div_tendsto {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : AsymptoticsApprox f (fun ε ↦ a * ε ^ 2))
    (hg : AsymptoticsApprox g (fun ε ↦ b * ε ^ 2)) :
    Tendsto (fun ε ↦ f ε / g ε) (nhdsWithin 0 (Ioi 0)) (nhds (a / b)) := by
  rw [asymptoticsApprox_iff] at hf hg
  have hquot := hf.div hg one_ne_zero
  rw [div_one] at hquot
  have hscale := hquot.const_mul (a / b)
  rw [mul_one] at hscale
  refine hscale.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Pi.div_apply]
  field_simp [hε.ne', ha.ne', hb.ne']

/-- Small-`ε` limit of the symmetric utility ratio `S^1(Q^*) / S^1_C(v, ε)` for any `v ≥ 2` and
SIC subset `ψ` in dimension `⌈√v⌉`. -/
theorem tendsto_quantumSymmUtility_proposedQLDPMech_div_classicalPUT_one {v : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin (Nat.ceil (Real.sqrt v)))}
    (hψ : IsSICSubset v (Nat.ceil (Real.sqrt v)) ψ) :
    Tendsto (fun ε ↦ quantumSymmUtility v 1 (proposedQLDPMech ψ ε) / classicalSymmPUT v 1 ε)
      (nhdsWithin 0 (Ioi 0))
      (nhds (if Even v then 4 * ((v : ℝ) - 1) / ((v : ℝ) * Nat.ceil (Real.sqrt v))
        else 4 * (v : ℝ) / (((v : ℝ) + 1) * Nat.ceil (Real.sqrt v)))) := by
  set d := Nat.ceil (Real.sqrt v)
  have hd : 2 ≤ d := two_le_ceil_sqrt hv
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  set a : ℝ := 1 / (4 * (d : ℝ))
  set b : ℝ := if Even v then (v : ℝ) / (16 * ((v : ℝ) - 1)) else ((v : ℝ) + 1) / (16 * v)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by dsimp only [b]; split_ifs <;> positivity
  have hab : a / b =
      if Even v then 4 * ((v : ℝ) - 1) / ((v : ℝ) * d)
      else 4 * (v : ℝ) / (((v : ℝ) + 1) * d) := by
    dsimp only [a, b]
    split_ifs
    · field_simp [hd_pos.ne', hv_pos.ne', hv1_pos.ne']; ring
    · field_simp [hd_pos.ne', hv_pos.ne', (by positivity : (v : ℝ) + 1 ≠ 0)]; ring
  rw [← hab]
  exact asymptoticsApprox_div_tendsto ha hb
    (asymptoticsApprox_quantumSymmUtility_proposedQLDPMech_one hv hψ)
    (asymptoticsApprox_classicalSymmPUT_one hv)

/-- For `3 ≤ v ≤ 9`, the small-`ε` symmetric utility ratio limit exceeds `1`. -/
theorem symm_asymptotic_ratio_gt_one_of_le_nine {v : ℕ} (hv3 : 3 ≤ v) (hv9 : v ≤ 9) :
    1 < (if Even v then 4 * ((v : ℝ) - 1) / ((v : ℝ) * Nat.ceil (Real.sqrt v))
      else 4 * (v : ℝ) / (((v : ℝ) + 1) * Nat.ceil (Real.sqrt v))) := by
  by_cases hv4 : v ≤ 4
  · have hceil : Nat.ceil (Real.sqrt v) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      have hv_lo : (3 : ℝ) ≤ v := by exact_mod_cast hv3
      have hv_hi : (v : ℝ) ≤ 4 := by exact_mod_cast hv4
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlt1 : ((2 - 1 : ℕ) : ℝ) < Real.sqrt v := by
        rw [Nat.cast_one, ← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      exact ⟨hlt1, (Real.sqrt_le_sqrt hv_hi).trans_eq hsqrt4⟩
    rw [hceil, Nat.cast_ofNat]
    interval_cases v <;> split_ifs <;> norm_num
  · have hceil : Nat.ceil (Real.sqrt v) = 3 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      have hv_lo : (5 : ℝ) ≤ v := by exact_mod_cast (by omega : 5 ≤ v)
      have hv_hi : (v : ℝ) ≤ 9 := by exact_mod_cast hv9
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlt2 : ((3 - 1 : ℕ) : ℝ) < Real.sqrt v := by
        rw [show ((3 - 1 : ℕ) : ℝ) = Real.sqrt 4 by norm_num; exact hsqrt4.symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact ⟨hlt2, (Real.sqrt_le_sqrt hv_hi).trans_eq hsqrt9⟩
    rw [hceil, Nat.cast_ofNat]
    interval_cases v <;> split_ifs <;> norm_num

/-- Small-`ε` limit of the asymmetric utility ratio `A^1(Q^*) / A^1_C(d^2, ε)` when `v = d^2`
(`d ≥ 2`) and `ψ` is a SIC state family in dimension `d`. -/
theorem tendsto_quantumAsymmUtility_proposedQLDPMech_div_classicalPUT_one {d : ℕ} (hd : 2 ≤ d)
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    Tendsto
      (fun ε ↦ quantumAsymmUtility (d ^ 2) 1 (proposedQLDPMech ψ ε) /
        classicalAsymmPUT (d ^ 2) 1 ε)
      (nhdsWithin 0 (Ioi 0))
      (nhds (if Even (d ^ 2) then 4 * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 3
        else 4 * (d : ℝ) / ((d : ℝ) ^ 2 + 1))) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hv : 2 ≤ d ^ 2 := by nlinarith
  set a : ℝ := ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 3)
  set b : ℝ := if Even (d ^ 2) then (1 : ℝ) / 8 else (((d ^ 2 : ℕ) : ℝ) ^ 2 - 1) /
    (8 * ((d ^ 2 : ℕ) : ℝ) ^ 2)
  have ha : 0 < a := div_pos (by nlinarith) (by positivity)
  have hb : 0 < b := by
    dsimp only [b]; split_ifs
    · norm_num
    · have : (2 : ℝ) ≤ (d ^ 2 : ℕ) := by exact_mod_cast hv
      exact div_pos (by nlinarith) (by positivity)
  have hab : a / b =
      if Even (d ^ 2) then 4 * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 3
      else 4 * (d : ℝ) / ((d : ℝ) ^ 2 + 1) := by
    dsimp only [a, b]
    split_ifs
    · field_simp [hd_pos.ne']; ring
    · simp only [Nat.cast_pow]
      have hd2_sq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hd4_ne : (d : ℝ) ^ 4 - 1 ≠ 0 := by nlinarith
      field_simp [hd_pos.ne', hd4_ne, (by positivity : (d : ℝ) ^ 2 + 1 ≠ 0)]
      ring
  rw [← hab]
  exact asymptoticsApprox_div_tendsto ha hb
    (asymptoticsApprox_quantumAsymmUtility_proposedQLDPMech_one hd hψ)
    (asymptoticsApprox_classicalAsymmPUT_one hv)

/-- For `d ∈ {2, 3}` (i.e. `v ∈ {4, 9}`), the small-`ε` asymmetric utility ratio limit
exceeds `1`. -/
theorem asymm_asymptotic_ratio_gt_one_of_two_or_three {d : ℕ} (hd : d = 2 ∨ d = 3) :
    1 < (if Even (d ^ 2) then 4 * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 3
      else 4 * (d : ℝ) / ((d : ℝ) ^ 2 + 1)) := by
  rcases hd with rfl | rfl <;> split_ifs <;> norm_num

/-- Symmetric part of Corollary 1: for all `v ≥ 2` and any SIC subset `ψ` in dimension `⌈√v⌉`,
`lim_{ε → 0⁺} S^1(Q^*) / S^1_C(v, ε)` exists, is at least `4(v - 1)/(v ⌈√v⌉)` (even `v`) or
`4v/((v + 1) ⌈√v⌉)` (odd `v`), and strictly exceeds `1` when `3 ≤ v ≤ 9`. -/
theorem corollary_one_symm {v : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin (Nat.ceil (Real.sqrt v)))}
    (hψ : IsSICSubset v (Nat.ceil (Real.sqrt v)) ψ) :
    ∃ L : ℝ,
      Tendsto (fun ε ↦ quantumSymmUtility v 1 (proposedQLDPMech ψ ε) / classicalSymmPUT v 1 ε)
        (nhdsWithin 0 (Ioi 0)) (nhds L) ∧
      (if Even v then 4 * ((v : ℝ) - 1) / ((v : ℝ) * Nat.ceil (Real.sqrt v))
        else 4 * (v : ℝ) / (((v : ℝ) + 1) * Nat.ceil (Real.sqrt v))) ≤ L ∧
      (3 ≤ v → v ≤ 9 → 1 < L) :=
  ⟨_, tendsto_quantumSymmUtility_proposedQLDPMech_div_classicalPUT_one hv hψ, le_rfl,
    fun hv3 hv9 ↦ symm_asymptotic_ratio_gt_one_of_le_nine hv3 hv9⟩

/-- Asymmetric part of Corollary 1: for `v = d^2` (`d ≥ 2`) and any SIC state family `ψ` in
dimension `d`, `lim_{ε → 0⁺} A^1(Q^*) / A^1_C(v, ε)` exists, is at least `4(d^2 - 1)/d^3`
(even `v`) or `4d/(d^2 + 1)` (odd `v`), and strictly exceeds `1` when `v = 4` or `9`. -/
theorem corollary_one_asymm {d : ℕ} (hd : 2 ≤ d)
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    ∃ L : ℝ,
      Tendsto
        (fun ε ↦ quantumAsymmUtility (d ^ 2) 1 (proposedQLDPMech ψ ε) /
          classicalAsymmPUT (d ^ 2) 1 ε)
        (nhdsWithin 0 (Ioi 0)) (nhds L) ∧
      (if Even (d ^ 2) then 4 * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 3
        else 4 * (d : ℝ) / ((d : ℝ) ^ 2 + 1)) ≤ L ∧
      (d ^ 2 = 4 ∨ d ^ 2 = 9 → 1 < L) := by
  refine ⟨_, tendsto_quantumAsymmUtility_proposedQLDPMech_div_classicalPUT_one hd hψ, le_rfl, ?_⟩
  rintro (h4 | h9)
  · have hd2 : d = 2 := by nlinarith
    exact asymm_asymptotic_ratio_gt_one_of_two_or_three (Or.inl hd2)
  · have hd3 : d = 3 := by nlinarith
    exact asymm_asymptotic_ratio_gt_one_of_two_or_three (Or.inr hd3)

end Asymptotics

end Papers.arxiv_2501_10152
