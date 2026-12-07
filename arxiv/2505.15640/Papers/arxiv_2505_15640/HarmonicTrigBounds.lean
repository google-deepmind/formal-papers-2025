module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15640.StringChainModel
public import Mathlib.Topology.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Harmonic Partial-Fraction Series, Trigonometric Bounds, and Non-Nodal Separation

Telescoping harmonic partial-fraction identities, small-angle trigonometric limits, uniform
Jordan-type cosine difference bounds, the finite-`n` counterexample to the upper bound printed on
line 1011, and non-nodal lower bounds for continuous damper positions `p`.

## Main declarations

* Harmonic partial-fraction series (Eqs. (50), (53)): `harmonicNumber`,
  `inv_sq_sub_sq_eq`, `sum_inv_sq_sub_sq_Icc`, `tendsto_sum_inv_sq_sub_sq_Icc`,
  `summable_one_div_sq_sub_sq`, `tsum_inv_sq_sub_sq_Ioi`.
* Trigonometric limits and uniform bounds: `tendsto_nat_div_nat_add_one`,
  `tendsto_nat_add_one_div_nat`, `tendsto_nat_add_one_mul_sin_div`, `tendsto_nat_mul_sin_div`,
  `tendsto_nat_sq_mul_stringEigenfreqNat_sq`, `tendsto_nat_add_one_sq_mul_cos_sub_cos`,
  `two_div_pi_mul_le_sin_of_le_pi`, `abs_cos_sub_cos_ge_of_add_le`,
  `abs_cos_sub_cos_ge_of_add_gt`, `exists_counterexample_gamma_bound_1011`.
* Irrational non-nodal lower bounds (`OptDampPositMC2025.tex` lines 975–981):
  `sin_pi_mul_pos_ne_zero_of_irrational`, `exists_pos_le_sin_sq_of_irrational`,
  `eventually_sin_sq_ge_quarter_of_irrational`.

## Source correspondence

* `OptDampPositMC2025.tex`:
  * Section 3.3 (Eqs. (50), (53), lines 975–1041): `harmonicNumber`,
    `sum_inv_sq_sub_sq_Icc`, `tendsto_sum_inv_sq_sub_sq_Icc`, `summable_one_div_sq_sub_sq`,
    `tsum_inv_sq_sub_sq_Ioi`, `abs_cos_sub_cos_ge_of_add_le`, `abs_cos_sub_cos_ge_of_add_gt`,
    `exists_counterexample_gamma_bound_1011`, `sin_pi_mul_pos_ne_zero_of_irrational`,
    `exists_pos_le_sin_sq_of_irrational`.
  * Section 3.4 (Eq. (59), line 1208): `tendsto_nat_sq_mul_stringEigenfreqNat_sq`.
-/

public section

namespace Papers.arxiv_2505_15640

noncomputable section

open Filter Topology

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Harmonic Numbers and Partial-Fraction Telescoping Series -/

section HarmonicPartialFraction

/-- `m`-th harmonic number `H_m = ∑_{r=1}^m 1 / r`. -/
def harmonicNumber (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, (1 / (r : ℝ))

@[simp] theorem harmonicNumber_zero : harmonicNumber 0 = 0 := by
  simp [harmonicNumber]

theorem harmonicNumber_succ (m : ℕ) :
    harmonicNumber (m + 1) = harmonicNumber m + 1 / ((m : ℝ) + 1) := by
  rw [harmonicNumber, harmonicNumber, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  push_cast; rfl

theorem harmonicNumber_pos {m : ℕ} (hm : 1 ≤ m) : 0 < harmonicNumber m := by
  rw [harmonicNumber]
  exact Finset.sum_pos' (fun r _ ↦ by positivity)
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩, by norm_num⟩

/-- Partial-fraction decomposition `1 / (j² - k²) = (1 / (2k)) * (1 / (j - k) - 1 / (j + k))`. -/
theorem inv_sq_sub_sq_eq {k j : ℝ} (hk : k ≠ 0) (hjk : j ≠ k) (hjk' : j ≠ -k) :
    1 / (j ^ 2 - k ^ 2) = (1 / (2 * k)) * (1 / (j - k) - 1 / (j + k)) := by
  have h1 : j - k ≠ 0 := sub_ne_zero.mpr hjk
  have h2 : j + k ≠ 0 := by intro h; apply hjk'; linarith
  have h3 : j ^ 2 - k ^ 2 ≠ 0 := by
    rw [show j ^ 2 - k ^ 2 = (j - k) * (j + k) by ring]
    exact mul_ne_zero h1 h2
  field_simp; ring

/-- Exact finite telescoping formula for `∑_{j=k+1}^N 1 / (j² - k²)` for `N ≥ 2k`:
`∑_{j=k+1}^N 1 / (j² - k²) = (1 / (2k)) * (H_{2k} - ∑_{r=1}^{2k} 1 / (N - k + r))`. -/
theorem sum_inv_sq_sub_sq_Icc {k N : ℕ} (hk : 1 ≤ k) (hN : 2 * k ≤ N) :
    ∑ j ∈ Finset.Icc (k + 1) N, (1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)) =
      (1 / (2 * (k : ℝ))) *
        (harmonicNumber (2 * k) - ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((N - k + r : ℕ) : ℝ)))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hsplit :
        ∑ j ∈ Finset.Icc (k + 1) (2 * k), (1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)) =
          (1 / (2 * (k : ℝ))) *
            (∑ j ∈ Finset.Icc (k + 1) (2 * k), (1 / ((j : ℝ) - (k : ℝ))) -
              ∑ j ∈ Finset.Icc (k + 1) (2 * k), (1 / ((j : ℝ) + (k : ℝ)))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      exact inv_sq_sub_sq_eq hk_ne (by exact_mod_cast (by omega : j ≠ k))
        (by linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast (by omega : 1 ≤ j),
          show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    have hs1 : ∑ j ∈ Finset.Icc (k + 1) (2 * k), (1 / ((j : ℝ) - (k : ℝ))) =
        ∑ r ∈ Finset.Icc 1 k, (1 / (r : ℝ)) := by
      rw [show Finset.Icc (k + 1) (2 * k) = Finset.image (fun r ↦ r + k) (Finset.Icc 1 k) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
        · intro hm; exact ⟨m - k, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨r, hr, rfl⟩; omega]
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; push_cast; ring_nf
    have hs2 : ∑ j ∈ Finset.Icc (k + 1) (2 * k), (1 / ((j : ℝ) + (k : ℝ))) =
        ∑ r ∈ Finset.Icc (2 * k + 1) (3 * k), (1 / (r : ℝ)) := by
      rw [show Finset.Icc (k + 1) (2 * k) =
          Finset.image (fun r ↦ r - k) (Finset.Icc (2 * k + 1) (3 * k)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
        · intro hm; exact ⟨m + k, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨r, hr, rfl⟩; omega]
      rw [Finset.sum_image (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_ge : k ≤ r := (Finset.mem_Icc.mp hr).1.trans' (by omega)
      rw [Nat.cast_sub hr_ge]; ring_nf
    have hs3 : ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((2 * k - k + r : ℕ) : ℝ))) =
        ∑ r ∈ Finset.Icc (k + 1) (3 * k), (1 / (r : ℝ)) := by
      rw [show Finset.Icc (k + 1) (3 * k) =
          Finset.image (fun r ↦ 2 * k - k + r) (Finset.Icc 1 (2 * k)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
        · intro hm; exact ⟨m - k, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨r, hr, rfl⟩; omega]
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hH2k : harmonicNumber (2 * k) =
        ∑ r ∈ Finset.Icc 1 k, (1 / (r : ℝ)) + ∑ r ∈ Finset.Icc (k + 1) (2 * k), (1 / (r : ℝ)) := by
      rw [harmonicNumber, ← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_Icc] at hx1 hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have htail : ∑ r ∈ Finset.Icc (k + 1) (3 * k), (1 / (r : ℝ)) =
        ∑ r ∈ Finset.Icc (k + 1) (2 * k), (1 / (r : ℝ)) +
          ∑ r ∈ Finset.Icc (2 * k + 1) (3 * k), (1 / (r : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_Icc] at hx1 hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit, hs1, hs2, hs3, hH2k, htail]; congr 1; ring
  | succ d ih =>
    have hle : k + 1 ≤ 2 * k + d + 1 := by omega
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top hle, ih (by omega)]
    have hstep :
        ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((2 * k + d + 1 - k + r : ℕ) : ℝ))) -
          ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((2 * k + d - k + r : ℕ) : ℝ))) =
        1 / (((2 * k + d + 1 + k : ℕ) : ℝ)) - 1 / (((2 * k + d + 1 - k : ℕ) : ℝ)) := by
      have hk1 : 1 ≤ 2 * k := by omega
      have hsub1 : Finset.Icc 1 (2 * k) = insert (2 * k) (Finset.Icc 1 (2 * k - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub2 : Finset.Icc 1 (2 * k) = insert 1 (Finset.Icc 2 (2 * k)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1 : 2 * k ∉ Finset.Icc 1 (2 * k - 1) := by simp; omega
      have hn2 : (1 : ℕ) ∉ Finset.Icc 2 (2 * k) := by simp
      conv_lhs => arg 1; rw [hsub1]
      conv_lhs => arg 2; rw [hsub2]
      rw [Finset.sum_insert hn1, Finset.sum_insert hn2]
      have hshift :
          ∑ r ∈ Finset.Icc 1 (2 * k - 1), (1 / (((2 * k + d + 1 - k + r : ℕ) : ℝ))) =
            ∑ r ∈ Finset.Icc 2 (2 * k), (1 / (((2 * k + d - k + r : ℕ) : ℝ))) := by
        rw [show Finset.Icc 2 (2 * k) =
            Finset.image (fun r ↦ r + 1) (Finset.Icc 1 (2 * k - 1)) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
          · intro hm; exact ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨r, hr, rfl⟩; omega]
        rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 2; omega
      rw [hshift]
      have heq1 : 2 * k + d + 1 - k + 2 * k = 2 * k + d + 1 + k := by omega
      have heq2 : 2 * k + d - k + 1 = 2 * k + d + 1 - k := by omega
      rw [heq1, heq2]; ring
    have hpf := inv_sq_sub_sq_eq (k := (k : ℝ)) (j := ((2 * k + d + 1 : ℕ) : ℝ)) hk_ne
      (by exact_mod_cast (by omega : 2 * k + d + 1 ≠ k))
      (by linarith [show (1 : ℝ) ≤ ((2 * k + d + 1 : ℕ) : ℝ) by
            exact_mod_cast (by omega : 1 ≤ 2 * k + d + 1),
        show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    have hcast1 : ((2 * k + d + 1 : ℕ) : ℝ) - (k : ℝ) = ((2 * k + d + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((2 * k + d + 1 : ℕ) : ℝ) + (k : ℝ) = ((2 * k + d + 1 + k : ℕ) : ℝ) := by
      push_cast; ring
    rw [hpf, hcast1, hcast2]
    calc (1 / (2 * (k : ℝ))) *
          (harmonicNumber (2 * k) -
            ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((2 * k + d - k + r : ℕ) : ℝ)))) +
          (1 / (2 * (k : ℝ))) *
            (1 / (((2 * k + d + 1 - k : ℕ) : ℝ)) - 1 / (((2 * k + d + 1 + k : ℕ) : ℝ)))
        = (1 / (2 * (k : ℝ))) *
            (harmonicNumber (2 * k) -
              (∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((2 * k + d - k + r : ℕ) : ℝ))) +
                (1 / (((2 * k + d + 1 + k : ℕ) : ℝ)) -
                  1 / (((2 * k + d + 1 - k : ℕ) : ℝ))))) := by ring
      _ = (1 / (2 * (k : ℝ))) *
            (harmonicNumber (2 * k) -
              ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((2 * k + d + 1 - k + r : ℕ) : ℝ)))) := by
            congr 2; linarith [hstep]

/-- Convergence `∑_{j=k+1}^N 1 / (j² - k²) → H_{2k} / (2k)` as `N → ∞`. -/
theorem tendsto_sum_inv_sq_sub_sq_Icc {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (k + 1) N, (1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)))
      atTop (nhds ((1 / (2 * (k : ℝ))) * harmonicNumber (2 * k))) := by
  have htail :
      Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((N - k + r : ℕ) : ℝ))))
        atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _r ∈ Finset.Icc 1 (2 * k), (0 : ℝ) by simp]
    refine tendsto_finset_sum_real _ fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hlim : Tendsto (fun N : ℕ ↦ (((N - k + r : ℕ) : ℝ))) atTop atTop := by
      rw [tendsto_natCast_atTop_iff]
      exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun N hN ↦ by omega⟩
    exact tendsto_const_nhds.div_atTop hlim
  have hlim :
      Tendsto (fun N : ℕ ↦
          (1 / (2 * (k : ℝ))) *
            (harmonicNumber (2 * k) - ∑ r ∈ Finset.Icc 1 (2 * k), (1 / (((N - k + r : ℕ) : ℝ)))))
        atTop (nhds ((1 / (2 * (k : ℝ))) * (harmonicNumber (2 * k) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub htail)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * k)] with N hN
  exact (sum_inv_sq_sub_sq_Icc hk hN).symm

/-- Summability of `j ↦ 1 / |j² - k²|` over `{j : ℕ | 1 ≤ j ∧ j ≠ k}`. -/
theorem summable_one_div_sq_sub_sq (k : ℕ) :
    Summable (fun j : ℕ ↦ if 1 ≤ j ∧ j ≠ k then 1 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| else 0) := by
  have hp2 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j - k : ℕ) : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff k]
    refine hp2.congr fun m ↦ ?_
    simp
  have hfin : Summable (fun j : ℕ ↦
      if j ∈ Finset.range (k + 1) then 1 / |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ite_eq_right hj
  refine Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ ?_)
    (hshift.add hfin)
  split_ifs with hjk hmem
  · linarith [show (0 : ℝ) ≤ 1 / ((j - k : ℕ) : ℝ) ^ 2 by positivity]
  · rw [add_zero]
    rcases hjk with ⟨hj1, hjk⟩
    have hgt : k + 1 ≤ j := by simp only [Finset.mem_range] at hmem; omega
    have hpos1 : (0 : ℝ) < ((j - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_sum : ((j - k : ℕ) : ℝ) ≤ (j : ℝ) + (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hpos_diff : (0 : ℝ) < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
      rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) * ((j : ℝ) + (k : ℝ)) by ring]
      rw [Nat.cast_sub (by omega)] at hpos1
      exact mul_pos hpos1 (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (by omega)) (by positivity))
    rw [abs_of_pos hpos_diff]
    refine one_div_le_one_div_of_le (sq_pos_of_pos hpos1) ?_
    rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j - k : ℕ) : ℝ) * ((j : ℝ) + (k : ℝ)) by
      rw [Nat.cast_sub (by omega)]; ring, sq]
    exact mul_le_mul_of_nonneg_left hle_sum hpos1.le
  · positivity
  · positivity

/-- Infinite series evaluation `∑'_{j=k+1}^∞ 1 / (j² - k²) = H_{2k} / (2k)`. -/
theorem tsum_inv_sq_sub_sq_Ioi {k : ℕ} (hk : 1 ≤ k) :
    (∑' j : ℕ, if k < j then 1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) else 0) =
      (1 / (2 * (k : ℝ))) * harmonicNumber (2 * k) := by
  have hsum : Summable (fun j : ℕ ↦ if k < j then 1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) else 0) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_one_div_sq_sub_sq k)
    · split_ifs with hkj
      · have hpos : (0 : ℝ) < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
          have : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hkj
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        positivity
      · exact le_refl 0
    · split_ifs with hkj hjk
      · have hpos : (0 : ℝ) < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
          have : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hkj
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        rw [abs_of_pos hpos]
      · omega
      · positivity
      · exact le_refl 0
  have ht1 := hsum.hasSum.tendsto_sum_nat
  have ht2 := tendsto_sum_inv_sq_sub_sq_Icc hk
  have heq : ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Finset.range N, if k < j then 1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) else 0) =
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), (1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)) := by
    filter_upwards [eventually_ge_atTop (k + 2)] with N hN
    rw [← Finset.sum_filter]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have ht2' :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (k + 1) (N - 1), (1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)))
        atTop (nhds ((1 / (2 * (k : ℝ))) * harmonicNumber (2 * k))) :=
    ht2.comp (tendsto_sub_atTop_nat 1)
  exact tendsto_nhds_unique (ht1.congr' heq) ht2'

end HarmonicPartialFraction

/-! ### 2. Trigonometric Limits, Uniform Jordan Bounds, and Line-1011 Counterexample -/

section TrigonometricAsymptotics

/-- `(n : ℝ) / ((n : ℝ) + 1) → 1` as `n → ∞`. -/
theorem tendsto_nat_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- `((n : ℝ) + 1) / (n : ℝ) → 1` as `n → ∞`. -/
theorem tendsto_nat_add_one_div_nat :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Fundamental small-angle limit `((n : ℝ) + 1) * sin(c / (2(n + 1))) → c / 2`. -/
theorem tendsto_nat_add_one_mul_sin_div (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.sin (c / (2 * ((n : ℝ) + 1))))
      atTop (nhds (c / 2)) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hslope : Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have harg : Tendsto (fun n : ℕ ↦ c / (2 * ((n : ℝ) + 1))) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact div_ne_zero hc (by positivity)
    have hlim := (hslope.comp harg).const_mul (c / 2)
    rw [mul_one] at hlim
    refine hlim.congr fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp

/-- `n * sin(c / (2(n + 1))) → c / 2` as `n → ∞`. -/
theorem tendsto_nat_mul_sin_div (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.sin (c / (2 * ((n : ℝ) + 1))))
      atTop (nhds (c / 2)) := by
  have hmul := tendsto_nat_div_nat_add_one.mul (tendsto_nat_add_one_mul_sin_div c)
  rw [one_mul] at hmul
  refine hmul.congr fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Eq. (59) (`OptDampPositMC2025.tex:1209`): `lim_{n → ∞} n² ω_k(n)² = k² π²`. -/
theorem tendsto_nat_sq_mul_stringEigenfreqNat_sq (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * stringEigenfreqNat n k ^ 2)
      atTop (nhds ((k : ℝ) ^ 2 * Real.pi ^ 2)) := by
  have h1 := (tendsto_nat_mul_sin_div ((k : ℝ) * Real.pi)).pow 2
  have hlim := h1.const_mul 4
  have hval : 4 * ((k : ℝ) * Real.pi / 2) ^ 2 = (k : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [stringEigenfreqNat_def]; ring

private lemma cos_sub_cos_grid (j k n : ℕ) :
    Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
      Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)) =
    -2 * Real.sin (((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) *
      Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) := by
  rw [Real.cos_sub_cos]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have harg1 : (Real.pi * (j : ℝ) / ((n : ℝ) + 1) + Real.pi * (k : ℝ) / ((n : ℝ) + 1)) / 2 =
      ((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) := by field_simp
  have harg2 : (Real.pi * (j : ℝ) / ((n : ℝ) + 1) - Real.pi * (k : ℝ) / ((n : ℝ) + 1)) / 2 =
      ((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) := by field_simp
  rw [harg1, harg2]

/-- Asymptotic cosine difference:
`((n : ℝ) + 1)² * (cos(π j / (n + 1)) - cos(π k / (n + 1))) → π² (k² - j²) / 2`. -/
theorem tendsto_nat_add_one_sq_mul_cos_sub_cos (j k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
        (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))
      atTop (nhds (Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2)) := by
  have h1 := tendsto_nat_add_one_mul_sin_div (((j : ℝ) + (k : ℝ)) * Real.pi)
  have h2 := tendsto_nat_add_one_mul_sin_div (((k : ℝ) - (j : ℝ)) * Real.pi)
  have hlim := (h1.mul h2).const_mul 2
  have hval :
      2 * ((((j : ℝ) + (k : ℝ)) * Real.pi / 2) * (((k : ℝ) - (j : ℝ)) * Real.pi / 2)) =
        Real.pi ^ 2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) / 2 := by ring
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [cos_sub_cos_grid,
    show ((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) =
      -(((k : ℝ) - (j : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) by ring,
    Real.sin_neg]
  ring

/-- Symmetric Jordan inequality on `[0, π]`: `(2 / π) * min x (π - x) ≤ sin x`. -/
theorem two_div_pi_mul_le_sin_of_le_pi {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    (2 / Real.pi) * min x (Real.pi - x) ≤ Real.sin x := by
  by_cases hhalf : x ≤ Real.pi / 2
  · have hmin : min x (Real.pi - x) = x := min_eq_left (by linarith)
    rw [hmin]; exact Real.mul_le_sin hx0 hhalf
  · push Not at hhalf
    have hmin : min x (Real.pi - x) = Real.pi - x := min_eq_right (by linarith)
    rw [hmin, ← Real.sin_pi_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)

private lemma abs_sin_eq_sin_abs_of_abs_le_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    |Real.sin y| = Real.sin |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at hy))]
  · have hy_nonneg : 0 ≤ -y := neg_nonneg.mpr h
    have hy_le : -y ≤ Real.pi := by rwa [abs_of_nonpos h] at hy
    have hsin_nn : 0 ≤ Real.sin (-y) := Real.sin_nonneg_of_nonneg_of_le_pi hy_nonneg hy_le
    calc |Real.sin y| = |-Real.sin (-y)| := by rw [← Real.sin_neg, neg_neg]
      _ = |Real.sin (-y)| := abs_neg _
      _ = Real.sin (-y) := abs_of_nonneg hsin_nn
      _ = Real.sin |y| := by rw [abs_of_nonpos h]

/-- Uniform cosine difference lower bound in the lower spectral half `j + k ≤ n + 1`. -/
theorem abs_cos_sub_cos_ge_of_add_le {j k n : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (_hjk : j ≠ k)
    (hadd : j + k ≤ n + 1) :
    2 * |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| / ((n : ℝ) + 1) ^ 2 ≤
      |Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))| := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_le : ((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hcast : (j : ℝ) + (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hadd
    nlinarith [Real.pi_pos]
  have hdiff_le : |(j : ℝ) - (k : ℝ)| * Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hcast : (j : ℝ) + (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hadd
    have habs : |(j : ℝ) - (k : ℝ)| ≤ (j : ℝ) + (k : ℝ) := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity,
        show (0 : ℝ) ≤ (k : ℝ) by positivity]
    nlinarith [Real.pi_pos]
  have hs1 : ((j : ℝ) + (k : ℝ)) / ((n : ℝ) + 1) ≤
      Real.sin (((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) := by
    have h := Real.mul_le_sin (by positivity) hsum_le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (2 / Real.pi) * (((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) =
        ((j : ℝ) + (k : ℝ)) / ((n : ℝ) + 1) := by field_simp
    rwa [heq] at h
  have hs2 : |(j : ℝ) - (k : ℝ)| / ((n : ℝ) + 1) ≤
      |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)))| := by
    have h := Real.mul_le_sin (by positivity) hdiff_le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (2 / Real.pi) * (|(j : ℝ) - (k : ℝ)| * Real.pi / (2 * ((n : ℝ) + 1))) =
        |(j : ℝ) - (k : ℝ)| / ((n : ℝ) + 1) := by field_simp
    rw [heq] at h
    have habs_arg : |((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))| ≤ Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)]
      linarith [Real.pi_pos]
    conv_rhs =>
      rw [abs_sin_eq_sin_abs_of_abs_le_pi habs_arg, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)]
    exact h
  rw [cos_sub_cos_grid, abs_mul, abs_mul, abs_neg, abs_two,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
  calc 2 * |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| / ((n : ℝ) + 1) ^ 2
      = 2 * (((j : ℝ) + (k : ℝ)) / ((n : ℝ) + 1)) * (|(j : ℝ) - (k : ℝ)| / ((n : ℝ) + 1)) := by
          rw [show (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) + (k : ℝ)) * ((j : ℝ) - (k : ℝ)) by ring,
            abs_mul, abs_of_pos (by positivity)]
          field_simp
    _ ≤ 2 * Real.sin (((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) *
          |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)))| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 two_pos.le) hs2
          (div_nonneg (abs_nonneg _) hn1_pos.le)
          (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith [Real.pi_pos])))

/-- Uniform cosine difference lower bound in the upper spectral tail `j + k > n + 1` when
`1 ≤ k ≤ s`, `j ≤ n`, and `4s ≤ n + 1`. -/
theorem abs_cos_sub_cos_ge_of_add_gt {j k s n : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) (hjn : j ≤ n)
    (hadd : n + 1 < j + k) (hn4s : 4 * s ≤ n + 1) :
    (1 : ℝ) / 2 ≤
      |Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))| := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1_le_s : 1 ≤ s := le_trans hk1 hks
  have hs1 : (1 : ℝ) / 2 ≤ Real.sin (((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) := by
    have hθ_le_pi : ((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (j : ℝ) + (k : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        exact_mod_cast (by omega : j + k ≤ 2 * (n + 1))
      nlinarith [Real.pi_pos]
    have hmin_ge : Real.pi / 4 ≤
        min (((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)))
          (Real.pi - ((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hcast : (n : ℝ) + 1 ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hadd.le
        nlinarith [Real.pi_pos]
      · have hcast : (j : ℝ) + (k : ℝ) ≤ (n : ℝ) + (s : ℝ) := by
          exact_mod_cast (by omega : j + k ≤ n + s)
        have hcast2 : 4 * (s : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn4s
        rw [le_sub_iff_add_le,
          ← mul_le_mul_iff_right₀ (show (0 : ℝ) < 4 * ((n : ℝ) + 1) by positivity)]
        have hmulL :
            4 * ((n : ℝ) + 1) *
              (Real.pi / 4 + ((j : ℝ) + (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) =
            Real.pi * ((n : ℝ) + 1 + 2 * ((j : ℝ) + (k : ℝ))) := by
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [hmulL]
        nlinarith [Real.pi_pos]
    have h := two_div_pi_mul_le_sin_of_le_pi (by positivity) hθ_le_pi
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hhalf : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by field_simp; norm_num
    nlinarith [show (0 : ℝ) < 2 / Real.pi by positivity]
  have hs2 : (1 : ℝ) / 2 ≤
      |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)))| := by
    have hjk_gt : k < j := by omega
    have hdiff_pos : (0 : ℝ) ≤ ((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) := by
      have : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjk_gt.le
      positivity
    have hdiff_le : ((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have hcast : (j : ℝ) - (k : ℝ) ≤ (n : ℝ) + 1 := by
        linarith [show (j : ℝ) ≤ (n : ℝ) by exact_mod_cast hjn,
          show (0 : ℝ) ≤ (k : ℝ) by positivity]
      nlinarith [Real.pi_pos]
    have h := Real.mul_le_sin hdiff_pos hdiff_le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (2 / Real.pi) * (((j : ℝ) - (k : ℝ)) * Real.pi / (2 * ((n : ℝ) + 1))) =
        ((j : ℝ) - (k : ℝ)) / ((n : ℝ) + 1) := by field_simp
    rw [heq] at h
    have hge_half : (1 : ℝ) / 2 ≤ ((j : ℝ) - (k : ℝ)) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ two_pos hn1_pos]
      have h1 : (n : ℝ) + 1 ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hadd.le
      have h2 : (k : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hks
      have h3 : 4 * (s : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn4s
      linarith
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hdiff_pos (by linarith [Real.pi_pos]))]
    linarith
  rw [cos_sub_cos_grid, abs_mul, abs_mul, abs_neg, abs_two,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by
        rw [div_le_iff₀ (by positivity)]
        have hcast : (j : ℝ) + (k : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
          exact_mod_cast (by omega : j + k ≤ 2 * (n + 1))
        nlinarith [Real.pi_pos]))]
  nlinarith

/-- **Finite-`n` counterexample to the upper bound on line 1011**:
at `n = 2`, `k = 1`, `j = 2`, `p = 1/2`,
`Γ(2, 1, 1/2) = stringEnergyGamma 2 1 2 (1/2) / 2 = 5/8 > 4 / π²`. -/
theorem exists_counterexample_gamma_bound_1011 :
    4 * ((2 : ℝ) + 1) * ((2 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) /
        (Real.pi ^ 2 * (2 : ℝ) * ((2 : ℝ) - (1 : ℝ)) ^ 2 * ((2 : ℝ) + (1 : ℝ)) ^ 2) <
      stringEnergyGamma 2 1 2 (1 / 2) / 2 := by
  have hval : stringEnergyGamma 2 1 2 (1 / 2) / 2 = 5 / 8 := by
    rw [stringEnergyGamma_def]
    push_cast
    rw [show Real.pi * 2 / (2 * 2 + 2) = Real.pi / 3 by ring,
      show Real.pi * 1 / (2 * 2 + 2) = Real.pi / 6 by ring,
      show Real.pi * 2 * 2 * (1 / 2) / (2 + 1) = Real.pi - Real.pi / 3 by ring,
      show Real.pi * 1 * 2 * (1 / 2) / (2 + 1) = Real.pi / 3 by ring,
      show Real.pi * 2 / (2 + 1) = Real.pi - Real.pi / 3 by ring,
      show Real.pi * 1 / (2 + 1) = Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.sin_pi_div_six, Real.cos_pi_div_three,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hrhs :
      4 * ((2 : ℝ) + 1) * ((2 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) /
        (Real.pi ^ 2 * (2 : ℝ) * ((2 : ℝ) - (1 : ℝ)) ^ 2 * ((2 : ℝ) + (1 : ℝ)) ^ 2) =
      4 / Real.pi ^ 2 := by
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp; ring
  rw [hval, hrhs]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end TrigonometricAsymptotics

/-! ### 3. Uniform Non-Nodal Lower Bounds for Irrational Damper Position `p` -/

section NonNodalSeparation

/-- For any irrational damper position `p` (`p ∉ ℚ`) and mode `1 ≤ k`, `sin(π k p) ≠ 0`
(`OptDampPositMC2025.tex` lines 975–981). -/
theorem sin_pi_mul_pos_ne_zero_of_irrational {p : ℝ} (hp : Irrational p) {k : ℕ} (hk : 1 ≤ k) :
    Real.sin (Real.pi * (k : ℝ) * p) ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : ((k : ℝ) * p) * Real.pi = (m : ℝ) * Real.pi := by linarith [hm]
  have hkp : (k : ℝ) * p = (m : ℝ) := mul_right_cancel₀ Real.pi_ne_zero heq
  have hp_rat : p = (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [mul_comm] at hkp
    exact (eq_div_iff hk_ne).mpr hkp
  exact hp ⟨(m : ℚ) / (k : ℚ), hp_rat.symm⟩

/-- **Uniform lower positivity (`OptDampPositMC2025.tex` lines 975–981)**:
for any irrational damper position `p` and spectral cutoff `s`, there exists `ε > 0` such that
`sin²(π k p) ≥ ε` for all `k ∈ {1, …, s}`. -/
theorem exists_pos_le_sin_sq_of_irrational {p : ℝ} (hp : Irrational p) (s : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ Finset.Icc 1 s, ε ≤ Real.sin (Real.pi * (k : ℝ) * p) ^ 2 := by
  by_cases hs : 1 ≤ s
  · have hne : (Finset.Icc 1 s).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩⟩
    refine ⟨(Finset.Icc 1 s).inf' hne (fun k ↦ Real.sin (Real.pi * (k : ℝ) * p) ^ 2), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro k hk
      exact sq_pos_of_ne_zero
        (sin_pi_mul_pos_ne_zero_of_irrational hp (Finset.mem_Icc.mp hk).1)
    · intro k hk
      exact Finset.inf'_le _ hk
  · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    have := (Finset.mem_Icc.mp hk).1
    have := (Finset.mem_Icc.mp hk).2
    omega

/-- Under `Irrational p`, for all sufficiently large `n`,
`sin²(π k n p / (n + 1)) ≥ (1 / 4) sin²(π k p) > 0` uniformly for `1 ≤ k ≤ s`. -/
theorem eventually_sin_sq_ge_quarter_of_irrational {p : ℝ} (hp : Irrational p) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 1 s,
      (1 / 4) * Real.sin (Real.pi * (k : ℝ) * p) ^ 2 ≤
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 := by
  rw [eventually_all_finset]
  intro k hk
  have hne : Real.sin (Real.pi * (k : ℝ) * p) ≠ 0 :=
    sin_pi_mul_pos_ne_zero_of_irrational hp (Finset.mem_Icc.mp hk).1
  have hpos : 0 < Real.sin (Real.pi * (k : ℝ) * p) ^ 2 := sq_pos_of_ne_zero hne
  have harg : Tendsto (fun n : ℕ ↦ Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1))
      atTop (nhds (Real.pi * (k : ℝ) * p)) := by
    have hlim := tendsto_nat_div_nat_add_one.const_mul (Real.pi * (k : ℝ) * p)
    rw [mul_one] at hlim
    refine hlim.congr fun n ↦ ?_; ring
  have hsq : Tendsto (fun n : ℕ ↦ Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)
      atTop (nhds (Real.sin (Real.pi * (k : ℝ) * p) ^ 2)) :=
    (Real.continuous_sin.tendsto _ |>.comp harg).pow 2
  filter_upwards [hsq.eventually (Ici_mem_nhds
    (by linarith : (1 / 4) * Real.sin (Real.pi * (k : ℝ) * p) ^ 2 <
      Real.sin (Real.pi * (k : ℝ) * p) ^ 2))] with n hn
  exact hn

end NonNodalSeparation

end

end Papers.arxiv_2505_15640
