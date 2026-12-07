module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Coherence and Transients in
   Nonlocally Coupled Dissipative Kicked Rotors", arXiv:2506.10828 (v2),
   https://arxiv.org/abs/2506.10828, DOI: https://doi.org/10.1103/652d-6vhw. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10828.Criticality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Wavenumber Selection and Quantitative Regime Witnesses (`N = 100`)

Formalizes the wavenumber-selection analysis and quantitative regime bounds at `N = 100`
from Section III.A of Jin Yan, *Coherence and Transients in Nonlocally Coupled Dissipative Kicked
Rotors*, `arXiv:2506.10828v2`:
- Non-realizability of wavenumber `l = 1` for `1 ≤ Pc ≤ 49` (`Pc < N / 2`, matching Fig. 3),
  together with the exact boundary classification at `Pc = 50 = N / 2` where
  `S_50(2π / 100) = -1 = S_min` ties all 50 odd wavenumbers (`Section II` and `Section III.A`).
- Exact symmetry reduction and rigorous Taylor enclosure proving that `l = 2` minimizes
  `S_32(2π l / 100)` over `l ∈ Fin 100`, with `-6.9435 < S_min < -6.9420` (`S_min ≈ -6.94219`)
  and `1.3147 < K_crit < 1.3148` (`K ≈ 1.31`) at `(γ, K₀) = (0.8, 2)`.
- Joint non-vacuity and upper-branch stability witness for `(γ, K₀, N, Pc) = (0.8, 2, 100, 32)`.

## Main declarations

- `Papers.arxiv_2506_10828.cosineSum_hundred_one_fifty`: boundary value `S_50(2π / 100) = -1`.
- `Papers.arxiv_2506_10828.discreteCosineSumMin_hundred_fifty`:
  `S_min = -1` at `(N, Pc) = (100, 50)`.
- `Papers.arxiv_2506_10828.cosineSum_hundred_one_fifty_eq_min`: at `Pc = 50 = N / 2`, `l = 1`
  non-uniquely attains `S_min = -1` alongside every odd wavenumber.
- `Papers.arxiv_2506_10828.not_isMin_wavenumber_one_of_hundred`: `l = 1` does not minimize
  `S_Pc(2π l / 100)` when `1 ≤ Pc ≤ 49`.
- `Papers.arxiv_2506_10828.paper_N100_Pc32_l2_min_and_approx`: global discrete minimality of
  `l = 2` at `(N, Pc) = (100, 32)` and enclosures for `S_min` and `K_crit`.
- `Papers.arxiv_2506_10828.paper_N100_Pc32_witness`: joint non-vacuity witness at
  `(γ, K₀, N, Pc) = (0.8, 2, 100, 32)`.

## Source correspondence

- `nonlocal_ckr_PRE_final.tex`, Section II (line 54), Section III.A (`Eq. (2)`, lines 93–107;
  `Fig. 1`, lines 83–88), and `Fig. 3` caption (line 131).

## Formalization Notes

- **Boundary tie at `Pc = 50 = N / 2` (`Section II` line 54, `Section III.A` line 106, `Fig. 3`
  line 131)**: `not_isMin_wavenumber_one_of_hundred` covers `1 ≤ Pc ≤ 49` (`Pc < N / 2`, matching
  `Fig. 3`). At `Pc = 50 = N / 2`, `S_50(2π l / 100)` evaluates to `50` (`l = 0`), `0` (nonzero
  even `l`), and `-1` (odd `l`), so `l = 1` ties all 50 odd wavenumbers at `S_min = -1`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_10828

open Real

section ModeSelection

/-- Half-period antisymmetry for `N = 100`: `cos (2π k / 100) + cos (2π (50 - k) / 100) = 0`. -/
private lemma cos_hundred_symm (k : ℕ) (hk : k ≤ 50) :
    Real.cos (2 * Real.pi * (k : ℝ) / 100) +
      Real.cos (2 * Real.pi * ((50 - k : ℕ) : ℝ) / 100) = 0 := by
  rw [Nat.cast_sub hk]
  push_cast
  have harg : 2 * Real.pi * ((50 : ℝ) - (k : ℝ)) / 100 =
      Real.pi - 2 * Real.pi * (k : ℝ) / 100 := by ring
  rw [harg, Real.cos_pi_sub]
  ring

private lemma cos_hundred_pos {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 24) :
    0 < Real.cos (2 * Real.pi * (k : ℝ) / 100) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have hpos : (0 : ℝ) < 2 * Real.pi * (k : ℝ) / 100 := by positivity
    linarith [Real.pi_pos]
  · have hk_le : (k : ℝ) ≤ 24 := Nat.cast_le.mpr hk2
    have hmul : 2 * Real.pi * (k : ℝ) ≤ 2 * Real.pi * 24 :=
      mul_le_mul_of_nonneg_left hk_le (by positivity)
    linarith [Real.pi_pos]

private lemma cosineSum_hundred_one_pos {Pc : ℕ} (hPc1 : 1 ≤ Pc) (hPc2 : Pc ≤ 48) :
    0 < cosineSum Pc (2 * Real.pi * ((1 : ℕ) : ℝ) / (100 : ℝ)) := by
  have hw : 2 * Real.pi * ((1 : ℕ) : ℝ) / (100 : ℝ) = 2 * Real.pi / 100 := by norm_num
  rw [cosineSum_def, hw]
  by_cases hle25 : Pc ≤ 25
  · have h25 : Real.cos (2 * Real.pi / 100 * (25 : ℝ)) = 0 := by
      have ha : 2 * Real.pi / 100 * (25 : ℝ) = Real.pi / 2 := by ring
      rw [ha, Real.cos_pi_div_two]
    have hnonneg : ∀ k ∈ Finset.Icc (1 : ℕ) Pc,
        0 ≤ Real.cos (2 * Real.pi / 100 * (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hk25 : k = 25
      · subst hk25
        norm_num
        exact le_of_eq h25.symm
      · have hk24 : k ≤ 24 := by omega
        have hpos := cos_hundred_pos hk.1 hk24
        have ha : 2 * Real.pi / 100 * (k : ℝ) = 2 * Real.pi * (k : ℝ) / 100 := by ring
        rw [ha]
        exact hpos.le
    refine Finset.sum_pos' hnonneg ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hPc1⟩, ?_⟩
    have ha : 2 * Real.pi / 100 * ((1 : ℕ) : ℝ) = 2 * Real.pi * ((1 : ℕ) : ℝ) / 100 := by ring
    rw [ha]
    exact cos_hundred_pos (le_refl 1) (by omega)
  · push Not at hle25
    have hsplit : Finset.Icc (1 : ℕ) Pc =
        Finset.Icc 1 (50 - Pc - 1) ∪ Finset.Icc (50 - Pc) Pc := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (50 - Pc - 1)) (Finset.Icc (50 - Pc) Pc) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail_zero :
        ∑ k ∈ Finset.Icc (50 - Pc) Pc, Real.cos (2 * Real.pi / 100 * (k : ℝ)) = 0 := by
      have hrev :
          ∑ k ∈ Finset.Icc (50 - Pc) Pc, Real.cos (2 * Real.pi / 100 * (k : ℝ)) =
            ∑ k ∈ Finset.Icc (50 - Pc) Pc,
              Real.cos (2 * Real.pi / 100 * ((50 - k : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun (k : ℕ) _ ↦ 50 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb hab
          rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
          rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
          omega
        · intro b hb
          rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
          exact ⟨50 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_sub_self (by omega)⟩
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
          congr 2
          exact congrArg Nat.cast (Nat.sub_sub_self (by omega)).symm
      have hdouble :
          2 * ∑ k ∈ Finset.Icc (50 - Pc) Pc, Real.cos (2 * Real.pi / 100 * (k : ℝ)) = 0 := by
        calc
          2 * ∑ k ∈ Finset.Icc (50 - Pc) Pc, Real.cos (2 * Real.pi / 100 * (k : ℝ)) =
              (∑ k ∈ Finset.Icc (50 - Pc) Pc, Real.cos (2 * Real.pi / 100 * (k : ℝ))) +
                ∑ k ∈ Finset.Icc (50 - Pc) Pc,
                  Real.cos (2 * Real.pi / 100 * ((50 - k : ℕ) : ℝ)) := by
            nth_rw 1 [two_mul]
            congr 1
          _ = ∑ k ∈ Finset.Icc (50 - Pc) Pc,
                (Real.cos (2 * Real.pi * (k : ℝ) / 100) +
                  Real.cos (2 * Real.pi * ((50 - k : ℕ) : ℝ) / 100)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring_nf
          _ = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
            exact cos_hundred_symm k (by omega)
      linarith
    rw [htail_zero, add_zero]
    refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have ha : 2 * Real.pi / 100 * (k : ℝ) = 2 * Real.pi * (k : ℝ) / 100 := by ring
    rw [ha]
    exact cos_hundred_pos hk1 (by omega)

private lemma cosineSum_hundred_one_forty_nine :
    cosineSum 49 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) = 0 := by
  have hw : 2 * Real.pi * (((1 : Fin 100) : ℕ) : ℝ) / (100 : ℝ) = 2 * Real.pi / 100 := by
    norm_num
  rw [cosineSum_def, hw]
  have hdouble :
      2 * ∑ k ∈ Finset.Icc (1 : ℕ) 49, Real.cos (2 * Real.pi / 100 * (k : ℝ)) = 0 := by
    calc
      2 * ∑ k ∈ Finset.Icc (1 : ℕ) 49, Real.cos (2 * Real.pi / 100 * (k : ℝ)) =
          (∑ k ∈ Finset.Icc (1 : ℕ) 49, Real.cos (2 * Real.pi / 100 * (k : ℝ))) +
            ∑ k ∈ Finset.Icc (1 : ℕ) 49,
              Real.cos (2 * Real.pi / 100 * ((50 - k : ℕ) : ℝ)) := by
        nth_rw 1 [two_mul]
        congr 1
        refine Finset.sum_bij (fun (k : ℕ) _ ↦ 50 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb hab
          rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
          rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
          omega
        · intro b hb
          rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
          exact ⟨50 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_sub_self (by omega)⟩
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
          congr 2
          exact congrArg Nat.cast (Nat.sub_sub_self (by omega)).symm
      _ = ∑ k ∈ Finset.Icc (1 : ℕ) 49,
            (Real.cos (2 * Real.pi * (k : ℝ) / 100) +
              Real.cos (2 * Real.pi * ((50 - k : ℕ) : ℝ) / 100)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
      _ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
        exact cos_hundred_symm k (by omega)
  linarith

/-- Sharpness at the boundary `Pc = 50 = N / 2`: `S_50(2π / 100) = -1` (since `S_49(2π / 100) = 0`
and `cos(π) = -1`), whereas for `Pc ≤ 49`, `l = 1` never realizes `S_min`. -/
theorem cosineSum_hundred_one_fifty :
    cosineSum 50 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) = -1 := by
  have hsplit : Finset.Icc (1 : ℕ) 50 = insert 50 (Finset.Icc 1 49) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (50 : ℕ) ∉ Finset.Icc 1 49 := by simp
  have hstep :
      cosineSum 50 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) =
        Real.cos (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ) * ((50 : ℕ) : ℝ)) +
          cosineSum 49 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) := by
    simp only [cosineSum_def, hsplit, Finset.sum_insert hnotmem]
  have h50 : 2 * Real.pi * (((1 : Fin 100) : ℕ) : ℝ) / (100 : ℝ) * ((50 : ℕ) : ℝ) = Real.pi := by
    have hval1 : (((1 : Fin 100) : ℕ) : ℝ) = 1 := by norm_num
    have hval50 : ((50 : ℕ) : ℝ) = 50 := by norm_num
    rw [hval1, hval50]
    ring
  rw [hstep, h50, Real.cos_pi, cosineSum_hundred_one_forty_nine, add_zero]

/-- For `N = 100` and any `1 ≤ Pc ≤ 49` (`Pc < N / 2`, matching `Fig. 3` at
`nonlocal_ckr_PRE_final.tex:131`), wavenumber `l = 1` never realizes the minimum of
`S(2π l / 100)` (`Section III.A`): for `1 ≤ Pc ≤ 48`, `S(2π / 100) > 0 ≥ S(π)`, and at
`Pc = 49`, `S(2π / 100) = 0 > -1 = S(π)`. -/
theorem not_isMin_wavenumber_one_of_hundred {Pc : ℕ} (hPc1 : 1 ≤ Pc) (hPc2 : Pc ≤ 49) :
    cosineSum Pc (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) ≠
      discreteCosineSumMin 100 Pc := by
  by_cases h48 : Pc ≤ 48
  · have hpos : 0 < cosineSum Pc (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) :=
      cosineSum_hundred_one_pos hPc1 h48
    have hmin_le : discreteCosineSumMin 100 Pc ≤ 0 :=
      discreteCosineSumMin_le_zero_of_even (by decide) (by decide) Pc
    linarith
  · have h49 : Pc = 49 := by omega
    subst h49
    rw [cosineSum_hundred_one_forty_nine]
    have hmin_le : discreteCosineSumMin 100 49 ≤
        cosineSum 49 (2 * Real.pi * ((50 : Fin 100) : ℕ) / (100 : ℝ)) :=
      discreteCosineSumMin_le 100 49 50
    have hpi : 2 * Real.pi * (((50 : Fin 100) : ℕ) : ℝ) / (100 : ℝ) = Real.pi := by
      have hval : (((50 : Fin 100) : ℕ) : ℝ) = 50 := by norm_num
      rw [hval]
      ring
    rw [hpi, cosineSum_pi] at hmin_le
    have hev : ¬ Even 49 := by decide
    simp [hev] at hmin_le
    linarith

/-- Exact evaluation of `S_50(2π l / 100)` for every discrete mode `l : Fin 100`: `50` at `l = 0`,
`0` for nonzero even `l`, and `-1` for odd `l`. -/
theorem cosineSum_hundred_fifty_eq (l : Fin 100) :
    cosineSum 50 (2 * Real.pi * (l : ℕ) / (100 : ℝ)) =
      if l = 0 then 50 else if Even (l : ℕ) then 0 else -1 := by
  by_cases hl0 : l = 0
  · subst hl0
    simp
  · have hl_pos : 0 < (l : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hl0 (Fin.ext h))
    have hl_lt : (l : ℕ) < 100 := l.isLt
    set w : ℝ := 2 * Real.pi * (l : ℕ) / (100 : ℝ)
    have hw_half : w / 2 = (l : ℕ) * Real.pi / 100 := by
      dsimp [w]
      ring
    have hsin_pos : 0 < Real.sin (w / 2) := by
      rw [hw_half]
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < (l : ℕ) := Nat.cast_pos.mpr hl_pos
        positivity
      · have : ((l : ℕ) : ℝ) < 100 := Nat.cast_lt.mpr hl_lt
        nlinarith [Real.pi_pos]
    have hsin_ne : Real.sin (w / 2) ≠ 0 := hsin_pos.ne'
    rw [cosineSum_eq_div_sin 50 hsin_ne]
    have h50w : ((50 : ℕ) : ℝ) * w / 2 = (l : ℕ) * (Real.pi / 2) := by
      dsimp [w]
      ring
    have h51w : (((50 : ℕ) : ℝ) + 1) * w / 2 = (l : ℕ) * (Real.pi / 2) + w / 2 := by
      dsimp [w]
      norm_num
      ring
    rw [h50w, h51w]
    simp only [hl0, ↓reduceIte]
    by_cases hev : Even (l : ℕ)
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨m, hm⟩
      have harg : ((l : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
        have hm' : ((l : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : (l : ℕ) = 2 * m)
        rw [hm']
        ring
      rw [harg, Real.sin_nat_mul_pi, zero_mul, zero_div]
    · simp only [hev, ↓reduceIte]
      rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
      have harg : ((l : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi + Real.pi / 2 := by
        have hm' : ((l : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        rw [hm']
        ring
      have hsin_val : Real.sin ((m : ℝ) * Real.pi + Real.pi / 2) = (-1 : ℝ) ^ m := by
        rw [Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      have hcos_val :
          Real.cos (((m : ℝ) * Real.pi + Real.pi / 2) + w / 2) =
            -((-1 : ℝ) ^ m * Real.sin (w / 2)) := by
        have hre : ((m : ℝ) * Real.pi + Real.pi / 2) + w / 2 =
            ((m : ℝ) * Real.pi + w / 2) + Real.pi / 2 := by ring
        rw [hre, Real.cos_add_pi_div_two, Real.sin_add, Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi, zero_mul, zero_add]
      rw [harg, hsin_val, hcos_val]
      have hsq : (-1 : ℝ) ^ m * -((-1 : ℝ) ^ m * Real.sin (w / 2)) = -Real.sin (w / 2) := by
        have hp : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          (-1 : ℝ) ^ m * -((-1 : ℝ) ^ m * Real.sin (w / 2)) =
              -(((((-1 : ℝ) ^ m) * (-1 : ℝ) ^ m) * Real.sin (w / 2))) := by ring
          _ = -(1 * Real.sin (w / 2)) := by rw [hp]
          _ = -Real.sin (w / 2) := by ring
      rw [hsq, neg_div_self hsin_ne]

/-- At `(N, Pc) = (100, 50)`, the discrete cosine-sum minimum is `S_min = -1`. -/
theorem discreteCosineSumMin_hundred_fifty : discreteCosineSumMin 100 50 = -1 := by
  apply le_antisymm
  · have hle : discreteCosineSumMin 100 50 ≤
        cosineSum 50 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) := by
      simpa using discreteCosineSumMin_le 100 50 1
    rwa [cosineSum_hundred_one_fifty] at hle
  · rcases exists_eq_discreteCosineSumMin 100 50 with ⟨l, hl⟩
    rw [← hl]
    have hval : cosineSum 50 (2 * Real.pi * (l : ℕ) / ((100 : ℕ) : ℝ)) =
        if l = 0 then 50 else if Even (l : ℕ) then 0 else -1 := by
      simpa using cosineSum_hundred_fifty_eq l
    rw [hval]
    split_ifs <;> norm_num

/-- At `(N, Pc) = (100, 50)`, every odd wavenumber `l : Fin 100` attains `S_min = -1`. -/
theorem cosineSum_hundred_fifty_eq_min_of_odd (l : Fin 100) (hl : Odd (l : ℕ)) :
    cosineSum 50 (2 * Real.pi * (l : ℕ) / (100 : ℝ)) = discreteCosineSumMin 100 50 := by
  have hl0 : l ≠ 0 := by
    intro h
    subst h
    simp at hl
  have hnot : ¬ Even (l : ℕ) := Nat.not_even_iff_odd.mpr hl
  rw [cosineSum_hundred_fifty_eq l, discreteCosineSumMin_hundred_fifty]
  simp [hl0, hnot]

/-- At the upper coupling-range boundary `Pc = 50 = N / 2` (`Section II` line 54), wavenumber
`l = 1` attains `S_min = -1` non-uniquely, tying all 50 odd wavenumbers (`Section III.A` line
106). -/
theorem cosineSum_hundred_one_fifty_eq_min :
    cosineSum 50 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) =
      discreteCosineSumMin 100 50 ∧
    (∃ l : Fin 100, l ≠ 1 ∧
      cosineSum 50 (2 * Real.pi * (l : ℕ) / (100 : ℝ)) =
        discreteCosineSumMin 100 50) := by
  refine ⟨cosineSum_hundred_fifty_eq_min_of_odd 1 (by decide),
    ⟨3, by decide, cosineSum_hundred_fifty_eq_min_of_odd 3 (by decide)⟩⟩

/-- 4th-order Taylor upper bound `cos x ≤ 1 - x^2 / 2 + x^4 / 24` for `x ≥ 0`. -/
private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono :
      MonotoneOn (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hderiv :
        HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert h using 1
      norm_num
      ring
    rw [hderiv.deriv]
    linarith [Real.sin_ge_sub_cube ht.le]
  have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h
  linarith

/-- 6th-order Taylor lower bound `cos x ≥ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720` for `x ≥ 0`. -/
private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hg2_mono :
      MonotoneOn (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hderiv :
        HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
      have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert h using 1
      · ext u
        norm_num
      · norm_num
        ring
    rw [hderiv.deriv]
    linarith [cos_le_taylor4 ht.le]
  have hg2 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have h := hg2_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero, Real.sin_zero] at h
    linarith
  have hg3_mono :
      MonotoneOn (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
        (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hderiv :
        HasDerivAt (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
          ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
      have h := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      convert h using 1
      norm_num
      ring
    rw [hderiv.deriv]
    linarith [hg2 t ht.le]
  have h := hg3_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h
  linarith

/-- Symmetric 8-term reduction for `cosineSum 32 (2 * π * 2 / 100)`:
pairing `k ∈ 1..7` with `25 + k ∈ 26..32` and `k ∈ 8..17` with `25 - k ∈ 17..8` reduces the sum
to `∑ m ∈ Icc 0 7, -cos (m * π / 25)`. -/
private lemma cosineSum_32_two_eq :
    cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) =
      ∑ m ∈ Finset.Icc (0 : ℕ) 7, -Real.cos ((m : ℝ) * Real.pi / 25) := by
  have hw : 2 * Real.pi * (((2 : Fin 100) : ℕ) : ℝ) / (100 : ℝ) = Real.pi / 25 := by
    norm_num
    ring
  rw [cosineSum_def, hw]
  have hsplit1 : Finset.Icc (1 : ℕ) 32 =
      Finset.Icc (1 : ℕ) 7 ∪ Finset.Icc (8 : ℕ) 17 ∪ Finset.Icc (18 : ℕ) 25 ∪
        Finset.Icc (26 : ℕ) 32 := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj1 : Disjoint (Finset.Icc (1 : ℕ) 7) (Finset.Icc (8 : ℕ) 17) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  have hdisj2 : Disjoint (Finset.Icc (1 : ℕ) 7 ∪ Finset.Icc (8 : ℕ) 17)
      (Finset.Icc (18 : ℕ) 25) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_Icc] at hk1 hk2
    omega
  have hdisj3 : Disjoint
      (Finset.Icc (1 : ℕ) 7 ∪ Finset.Icc (8 : ℕ) 17 ∪ Finset.Icc (18 : ℕ) 25)
      (Finset.Icc (26 : ℕ) 32) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit1, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hcancel_1_7 :
      ∑ k ∈ Finset.Icc (26 : ℕ) 32, Real.cos (Real.pi / 25 * (k : ℝ)) =
        -∑ k ∈ Finset.Icc (1 : ℕ) 7, Real.cos (Real.pi / 25 * (k : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ k - 25)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact ⟨m + 25, by simp; omega, by omega⟩)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.cast_sub (by omega : 25 ≤ k)]
    push_cast
    have harg : Real.pi / 25 * ((k : ℝ) - 25) = Real.pi / 25 * (k : ℝ) - Real.pi := by ring
    rw [harg, Real.cos_sub_pi]
    ring
  have hcancel_8_17 :
      ∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * (k : ℝ)) = 0 := by
    have hdouble :
        2 * ∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * (k : ℝ)) = 0 := by
      have hrev :
          ∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * (k : ℝ)) =
            ∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * ((25 - k : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ 25 - k)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
          (fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            exact ⟨25 - m, by simp; omega, by omega⟩)
          fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        congr 2
        exact congrArg Nat.cast (Nat.sub_sub_self (by omega)).symm
      calc
        2 * ∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * (k : ℝ)) =
            (∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * (k : ℝ))) +
              ∑ k ∈ Finset.Icc (8 : ℕ) 17, Real.cos (Real.pi / 25 * ((25 - k : ℕ) : ℝ)) := by
          nth_rw 1 [two_mul]
          congr 1
        _ = ∑ k ∈ Finset.Icc (8 : ℕ) 17,
              (Real.cos (Real.pi / 25 * (k : ℝ)) +
                Real.cos (Real.pi / 25 * ((25 - k : ℕ) : ℝ))) := by
          rw [← Finset.sum_add_distrib]
        _ = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [Nat.cast_sub (by omega : k ≤ 25)]
          push_cast
          have harg : Real.pi / 25 * ((25 : ℝ) - (k : ℝ)) =
              Real.pi - Real.pi / 25 * (k : ℝ) := by ring
          rw [harg, Real.cos_pi_sub]
          ring
    linarith
  have hmid :
      ∑ k ∈ Finset.Icc (18 : ℕ) 25, Real.cos (Real.pi / 25 * (k : ℝ)) =
        ∑ m ∈ Finset.Icc (0 : ℕ) 7, -Real.cos ((m : ℝ) * Real.pi / 25) := by
    refine Finset.sum_bij (fun k _ ↦ 25 - k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact ⟨25 - m, by simp; omega, by omega⟩)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.cast_sub (by omega : k ≤ 25)]
    push_cast
    have harg : Real.pi / 25 * (k : ℝ) = Real.pi - ((25 : ℝ) - (k : ℝ)) * Real.pi / 25 := by ring
    rw [harg, Real.cos_pi_sub]
  rw [hcancel_1_7, hcancel_8_17, add_zero, hmid]
  ring

/-- Rigorous enclosure of `S_32(2π * 2 / 100)` (Section III.A, line 104: `S_min ≈ -6.94219`) and
verification that `l = 2` minimizes `S_32(2π l / 100)` on `Fin 100`, yielding
`1.3147 < K_crit < 1.3148` (`K ≈ 1.31`). -/
theorem paper_N100_Pc32_l2_min_and_approx :
    let S2 := cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ))
    let K_crit := periodDoublingCriticalCoupling 100 32 (4 / 5) 2
    (-69435 / 10000 : ℝ) < S2 ∧ S2 < (-69420 / 10000 : ℝ) ∧
      discreteCosineSumMin 100 32 = S2 ∧
      ((13147 / 10000 : ℝ) < K_crit ∧ K_crit < (13148 / 10000 : ℝ)) := by
  have hS2_eq := cosineSum_32_two_eq
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hterm_bnd : ∀ m : ℕ, m ≤ 7 →
      -(1 - ((m : ℝ) * (3141592 / 1000000) / 25) ^ 2 / 2 +
          ((m : ℝ) * (3141593 / 1000000) / 25) ^ 4 / 24) ≤
        -Real.cos ((m : ℝ) * Real.pi / 25) ∧
      -Real.cos ((m : ℝ) * Real.pi / 25) ≤
        -(1 - ((m : ℝ) * (3141593 / 1000000) / 25) ^ 2 / 2 +
          ((m : ℝ) * (3141592 / 1000000) / 25) ^ 4 / 24 -
          ((m : ℝ) * (3141593 / 1000000) / 25) ^ 6 / 720) := by
    intro m _
    set y : ℝ := (m : ℝ) * Real.pi / 25
    set y_lo : ℝ := (m : ℝ) * (3141592 / 1000000) / 25
    set y_hi : ℝ := (m : ℝ) * (3141593 / 1000000) / 25
    have hy0 : 0 ≤ y := by positivity
    have hy_lo0 : 0 ≤ y_lo := by positivity
    have hy_lo_le : y_lo ≤ y := by dsimp [y, y_lo]; gcongr
    have hy_le_hi : y ≤ y_hi := by dsimp [y, y_hi]; gcongr
    have hcos_lb : 1 - y_hi ^ 2 / 2 + y_lo ^ 4 / 24 - y_hi ^ 6 / 720 ≤ Real.cos y := by
      have h1 := cos_ge_taylor6 hy0
      have h2 : y ^ 2 ≤ y_hi ^ 2 := pow_le_pow_left₀ hy0 hy_le_hi 2
      have h4 : y_lo ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hy_lo0 hy_lo_le 4
      have h6 : y ^ 6 ≤ y_hi ^ 6 := pow_le_pow_left₀ hy0 hy_le_hi 6
      linarith
    have hcos_ub : Real.cos y ≤ 1 - y_lo ^ 2 / 2 + y_hi ^ 4 / 24 := by
      have h1 := cos_le_taylor4 hy0
      have h2 : y_lo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hy_lo0 hy_lo_le 2
      have h4 : y ^ 4 ≤ y_hi ^ 4 := pow_le_pow_left₀ hy0 hy_le_hi 4
      linarith
    constructor <;> linarith
  have hS2_lb :
      (-69435 / 10000 : ℝ) < cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) := by
    rw [hS2_eq]
    have hsum :
        (∑ m ∈ Finset.Icc (0 : ℕ) 7,
          -(1 - ((m : ℝ) * (3141592 / 1000000) / 25) ^ 2 / 2 +
              ((m : ℝ) * (3141593 / 1000000) / 25) ^ 4 / 24)) ≤
          ∑ m ∈ Finset.Icc (0 : ℕ) 7, -Real.cos ((m : ℝ) * Real.pi / 25) :=
      Finset.sum_le_sum fun m hm ↦ (hterm_bnd m (Finset.mem_Icc.mp hm).2).1
    have hnum : (-69435 / 10000 : ℝ) <
        ∑ m ∈ Finset.Icc (0 : ℕ) 7,
          -(1 - ((m : ℝ) * (3141592 / 1000000) / 25) ^ 2 / 2 +
              ((m : ℝ) * (3141593 / 1000000) / 25) ^ 4 / 24) := by
      rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
      norm_num
    linarith
  have hS2_ub :
      cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) < (-69420 / 10000 : ℝ) := by
    rw [hS2_eq]
    have hsum :
        ∑ m ∈ Finset.Icc (0 : ℕ) 7, -Real.cos ((m : ℝ) * Real.pi / 25) ≤
          ∑ m ∈ Finset.Icc (0 : ℕ) 7,
            -(1 - ((m : ℝ) * (3141593 / 1000000) / 25) ^ 2 / 2 +
              ((m : ℝ) * (3141592 / 1000000) / 25) ^ 4 / 24 -
              ((m : ℝ) * (3141593 / 1000000) / 25) ^ 6 / 720) :=
      Finset.sum_le_sum fun m hm ↦ (hterm_bnd m (Finset.mem_Icc.mp hm).2).2
    have hnum :
        ∑ m ∈ Finset.Icc (0 : ℕ) 7,
          -(1 - ((m : ℝ) * (3141593 / 1000000) / 25) ^ 2 / 2 +
            ((m : ℝ) * (3141592 / 1000000) / 25) ^ 4 / 24 -
            ((m : ℝ) * (3141593 / 1000000) / 25) ^ 6 / 720) < (-69420 / 10000 : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
      norm_num
    linarith
  have hall : ∀ l : Fin 100,
      cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) ≤
        cosineSum 32 (2 * Real.pi * (l : ℕ) / (100 : ℝ)) := by
    have hlb_sin : ∀ {w : ℝ}, 0 < Real.sin (w / 2) →
        -(1 / 2) - 1 / (2 * Real.sin (w / 2)) ≤ cosineSum 32 w := by
      intro w hsin
      rw [cosineSum_eq_div_sin 32 hsin.ne']
      have htrig : Real.sin ((32 : ℝ) * w / 2) * Real.cos (((32 : ℝ) + 1) * w / 2) =
          (Real.sin (((32 : ℝ) + 1 / 2) * w) - Real.sin (w / 2)) / 2 := by
        rw [Real.sin_sub_sin]
        have ha : (((32 : ℝ) + 1 / 2) * w - w / 2) / 2 = (32 : ℝ) * w / 2 := by ring
        have hb : (((32 : ℝ) + 1 / 2) * w + w / 2) / 2 = ((32 : ℝ) + 1) * w / 2 := by ring
        rw [ha, hb]
        ring
      have hcast : ((32 : ℕ) : ℝ) = (32 : ℝ) := by norm_num
      rw [hcast, htrig]
      have hdiv : -(1 / 2) - 1 / (2 * Real.sin (w / 2)) =
          (-1 - Real.sin (w / 2)) / 2 / Real.sin (w / 2) := by
        field_simp [hsin.ne']
        ring
      rw [hdiv]
      refine div_le_div_of_nonneg_right ?_ hsin.le
      linarith [Real.neg_one_le_sin (((32 : ℝ) + 1 / 2) * w)]
    have hlow_half : ∀ k : ℕ, k ≤ 50 →
        cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) ≤
          cosineSum 32 (2 * Real.pi * (k : ℝ) / (100 : ℝ)) := by
      intro k hk50
      by_cases hk0 : k = 0
      · subst hk0
        have harg : 2 * Real.pi * ((0 : ℕ) : ℝ) / (100 : ℝ) = 0 := by norm_num
        rw [harg, cosineSum_eval_zero]
        linarith
      · by_cases hk1 : k = 1
        · subst hk1
          have hpos := cosineSum_hundred_one_pos (Pc := 32) (by decide) (by decide)
          linarith
        · by_cases hk2 : k = 2
          · subst hk2
            have harg : 2 * Real.pi * (((2 : Fin 100) : ℕ) : ℝ) / (100 : ℝ) =
                2 * Real.pi * ((2 : ℕ) : ℝ) / (100 : ℝ) := by norm_num
            rw [harg]
          · have hk3 : 3 ≤ k := by omega
            set w : ℝ := 2 * Real.pi * (k : ℝ) / (100 : ℝ)
            have hw_half : w / 2 = (k : ℝ) * Real.pi / 100 := by dsimp [w]; ring
            have hw0 : 0 ≤ w / 2 := by rw [hw_half]; positivity
            have hw_pi2 : w / 2 ≤ Real.pi / 2 := by
              rw [hw_half]
              have hk_le : (k : ℝ) ≤ 50 := Nat.cast_le.mpr hk50
              nlinarith [Real.pi_pos]
            by_cases hk4 : k = 3
            · subst hk4
              have hsin_lb : (88 / 1000 : ℝ) < Real.sin (w / 2) := by
                have hgt := Real.sin_gt_sub_cube (show 0 < w / 2 by rw [hw_half]; positivity)
                have hw3_lo : (9 / 100 : ℝ) < w / 2 := by rw [hw_half]; linarith
                have hw3_hi : w / 2 < (95 / 1000 : ℝ) := by rw [hw_half]; linarith
                have hpow : (w / 2) ^ 3 ≤ (95 / 1000 : ℝ) ^ 3 :=
                  pow_le_pow_left₀ hw0 hw3_hi.le 3
                linarith
              have hlb := hlb_sin (by linarith : 0 < Real.sin (w / 2))
              have hinv : 1 / (2 * Real.sin (w / 2)) ≤ 1 / (2 * (88 / 1000 : ℝ)) :=
                one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
            · have hk4ge : 4 ≤ k := by omega
              have hmul_sin := Real.mul_le_sin hw0 hw_pi2
              have hsin_lb : (8 / 100 : ℝ) ≤ Real.sin (w / 2) := by
                have h2pi : 2 / Real.pi * (w / 2) = (k : ℝ) / 50 := by
                  rw [hw_half]
                  field_simp [Real.pi_pos.ne']
                  norm_num
                rw [h2pi] at hmul_sin
                have hk_r : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk4ge
                linarith
              have hlb := hlb_sin (by linarith : 0 < Real.sin (w / 2))
              have hinv : 1 / (2 * Real.sin (w / 2)) ≤ 1 / (2 * (8 / 100 : ℝ)) :=
                one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
    intro l
    by_cases hl50 : (l : ℕ) ≤ 50
    · exact hlow_half (l : ℕ) hl50
    · have hl_lt : (l : ℕ) < 100 := l.isLt
      have hsymm :
          cosineSum 32 (2 * Real.pi * ((l : ℕ) : ℝ) / (100 : ℝ)) =
            cosineSum 32 (2 * Real.pi * ((100 - (l : ℕ) : ℕ) : ℝ) / (100 : ℝ)) := by
        simp only [cosineSum_def]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Nat.cast_sub hl_lt.le]
        push_cast
        have harg :
            2 * Real.pi * ((100 : ℝ) - ((l : ℕ) : ℝ)) / 100 * (m : ℝ) =
              ((m : ℤ) : ℝ) * (2 * Real.pi) -
                2 * Real.pi * ((l : ℕ) : ℝ) / 100 * (m : ℝ) := by
          push_cast
          ring
        rw [harg]
        have heq :
            Real.cos (((m : ℤ) : ℝ) * (2 * Real.pi) -
                2 * Real.pi * ((l : ℕ) : ℝ) / 100 * (m : ℝ)) =
              Real.cos (-(2 * Real.pi * ((l : ℕ) : ℝ) / 100 * (m : ℝ)) +
                ((m : ℤ) : ℝ) * (2 * Real.pi)) := by
          ring_nf
        rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [hsymm]
      exact hlow_half (100 - (l : ℕ)) (by omega)
  have hmin_eq :
      discreteCosineSumMin 100 32 =
        cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) := by
    apply le_antisymm
    · exact discreteCosineSumMin_le 100 32 2
    · rcases exists_eq_discreteCosineSumMin 100 32 with ⟨l₀, hl₀⟩
      rw [← hl₀]
      exact hall l₀
  refine ⟨hS2_lb, hS2_ub, hmin_eq, ?_⟩
  have hK_eq :
      periodDoublingCriticalCoupling 100 32 (4 / 5) 2 =
        (8 / 5 : ℝ) * ((32 : ℝ) / ((32 : ℝ) -
          cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)))) := by
    rw [periodDoublingCriticalCoupling_def, hmin_eq]
    norm_num
  rw [hK_eq]
  have hden_pos : (0 : ℝ) <
      (32 : ℝ) - cosineSum 32 (2 * Real.pi * ((2 : Fin 100) : ℕ) / (100 : ℝ)) := by
    linarith
  constructor
  · rw [← mul_div_assoc, lt_div_iff₀ hden_pos]
    nlinarith
  · rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
    nlinarith

/-- Joint non-vacuity and parameter-regime witness for the paper's main example
`(γ, K₀, N, Pc) = (0.8, 2, 100, 32)` (Section III.A, `Fig. 1` at lines 83–88):
1. `K_crit > 0` (`periodDoublingCriticalCoupling 100 32 (4/5) 2 > 0`);
2. Every upper eigenvalue satisfies `‖λ_l^+‖ < 1` at `K = K_crit`;
3. `K_crit` satisfies `K_crit ≤ 2(1 + γ) - K₀` (actually `< 1.6`, since `S_min ≤ 0`);
4. Wavenumber `l = 1` does not achieve `S_min`. -/
theorem paper_N100_Pc32_witness :
    let γ : ℝ := 4 / 5
    let K₀ : ℝ := 2
    let K_crit : ℝ := periodDoublingCriticalCoupling 100 32 γ K₀
    0 < K_crit ∧
      K_crit ≤ 2 * (1 + γ) - K₀ ∧
      (∀ l : Fin 100,
        ‖modeEigenvaluePlus γ
          (modeCouplingCoeff K₀ K_crit 32 (2 * Real.pi * (l : ℕ) / (100 : ℝ)))‖ < 1) ∧
      cosineSum 32 (2 * Real.pi * ((1 : Fin 100) : ℕ) / (100 : ℝ)) ≠
        discreteCosineSumMin 100 32 := by
  have hN : (2 : ℕ) ≤ 100 := by decide
  have heven : Even (100 : ℕ) := by decide
  have hPc : (1 : ℕ) ≤ 32 := by decide
  have hK_pos : 0 < periodDoublingCriticalCoupling 100 32 (4 / 5) 2 :=
    periodDoublingCriticalCoupling_pos hN heven hPc (by norm_num)
  have hle0 : discreteCosineSumMin 100 32 ≤ 0 :=
    discreteCosineSumMin_le_zero_of_even hN heven 32
  have hden_ge : (32 : ℝ) ≤ (32 : ℝ) - discreteCosineSumMin 100 32 := by linarith
  have hden_pos : (0 : ℝ) < (32 : ℝ) - discreteCosineSumMin 100 32 := by linarith
  have hfrac : (32 : ℝ) / ((32 : ℝ) - discreteCosineSumMin 100 32) ≤ 1 := by
    rw [div_le_one hden_pos]
    exact hden_ge
  refine ⟨hK_pos, ?_, ?_, not_isMin_wavenumber_one_of_hundred (by decide) (by decide)⟩
  · rw [periodDoublingCriticalCoupling_def]
    have hcoeff : (0 : ℝ) ≤ 2 * (1 + (4 / 5 : ℝ)) - 2 := by norm_num
    nlinarith
  · intro l
    exact norm_modeEigenvaluePlus_lt_one (by norm_num) (by norm_num) (by norm_num) hK_pos hPc _

end ModeSelection

end Papers.arxiv_2506_10828
