module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhang, Tao Xiao, Weizong Wang, Bijiao
   He, "Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
   Particle-in-Cell Simulations", arXiv:2510.17580 (v2), https://arxiv.org/abs/2510.17580, DOI:
   https://doi.org/10.3390/computation14010013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17580.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PIC Right-Hand-Side Sampling Normalization, 1D Continuum Ratio, and RHS Calibration

Formalization of the particle-in-cell (PIC) cloud-in-cell right-hand-side (RHS) sampling
properties, 1D continuum deposition ratio, and `δ̄`-calibration accuracy from `arXiv:2510.17580v2`
(*Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in Particle-in-Cell
Simulations*, Kai Zhang, Tao Xiao, Weizong Wang, and Bijiao He).

## Main results

- `Papers.arxiv_2510_17580.sum_tentWeight1D_subcellCenter1D` and
  `Papers.arxiv_2510_17580.sum_tentWeight_subcellCenter`: exact partition-of-unity weight
  normalization for subcell-center virtual particles in 1D and arbitrary dimension `D`.
- `Papers.arxiv_2510_17580.picSampledRhs_const`,
  `Papers.arxiv_2510_17580.rhsRatio_picSampledRhs_const`,
  `Papers.arxiv_2510_17580.picUniformRatio_eq_one_of_interior`, and
  `Papers.arxiv_2510_17580.picUniformRatio_lt_one`: exact derivation of the locally uniform RHS
  inaccuracy ratio `δ̄` and proof that `δ̄ ∈ (0, 1]` with `δ̄ < 1` whenever the boundary truncates
  at least one subcell center.
- `Papers.arxiv_2510_17580.rhsRatio1DIntegral_const`,
  `Papers.arxiv_2510_17580.uniformRhsRatio1D_strictMonoOn`, and
  `Papers.arxiv_2510_17580.abs_rhsRatio1DIntegral_sub_uniformRhsRatio1D_le`: closed-form 1D
  continuum ratio `δ̄(θ) = -θ² / 2 + θ + 1 / 2`, its monotonicity on `[0, 1]`, and the `O(Δ)`
  approximation bound for Lipschitz and `C¹` source terms.
- `Papers.arxiv_2510_17580.calibratedRhs_picSampledRhs_const` and
  `Papers.arxiv_2510_17580.abs_calibratedRhs_picSampledRhs_sub_le`: exact recovery of constant
  RHS values and `δ̄`-independent `O(Δ)` error bound for the calibrated RHS `b̃ = b̄ / δ̄`.

## Source correspondence

- `KaiZhang_MainTEXT.tex`, Section 2.2 (`\label{eqn:rhs_calc}`, Eqs. (5)–(8)): subcell PIC
  weight normalization,
  1D deposition integral, and locally uniform RHS ratio `δ̄`.
- `KaiZhang_MainTEXT.tex`, Section 4.1 and Conclusion:
  `O(Δ)` agreement between `δ_i` and `δ̄(θ)` on refined grids.
- `KaiZhang_MainTEXT.tex`, Section 4.2.2 (`\label{subsec:overall_accuracy}`, Tables 3–5):
  exactness and accuracy of the calibrated near-boundary RHS `b̃ = b̄ / δ̄`.
-/

public section

namespace Papers.arxiv_2510_17580

open MeasureTheory Set

/-! ### 1D and Multi-D Subcell PIC Weight Normalization (Section 2.2, Eqs. (5) & (8)) -/

/-- Every 1D subcell center `subcellCenter1D Δ X l m` lies strictly inside `(X - Δ, X + Δ)`. -/
theorem subcellCenter1D_mem_Ioo {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) (l : ℕ)
    (m : Fin (2 ^ (l + 1))) :
    subcellCenter1D Δ X l m ∈ Ioo (X - Δ) (X + Δ) := by
  rw [subcellCenter1D_apply, mem_Ioo]
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm_lt_nat : (m : ℕ) < 2 * 2 ^ l := by
    simpa [pow_succ'] using m.isLt
  have hm_le : (m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ l := by
    exact_mod_cast Nat.succ_le_of_lt hm_lt_nat
  have hstep : 0 < Δ / (2 : ℝ) ^ l := div_pos hΔ h2l
  constructor
  · have : 0 < ((m : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l) := by positivity
    linarith
  · have hcoeff : (m : ℝ) + 1 / 2 < 2 * (2 : ℝ) ^ l := by linarith
    have hmul : ((m : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l) < 2 * (2 : ℝ) ^ l * (Δ / (2 : ℝ) ^ l) :=
      mul_lt_mul_of_pos_right hcoeff hstep
    have hcancel : 2 * (2 : ℝ) ^ l * (Δ / (2 : ℝ) ^ l) = 2 * Δ := by
      field_simp [h2l.ne']
    linarith

/-- The 1D cloud-in-cell tent weight is strictly positive at every subcell center. -/
theorem tentWeight1D_subcellCenter1D_pos {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) (l : ℕ)
    (m : Fin (2 ^ (l + 1))) :
    0 < tentWeight1D Δ X (subcellCenter1D Δ X l m) := by
  rw [tentWeight1D_apply]
  have hmem := subcellCenter1D_mem_Ioo hΔ X l m
  rw [mem_Ioo] at hmem
  have habs : |subcellCenter1D Δ X l m - X| < Δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiv : |subcellCenter1D Δ X l m - X| / Δ < 1 := (div_lt_one hΔ).mpr habs
  linarith

/-- The 1D cloud-in-cell tent weight is at most `1` at every subcell center. -/
theorem tentWeight1D_subcellCenter1D_le_one {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) (l : ℕ)
    (m : Fin (2 ^ (l + 1))) :
    tentWeight1D Δ X (subcellCenter1D Δ X l m) ≤ 1 := by
  rw [tentWeight1D_apply]
  have hdiv : 0 ≤ |subcellCenter1D Δ X l m - X| / Δ := div_nonneg (abs_nonneg _) hΔ.le
  linarith

private lemma tentWeight1D_subcellCenter1D_left {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) (l : ℕ)
    (k : Fin (2 ^ l)) :
    tentWeight1D Δ X
        (subcellCenter1D Δ X l (finCongr (by ring : 2 ^ l + 2 ^ l = 2 ^ (l + 1))
          (Fin.castAdd (2 ^ l) k))) =
      ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ l := by
  rw [tentWeight1D_apply, subcellCenter1D_apply]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hdiff :
      X - Δ + ((k : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l) - X =
        Δ * (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ l - 1) := by
    field_simp [h2l.ne']
    ring
  have hfrac_lt : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ l < 1 := by
    rw [div_lt_one h2l]
    linarith
  rw [hdiff, abs_of_neg (mul_neg_of_pos_of_neg hΔ (by linarith))]
  field_simp [hΔ.ne']
  ring

private lemma tentWeight1D_subcellCenter1D_right {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) (l : ℕ)
    (k : Fin (2 ^ l)) :
    tentWeight1D Δ X
        (subcellCenter1D Δ X l (finCongr (by ring : 2 ^ l + 2 ^ l = 2 ^ (l + 1))
          (Fin.natAdd (2 ^ l) k))) =
      1 - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ l := by
  rw [tentWeight1D_apply, subcellCenter1D_apply]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hdiff :
      X - Δ + ((2 : ℝ) ^ l + (k : ℝ) + 1 / 2) * (Δ / (2 : ℝ) ^ l) - X =
        Δ * (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ l) := by
    field_simp [h2l.ne']
    ring
  have hfrac_pos : 0 < ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ l := by positivity
  rw [hdiff, abs_of_pos (mul_pos hΔ hfrac_pos)]
  field_simp [hΔ.ne']

/-- Partition-of-unity normalization of 1D subcell cloud-in-cell weights:
`(1 / 2 ^ l) * ∑ m : Fin (2 ^ (l + 1)), tentWeight1D Δ X (subcellCenter1D Δ X l m) = 1`. -/
theorem sum_tentWeight1D_subcellCenter1D {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) (l : ℕ) :
    (1 / (2 : ℝ) ^ l) *
      ∑ m : Fin (2 ^ (l + 1)), tentWeight1D Δ X (subcellCenter1D Δ X l m) = 1 := by
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hlen : 2 ^ l + 2 ^ l = 2 ^ (l + 1) := by ring
  have hreindex :
      ∑ m : Fin (2 ^ (l + 1)), tentWeight1D Δ X (subcellCenter1D Δ X l m) =
        ∑ m : Fin (2 ^ l + 2 ^ l),
          tentWeight1D Δ X (subcellCenter1D Δ X l (finCongr hlen m)) :=
    (Equiv.sum_comp (finCongr hlen)
      (fun m ↦ tentWeight1D Δ X (subcellCenter1D Δ X l m))).symm
  rw [hreindex, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  have hpair :
      ∑ k : Fin (2 ^ l),
          (tentWeight1D Δ X (subcellCenter1D Δ X l (finCongr hlen (Fin.castAdd (2 ^ l) k))) +
            tentWeight1D Δ X (subcellCenter1D Δ X l (finCongr hlen (Fin.natAdd (2 ^ l) k)))) =
        (2 : ℝ) ^ l := by
    simp_rw [tentWeight1D_subcellCenter1D_left hΔ X l, tentWeight1D_subcellCenter1D_right hΔ X l,
      add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpair]
  field_simp [h2l.ne']

/-- The tensor-product cloud-in-cell tent weight is strictly positive at every multi-dimensional
subcell center. -/
theorem tentWeight_subcellCenter_pos {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (idx : Fin D → Fin (2 ^ (l + 1))) :
    0 < tentWeight D Δ X (subcellCenter D l Δ X idx) := by
  rw [tentWeight_apply]
  exact Finset.prod_pos fun d _ ↦ by
    rw [subcellCenter_apply]
    exact tentWeight1D_subcellCenter1D_pos hΔ (X d) l (idx d)

/-- The tensor-product cloud-in-cell tent weight is at most `1` at every multi-dimensional
subcell center. -/
theorem tentWeight_subcellCenter_le_one {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (idx : Fin D → Fin (2 ^ (l + 1))) :
    tentWeight D Δ X (subcellCenter D l Δ X idx) ≤ 1 := by
  rw [tentWeight_apply]
  suffices h : ∀ s : Finset (Fin D),
      ∏ d ∈ s, tentWeight1D Δ (X d) (subcellCenter D l Δ X idx d) ≤ 1 from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert d s hd ih =>
    rw [Finset.prod_insert hd, subcellCenter_apply]
    have hpos := (tentWeight1D_subcellCenter1D_pos hΔ (X d) l (idx d)).le
    have hle := tentWeight1D_subcellCenter1D_le_one hΔ (X d) l (idx d)
    have hprod_nonneg : 0 ≤ ∏ d' ∈ s, tentWeight1D Δ (X d') (subcellCenter D l Δ X idx d') :=
      Finset.prod_nonneg fun d' _ ↦ by
        rw [subcellCenter_apply]
        exact (tentWeight1D_subcellCenter1D_pos hΔ (X d') l (idx d')).le
    nlinarith

/-- Partition-of-unity normalization of multi-dimensional subcell cloud-in-cell weights in
arbitrary dimension `D`:
`(1 / (2 ^ l) ^ D) * ∑ idx, tentWeight D Δ X (subcellCenter D l Δ X idx) = 1`. -/
theorem sum_tentWeight_subcellCenter {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ) :
    (1 / ((2 : ℝ) ^ l) ^ D) *
      ∑ idx : Fin D → Fin (2 ^ (l + 1)),
        tentWeight D Δ X (subcellCenter D l Δ X idx) = 1 := by
  have hprod_sum :
      (∑ idx : Fin D → Fin (2 ^ (l + 1)), tentWeight D Δ X (subcellCenter D l Δ X idx)) =
        ∏ d : Fin D, ∑ m : Fin (2 ^ (l + 1)),
          tentWeight1D Δ (X d) (subcellCenter1D Δ (X d) l m) := by
    simp_rw [tentWeight_apply, subcellCenter_apply]
    exact (Fintype.prod_sum
      (fun d m ↦ tentWeight1D Δ (X d) (subcellCenter1D Δ (X d) l m))).symm
  have hscale : (1 / ((2 : ℝ) ^ l) ^ D) = ∏ _d : Fin D, (1 / (2 : ℝ) ^ l) := by
    simp [Finset.prod_const, Finset.card_univ]
  rw [hprod_sum, hscale, ← Finset.prod_mul_distrib]
  simp_rw [sum_tentWeight1D_subcellCenter1D hΔ _ l, Finset.prod_const_one]

/-- Under a locally uniform RHS `b ≡ c`, the PIC sampled RHS equals `c * picUniformRatio`. -/
theorem picSampledRhs_const (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ) (Ω : (Fin D → ℝ) → ℝ) (c : ℝ) :
    picSampledRhs D l Δ X Ω (fun _ ↦ c) = c * picUniformRatio D l Δ X Ω := by
  rw [picSampledRhs_def, picUniformRatio_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs <;> ring

/-- Exact derivation of `\label{eqn:delta}` from `\label{eqn:rhs_calc}`: for a nonzero constant
RHS `b ≡ c`, `rhsRatio (picSampledRhs D l Δ X Ω (fun _ ↦ c)) c = picUniformRatio D l Δ X Ω`. -/
theorem rhsRatio_picSampledRhs_const (D l : ℕ) (Δ : ℝ) (X : Fin D → ℝ) (Ω : (Fin D → ℝ) → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    rhsRatio (picSampledRhs D l Δ X Ω (fun _ ↦ c)) c = picUniformRatio D l Δ X Ω := by
  rw [rhsRatio_apply, picSampledRhs_const]
  exact mul_div_cancel_left₀ (picUniformRatio D l Δ X Ω) hc

/-- At an interior node where all subcell centers lie inside the physical domain (`0 ≤ Ω`),
the locally uniform PIC ratio equals `1`. -/
theorem picUniformRatio_eq_one_of_interior {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) (hInt : ∀ idx, 0 ≤ Ω (subcellCenter D l Δ X idx)) :
    picUniformRatio D l Δ X Ω = 1 := by
  rw [picUniformRatio_def]
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hInt _))), ← Finset.mul_sum]
  exact sum_tentWeight_subcellCenter hΔ D l X

/-- At an interior node (`0 ≤ Ω` on all subcell centers), virtual-particle PIC sampling recovers a
constant RHS `b ≡ c` without error. -/
theorem picSampledRhs_const_of_interior {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) (hInt : ∀ idx, 0 ≤ Ω (subcellCenter D l Δ X idx)) (c : ℝ) :
    picSampledRhs D l Δ X Ω (fun _ ↦ c) = c := by
  rw [picSampledRhs_const, picUniformRatio_eq_one_of_interior hΔ D l X Ω hInt, mul_one]

/-- The locally uniform PIC ratio `δ̄` is always nonnegative for `0 < Δ`. -/
theorem picUniformRatio_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) :
    0 ≤ picUniformRatio D l Δ X Ω := by
  rw [picUniformRatio_def]
  refine Finset.sum_nonneg fun idx _ ↦ ?_
  split_ifs
  · exact mul_nonneg (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx).le
  · exact le_rfl

/-- The locally uniform PIC ratio `δ̄` is at most `1` for `0 < Δ`. -/
theorem picUniformRatio_le_one {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) :
    picUniformRatio D l Δ X Ω ≤ 1 := by
  rw [picUniformRatio_def]
  calc
    (∑ idx : Fin D → Fin (2 ^ (l + 1)),
        if 0 ≤ Ω (subcellCenter D l Δ X idx) then
          (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)
        else 0)
      ≤ ∑ idx : Fin D → Fin (2 ^ (l + 1)),
          (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx) := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx).le
    _ = (1 / ((2 : ℝ) ^ l) ^ D) *
          ∑ idx : Fin D → Fin (2 ^ (l + 1)), tentWeight D Δ X (subcellCenter D l Δ X idx) := by
        rw [Finset.mul_sum]
    _ = 1 := sum_tentWeight_subcellCenter hΔ D l X

/-- If at least one subcell center lies inside the computational domain (`0 ≤ Ω`), then `0 < δ̄`. -/
theorem picUniformRatio_pos {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) (hIn : ∃ idx, 0 ≤ Ω (subcellCenter D l Δ X idx)) :
    0 < picUniformRatio D l Δ X Ω := by
  rw [picUniformRatio_def]
  rcases hIn with ⟨idx₀, hidx₀⟩
  refine Finset.sum_pos'
    (fun idx _ ↦ by
      split_ifs
      · exact mul_nonneg (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx).le
      · exact le_rfl)
    ⟨idx₀, Finset.mem_univ idx₀, by
      simp only [hidx₀, ↓reduceIte]
      exact mul_pos (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx₀)⟩

/-- Whenever the Dirichlet boundary truncates at least one subcell center (`Ω < 0`), the locally
uniform PIC ratio satisfies `δ̄ < 1` (confirming `δ̄ ∈ (0, 1)` at cut boundary nodes). -/
theorem picUniformRatio_lt_one {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) (hOut : ∃ idx, Ω (subcellCenter D l Δ X idx) < 0) :
    picUniformRatio D l Δ X Ω < 1 := by
  rw [picUniformRatio_def]
  rcases hOut with ⟨idx₀, hidx₀⟩
  calc
    (∑ idx : Fin D → Fin (2 ^ (l + 1)),
        if 0 ≤ Ω (subcellCenter D l Δ X idx) then
          (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)
        else 0)
      < ∑ idx : Fin D → Fin (2 ^ (l + 1)),
          (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx) := by
        refine Finset.sum_lt_sum
          (fun idx _ ↦ by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx).le)
          ⟨idx₀, Finset.mem_univ idx₀, by
            simp only [not_le.mpr hidx₀, ↓reduceIte]
            exact mul_pos (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx₀)⟩
    _ = (1 / ((2 : ℝ) ^ l) ^ D) *
          ∑ idx : Fin D → Fin (2 ^ (l + 1)), tentWeight D Δ X (subcellCenter D l Δ X idx) := by
        rw [Finset.mul_sum]
    _ = 1 := sum_tentWeight_subcellCenter hΔ D l X

/-! ### 1D Continuum Deposition Integral and Closed-Form `δ̄(θ)` (Section 2.2 & Section 4.1) -/

private lemma integral_id_eq (a b : ℝ) : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1
    · ext t
      simp [sq]
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable a b)]
  ring

private lemma integral_left_tent_1D {Δ : ℝ} (hΔ : Δ ≠ 0) (Xi : ℝ) :
    (∫ x in (Xi - Δ)..Xi, (x - (Xi - Δ)) / Δ) = Δ / 2 := by
  have hint :
      (∫ x in (Xi - Δ)..Xi, (x - (Xi - Δ)) / Δ) =
        ((∫ x in (Xi - Δ)..Xi, x) - ∫ _x in (Xi - Δ)..Xi, (Xi - Δ)) / Δ := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun x ↦ x) (g := fun _ ↦ Xi - Δ)
        (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
  rw [hint, integral_id_eq, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hΔ]
  ring

private lemma integral_right_tent_1D {Δ : ℝ} (hΔ : Δ ≠ 0) (Xi θ : ℝ) :
    (∫ x in Xi..(Xi + θ * Δ), (Xi + Δ - x) / Δ) = Δ * (θ - θ ^ 2 / 2) := by
  have hint :
      (∫ x in Xi..(Xi + θ * Δ), (Xi + Δ - x) / Δ) =
        ((∫ _x in Xi..(Xi + θ * Δ), (Xi + Δ)) - ∫ x in Xi..(Xi + θ * Δ), x) / Δ := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun _ ↦ Xi + Δ) (g := fun x ↦ x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
  rw [hint, integral_id_eq, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hΔ]
  ring

/-- For a constant source `b ≡ c` and `Δ ≠ 0`, the 1D continuum deposition integral evaluates to
`c * uniformRhsRatio1D θ`. -/
theorem sampledRhs1DIntegral_const {Δ : ℝ} (hΔ : Δ ≠ 0) (Xi θ c : ℝ) :
    sampledRhs1DIntegral Δ Xi θ (fun _ ↦ c) = c * uniformRhsRatio1D θ := by
  rw [sampledRhs1DIntegral_def, uniformRhsRatio1D_apply,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_left_tent_1D hΔ Xi, integral_right_tent_1D hΔ Xi θ]
  field_simp [hΔ]
  ring

/-- Exact derivation of Eq. (7) from Eq. (6):
for a nonzero constant RHS `b ≡ c`,
`rhsRatio1DIntegral Δ Xi θ (fun _ ↦ c) = uniformRhsRatio1D θ`. -/
theorem rhsRatio1DIntegral_const {Δ : ℝ} (hΔ : Δ ≠ 0) (Xi θ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    rhsRatio1DIntegral Δ Xi θ (fun _ ↦ c) = uniformRhsRatio1D θ := by
  rw [rhsRatio1DIntegral_def, sampledRhs1DIntegral_const hΔ Xi θ c]
  exact mul_div_cancel_left₀ _ hc

/-- Limiting value `δ̄(0) = 1 / 2` when the Dirichlet boundary coincides with node `i`. -/
theorem uniformRhsRatio1D_zero : uniformRhsRatio1D 0 = 1 / 2 := by
  rw [uniformRhsRatio1D_apply]
  norm_num

/-- Limiting value `δ̄(1) = 1` when the Dirichlet boundary coincides with neighbor node `i + 1`. -/
theorem uniformRhsRatio1D_one : uniformRhsRatio1D 1 = 1 := by
  rw [uniformRhsRatio1D_apply]
  norm_num

/-- The closed-form 1D ratio `δ̄(θ) = -θ² / 2 + θ + 1 / 2` is strictly increasing on `[0, 1]`. -/
theorem uniformRhsRatio1D_strictMonoOn :
    StrictMonoOn uniformRhsRatio1D (Icc (0 : ℝ) 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [uniformRhsRatio1D_apply, uniformRhsRatio1D_apply]
  have hfactor :
      -(1 / 2 : ℝ) * θ₂ ^ 2 + θ₂ + 1 / 2 - (-(1 / 2 : ℝ) * θ₁ ^ 2 + θ₁ + 1 / 2) =
        (θ₂ - θ₁) * (1 - (θ₁ + θ₂) / 2) := by
    ring
  have hpos : 0 < 1 - (θ₁ + θ₂) / 2 := by linarith [hθ₁.2, hθ₂.2]
  have hprod : 0 < (θ₂ - θ₁) * (1 - (θ₁ + θ₂) / 2) := mul_pos (sub_pos.mpr hlt) hpos
  linarith

/-- For `θ ∈ [0, 1]`, the closed-form 1D ratio `δ̄(θ)` lies in `[1 / 2, 1]`. -/
theorem uniformRhsRatio1D_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    uniformRhsRatio1D θ ∈ Icc (1 / 2 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← uniformRhsRatio1D_zero]
    exact uniformRhsRatio1D_strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ hθ hθ.1
  · rw [← uniformRhsRatio1D_one]
    exact uniformRhsRatio1D_strictMonoOn.monotoneOn hθ ⟨zero_le_one, le_rfl⟩ hθ.2

/-- For `θ ∈ (0, 1)`, the closed-form 1D ratio `δ̄(θ)` lies strictly inside `(1 / 2, 1)`. -/
theorem uniformRhsRatio1D_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    uniformRhsRatio1D θ ∈ Ioo (1 / 2 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← uniformRhsRatio1D_zero]
    exact uniformRhsRatio1D_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  · rw [← uniformRhsRatio1D_one]
    exact uniformRhsRatio1D_strictMonoOn ⟨hθ.1.le, hθ.2.le⟩ ⟨zero_le_one, le_rfl⟩ hθ.2

/-- Quantitative `O(Δ)` error bound between the continuum 1D sampled RHS integral and
`b(X_i) * δ̄(θ)` when `b` is continuous and `L`-Lipschitz at `X_i` on `[X_i - Δ, X_i + θ Δ]`. -/
theorem abs_sampledRhs1DIntegral_sub_mul_uniformRhsRatio1D_le {Δ Xi θ L : ℝ} (hΔ : 0 < Δ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) {b : ℝ → ℝ}
    (hbCont : ContinuousOn b (Icc (Xi - Δ) (Xi + θ * Δ)))
    (hbLip : ∀ x ∈ Icc (Xi - Δ) (Xi + θ * Δ), |b x - b Xi| ≤ L * |x - Xi|) :
    |sampledRhs1DIntegral Δ Xi θ b - b Xi * uniformRhsRatio1D θ| ≤
      L * Δ * uniformRhsRatio1D θ := by
  have hXi_le_right : Xi ≤ Xi + θ * Δ := by nlinarith [hθ.1]
  have hright_le_plus : Xi + θ * Δ ≤ Xi + Δ := by nlinarith [hθ.2]
  have hint1_b : IntervalIntegrable (fun x ↦ b x * ((x - (Xi - Δ)) / Δ)) volume (Xi - Δ) Xi :=
    ((hbCont.mono (Icc_subset_Icc_right hXi_le_right)).mul
      ((continuous_id.sub continuous_const).div_const Δ).continuousOn).intervalIntegrable_of_Icc
      (by linarith)
  have hint1_c :
      IntervalIntegrable (fun x ↦ b Xi * ((x - (Xi - Δ)) / Δ)) volume (Xi - Δ) Xi :=
    (continuous_const.mul ((continuous_id.sub continuous_const).div_const Δ)).intervalIntegrable _ _
  have hint2_b :
      IntervalIntegrable (fun x ↦ b x * ((Xi + Δ - x) / Δ)) volume Xi (Xi + θ * Δ) :=
    ((hbCont.mono (Icc_subset_Icc_left (by linarith))).mul
      ((continuous_const.sub continuous_id).div_const Δ).continuousOn).intervalIntegrable_of_Icc
      hXi_le_right
  have hint2_c :
      IntervalIntegrable (fun x ↦ b Xi * ((Xi + Δ - x) / Δ)) volume Xi (Xi + θ * Δ) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).div_const Δ)).intervalIntegrable _ _
  have hint1_g :
      IntervalIntegrable (fun x ↦ (L * Δ) * ((x - (Xi - Δ)) / Δ)) volume (Xi - Δ) Xi :=
    (continuous_const.mul ((continuous_id.sub continuous_const).div_const Δ)).intervalIntegrable _ _
  have hint2_g :
      IntervalIntegrable (fun x ↦ (L * Δ) * ((Xi + Δ - x) / Δ)) volume Xi (Xi + θ * Δ) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).div_const Δ)).intervalIntegrable _ _
  have hdiff :
      sampledRhs1DIntegral Δ Xi θ b - b Xi * uniformRhsRatio1D θ =
        ((∫ x in (Xi - Δ)..Xi, (b x - b Xi) * ((x - (Xi - Δ)) / Δ)) +
          ∫ x in Xi..(Xi + θ * Δ), (b x - b Xi) * ((Xi + Δ - x) / Δ)) / Δ := by
    rw [← sampledRhs1DIntegral_const hΔ.ne' Xi θ (b Xi), sampledRhs1DIntegral_def,
      sampledRhs1DIntegral_def, ← sub_div, add_sub_add_comm,
      ← intervalIntegral.integral_sub hint1_b hint1_c,
      ← intervalIntegral.integral_sub hint2_b hint2_c]
    congr 2
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
  have hbound1 :
      ‖∫ x in (Xi - Δ)..Xi, (b x - b Xi) * ((x - (Xi - Δ)) / Δ)‖ ≤
        ∫ x in (Xi - Δ)..Xi, (L * Δ) * ((x - (Xi - Δ)) / Δ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hint1_g
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx_mem : x ∈ Icc (Xi - Δ) (Xi + θ * Δ) := ⟨hx.1.le, hx.2.trans hXi_le_right⟩
    have hw : 0 ≤ (x - (Xi - Δ)) / Δ := div_nonneg (by linarith [hx.1]) hΔ.le
    have habs_x : |x - Xi| ≤ Δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right
      ((hbLip x hx_mem).trans (mul_le_mul_of_nonneg_left habs_x hL)) hw
  have hbound2 :
      ‖∫ x in Xi..(Xi + θ * Δ), (b x - b Xi) * ((Xi + Δ - x) / Δ)‖ ≤
        ∫ x in Xi..(Xi + θ * Δ), (L * Δ) * ((Xi + Δ - x) / Δ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hXi_le_right ?_ hint2_g
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx_mem : x ∈ Icc (Xi - Δ) (Xi + θ * Δ) := ⟨by linarith [hx.1], hx.2⟩
    have hw : 0 ≤ (Xi + Δ - x) / Δ := div_nonneg (by linarith [hx.2]) hΔ.le
    have habs_x : |x - Xi| ≤ Δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right
      ((hbLip x hx_mem).trans (mul_le_mul_of_nonneg_left habs_x hL)) hw
  rw [hdiff, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
  calc
    |(∫ x in (Xi - Δ)..Xi, (b x - b Xi) * ((x - (Xi - Δ)) / Δ)) +
        ∫ x in Xi..(Xi + θ * Δ), (b x - b Xi) * ((Xi + Δ - x) / Δ)|
      ≤ |(∫ x in (Xi - Δ)..Xi, (b x - b Xi) * ((x - (Xi - Δ)) / Δ))| +
          |(∫ x in Xi..(Xi + θ * Δ), (b x - b Xi) * ((Xi + Δ - x) / Δ))| := abs_add_le _ _
    _ = ‖∫ x in (Xi - Δ)..Xi, (b x - b Xi) * ((x - (Xi - Δ)) / Δ)‖ +
          ‖∫ x in Xi..(Xi + θ * Δ), (b x - b Xi) * ((Xi + Δ - x) / Δ)‖ := by
        simp [Real.norm_eq_abs]
    _ ≤ (∫ x in (Xi - Δ)..Xi, (L * Δ) * ((x - (Xi - Δ)) / Δ)) +
          ∫ x in Xi..(Xi + θ * Δ), (L * Δ) * ((Xi + Δ - x) / Δ) := add_le_add hbound1 hbound2
    _ = L * Δ * uniformRhsRatio1D θ * Δ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_left_tent_1D hΔ.ne' Xi, integral_right_tent_1D hΔ.ne' Xi θ,
          uniformRhsRatio1D_apply]
        ring

/-- Quantitative `O(Δ)` convergence of the exact 1D continuum RHS ratio `δ_i` to the uniform-RHS
approximation `δ̄(θ)` (Section 4.1, Figure 12, and Conclusion):
`|rhsRatio1DIntegral Δ Xi θ b - uniformRhsRatio1D θ| ≤ (L / |b Xi|) * Δ`. -/
theorem abs_rhsRatio1DIntegral_sub_uniformRhsRatio1D_le {Δ Xi θ L : ℝ} (hΔ : 0 < Δ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) {b : ℝ → ℝ} (hbXi : b Xi ≠ 0)
    (hbCont : ContinuousOn b (Icc (Xi - Δ) (Xi + θ * Δ)))
    (hbLip : ∀ x ∈ Icc (Xi - Δ) (Xi + θ * Δ), |b x - b Xi| ≤ L * |x - Xi|) :
    |rhsRatio1DIntegral Δ Xi θ b - uniformRhsRatio1D θ| ≤ (L / |b Xi|) * Δ := by
  have hbXi_pos : 0 < |b Xi| := abs_pos.mpr hbXi
  have hratio :
      rhsRatio1DIntegral Δ Xi θ b - uniformRhsRatio1D θ =
        (sampledRhs1DIntegral Δ Xi θ b - b Xi * uniformRhsRatio1D θ) / b Xi := by
    rw [rhsRatio1DIntegral_def]
    field_simp [hbXi]
  have hδ_le : uniformRhsRatio1D θ ≤ 1 := (uniformRhsRatio1D_mem_Icc hθ).2
  rw [hratio, abs_div, div_le_iff₀ hbXi_pos]
  calc
    |sampledRhs1DIntegral Δ Xi θ b - b Xi * uniformRhsRatio1D θ|
      ≤ L * Δ * uniformRhsRatio1D θ :=
        abs_sampledRhs1DIntegral_sub_mul_uniformRhsRatio1D_le hΔ hθ hL hbCont hbLip
    _ ≤ L * Δ * 1 := mul_le_mul_of_nonneg_left hδ_le (mul_nonneg hL hΔ.le)
    _ = L / |b Xi| * Δ * |b Xi| := by field_simp [hbXi_pos.ne']

/-- Differentiable (`C¹` / bounded-derivative) corollary of
`abs_rhsRatio1DIntegral_sub_uniformRhsRatio1D_le`: if `b` is differentiable on
`[X_i - Δ, X_i + θ Δ]` with `|deriv b x| ≤ L`, then `|δ_i - δ̄(θ)| ≤ (L / |b X_i|) * Δ`. -/
theorem abs_rhsRatio1DIntegral_sub_uniformRhsRatio1D_le_of_differentiable {Δ Xi θ L : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) {b : ℝ → ℝ} (hbXi : b Xi ≠ 0)
    (hbDiff : ∀ x ∈ Icc (Xi - Δ) (Xi + θ * Δ), DifferentiableAt ℝ b x)
    (hbDeriv : ∀ x ∈ Icc (Xi - Δ) (Xi + θ * Δ), |deriv b x| ≤ L) :
    |rhsRatio1DIntegral Δ Xi θ b - uniformRhsRatio1D θ| ≤ (L / |b Xi|) * Δ := by
  have hXi_mem : Xi ∈ Icc (Xi - Δ) (Xi + θ * Δ) := ⟨by linarith, by nlinarith [hθ.1]⟩
  have hbCont : ContinuousOn b (Icc (Xi - Δ) (Xi + θ * Δ)) :=
    fun x hx ↦ (hbDiff x hx).continuousAt.continuousWithinAt
  refine abs_rhsRatio1DIntegral_sub_uniformRhsRatio1D_le hΔ hθ hL hbXi hbCont ?_
  intro x hx
  have hmvt := (convex_Icc (Xi - Δ) (Xi + θ * Δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := b) (f' := deriv b)
    (fun y hy ↦ (hbDiff y hy).hasDerivAt.hasDerivWithinAt)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbDeriv y hy) hXi_mem hx
  simpa [Real.norm_eq_abs] using hmvt

/-! ### RHS Calibration `b̃ = b̄ / δ̄` Exactness and Accuracy (Section 4.2.2, Tables 3–5) -/

/-- Exactness of RHS calibration on locally uniform sources (Table 3, Section 4.2.2): when
`b ≡ c` and at least one subcell center lies inside the domain, `b̃ = b̄ / δ̄` recovers `c`
identically. -/
theorem calibratedRhs_picSampledRhs_const {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω : (Fin D → ℝ) → ℝ) (hIn : ∃ idx, 0 ≤ Ω (subcellCenter D l Δ X idx)) (c : ℝ) :
    calibratedRhs (picSampledRhs D l Δ X Ω (fun _ ↦ c)) (picUniformRatio D l Δ X Ω) = c := by
  have hpos := picUniformRatio_pos hΔ D l X Ω hIn
  rw [calibratedRhs_apply, picSampledRhs_const]
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- Exactness of RHS calibration for the 1D continuum deposition integral under a constant source
`b ≡ c` and `θ ∈ [0, 1]`. -/
theorem calibratedRhs_sampledRhs1DIntegral_const {Δ : ℝ} (hΔ : Δ ≠ 0) (Xi : ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    calibratedRhs (sampledRhs1DIntegral Δ Xi θ (fun _ ↦ c)) (uniformRhsRatio1D θ) = c := by
  have hpos : 0 < uniformRhsRatio1D θ := by linarith [(uniformRhsRatio1D_mem_Icc hθ).1]
  rw [calibratedRhs_apply, sampledRhs1DIntegral_const hΔ Xi θ c]
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- Convex-combination error bound for the calibrated RHS `b̃ = b̄ / δ̄` on general non-uniform
sources (Tables 4 & 5, Section 4.2.2): if `|b(y) - b(X)| ≤ M` on every active subcell center
(`0 ≤ Ω(y)`), then `|b̃ - b(X)| ≤ M` independently of how small `δ̄ > 0` is. -/
theorem abs_calibratedRhs_picSampledRhs_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ) (X : Fin D → ℝ)
    (Ω b : (Fin D → ℝ) → ℝ) (hIn : ∃ idx, 0 ≤ Ω (subcellCenter D l Δ X idx))
    {M : ℝ} (hb : ∀ idx, 0 ≤ Ω (subcellCenter D l Δ X idx) →
      |b (subcellCenter D l Δ X idx) - b X| ≤ M) :
    |calibratedRhs (picSampledRhs D l Δ X Ω b) (picUniformRatio D l Δ X Ω) - b X| ≤ M := by
  have hδ_pos := picUniformRatio_pos hΔ D l X Ω hIn
  have hcal :
      calibratedRhs (picSampledRhs D l Δ X Ω b) (picUniformRatio D l Δ X Ω) - b X =
        (picSampledRhs D l Δ X Ω b - b X * picUniformRatio D l Δ X Ω) /
          picUniformRatio D l Δ X Ω := by
    rw [calibratedRhs_apply]
    field_simp [hδ_pos.ne']
  have hnum :
      picSampledRhs D l Δ X Ω b - b X * picUniformRatio D l Δ X Ω =
        ∑ idx : Fin D → Fin (2 ^ (l + 1)),
          if 0 ≤ Ω (subcellCenter D l Δ X idx) then
            ((1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)) *
              (b (subcellCenter D l Δ X idx) - b X)
          else 0 := by
    rw [picSampledRhs_def, picUniformRatio_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> ring
  rw [hcal, abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos, hnum]
  calc
    |∑ idx : Fin D → Fin (2 ^ (l + 1)),
        if 0 ≤ Ω (subcellCenter D l Δ X idx) then
          ((1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)) *
            (b (subcellCenter D l Δ X idx) - b X)
        else 0|
      ≤ ∑ idx : Fin D → Fin (2 ^ (l + 1)),
          |if 0 ≤ Ω (subcellCenter D l Δ X idx) then
            ((1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)) *
              (b (subcellCenter D l Δ X idx) - b X)
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : Fin D → Fin (2 ^ (l + 1)),
          if 0 ≤ Ω (subcellCenter D l Δ X idx) then
            ((1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx)) * M
          else 0 := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        split_ifs with hΩ
        · have hw : 0 ≤ (1 / ((2 : ℝ) ^ l) ^ D) * tentWeight D Δ X (subcellCenter D l Δ X idx) :=
            mul_nonneg (by positivity) (tentWeight_subcellCenter_pos hΔ D l X idx).le
          rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (hb idx hΩ) hw
        · simp
    _ = M * picUniformRatio D l Δ X Ω := by
        rw [picUniformRatio_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring

/-- Lipschitz `O(Δ)` accuracy bound for the calibrated RHS `b̃ = b̄ / δ̄`: if `b` satisfies
`|b(y) - b(X)| ≤ L * Δ` on the cell neighborhood `∏ d, (X_d - Δ, X_d + Δ)`, then
`|b̃ - b(X)| ≤ L * Δ` regardless of how small the boundary cut fraction `δ̄ > 0` is. -/
theorem abs_calibratedRhs_picSampledRhs_sub_le_of_lipschitz {Δ : ℝ} (hΔ : 0 < Δ) (D l : ℕ)
    (X : Fin D → ℝ) (Ω b : (Fin D → ℝ) → ℝ)
    (hIn : ∃ idx, 0 ≤ Ω (subcellCenter D l Δ X idx)) {L : ℝ}
    (hLip : ∀ y, (∀ d, y d ∈ Ioo (X d - Δ) (X d + Δ)) → |b y - b X| ≤ L * Δ) :
    |calibratedRhs (picSampledRhs D l Δ X Ω b) (picUniformRatio D l Δ X Ω) - b X| ≤ L * Δ := by
  refine abs_calibratedRhs_picSampledRhs_sub_le hΔ D l X Ω b hIn fun idx _ ↦ ?_
  refine hLip (subcellCenter D l Δ X idx) fun d ↦ ?_
  rw [subcellCenter_apply]
  exact subcellCenter1D_mem_Ioo hΔ (X d) l (idx d)

end Papers.arxiv_2510_17580
