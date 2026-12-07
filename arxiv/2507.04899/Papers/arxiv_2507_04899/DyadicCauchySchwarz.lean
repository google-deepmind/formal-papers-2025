module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narutaka Ozawa, "Total sequences and the
   lower frame inequality", arXiv:2507.04899, https://arxiv.org/abs/2507.04899v2. Original
   paper copyright (c) 2025 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2507_04899.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic Cauchy--Schwarz Inequalities and Geometric Series (`arXiv:2507.04899`)

Proves the geometric series identities and extended-real dyadic Cauchy--Schwarz inequalities
used in Narutaka Ozawa, *"Total sequences and the lower frame inequality"* (`arXiv:2507.04899`,
`lower_frame.tex`).

## Main declarations

- `tsum_pnat_three_inv_pow`: `∑' n : ℕ+, (3 : ℝ)⁻¹ ^ (n : ℕ) = 1 / 2`.
- `ennreal_tsum_sq_le_tsum_two_pow_mul_sq`:
  `(∑' n : ℕ+, β n) ^ 2 ≤ ∑' n : ℕ+, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2` for `β : ℕ+ → ℝ≥0∞`.
- `ennreal_sum_tail_sq_le`:
  `(∑ k ∈ s, γ k) ^ 2 ≤`
  `  ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) * ∑ k ∈ s, 2 ^ k * (γ k) ^ 2`
  for finite tail sets `s` with `n ≤ 2 * k`.
-/

public section

namespace Papers.arxiv_2507_04899

open Filter Set Topology InnerProductSpace
open scoped ENNReal NNReal

private def pnatSuccEquivNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := (m : ℕ) - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv m := PNat.eq (Nat.sub_add_cancel m.pos)

private lemma hasSum_pnat_two_inv_pow :
    HasSum (fun n : ℕ+ ↦ ((2 : ℝ)⁻¹) ^ (n : ℕ)) 1 := by
  rw [← pnatSuccEquivNat.hasSum_iff]
  have hgeom : HasSum (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) (1 - (2 : ℝ)⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul := hgeom.mul_left (2 : ℝ)⁻¹
  have hterm : (fun k : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k) =
      fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ ((pnatSuccEquivNat k : ℕ)) := by
    ext k
    exact (pow_succ' (2 : ℝ)⁻¹ k).symm
  rw [hterm] at hmul
  have hval : (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 := by norm_num
  rwa [hval] at hmul

private lemma sum_pnat_two_inv_pow_le_one (s : Finset ℕ+) :
    ∑ n ∈ s, ((2 : ℝ)⁻¹) ^ (n : ℕ) ≤ 1 :=
  sum_le_hasSum s (fun _ _ ↦ by positivity) hasSum_pnat_two_inv_pow

/-- Geometric series identity `∑' n : ℕ+, (3 : ℝ)⁻¹ ^ (n : ℕ) = 1 / 2`. -/
theorem tsum_pnat_three_inv_pow :
    ∑' n : ℕ+, ((3 : ℝ)⁻¹) ^ (n : ℕ) = (1 / 2 : ℝ) := by
  rw [← pnatSuccEquivNat.tsum_eq]
  have hterm : (fun k : ℕ ↦ ((3 : ℝ)⁻¹) ^ ((pnatSuccEquivNat k : ℕ))) =
      fun k : ℕ ↦ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ k := by
    ext k
    exact pow_succ' (3 : ℝ)⁻¹ k
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma ennreal_finset_sum_sq_le_of_weights {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤
      ENNReal.ofReal (∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, ENNReal.ofReal (w i) * (f i) ^ 2 := by
  by_cases htop : ∃ i ∈ s, f i = ⊤
  · rcases htop with ⟨i₀, hi₀, hfi₀⟩
    have hw_sum_pos : 0 < ∑ i ∈ s, (w i)⁻¹ :=
      lt_of_lt_of_le (inv_pos.mpr (hw i₀ hi₀))
        (Finset.single_le_sum (fun i hi ↦ inv_nonneg.mpr (le_of_lt (hw i hi))) hi₀)
    have hfirst_ne : ENNReal.ofReal (∑ i ∈ s, (w i)⁻¹) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hw_sum_pos).ne'
    have hterm_top : ENNReal.ofReal (w i₀) * (f i₀) ^ 2 = ⊤ := by
      rw [hfi₀, ENNReal.top_pow (by norm_num),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hw i₀ hi₀)).ne']
    have hsum_top : ∑ i ∈ s, ENNReal.ofReal (w i) * (f i) ^ 2 = ⊤ := by
      refine eq_top_iff.mpr ?_
      rw [← hterm_top]
      exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (w i) * (f i) ^ 2)
        (fun _ _ ↦ zero_le) hi₀
    rw [hsum_top, ENNReal.mul_top hfirst_ne]
    exact le_top
  · push Not at htop
    have hnn_f : ∀ i : ι, 0 ≤ (f i).toReal := fun _ ↦ ENNReal.toReal_nonneg
    have hnn_wf : ∀ i ∈ s, 0 ≤ w i * (f i).toReal ^ 2 := fun i hi ↦
      mul_nonneg (le_of_lt (hw i hi)) (sq_nonneg _)
    have hnn_inv : 0 ≤ ∑ i ∈ s, (w i)⁻¹ :=
      Finset.sum_nonneg fun i hi ↦ inv_nonneg.mpr (le_of_lt (hw i hi))
    have hlhs : (∑ i ∈ s, f i) ^ 2 = ENNReal.ofReal ((∑ i ∈ s, (f i).toReal) ^ 2) := by
      have hsum : ∑ i ∈ s, f i = ∑ i ∈ s, ENNReal.ofReal (f i).toReal :=
        Finset.sum_congr rfl fun i hi ↦ (ENNReal.ofReal_toReal (htop i hi)).symm
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn_f i),
        ← ENNReal.ofReal_pow (Finset.sum_nonneg fun i _ ↦ hnn_f i)]
    have hrhs : ENNReal.ofReal (∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, ENNReal.ofReal (w i) * (f i) ^ 2 =
        ENNReal.ofReal ((∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, w i * (f i).toReal ^ 2) := by
      have hsum : ∑ i ∈ s, ENNReal.ofReal (w i) * (f i) ^ 2 =
          ∑ i ∈ s, ENNReal.ofReal (w i * (f i).toReal ^ 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ENNReal.ofReal_mul (le_of_lt (hw i hi)), ENNReal.ofReal_pow (hnn_f i),
          ENNReal.ofReal_toReal (htop i hi)]
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg hnn_wf, ← ENNReal.ofReal_mul hnn_inv]
    rw [hlhs, hrhs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : ∑ i ∈ s, (f i).toReal =
        ∑ i ∈ s, (Real.sqrt (w i))⁻¹ * (Real.sqrt (w i) * (f i).toReal) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsqrt : Real.sqrt (w i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hw i hi)
      rw [inv_mul_cancel_left₀ hsqrt]
    rw [hsplit]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ (Real.sqrt (w i))⁻¹) (fun i ↦ Real.sqrt (w i) * (f i).toReal)).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inv_pow, Real.sq_sqrt (le_of_lt (hw i hi))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hw i hi))]

/-- Extended-real dyadic Cauchy--Schwarz inequality over `ℕ+`:
`(∑' n : ℕ+, β n) ^ 2 ≤ ∑' n : ℕ+, 2 ^ n * (β n) ^ 2`. -/
theorem ennreal_tsum_sq_le_tsum_two_pow_mul_sq (β : ℕ+ → ℝ≥0∞) :
    (∑' n : ℕ+, β n) ^ 2 ≤ ∑' n : ℕ+, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2 := by
  have hfin : ∀ s : Finset ℕ+,
      (∑ n ∈ s, β n) ^ 2 ≤ ∑ n ∈ s, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2 := by
    intro s
    have hcs := ennreal_finset_sum_sq_le_of_weights s
      (fun n : ℕ+ ↦ (2 : ℝ) ^ (n : ℕ)) (fun _ _ ↦ by positivity) β
    have hwt : ENNReal.ofReal (∑ n ∈ s, ((2 : ℝ) ^ (n : ℕ))⁻¹) ≤ 1 := by
      have hinv : ∑ n ∈ s, ((2 : ℝ) ^ (n : ℕ))⁻¹ = ∑ n ∈ s, ((2 : ℝ)⁻¹) ^ (n : ℕ) :=
        Finset.sum_congr rfl fun n _ ↦ (inv_pow (2 : ℝ) (n : ℕ)).symm
      rw [hinv]
      exact (ENNReal.ofReal_le_ofReal (sum_pnat_two_inv_pow_le_one s)).trans_eq ENNReal.ofReal_one
    have hrhs : ∑ n ∈ s, ENNReal.ofReal ((2 : ℝ) ^ (n : ℕ)) * (β n) ^ 2 =
        ∑ n ∈ s, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hrhs] at hcs
    calc
      (∑ n ∈ s, β n) ^ 2
        ≤ ENNReal.ofReal (∑ n ∈ s, ((2 : ℝ) ^ (n : ℕ))⁻¹) *
            ∑ n ∈ s, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2 := hcs
      _ ≤ 1 * ∑ n ∈ s, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2 := by gcongr
      _ = ∑ n ∈ s, (2 : ℝ≥0∞) ^ (n : ℕ) * (β n) ^ 2 := one_mul _
  have hlim : Tendsto (fun s : Finset ℕ+ ↦ (∑ n ∈ s, β n) ^ 2)
      atTop (𝓝 ((∑' n : ℕ+, β n) ^ 2)) :=
    (ENNReal.continuous_pow 2).continuousAt.tendsto.comp CompleteLattice.summable.hasSum
  exact le_of_tendsto hlim
    (Eventually.of_forall fun s ↦ (hfin s).trans (sum_le_tsum s))

private lemma sum_tail_two_inv_pow_le (n : ℕ+) (s : Finset ℕ+)
    (hs : ∀ k ∈ s, (n : ℕ) ≤ 2 * (k : ℕ)) :
    ∑ k ∈ s, ((2 : ℝ)⁻¹) ^ (k : ℕ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2 + 1) := by
  let d : ℕ := ((n : ℕ) - 1) / 2
  have hn_pos : 0 < (n : ℕ) := n.pos
  have hd_lt : ∀ k ∈ s, d < (k : ℕ) := by
    intro k hk
    have hk2 := hs k hk
    omega
  let shift : ℕ+ → ℕ+ := fun k ↦
    if h : d < (k : ℕ) then ⟨(k : ℕ) - d, Nat.sub_pos_of_lt h⟩ else 1
  have hshift_val : ∀ k ∈ s, (shift k : ℕ) = (k : ℕ) - d := by
    intro k hk
    simp [shift, hd_lt k hk]
  have hinj : ∀ k₁ ∈ s, ∀ k₂ ∈ s, shift k₁ = shift k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := hd_lt k₁ hk₁
    have h2 := hd_lt k₂ hk₂
    have hval : (shift k₁ : ℕ) = (shift k₂ : ℕ) := congrArg PNat.val heq
    rw [hshift_val k₁ hk₁, hshift_val k₂ hk₂] at hval
    exact PNat.eq (by omega)
  have hsum_eq : ∑ k ∈ s, ((2 : ℝ)⁻¹) ^ (k : ℕ) =
      ((2 : ℝ)⁻¹) ^ d * ∑ j ∈ s.image shift, ((2 : ℝ)⁻¹) ^ (j : ℕ) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h1 := hd_lt k hk
    have hadd : (k : ℕ) = d + (shift k : ℕ) := by
      rw [hshift_val k hk]
      omega
    rw [hadd, pow_add]
  have hle_pow : ∑ k ∈ s, ((2 : ℝ)⁻¹) ^ (k : ℕ) ≤ ((2 : ℝ)⁻¹) ^ d := by
    rw [hsum_eq]
    have hle1 := sum_pnat_two_inv_pow_le_one (s.image shift)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (by positivity)
  refine hle_pow.trans ?_
  have hrpow_eq : ((2 : ℝ)⁻¹) ^ d = (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [hrpow_eq]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hn_le_nat : (n : ℕ) ≤ 2 * d + 2 := by omega
  have hn_le_real : (n : ℝ) ≤ 2 * (d : ℝ) + 2 := by exact_mod_cast hn_le_nat
  linarith

/-- Finite tail Cauchy--Schwarz inequality in `ℝ≥0∞`: if `n ≤ 2 * k` for all `k ∈ s`, then
`(∑ k ∈ s, γ k) ^ 2 ≤ ENNReal.ofReal (2 ^ (-(n : ℝ) / 2 + 1)) * ∑ k ∈ s, 2 ^ k * (γ k) ^ 2`. -/
theorem ennreal_sum_tail_sq_le (n : ℕ+) (s : Finset ℕ+)
    (hs : ∀ k ∈ s, (n : ℕ) ≤ 2 * (k : ℕ)) (γ : ℕ+ → ℝ≥0∞) :
    (∑ k ∈ s, γ k) ^ 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) *
        ∑ k ∈ s, (2 : ℝ≥0∞) ^ (k : ℕ) * (γ k) ^ 2 := by
  have hcs := ennreal_finset_sum_sq_le_of_weights s
    (fun k : ℕ+ ↦ (2 : ℝ) ^ (k : ℕ)) (fun _ _ ↦ by positivity) γ
  have hwt : ENNReal.ofReal (∑ k ∈ s, ((2 : ℝ) ^ (k : ℕ))⁻¹) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) := by
    have hinv : ∑ k ∈ s, ((2 : ℝ) ^ (k : ℕ))⁻¹ = ∑ k ∈ s, ((2 : ℝ)⁻¹) ^ (k : ℕ) :=
      Finset.sum_congr rfl fun k _ ↦ (inv_pow (2 : ℝ) (k : ℕ)).symm
    rw [hinv]
    exact ENNReal.ofReal_le_ofReal (sum_tail_two_inv_pow_le n s hs)
  have hrhs : ∑ k ∈ s, ENNReal.ofReal ((2 : ℝ) ^ (k : ℕ)) * (γ k) ^ 2 =
      ∑ k ∈ s, (2 : ℝ≥0∞) ^ (k : ℕ) * (γ k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hrhs] at hcs
  calc
    (∑ k ∈ s, γ k) ^ 2
      ≤ ENNReal.ofReal (∑ k ∈ s, ((2 : ℝ) ^ (k : ℕ))⁻¹) *
          ∑ k ∈ s, (2 : ℝ≥0∞) ^ (k : ℕ) * (γ k) ^ 2 := hcs
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2 + 1)) *
          ∑ k ∈ s, (2 : ℝ≥0∞) ^ (k : ℕ) * (γ k) ^ 2 := by gcongr

end Papers.arxiv_2507_04899
