module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.CKMDuality

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concave-Hull Separation Between $E_{\mathrm{x}}'$ and $E_{\mathrm{x}}$ (`arXiv:2507.03481v3`)

Explicit counterexample channel demonstrating strict separation between Csiszár–Körner–Marton's
expurgated exponent $E_{\mathrm{x}}(\lambda)$ and the upper concave hull
$\mathrm{concHull}_{[1,\infty)}(E_{\mathrm{x}}')(\lambda)$ on $[1, \infty)$ for Moeini and
Guillén i Fàbregas, *Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Section IV, `ITW-2025_v02.tex`, lines 507–509):

* `sepChannel`: explicit 61-input discrete memoryless channel combining one noiseless symbol
  (`Sum.inl ()`) with a 60-symbol symmetric noisy subchannel (`Sum.inr i`) having off-diagonal
  Bhattacharyya coefficient $2 / 29$.
* `exists_channel_exGlobal_lt_concaveHull_exPrimeGlobal`: strict inequality
  $E_{\mathrm{x}}(W, 3) < \mathrm{concHull}_{[1,\infty)}(E_{\mathrm{x}}'(W))(3)$ attained on
  `sepChannel`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Concave-Hull Separation Between $E_{\mathrm{x}}'$ and $E_{\mathrm{x}}$ -/

section ConcaveHullSeparation

private def sepSubchannel (i : Fin 60) : PMF (Unit ⊕ Fin 60) :=
  PMF.ofFintype (fun y : Unit ⊕ Fin 60 ↦ match y with
    | Sum.inl () => 0
    | Sum.inr j => if j = i then ENNReal.ofReal ((2116 : ℝ) / 2175)
      else ENNReal.ofReal ((1 : ℝ) / 2175)) (by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag_val : (match (Sum.inr i : Unit ⊕ Fin 60) with
        | Sum.inl () => (0 : ℝ≥0∞)
        | Sum.inr j => if j = i then ENNReal.ofReal ((2116 : ℝ) / 2175)
          else ENNReal.ofReal ((1 : ℝ) / 2175)) = ENNReal.ofReal ((2116 : ℝ) / 2175) := by
      simp
    have hterm : ∑ j ∈ Finset.univ.erase i,
        (match (Sum.inr j : Unit ⊕ Fin 60) with
          | Sum.inl () => (0 : ℝ≥0∞)
          | Sum.inr k => if k = i then ENNReal.ofReal ((2116 : ℝ) / 2175)
            else ENNReal.ofReal ((1 : ℝ) / 2175)) =
        (59 : ℕ) • ENNReal.ofReal ((1 : ℝ) / 2175) := by
      have hcard : (Finset.univ.erase i).card = 59 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [← hcard, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      change (if j = i then ENNReal.ofReal ((2116 : ℝ) / 2175)
        else ENNReal.ofReal ((1 : ℝ) / 2175)) = ENNReal.ofReal ((1 : ℝ) / 2175)
      rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [hdiag_val, hterm, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- Explicit 61-input discrete memoryless channel combining one noiseless symbol (`Sum.inl ()`)
with a 60-symbol symmetric noisy subchannel (`Sum.inr i`) having off-diagonal Bhattacharyya
coefficient `2 / 29` (`ITW-2025_v02.tex:507-509`). -/
def sepChannel : DiscreteChannel (Unit ⊕ Fin 60) (Unit ⊕ Fin 60) := fun x ↦ match x with
  | Sum.inl () => PMF.pure (Sum.inl ())
  | Sum.inr i => sepSubchannel i

private lemma bhattacharyyaCoeff_sepChannel_inl_inr (j : Fin 60) :
    InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inl ()) (Sum.inr j) = 0 := by
  rw [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  have h1 : (sepChannel (Sum.inr j) (Sum.inl ())).toReal = 0 := by
    change (sepSubchannel j (Sum.inl ())).toReal = 0
    simp [sepSubchannel]
  have h2 : ∀ k : Fin 60, (sepChannel (Sum.inl ()) (Sum.inr k)).toReal = 0 := fun k ↦ by
    change (PMF.pure (Sum.inl () : Unit ⊕ Fin 60) (Sum.inr k)).toReal = 0
    simp
  simp [h1, h2]

private lemma bhattacharyyaCoeff_sepChannel_inr_inl (i : Fin 60) :
    InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inl ()) = 0 := by
  rw [InformationTheory.bhattacharyyaCoeff_comm]
  exact bhattacharyyaCoeff_sepChannel_inl_inr i

private lemma bhattacharyyaCoeff_sepChannel_inr_inr {i j : Fin 60} (hij : i ≠ j) :
    InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inr j) = 2 / 29 := by
  rw [InformationTheory.bhattacharyyaCoeff_def, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  have h0 : (sepChannel (Sum.inr i) (Sum.inl ())).toReal = 0 := by
    change (sepSubchannel i (Sum.inl ())).toReal = 0
    simp [sepSubchannel]
  rw [h0, zero_mul, Real.sqrt_zero, zero_add]
  have hdiag : Real.sqrt ((2116 / 2175 : ℝ) * (1 / 2175)) = 46 / 2175 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    norm_num
  have hoff : Real.sqrt ((1 / 2175 : ℝ) * (1 / 2175)) = 1 / 2175 :=
    Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity) |>.2 (by norm_num)
  have hval : ∀ x y : Fin 60,
      (sepChannel (Sum.inr x) (Sum.inr y)).toReal =
        if y = x then (2116 : ℝ) / 2175 else (1 : ℝ) / 2175 := fun x y ↦ by
    change (sepSubchannel x (Sum.inr y)).toReal = _
    dsimp [sepSubchannel]
    split_ifs <;> exact ENNReal.toReal_ofReal (by norm_num)
  simp_rw [hval]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hi_term : Real.sqrt ((if i = i then (2116 : ℝ) / 2175 else 1 / 2175) *
      (if i = j then 2116 / 2175 else 1 / 2175)) = 46 / 2175 := by
    rw [ite_eq_left rfl, ite_eq_right hij]
    exact hdiag
  have hj_term : Real.sqrt ((if j = i then (2116 : ℝ) / 2175 else 1 / 2175) *
      (if j = j then 2116 / 2175 else 1 / 2175)) = 46 / 2175 := by
    rw [ite_eq_right hij.symm, ite_eq_left rfl, mul_comm]
    exact hdiag
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      Real.sqrt ((if k = i then (2116 : ℝ) / 2175 else 1 / 2175) *
        (if k = j then 2116 / 2175 else 1 / 2175)) = (58 : ℕ) • ((1 : ℝ) / 2175) := by
    have hcard : ((Finset.univ.erase i).erase j).card = 58 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
    rw [← hcard, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [ite_eq_right hki, ite_eq_right hkj]
    exact hoff
  rw [hi_term, hj_term, hrest, nsmul_eq_mul]
  norm_num

private def sepTwoWeightPMF {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hsum : w0 + 60 * w1 = 1) : PMF (Unit ⊕ Fin 60) :=
  PMF.ofFintype (fun x : Unit ⊕ Fin 60 ↦ match x with
    | Sum.inl () => ENNReal.ofReal w0
    | Sum.inr _ => ENNReal.ofReal w1) (by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add hw0 (by positivity), Nat.cast_ofNat, hsum, ENNReal.ofReal_one])

private lemma sepTwoWeightPMF_exPrime_ge {w0 w1 : ℝ} (hw0 : 0 < w0) (hw1 : 0 < w1)
    (hsum : w0 + 60 * w1 = 1) {ρ : ℝ} (hρ : 0 < ρ) {z_ub : ℝ}
    (hz_ub : (2 / 29 : ℝ) ^ (1 / ρ) ≤ z_ub) :
    -ρ * (w0 * Real.log w0 + 60 * w1 * Real.log (w1 * (1 + 59 * z_ub))) ≤
      exPrime sepChannel (sepTwoWeightPMF hw0.le hw1.le hsum) ρ := by
  let Q := sepTwoWeightPMF hw0.le hw1.le hsum
  change -ρ * (w0 * Real.log w0 + 60 * w1 * Real.log (w1 * (1 + 59 * z_ub))) ≤
    exPrime sepChannel Q ρ
  have hQw0 : (Q (Sum.inl ())).toReal = w0 := ENNReal.toReal_ofReal hw0.le
  have hQw1 : ∀ i : Fin 60, (Q (Sum.inr i)).toReal = w1 := fun _ ↦ ENNReal.toReal_ofReal hw1.le
  have hsupp_inl : Sum.inl () ∈ Q.support := by
    rw [Q.mem_support_iff]
    exact (ENNReal.ofReal_pos.2 hw0).ne'
  have hsupp_inr : ∀ i : Fin 60, Sum.inr i ∈ Q.support := fun i ↦ by
    rw [Q.mem_support_iff]
    exact (ENNReal.ofReal_pos.2 hw1).ne'
  set α : ℝ := (2 / 29 : ℝ) ^ (1 / ρ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_lt : α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hρ)
  have hz_ub_pos : 0 < 1 + 59 * z_ub := by linarith
  rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf sepChannel Q hρ]
  refine le_iInf fun Q' ↦ ?_
  by_cases hpos : ∀ x ∈ Q.support, 0 < ∑ x' : Unit ⊕ Fin 60,
      (Q' x').toReal * (InformationTheory.bhattacharyyaCoeff sepChannel x x') ^ (1 / ρ)
  · rw [exPrimeAux_of_pos sepChannel Q Q' ρ hpos, EReal.coe_le_coe_iff]
    set s0' : ℝ := (Q' (Sum.inl ())).toReal
    set q' : Fin 60 → ℝ := fun i ↦ (Q' (Sum.inr i)).toReal
    set s1' : ℝ := ∑ i : Fin 60, q' i
    have hs0'_nn : 0 ≤ s0' := ENNReal.toReal_nonneg
    have hq'_nn : ∀ i : Fin 60, 0 ≤ q' i := fun _ ↦ ENNReal.toReal_nonneg
    have hs1'_nn : 0 ≤ s1' := Finset.sum_nonneg fun i _ ↦ hq'_nn i
    have hs01' : s0' + s1' = 1 := by
      have h := Q'.sum_toReal_eq_one
      rwa [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at h
    have hinl_eq : (∑ x' : Unit ⊕ Fin 60, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inl ()) x') ^ (1 / ρ)) = s0' := by
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        InformationTheory.bhattacharyyaCoeff_self, Real.one_rpow, mul_one]
      simp only [s0', bhattacharyyaCoeff_sepChannel_inl_inr,
        Real.zero_rpow (one_div_ne_zero hρ.ne'), mul_zero, Finset.sum_const_zero, add_zero]
    have hs0'_pos : 0 < s0' := hinl_eq ▸ hpos (Sum.inl ()) hsupp_inl
    have hinr_eq : ∀ i : Fin 60, (∑ x' : Unit ⊕ Fin 60, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) x') ^ (1 / ρ)) =
        (1 - α) * q' i + α * s1' := fun i ↦ by
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        bhattacharyyaCoeff_sepChannel_inr_inl, Real.zero_rpow (one_div_ne_zero hρ.ne'), mul_zero,
        zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (Q' (Sum.inr i)).toReal *
          (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inr i)) ^ (1 / ρ) =
          q' i := by
        rw [InformationTheory.bhattacharyyaCoeff_self, Real.one_rpow, mul_one]
      have hoff_sum : ∑ j ∈ Finset.univ.erase i, (Q' (Sum.inr j)).toReal *
          (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inr j)) ^ (1 / ρ) =
          α * (s1' - q' i) := by
        have hcongr : ∑ j ∈ Finset.univ.erase i, (Q' (Sum.inr j)).toReal *
            (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inr j)) ^ (1 / ρ) =
            ∑ j ∈ Finset.univ.erase i, α * q' j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [bhattacharyyaCoeff_sepChannel_inr_inr (Finset.ne_of_mem_erase hj).symm]
          exact mul_comm _ _
        rw [hcongr, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      rw [hdiag, hoff_sum]
      ring
    have hpi_pos : ∀ i : Fin 60, 0 < (1 - α) * q' i + α * s1' := fun i ↦
      hinr_eq i ▸ hpos (Sum.inr i) (hsupp_inr i)
    have hs1'_pos : 0 < s1' := by
      rcases hs1'_nn.eq_or_lt with hs1'0 | hs1'_lt
      · exfalso
        have h0 : q' 0 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq'_nn j).1 hs1'0.symm 0 (Finset.mem_univ 0)
        have hp0 := hpi_pos 0
        rw [h0, ← hs1'0, mul_zero, mul_zero, add_zero] at hp0
        exact lt_irrefl _ hp0
      · exact hs1'_lt
    have hjensen : (∑ i : Fin 60, (1 / 60 : ℝ) * Real.log ((1 - α) * q' i + α * s1')) ≤
        Real.log ((s1' / 60) * (1 + 59 * z_ub)) := by
      set avg : ℝ := (s1' / 60) * (1 + 59 * α)
      have havg : (∑ i : Fin 60, (1 / 60 : ℝ) * ((1 - α) * q' i + α * s1')) = avg := by
        simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        change (1 / 60 : ℝ) * (1 - α) * s1' + (1 / 60 : ℝ) * α * ((60 : ℝ) * s1') =
          (s1' / 60) * (1 + 59 * α)
        ring
      have havg_pos : 0 < avg := by dsimp [avg]; positivity
      have hpt : ∀ i : Fin 60,
          (1 / 60 : ℝ) * (Real.log ((1 - α) * q' i + α * s1') - Real.log avg) ≤
          (1 / 60 : ℝ) * (((1 - α) * q' i + α * s1') / avg - 1) := fun i ↦ by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hpi_pos i) havg_pos)
        rw [Real.log_div (hpi_pos i).ne' havg_pos.ne'] at h1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
      have hlhs : (∑ i : Fin 60, (1 / 60 : ℝ) *
          (Real.log ((1 - α) * q' i + α * s1') - Real.log avg)) =
          (∑ i : Fin 60, (1 / 60 : ℝ) * Real.log ((1 - α) * q' i + α * s1')) - Real.log avg := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        ring
      have hrhs : (∑ i : Fin 60, (1 / 60 : ℝ) * (((1 - α) * q' i + α * s1') / avg - 1)) = 0 := by
        simp_rw [mul_sub, mul_div_assoc', Finset.sum_sub_distrib, ← Finset.sum_div, havg,
          div_self havg_pos.ne', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      have hle_avg : (∑ i : Fin 60, (1 / 60 : ℝ) * Real.log ((1 - α) * q' i + α * s1')) ≤
          Real.log avg := by linarith
      have havg_le : avg ≤ (s1' / 60) * (1 + 59 * z_ub) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hle_avg.trans (Real.log_le_log havg_pos havg_le)
    have hkl_bool : w0 * Real.log s0' + 60 * w1 * Real.log (s1' / 60) ≤
        w0 * Real.log w0 + 60 * w1 * Real.log w1 := by
      let p_b : Bool → ℝ := fun b ↦ if b then w0 else 60 * w1
      let q_b : Bool → ℝ := fun b ↦ if b then s0' else s1'
      have hp_nn : ∀ b : Bool, 0 ≤ p_b b := fun b ↦ by cases b <;> dsimp [p_b] <;> positivity
      have hq_nn : ∀ b : Bool, 0 ≤ q_b b := fun b ↦ by cases b <;> dsimp [q_b] <;> positivity
      have hsp : (∑ b : Bool, p_b b) = 1 := by
        rw [Fintype.sum_bool]; dsimp [p_b]; linarith
      have hsq : (∑ b : Bool, q_b b) = 1 := by
        rw [Fintype.sum_bool]; dsimp [q_b]; linarith
      have hkl := discreteKLDiv_nonneg hp_nn hq_nn hsp hsq fun b h0 ↦ by
        cases b
        · dsimp [q_b] at h0; exact False.elim (hs1'_pos.ne' h0)
        · dsimp [q_b] at h0; exact False.elim (hs0'_pos.ne' h0)
      rw [discreteKLDiv_eq_sum, Fintype.sum_bool] at hkl
      dsimp [p_b, q_b] at hkl
      rw [show (60 * w1 : ℝ) / s1' = w1 / (s1' / 60) by ring,
        Real.log_div hw0.ne' hs0'_pos.ne',
        Real.log_div hw1.ne' (by positivity : (s1' / 60 : ℝ) ≠ 0)] at hkl
      linarith
    have hsum_le : ∑ x : Unit ⊕ Fin 60, (Q x).toReal * Real.log (∑ x' : Unit ⊕ Fin 60,
        (Q' x').toReal * (InformationTheory.bhattacharyyaCoeff sepChannel x x') ^ (1 / ρ)) ≤
        w0 * Real.log w0 + 60 * w1 * Real.log (w1 * (1 + 59 * z_ub)) := by
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hinl_eq, hQw0]
      have hinr_sum : (∑ i : Fin 60, (Q (Sum.inr i)).toReal * Real.log (∑ x' : Unit ⊕ Fin 60,
          (Q' x').toReal *
            (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) x') ^ (1 / ρ))) =
          (60 * w1) * (∑ i : Fin 60, (1 / 60 : ℝ) * Real.log ((1 - α) * q' i + α * s1')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hQw1 i, hinr_eq i]
        ring
      have hinr_ub : (60 * w1) * (∑ i : Fin 60, (1 / 60 : ℝ) * Real.log ((1 - α) * q' i +
        α * s1')) ≤
          60 * w1 * Real.log (s1' / 60) + 60 * w1 * Real.log (1 + 59 * z_ub) := by
        have hmul := mul_le_mul_of_nonneg_left hjensen (by positivity : (0 : ℝ) ≤ 60 * w1)
        rw [Real.log_mul (by positivity : (s1' / 60 : ℝ) ≠ 0) hz_ub_pos.ne'] at hmul
        linarith
      have hrhs_eq : w0 * Real.log w0 + 60 * w1 * Real.log (w1 * (1 + 59 * z_ub)) =
          w0 * Real.log w0 + 60 * w1 * Real.log w1 + 60 * w1 * Real.log (1 + 59 * z_ub) := by
        rw [Real.log_mul hw1.ne' hz_ub_pos.ne']
        ring
      linarith
    exact mul_le_mul_of_nonpos_left hsum_le (neg_nonpos.2 hρ.le)
  · rw [exPrimeAux_def, ite_eq_right hpos]
    exact le_top

private lemma two_point_log_concave {w A B : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hA : 0 < A) (hB : 0 < B) :
    (1 - w) * Real.log A + w * Real.log B ≤ Real.log ((1 - w) * A + w * B) := by
  set M : ℝ := (1 - w) * A + w * B
  have hM : 0 < M := by
    rcases hw0.eq_or_lt with rfl | hw_pos
    · have hMA : M = A := by dsimp [M]; ring
      rw [hMA]; exact hA
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hw1) hA.le) (mul_pos hw_pos hB)
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hA hM)) (sub_nonneg.2 hw1)
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hB hM)) hw0
  rw [Real.log_div hA.ne' hM.ne'] at h1
  rw [Real.log_div hB.ne' hM.ne'] at h2
  have hsum : (1 - w) * (A / M - 1) + w * (B / M - 1) = 0 := by
    calc (1 - w) * (A / M - 1) + w * (B / M - 1)
        = ((1 - w) * A + w * B) / M - ((1 - w) + w) := by ring
      _ = M / M - 1 := by simp [M]
      _ = 0 := by rw [div_self hM.ne', sub_self]
  have hlin : (1 - w) * Real.log A + w * Real.log B - Real.log M =
      (1 - w) * (Real.log A - Real.log M) + w * (Real.log B - Real.log M) := by ring
  linarith

private lemma sepChannel_exGlobal_three_le :
    exGlobal sepChannel 3 ≤ 3 * Real.log (141 / 41) := by
  rw [exGlobal_def]
  refine csSup_le ⟨_, PMF.uniformFintype (Unit ⊕ Fin 60), rfl⟩ fun _ ⟨Q, hQ⟩ ↦ ?_
  dsimp only at hQ
  rw [← hQ, ex_def, ite_eq_right (by norm_num)]
  refine csSup_le ⟨exObj sepChannel Q 0 3, 0, rfl⟩ fun _ ⟨a, ha⟩ ↦ ?_
  dsimp only at ha
  rw [← ha, exObj_def]
  set α : ℝ := (2 / 29 : ℝ) ^ (1 / (3 : ℝ))
  have hα_ge : (2 / 5 : ℝ) ≤ α := by
    have hpow : ((2 / 5 : ℝ) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) ≤ (2 / 29 : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
    rwa [← Real.rpow_natCast (2 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (1 / (3 : ℝ)) = 1 by norm_num, Real.rpow_one] at hpow
  have hα_lt : α < 1 := by
    have hpow : (2 / 29 : ℝ) ^ (1 / (3 : ℝ)) < (1 : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 2 / 29) (by norm_num : (2 / 29 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1 / 3)
    simpa only [Real.one_rpow] using hpow
  have hα_pos : 0 < α := by linarith
  set s1 : ℝ := (Q (Sum.inl ())).toReal
  set q : Fin 60 → ℝ := fun i ↦ (Q (Sum.inr i)).toReal
  set s2 : ℝ := ∑ i : Fin 60, q i
  have hs1_nn : 0 ≤ s1 := ENNReal.toReal_nonneg
  have hq_nn : ∀ i : Fin 60, 0 ≤ q i := fun _ ↦ ENNReal.toReal_nonneg
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun i _ ↦ hq_nn i
  have hs12 : s1 + s2 = 1 := by
    have hsum := Q.sum_toReal_eq_one
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hsum
    exact hsum
  have hinl_eq : (∑ x' : Unit ⊕ Fin 60, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inl ()) x') ^ (1 / (3 : ℝ)) *
        Real.exp ((a x' - a (Sum.inl ())) / 3)) = s1 := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      InformationTheory.bhattacharyyaCoeff_self, Real.one_rpow, mul_one, sub_self, zero_div,
      Real.exp_zero, mul_one]
    simp [s1, bhattacharyyaCoeff_sepChannel_inl_inr]
  set T : ℝ := ∑ j : Fin 60, q j * Real.exp (a (Sum.inr j) / 3)
  have hinr_eq : ∀ i : Fin 60, (∑ x' : Unit ⊕ Fin 60, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) x') ^ (1 / (3 : ℝ)) *
        Real.exp ((a x' - a (Sum.inr i)) / 3)) =
      (1 - α) * q i + α * Real.exp (-a (Sum.inr i) / 3) * T := fun i ↦ by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      bhattacharyyaCoeff_sepChannel_inr_inl, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
      mul_zero, zero_mul, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (Q (Sum.inr i)).toReal *
        (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inr i)) ^ (1 / (3 : ℝ)) *
          Real.exp ((a (Sum.inr i) - a (Sum.inr i)) / 3) = q i := by
      rw [InformationTheory.bhattacharyyaCoeff_self, Real.one_rpow, mul_one, sub_self, zero_div,
        Real.exp_zero, mul_one]
    have hoff_eq : ∑ j ∈ Finset.univ.erase i, (Q (Sum.inr j)).toReal *
        (InformationTheory.bhattacharyyaCoeff sepChannel (Sum.inr i) (Sum.inr j)) ^ (1 / (3 : ℝ)) *
          Real.exp ((a (Sum.inr j) - a (Sum.inr i)) / 3) =
        ∑ j ∈ Finset.univ.erase i, α * Real.exp (-a (Sum.inr i) / 3) *
          (q j * Real.exp (a (Sum.inr j) / 3)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [bhattacharyyaCoeff_sepChannel_inr_inr (Finset.ne_of_mem_erase hj).symm]
      change q j * α * Real.exp ((a (Sum.inr j) - a (Sum.inr i)) / 3) =
        α * Real.exp (-a (Sum.inr i) / 3) * (q j * Real.exp (a (Sum.inr j) / 3))
      rw [show (a (Sum.inr j) - a (Sum.inr i)) / 3 =
        a (Sum.inr j) / 3 + (-a (Sum.inr i) / 3) by ring, Real.exp_add]
      ring
    have hT_split : α * Real.exp (-a (Sum.inr i) / 3) * T =
        α * q i + ∑ j ∈ Finset.univ.erase i, α * Real.exp (-a (Sum.inr i) / 3) *
          (q j * Real.exp (a (Sum.inr j) / 3)) := by
      dsimp only [T]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add]
      congr 1
      · calc α * Real.exp (-a (Sum.inr i) / 3) * (q i * Real.exp (a (Sum.inr i) / 3))
            = α * q i * (Real.exp (-a (Sum.inr i) / 3) * Real.exp (a (Sum.inr i) / 3)) := by ring
          _ = α * q i * Real.exp (-a (Sum.inr i) / 3 + a (Sum.inr i) / 3) := by
              rw [← Real.exp_add]
          _ = α * q i := by rw [neg_div, neg_add_cancel, Real.exp_zero, mul_one]
      · exact Finset.mul_sum _ _ _
    rw [hdiag, hoff_eq, hT_split]
    ring
  have hinr_lb : s2 * Real.log s2 + s2 * Real.log ((1 + 59 * α) / 60) ≤
      ∑ i : Fin 60, q i * Real.log ((1 - α) * q i + α * Real.exp (-a (Sum.inr i) / 3) * T) := by
    rcases hs2_nn.eq_or_lt with hs20 | hs2_pos
    · have hq0 : ∀ i : Fin 60, q i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq_nn j).1 hs20.symm i (Finset.mem_univ i)
      simp [← hs20, hq0]
    let r : Fin 60 → ℝ := fun i ↦ q i / s2
    have hr_nn : ∀ i : Fin 60, 0 ≤ r i := fun i ↦ div_nonneg (hq_nn i) hs2_nn
    have hr_sum : ∑ i : Fin 60, r i = 1 := by
      dsimp only [r]; rw [← Finset.sum_div, div_self hs2_pos.ne']
    let Tilde : ℝ := ∑ j : Fin 60, r j * Real.exp (a (Sum.inr j) / 3)
    have hTilde_eq : Tilde = T / s2 := by
      dsimp only [Tilde, T, r]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hTilde_pos : 0 < Tilde := by
      obtain ⟨j₀, hj₀, hqj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs2_pos.ne'
      have hrj₀ : 0 < r j₀ := div_pos (lt_of_le_of_ne (hq_nn j₀) (Ne.symm hqj₀)) hs2_pos
      exact lt_of_lt_of_le (mul_pos hrj₀ (Real.exp_pos _))
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hr_nn j) (Real.exp_pos _).le) hj₀)
    have hjensen : ∑ i : Fin 60, r i * (a (Sum.inr i) / 3) ≤ Real.log Tilde := by
      have hc := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin 60))) (w := r)
        (p := fun i ↦ a (Sum.inr i) / 3) (fun i _ ↦ hr_nn i) hr_sum
        (fun i _ ↦ Set.mem_univ (a (Sum.inr i) / 3))
      simp only [smul_eq_mul] at hc
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hc
    have hkl_unif : 0 ≤ ∑ i : Fin 60, r i * Real.log (60 * r i) := by
      have hkl := discreteKLDiv_nonneg hr_nn (fun _ ↦ by norm_num : ∀ _ : Fin 60, (0 : ℝ) ≤ 1 / 60)
        hr_sum (by simp [Finset.sum_const]) fun i h0 ↦ by norm_num at h0
      rw [discreteKLDiv_eq_sum] at hkl
      simpa only [one_div, div_inv_eq_mul, mul_comm _ (60 : ℝ)] using hkl
    let C : ℝ := 1 + 59 * α
    have hC_pos : 0 < C := by linarith
    let w : ℝ := 60 * α / C
    have hw0 : 0 ≤ w := by dsimp [w]; positivity
    have hw1 : w ≤ 1 := by dsimp [w, C]; rw [div_le_one hC_pos]; linarith
    have h1mw : 1 - w = (1 - α) / C := by
      dsimp [w, C]; field_simp; ring
    have hpt_r : ∑ i : Fin 60, r i * (Real.log (C / 60) + (1 - w) * Real.log (60 * r i) +
          w * (Real.log Tilde - a (Sum.inr i) / 3)) ≤
        ∑ i : Fin 60, r i * Real.log ((1 - α) * r i +
          α * Real.exp (-a (Sum.inr i) / 3) * Tilde) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases (hr_nn i).eq_or_lt with hri0 | hri_pos
      · simp [← hri0]
      have hA : 0 < C * r i := mul_pos hC_pos hri_pos
      have hB : 0 < (C / 60) * (Real.exp (-a (Sum.inr i) / 3) * Tilde) :=
        mul_pos (by positivity) (mul_pos (Real.exp_pos _) hTilde_pos)
      have hconc := two_point_log_concave hw0 hw1 hA hB
      have hcomb_eq : (1 - w) * (C * r i) +
        w * ((C / 60) * (Real.exp (-a (Sum.inr i) / 3) * Tilde)) =
          (1 - α) * r i + α * Real.exp (-a (Sum.inr i) / 3) * Tilde := by
        rw [h1mw]
        dsimp [w]
        have : (1 - α) / C * (C * r i) = (1 - α) * r i := by
          rw [← mul_assoc, div_mul_cancel₀ _ hC_pos.ne']
        have : 60 * α / C * (C / 60 * (Real.exp (-a (Sum.inr i) / 3) * Tilde)) =
            α * Real.exp (-a (Sum.inr i) / 3) * Tilde := by
          calc 60 * α / C * (C / 60 * (Real.exp (-a (Sum.inr i) / 3) * Tilde))
              = (60 * α / C * (C / 60)) * (Real.exp (-a (Sum.inr i) / 3) * Tilde) := by ring
            _ = α * (Real.exp (-a (Sum.inr i) / 3) * Tilde) := by
                congr 1; field_simp [hC_pos.ne']
            _ = α * Real.exp (-a (Sum.inr i) / 3) * Tilde := by ring
        linarith
      have hlogA : Real.log (C * r i) = Real.log (C / 60) + Real.log (60 * r i) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        ring
      have hlogB : Real.log ((C / 60) * (Real.exp (-a (Sum.inr i) / 3) * Tilde)) =
          Real.log (C / 60) + (Real.log Tilde - a (Sum.inr i) / 3) := by
        rw [Real.log_mul (by positivity) (mul_pos (Real.exp_pos _) hTilde_pos).ne',
          Real.log_mul (Real.exp_pos _).ne' hTilde_pos.ne', Real.log_exp]
        ring
      rw [hcomb_eq, hlogA, hlogB] at hconc
      exact mul_le_mul_of_nonneg_left (by linarith) hri_pos.le
    have hlhs_eq : (∑ i : Fin 60, r i * Real.log (C / 60)) = Real.log (C / 60) := by
      rw [← Finset.sum_mul, hr_sum, one_mul]
    have hexp1 : (∑ i : Fin 60, r i * ((1 - w) * Real.log (60 * r i))) =
        (1 - w) * ∑ i : Fin 60, r i * Real.log (60 * r i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexp2 : (∑ i : Fin 60, r i * (w * (Real.log Tilde - a (Sum.inr i) / 3))) =
        w * (Real.log Tilde - ∑ i : Fin 60, r i * (a (Sum.inr i) / 3)) := by
      calc (∑ i : Fin 60, r i * (w * (Real.log Tilde - a (Sum.inr i) / 3)))
          = ∑ i : Fin 60, (w * Real.log Tilde * r i - w * (r i * (a (Sum.inr i) / 3))) := by
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = w * Real.log Tilde * (∑ i : Fin 60, r i) -
              w * (∑ i : Fin 60, r i * (a (Sum.inr i) / 3)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = w * (Real.log Tilde - ∑ i : Fin 60, r i * (a (Sum.inr i) / 3)) := by
              rw [hr_sum]; ring
    have hsum_step : ∑ i : Fin 60, r i * (Real.log (C / 60) + (1 - w) * Real.log (60 * r i) +
          w * (Real.log Tilde - a (Sum.inr i) / 3)) =
        Real.log (C / 60) + (1 - w) * (∑ i : Fin 60, r i * Real.log (60 * r i)) +
          w * (Real.log Tilde - ∑ i : Fin 60, r i * (a (Sum.inr i) / 3)) := by
      simp only [mul_add, Finset.sum_add_distrib, hlhs_eq, hexp1, hexp2]
    have hterm1 : 0 ≤ (1 - w) * ∑ i : Fin 60, r i * Real.log (60 * r i) :=
      mul_nonneg (sub_nonneg.2 hw1) hkl_unif
    have hterm2 : 0 ≤ w * (Real.log Tilde - ∑ i : Fin 60, r i * (a (Sum.inr i) / 3)) :=
      mul_nonneg hw0 (sub_nonneg.2 hjensen)
    have hcomb_r : Real.log (C / 60) ≤
        ∑ i : Fin 60, r i *
          Real.log ((1 - α) * r i + α * Real.exp (-a (Sum.inr i) / 3) * Tilde) := by
      linarith
    have h1 : (∑ i : Fin 60, q i * Real.log s2) = s2 * Real.log s2 := by
      rw [← Finset.sum_mul]
    have h2 : (∑ i : Fin 60, q i *
        Real.log ((1 - α) * r i + α * Real.exp (-a (Sum.inr i) / 3) * Tilde)) =
        s2 * ∑ i : Fin 60, r i *
          Real.log ((1 - α) * r i + α * Real.exp (-a (Sum.inr i) / 3) * Tilde) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [r]
      have := hs2_pos.ne'
      field_simp
    have hscale : s2 * Real.log s2 + s2 * Real.log (C / 60) ≤
        ∑ i : Fin 60, q i * (Real.log s2 +
          Real.log ((1 - α) * r i + α * Real.exp (-a (Sum.inr i) / 3) * Tilde)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hcomb_r hs2_pos.le) (s2 * Real.log s2)
    refine hscale.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rcases (hq_nn i).eq_or_lt with hqi0 | hqi_pos
    · simp [hqi0]
    have harg_pos : 0 < (1 - α) * r i + α * Real.exp (-a (Sum.inr i) / 3) * Tilde :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hα_lt) (div_pos hqi_pos hs2_pos))
        (mul_nonneg (mul_nonneg hα_pos.le (Real.exp_pos _).le) hTilde_pos.le)
    rw [← Real.log_mul hs2_pos.ne' harg_pos.ne']
    congr 2
    dsimp [r]
    rw [hTilde_eq]
    have := hs2_pos.ne'
    field_simp
  let K : ℝ := 60 / (1 + 59 * α)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let M : ℝ := 1 + K
  have hM_pos : 1 < M := by dsimp [M]; linarith
  have hlogK_inv : Real.log ((1 + 59 * α) / 60) = -Real.log K := by
    have hinv : (1 + 59 * α) / 60 = K⁻¹ := by dsimp [K]; rw [inv_div]
    rw [hinv, Real.log_inv]
  have hkl_M : -Real.log M ≤ s1 * Real.log s1 + s2 * Real.log s2 - s2 * Real.log K := by
    let p_bool : Bool → ℝ := fun b ↦ if b then s1 else s2
    let q_bool : Bool → ℝ := fun b ↦ if b then 1 / M else K / M
    have hp_nn : ∀ b : Bool, 0 ≤ p_bool b := fun b ↦ by
      cases b <;> [exact hs2_nn; exact hs1_nn]
    have hq_nn' : ∀ b : Bool, 0 ≤ q_bool b := fun b ↦ by
      cases b
      · dsimp [q_bool]; exact div_nonneg hK_pos.le (by positivity)
      · dsimp [q_bool]; exact div_nonneg zero_le_one (by positivity)
    have hsum_p : (∑ b : Bool, p_bool b) = 1 := by
      rw [Fintype.sum_bool]
      dsimp [p_bool]
      linarith
    have hsum_q : (∑ b : Bool, q_bool b) = 1 := by
      rw [Fintype.sum_bool]
      dsimp [q_bool, M]
      rw [← add_div]
      exact div_self (by positivity)
    have hkl := discreteKLDiv_nonneg hp_nn hq_nn' hsum_p hsum_q fun b h0 ↦ by
      cases b
      · dsimp [q_bool] at h0
        exact False.elim ((div_pos hK_pos (by positivity)).ne' h0)
      · dsimp [q_bool] at h0
        exact False.elim ((div_pos zero_lt_one (by positivity)).ne' h0)
    rw [discreteKLDiv_eq_sum, Fintype.sum_bool] at hkl
    dsimp [p_bool, q_bool] at hkl
    have hid_M : (s1 * Real.log (s1 / (1 / M)) + s2 * Real.log (s2 / (K / M))) =
        s1 * Real.log s1 + s2 * Real.log s2 - s2 * Real.log K + Real.log M := by
      have hs1_term : s1 * Real.log (s1 / (1 / M)) = s1 * Real.log s1 + s1 * Real.log M := by
        rcases hs1_nn.eq_or_lt with hs10 | hs1_pos
        · simp [← hs10]
        rw [show s1 / (1 / M) = s1 * M by field_simp, Real.log_mul hs1_pos.ne' (by positivity)]
        ring
      have hs2_term : s2 * Real.log (s2 / (K / M)) =
          s2 * Real.log s2 - s2 * Real.log K + s2 * Real.log M := by
        rcases hs2_nn.eq_or_lt with hs20 | hs2_pos
        · simp [← hs20]
        rw [Real.log_div hs2_pos.ne' (div_pos hK_pos (by positivity)).ne',
          Real.log_div hK_pos.ne' (by positivity)]
        ring
      rw [hs1_term, hs2_term]
      linear_combination Real.log M * hs12
    linarith
  have hsum_full : -Real.log M ≤ ∑ x : Unit ⊕ Fin 60, (Q x).toReal * Real.log
      (∑ x' : Unit ⊕ Fin 60, (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff sepChannel x x') ^ (1 / (3 : ℝ)) *
          Real.exp ((a x' - a x) / 3)) := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hinl_eq]
    simp_rw [hinr_eq]
    have hlogK' : s2 * Real.log ((1 + 59 * α) / 60) = -s2 * Real.log K := by
      rw [hlogK_inv]; ring
    linarith
  have hex_ub1 : -3 * ∑ x : Unit ⊕ Fin 60, (Q x).toReal * Real.log (∑ x' : Unit ⊕ Fin 60,
      (Q x').toReal * (InformationTheory.bhattacharyyaCoeff sepChannel x x') ^ (1 / (3 : ℝ)) *
        Real.exp ((a x' - a x) / 3)) ≤ 3 * Real.log M := by linarith
  have hM_le : M ≤ 141 / 41 := by
    dsimp [M, K]
    have hdenom : (41 : ℝ) * 3 / 5 ≤ 1 + 59 * α := by linarith
    have h1 : (60 : ℝ) / (1 + 59 * α) ≤ 60 / ((41 : ℝ) * 3 / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
    linarith
  exact hex_ub1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hM_le)
    (by norm_num))

/-- Strict separation between `exGlobal W λ` and the concave hull of `exPrimeGlobal W` on `[1, ∞)`
(`ITW-2025_v02.tex:507-509`): there exist a discrete memoryless channel `W` and `λ ≥ 1` such that
`(exGlobal W λ : EReal) < concaveHullIciOne (exPrimeGlobal W) λ`, even though `exPrimeGlobal W ≤
exGlobal W` holds pointwise everywhere. -/
theorem exists_channel_exGlobal_lt_concaveHull_exPrimeGlobal :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype Y) (_ : Nonempty Y)
      (W : DiscreteChannel X Y) (lam : ℝ),
      1 ≤ lam ∧ (exGlobal W lam : EReal) < concaveHullIciOne (exPrimeGlobal W) lam := by
  refine ⟨Unit ⊕ Fin 60, Unit ⊕ Fin 60, inferInstance, inferInstance, inferInstance, inferInstance,
    sepChannel, 3, by norm_num, ?_⟩
  let Q1 := sepTwoWeightPMF (w0 := 49 / 629) (w1 := 29 / 1887)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : Real.log (629 / 49) ≤ exPrimeGlobal sepChannel 1 := by
    refine le_trans ?_ (exPrime_le_exPrimeGlobal sepChannel Q1 1)
    have hraw := sepTwoWeightPMF_exPrime_ge (w0 := 49 / 629) (w1 := 29 / 1887)
      (by norm_num) (by norm_num) (by norm_num) (ρ := 1) (by norm_num) (z_ub := 2 / 29)
      (by norm_num)
    refine hraw.trans_eq' ?_
    rw [show (29 / 1887 : ℝ) * (1 + 59 * (2 / 29)) = 49 / 629 by norm_num,
      show Real.log (629 / 49 : ℝ) = -Real.log (49 / 629) by rw [← Real.log_inv]; norm_num]
    ring
  let Q5 := sepTwoWeightPMF (w0 := 91 / 241) (w1 := 5 / 482)
    (by norm_num) (by norm_num) (by norm_num)
  have hz5 : (2 / 29 : ℝ) ^ (1 / (5 : ℝ)) ≤ 3 / 5 := by
    have hpow : (2 / 29 : ℝ) ^ (1 / (5 : ℝ)) ≤ ((3 / 5 : ℝ) ^ (5 : ℕ)) ^ (1 / (5 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
    rwa [← Real.rpow_natCast (3 / 5 : ℝ) 5, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / (5 : ℝ)) = 1 by norm_num, Real.rpow_one] at hpow
  have h5 : 5 * Real.log (241 / 91) ≤ exPrimeGlobal sepChannel 5 := by
    refine le_trans ?_ (exPrime_le_exPrimeGlobal sepChannel Q5 5)
    have hraw := sepTwoWeightPMF_exPrime_ge (w0 := 91 / 241) (w1 := 5 / 482)
      (by norm_num) (by norm_num) (by norm_num) (ρ := 5) (by norm_num) (z_ub := 3 / 5) hz5
    refine hraw.trans_eq' ?_
    rw [show (5 / 482 : ℝ) * (1 + 59 * (3 / 5)) = 91 / 241 by norm_num,
      show Real.log (241 / 91 : ℝ) = -Real.log (91 / 241) by rw [← Real.log_inv]; norm_num]
    ring
  have hhull : ((1 / 2 * exPrimeGlobal sepChannel 1 + 1 / 2 * exPrimeGlobal sepChannel 5 : ℝ) :
      EReal) ≤ concaveHullIciOne (exPrimeGlobal sepChannel) 3 := by
    rw [concaveHullIciOne_def]
    refine le_trans ?_ (le_iSup (fun c : {c : Σ r : ℕ, (Fin r → ℝ) × (Fin r → ℝ) //
        (∀ k, 0 ≤ c.2.1 k) ∧ (∑ k, c.2.1 k = 1) ∧
        (∀ k, 1 ≤ c.2.2 k) ∧ (∑ k, c.2.1 k * c.2.2 k = 3)} ↦
      ((∑ k, c.1.2.1 k * exPrimeGlobal sepChannel (c.1.2.2 k) : ℝ) : EReal))
      ⟨⟨2, (fun _ ↦ 1 / 2, fun k ↦ if k = 0 then 1 else 5)⟩,
        fun _ ↦ by norm_num, by simp,
        fun k ↦ by fin_cases k <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩)
    rw [EReal.coe_le_coe_iff, Fin.sum_univ_two]
    simp
  have hgap : exGlobal sepChannel 3 <
      1 / 2 * exPrimeGlobal sepChannel 1 + 1 / 2 * exPrimeGlobal sepChannel 5 := by
    have hnum : (3 : ℝ) * Real.log (141 / 41) <
        1 / 2 * Real.log (629 / 49) + 1 / 2 * (5 * Real.log (241 / 91)) := by
      have hlog : Real.log ((141 / 41 : ℝ) ^ 6) < Real.log ((629 / 49 : ℝ) * (241 / 91 : ℝ) ^ 5) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      linarith
    linarith [sepChannel_exGlobal_three_le]
  exact (EReal.coe_lt_coe_iff.2 hgap).trans_le hhull

end ConcaveHullSeparation

end Papers.arxiv_2507_03481

end
