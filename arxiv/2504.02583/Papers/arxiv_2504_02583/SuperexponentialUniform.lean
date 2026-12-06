module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Li, Bo Wang, "Ramírez's problems and
   fibers on well approximable set of systems of affine forms", arXiv:2504.02583 (v1),
   https://arxiv.org/abs/2504.02583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Pillars
public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.UniformRotation

import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Superexponential Continued Fractions and Uniform Rotation Dimension

This module formalizes Lemma 4.3 of `arXiv:2504.02583v1`: for every irrational
$\alpha \in [0, 1)$ whose continued-fraction convergent denominators grow superexponentially,
$\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} > 1$, the subcritical and supercritical
Kim–Liao subsequences eventually align with all convergent denominators and yield the exact
Hausdorff dimension identity
\[
  \dim_{\mathrm{H}}\Bigl(\bigcup_{\tau > 1} \mathcal{U}_\tau[\alpha]\Bigr)
  = \dim_{\mathrm{H}}\bigl(\mathcal{U}_1[\alpha]\bigr)
  = \frac{1}{w(\alpha) + 1}.
\]
The proof uses the Kim–Liao Hausdorff dimension pillar
`PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet`.

## Main declarations

- `Papers.arxiv_2504_02583.dimH_uniformInhomApproxSet_of_superexponential`: exact Hausdorff
  dimension of $\bigcup_{\tau > 1} \mathcal{U}_\tau[\alpha]$ and $\mathcal{U}_1[\alpha]$ under
  superexponential growth of convergent denominators.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 4.2, Lemma 4.3 (`main.tex` lines 937–1035):
  `dimH_uniformInhomApproxSet_of_superexponential`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology DiophantineApproximation

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Continued-Fraction Growth and Subsequence Alignment Helpers -/

private lemma simultaneousExponent_eq_limsup_log_den {α : ℝ} (hα : Irrational α) :
    TauCeti.simultaneousExponent ![α] =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop := by
  have h1 : TauCeti.simultaneousExponent ![α] + 1 =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den))
        Filter.atTop + 1 := by
    rw [hα.simultaneousExponent_add_one, TauCeti.irrationalityExponent_eq_one_add_limsup hα,
      add_comm]
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1

private lemma distInt_natMul_pos_of_irrational {α : ℝ} (hα : Irrational α) {q : ℕ} (hq : 1 ≤ q) :
    0 < Real.distInt ((q : ℝ) * α) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
  obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp h0
  exact hα.ne_rat (p / q) (by push_cast; field_simp [hqR.ne']; linarith)

private lemma one_div_two_mul_lt_abs_convergent_err {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 / (2 * ((α.convergent (k + 1)).den : ℝ)) <
      |((α.convergent k).den : ℝ) * α - (α.convergent k).num| := by
  set q : ℕ := (α.convergent k).den
  set q' : ℕ := (α.convergent (k + 1)).den
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent k).pos
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (α.convergent (k + 1)).pos
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast Real.monotone_den_convergent α k.le_succ
  have hconv : |(q : ℝ) * α - ((α.convergent k).num : ℝ)| = (q : ℝ) * |α - α.convergent k| := by
    calc |(q : ℝ) * α - ((α.convergent k).num : ℝ)|
        = |(q : ℝ) * (α - (α.convergent k : ℝ))| := by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      _ = (q : ℝ) * |α - (α.convergent k : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  rw [hconv]
  have hcf := mul_lt_mul_of_pos_left (Real.one_div_lt_abs_sub_convergent hα k) hq_pos
  have hlow : 1 / ((q : ℝ) + q') < (q : ℝ) * |α - α.convergent k| := by
    field_simp [hq_pos.ne'] at hcf ⊢; linarith
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hlow

private lemma distInt_convergent_den_le_inv (α : ℝ) (j : ℕ) :
    Real.distInt (((α.convergent j).den : ℝ) * α) ≤ 1 / ((α.convergent (j + 1)).den : ℝ) := by
  set q : ℕ := (α.convergent j).den
  set q' : ℕ := (α.convergent (j + 1)).den
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent j).pos
  calc Real.distInt ((q : ℝ) * α)
      ≤ |(q : ℝ) * α - ((α.convergent j).num : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = (q : ℝ) * |α - (α.convergent j : ℝ)| := by
          rw [show (q : ℝ) * α - ((α.convergent j).num : ℝ) = (q : ℝ) * (α - α.convergent j) by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne'], abs_mul, abs_of_pos hq_pos]
    _ ≤ (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le α j) hq_pos.le
    _ = 1 / (q' : ℝ) := by field_simp [hq_pos.ne']

private lemma one_div_two_mul_lt_distInt_convergent_den {α : ℝ} (hα : Irrational α) {j : ℕ}
    (hj : 2 ≤ (α.convergent (j + 1)).den) :
    1 / (2 * ((α.convergent (j + 1)).den : ℝ)) <
      Real.distInt (((α.convergent j).den : ℝ) * α) := by
  set q : ℕ := (α.convergent j).den
  set q' : ℕ := (α.convergent (j + 1)).den
  set p : ℤ := (α.convergent j).num
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent j).pos
  have hub : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / 2 := by
    calc |(q : ℝ) * α - (p : ℝ)|
        = (q : ℝ) * |α - (α.convergent j : ℝ)| := by
            rw [show (q : ℝ) * α - (p : ℝ) = (q : ℝ) * (α - α.convergent j) by
              rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne'], abs_mul, abs_of_pos hq_pos]
      _ ≤ (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le α j) hq_pos.le
      _ = 1 / (q' : ℝ) := by field_simp [hq_pos.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hj)
  have heq : Real.distInt ((q : ℝ) * α) = |(q : ℝ) * α - (p : ℝ)| := by
    refine le_antisymm (Real.distInt_le_abs_sub_int _ p) ?_
    rw [Real.distInt_def]
    by_cases hr : round ((q : ℝ) * α) = p
    · rw [hr]
    · have h1 : (1 : ℝ) ≤ |((round ((q : ℝ) * α) : ℝ) - p)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hr)
      have htri : |((round ((q : ℝ) * α) : ℝ) - p)| ≤
          |(q : ℝ) * α - p| + |(q : ℝ) * α - round ((q : ℝ) * α)| := by
        calc |((round ((q : ℝ) * α) : ℝ) - p)|
            = |((q : ℝ) * α - p) - ((q : ℝ) * α - round ((q : ℝ) * α))| := by ring_nf
          _ ≤ |(q : ℝ) * α - p| + |(q : ℝ) * α - round ((q : ℝ) * α)| := abs_sub _ _
      linarith
  rw [heq]; exact one_div_two_mul_lt_abs_convergent_err hα j

private lemma sum_Ico_le_div_sub_one_of_mul_le {x : ℕ → ℝ} {r : ℝ} (hr : 1 < r) {K₀ : ℕ}
    (hx₀ : 0 ≤ x K₀) (hstep : ∀ j, K₀ ≤ j → r * x j ≤ x (j + 1)) :
    ∀ k, K₀ ≤ k → ∑ j ∈ Finset.Ico K₀ k, x j ≤ (1 / (r - 1)) * x k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      simp only [Finset.Ico_self, Finset.sum_empty]
      exact mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hr.le)) hx₀
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hsub : 0 < r - 1 := sub_pos.mpr hr
      calc (∑ j ∈ Finset.Ico K₀ m, x j) + x m
          ≤ (1 / (r - 1)) * x m + x m := by linarith
        _ = (1 / (r - 1)) * (r * x m) := by field_simp [hsub.ne']; ring
        _ ≤ (1 / (r - 1)) * x (m + 1) :=
            mul_le_mul_of_nonneg_left (hstep m hm) (by positivity)

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hka ih => rw [Finset.sum_Ico_succ_top hka, ih]; ring

private lemma nth_add_eq_convergent_den_add {α : ℝ} {S : Set ℕ} (hS_inf : S.Infinite)
    (hS_sub : ∀ n ∈ S, ∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den)
    {J : ℕ} (hstrict : ∀ j, J ≤ j → (α.convergent j).den < (α.convergent (j + 1)).den)
    (hmem : ∀ j, J ≤ j → (α.convergent j).den ∈ S) :
    ∃ M K : ℕ, J + 1 ≤ K ∧ ∀ t : ℕ, Nat.nth (· ∈ S) (t + M) = (α.convergent (t + K)).den := by
  classical
  let K : ℕ := J + 1
  let M : ℕ := Nat.count (· ∈ S) (α.convergent K).den
  have hnth_strict : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hS_inf
  have hq_strict : StrictMono (fun t : ℕ ↦ (α.convergent (t + K)).den) :=
    strictMono_nat_of_lt_succ fun t ↦ by
      rw [Nat.add_right_comm]
      exact hstrict (t + K) (by omega)
  have hge_iff : ∀ n ∈ S, (α.convergent K).den ≤ n →
      ∃ j : ℕ, n = (α.convergent (j + K)).den := by
    intro n hnS hle
    obtain ⟨m, _, rfl⟩ := hS_sub n hnS
    have hmK : K ≤ m := by
      by_contra hlt
      have h1 : (α.convergent m).den ≤ (α.convergent J).den :=
        Real.monotone_den_convergent α (by omega)
      have h2 : (α.convergent J).den < (α.convergent K).den := hstrict J le_rfl
      omega
    exact ⟨m - K, by rw [Nat.sub_add_cancel hmK]⟩
  refine ⟨M, K, le_rfl, fun t ↦ ?_⟩
  induction t with
  | zero =>
      simpa [M] using Nat.nth_count (p := (· ∈ S)) (hmem K (by omega))
  | succ t ih =>
      set n : ℕ := Nat.nth (· ∈ S) (t + 1 + M)
      have hnS : n ∈ S := Nat.nth_mem_of_infinite hS_inf (t + 1 + M)
      have hgt : (α.convergent (t + K)).den < n := by
        rw [← ih]; exact hnth_strict (by omega)
      have hKn : (α.convergent K).den ≤ n :=
        (by simpa using hq_strict.monotone (Nat.zero_le t) :
          (α.convergent K).den ≤ (α.convergent (t + K)).den).trans hgt.le
      obtain ⟨j, hj⟩ := hge_iff n hnS hKn
      have htj : t + 1 ≤ j := by
        have : t < j := hq_strict.lt_iff_lt.mp (hj ▸ hgt)
        omega
      have hle1 : (α.convergent (t + 1 + K)).den ≤ n :=
        hj.symm ▸ hq_strict.monotone htj
      let m : ℕ := Nat.count (· ∈ S) (α.convergent (t + 1 + K)).den
      have hm_eq : Nat.nth (· ∈ S) m = (α.convergent (t + 1 + K)).den :=
        Nat.nth_count (p := (· ∈ S)) (hmem (t + 1 + K) (by omega))
      have htm : t + M < m := hnth_strict.lt_iff_lt.mp <| by
        rw [ih, hm_eq, Nat.add_right_comm]; exact hstrict (t + K) (by omega)
      have hle2 : n ≤ (α.convergent (t + 1 + K)).den :=
        hm_eq ▸ hnth_strict.monotone (by omega : t + 1 + M ≤ m)
      exact le_antisymm hle2 hle1

/-! ### Subcritical and Supercritical Superexponential Asymptotics -/

private lemma liminf_kimLiaoSub_le_of_superexponential {α wR r τ : ℝ} (hα : Irrational α)
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal wR)
    (hr1 : 1 < r) (hrw : r ≤ wR) (hτ_lo : 1 / r < τ) (hτ_hi : τ < 1)
    (hev_r : ∀ᶠ k : ℕ in atTop,
      2 ≤ (α.convergent k).den ∧
        r * Real.log (α.convergent k).den < Real.log (α.convergent (k + 1)).den) :
    Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log ((kimLiaoSubseqSub α τ k : ℝ) ^ (1 + 1 / τ) *
          ∏ j ∈ Finset.range k, (kimLiaoSubseqSub α τ j : ℝ) ^ (1 / τ) *
            Real.distInt ((kimLiaoSubseqSub α τ j : ℝ) * α)) /
        Real.log ((kimLiaoSubseqSub α τ k : ℝ) *
          (Real.distInt ((kimLiaoSubseqSub α τ k : ℝ) * α))⁻¹)))
      Filter.atTop ≤
      ENNReal.ofReal ((1 / τ + (1 / τ - 1) / (r - 1)) / (1 + wR)) := by
  have hτ_pos : 0 < τ := (one_div_pos.mpr (zero_lt_one.trans hr1)).trans hτ_lo
  have hinv_lt_r : 1 / τ < r := (div_lt_iff₀ hτ_pos).mpr
    (((div_lt_iff₀ (zero_lt_one.trans hr1)).mp hτ_lo).trans_eq (mul_comm _ _))
  have hτw : (ENNReal.ofReal τ)⁻¹ < TauCeti.simultaneousExponent ![α] := by
    rw [hw_eq, ← ENNReal.ofReal_inv_of_pos hτ_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (hr1.trans_le hrw))).mpr
      (by rw [← one_div]; exact hinv_lt_r.trans_le hrw)
  obtain ⟨K₀', hK₀'⟩ := Filter.eventually_atTop.mp hev_r
  let K₀ : ℕ := max K₀' 1
  let q : ℕ → ℕ := fun k ↦ (α.convergent k).den
  let x : ℕ → ℝ := fun k ↦ Real.log (q k : ℝ)
  let y : ℕ → ℝ := fun k ↦ -Real.log (Real.distInt ((q k : ℝ) * α))
  have hK₀ : ∀ j, K₀ ≤ j → 2 ≤ q j ∧ r * x j < x (j + 1) := fun j hj ↦
    hK₀' j ((le_max_left _ _).trans hj)
  have hx_pos : ∀ j, K₀ ≤ j → 0 < x j := fun j hj ↦
    Real.log_pos (by exact_mod_cast (show 1 < q j by have := (hK₀ j hj).1; omega))
  have hq_strict : ∀ j, K₀ ≤ j → q j < q (j + 1) := fun j hj ↦ by
    have h1 := (hK₀ j hj).2
    have h2 : x j < x (j + 1) := by nlinarith [hx_pos j hj]
    have hpos : (0 : ℝ) < q j := by exact_mod_cast (α.convergent j).pos
    exact_mod_cast (Real.log_lt_log_iff hpos (by exact_mod_cast (α.convergent (j + 1)).pos)).mp h2
  have hmem_sub : ∀ j, K₀ ≤ j → q j ∈ kimLiaoSubseqSetSub α τ := fun j hj ↦ by
    rw [mem_kimLiaoSubseqSetSub]
    refine ⟨⟨j, by omega, rfl⟩, ?_⟩
    have hqj_pos : (0 : ℝ) < q j := by exact_mod_cast (α.convergent j).pos
    have hqj1_pos : (0 : ℝ) < q (j + 1) := by exact_mod_cast (α.convergent (j + 1)).pos
    have hlt_exp : x j < τ * x (j + 1) := by
      have h1 := (hK₀ j hj).2
      have h2 := (div_lt_iff₀ hτ_pos).mp hinv_lt_r
      nlinarith [hx_pos j hj]
    have hq_lt : (q j : ℝ) < (q (j + 1) : ℝ) ^ τ := by
      rw [← Real.exp_log hqj_pos, Real.rpow_def_of_pos hqj1_pos, mul_comm]
      exact Real.exp_lt_exp.mpr hlt_exp
    have hdist_le : Real.distInt ((q j : ℝ) * α) ^ τ ≤ ((q (j + 1) : ℝ) ^ τ)⁻¹ := by
      calc Real.distInt ((q j : ℝ) * α) ^ τ
          ≤ (1 / (q (j + 1) : ℝ)) ^ τ :=
            Real.rpow_le_rpow (Real.distInt_nonneg _) (distInt_convergent_den_le_inv α j) hτ_pos.le
        _ = ((q (j + 1) : ℝ) ^ τ)⁻¹ := by rw [one_div, Real.inv_rpow hqj1_pos.le]
    calc (q j : ℝ) * Real.distInt ((q j : ℝ) * α) ^ τ
        ≤ (q j : ℝ) * ((q (j + 1) : ℝ) ^ τ)⁻¹ := mul_le_mul_of_nonneg_left hdist_le hqj_pos.le
      _ < (q (j + 1) : ℝ) ^ τ * ((q (j + 1) : ℝ) ^ τ)⁻¹ :=
          mul_lt_mul_of_pos_right hq_lt (inv_pos.mpr (Real.rpow_pos_of_pos hqj1_pos τ))
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hqj1_pos τ).ne'
  obtain ⟨M, K, hKK₀, halign⟩ := nth_add_eq_convergent_den_add
    (infinite_kimLiaoSubseqSetSub hα hτ_pos hτw)
    (fun _ hn ↦ (mem_kimLiaoSubseqSetSub.mp hn).1) hq_strict hmem_sub
  let seq : ℕ → ℕ := kimLiaoSubseqSub α τ
  have hseq_pos : ∀ j, 1 ≤ seq j := fun j ↦ by
    obtain ⟨m, _, hm⟩ := (mem_kimLiaoSubseqSetSub.mp (kimLiaoSubseqSub_mem hα hτ_pos hτw j)).1
    change 1 ≤ kimLiaoSubseqSub α τ j; rw [hm]; exact (α.convergent m).pos
  have hd_pos : ∀ j, 0 < Real.distInt ((seq j : ℝ) * α) := fun j ↦
    distInt_natMul_pos_of_irrational hα (hseq_pos j)
  have hy_ge : ∀ j, x (j + 1) ≤ y j := fun j ↦ by
    have hqj_pos : 1 ≤ q j := (α.convergent j).pos
    have hlog := Real.log_le_log (distInt_natMul_pos_of_irrational hα hqj_pos)
      (distInt_convergent_den_le_inv α j)
    rw [one_div, Real.log_inv] at hlog; dsimp [x, y]; linarith
  let A : ℝ := 1 / τ + (1 / τ - 1) / (r - 1)
  have hA_pos : 0 < A := by
    have h1t : 1 < 1 / τ := (one_lt_div hτ_pos).mpr hτ_hi
    dsimp [A]; positivity
  let S₀ : ℝ := ∑ j ∈ Finset.range M,
    ((1 / τ) * Real.log (seq j : ℝ) + Real.log (Real.distInt ((seq j : ℝ) * α)))
  let C : ℝ := S₀ + x K
  have hx_top : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα))
  have hbound_vε : ∀ v : ℝ, 0 < v → v < wR → ∀ ε : ℝ, 0 < ε →
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log ((seq k : ℝ) ^ (1 + 1 / τ) *
            ∏ j ∈ Finset.range k, (seq j : ℝ) ^ (1 / τ) *
              Real.distInt ((seq j : ℝ) * α)) /
          Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹)))
        Filter.atTop ≤ ENNReal.ofReal (A / (1 + v) + ε) := fun v hv0 hvw ε hε ↦ by
    have hfreq : ∃ᶠ k : ℕ in atTop, v < x (k + 1) / x k := by
      have hvL : ENNReal.ofReal v < Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal
          (x (k + 1) / x k)) atTop := by
        rw [← simultaneousExponent_eq_limsup_log_den hα, hw_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (hr1.trans_le hrw))).mpr hvw
      exact (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hvL).mono fun _ hk ↦
        (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1
    have htend_C : Tendsto (fun k : ℕ ↦ C / x k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hx_top
    have hev_k : ∀ᶠ k : ℕ in atTop, K ≤ k ∧ C / x k ≤ (1 + v) * ε :=
      (Filter.eventually_ge_atTop K).and
        (htend_C.eventually (ge_mem_nhds (mul_pos (by linarith) hε)))
    refine Filter.liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨k, hvk, hKk, hCk⟩ :=
      (hfreq.and_eventually (hev_k.and (Filter.eventually_ge_atTop (N + K)))).exists
    obtain ⟨hKk, hCk⟩ := hKk
    let t : ℕ := k - K
    have htK : t + K = k := Nat.sub_add_cancel hKk
    have hseq_tM : ∀ i : ℕ, seq (i + M) = q (i + K) := fun i ↦ by
      dsimp only [seq]; rw [kimLiaoSubseqSub_def]; exact halign i
    refine ⟨t + M, by omega, ENNReal.ofReal_le_ofReal ?_⟩
    have hqk_pos : (0 : ℝ) < seq (t + M) := by exact_mod_cast hseq_pos (t + M)
    have hprod_pos : 0 < ∏ j ∈ Finset.range (t + M),
        (seq j : ℝ) ^ (1 / τ) * Real.distInt ((seq j : ℝ) * α) :=
      Finset.prod_pos fun j _ ↦ mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hseq_pos j) _)
        (hd_pos j)
    have hnum_eq : Real.log ((seq (t + M) : ℝ) ^ (1 + 1 / τ) *
        ∏ j ∈ Finset.range (t + M), (seq j : ℝ) ^ (1 / τ) *
          Real.distInt ((seq j : ℝ) * α)) =
        (1 + 1 / τ) * x k + S₀ + ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K) - y (i + K)) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hqk_pos _).ne' hprod_pos.ne',
        Real.log_rpow hqk_pos, hseq_tM t, htK,
        Real.log_prod fun j _ ↦
          (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hseq_pos j) _) (hd_pos j)).ne',
        add_comm t M, Finset.sum_range_add]
      have hpref : ∑ j ∈ Finset.range M,
          Real.log ((seq j : ℝ) ^ (1 / τ) * Real.distInt ((seq j : ℝ) * α)) = S₀ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hqj : (0 : ℝ) < seq j := by exact_mod_cast hseq_pos j
        rw [Real.log_mul (Real.rpow_pos_of_pos hqj _).ne' (hd_pos j).ne', Real.log_rpow hqj]
      have htail : ∑ i ∈ Finset.range t,
          Real.log ((seq (M + i) : ℝ) ^ (1 / τ) * Real.distInt ((seq (M + i) : ℝ) * α)) =
          ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K) - y (i + K)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hqi : (0 : ℝ) < seq (M + i) := by exact_mod_cast hseq_pos (M + i)
        rw [Real.log_mul (Real.rpow_pos_of_pos hqi _).ne' (hd_pos (M + i)).ne', Real.log_rpow hqi,
          add_comm M i, hseq_tM i]
        dsimp [x, y]; ring
      rw [hpref, htail]; ring
    have hden_eq : Real.log ((seq (t + M) : ℝ) *
        (Real.distInt ((seq (t + M) : ℝ) * α))⁻¹) = x k + y k := by
      rw [Real.log_mul hqk_pos.ne' (inv_pos.mpr (hd_pos (t + M))).ne', Real.log_inv,
        hseq_tM t, htK]
    have hsum_ico : ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K) - y (i + K)) ≤
        ∑ j ∈ Finset.Ico K k, ((1 / τ) * x j - x (j + 1)) := by
      have h1 : ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K) - y (i + K)) ≤
          ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K) - x (i + K + 1)) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [hy_ge (i + K)]
      have h2 : ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K) - x (i + K + 1)) =
          ∑ j ∈ Finset.Ico K k, ((1 / τ) * x j - x (j + 1)) := by
        have hs := Finset.sum_Ico_add' (fun j ↦ (1 / τ) * x j - x (j + 1)) 0 t K
        rw [zero_add, htK, Nat.Ico_zero_eq_range] at hs
        exact hs
      exact h1.trans_eq h2
    have htele : ∑ j ∈ Finset.Ico K k, ((1 / τ) * x j - x (j + 1)) =
        (x K - x k) + (1 / τ - 1) * ∑ j ∈ Finset.Ico K k, x j := by
      rw [← sum_Ico_sub_succ x hKk, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hgeom : ∑ j ∈ Finset.Ico K k, x j ≤ (1 / (r - 1)) * x k := by
      have hsub : Finset.Ico K k ⊆ Finset.Ico K₀ k := Finset.Ico_subset_Ico_left (by omega)
      calc ∑ j ∈ Finset.Ico K k, x j
          ≤ ∑ j ∈ Finset.Ico K₀ k, x j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
              (hx_pos j (Finset.mem_Ico.mp hj).1).le
        _ ≤ (1 / (r - 1)) * x k := sum_Ico_le_div_sub_one_of_mul_le hr1
            (hx_pos K₀ le_rfl).le (fun j hj ↦ (hK₀ j hj).2.le) k (by omega)
    have h1t_sub : 0 ≤ 1 / τ - 1 := by
      have : 1 < 1 / τ := (one_lt_div hτ_pos).mpr hτ_hi
      linarith
    have hxk_pos : 0 < x k := hx_pos k (by omega)
    have hnum_le : Real.log ((seq (t + M) : ℝ) ^ (1 + 1 / τ) *
        ∏ j ∈ Finset.range (t + M), (seq j : ℝ) ^ (1 / τ) *
          Real.distInt ((seq j : ℝ) * α)) ≤ (A + (1 + v) * ε) * x k := by
      have hC_mul : C ≤ (1 + v) * ε * x k := (div_le_iff₀ hxk_pos).mp hCk
      have hgm := mul_le_mul_of_nonneg_left hgeom h1t_sub
      have hdiv_eq : (1 / τ - 1) * (1 / (r - 1) * x k) = (1 / τ - 1) / (r - 1) * x k := by ring
      rw [hnum_eq]
      dsimp [A, C] at hC_mul ⊢
      linarith
    have hden_ge : (1 + v) * x k ≤ x k + y k := by
      have hlt : v * x k < x (k + 1) := (lt_div_iff₀ hxk_pos).mp hvk
      linarith [hy_ge k]
    have hden_pos : 0 < x k + y k := lt_of_lt_of_le (mul_pos (by linarith) hxk_pos) hden_ge
    rw [hden_eq]
    calc Real.log _ / (x k + y k)
        ≤ ((A + (1 + v) * ε) * x k) / (x k + y k) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ ((A + (1 + v) * ε) * x k) / ((1 + v) * x k) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hxk_pos) hden_ge
      _ = A / (1 + v) + ε := by field_simp [hxk_pos.ne', (show (0 : ℝ) < 1 + v by linarith).ne']
  let seq_v : ℕ → ℝ := fun n ↦ wR - wR / ((n : ℝ) + 2)
  let seq_ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hwR_pos : 0 < wR := zero_lt_one.trans (hr1.trans_le hrw)
  have htend_v : Tendsto seq_v atTop (𝓝 wR) := by
    simpa [seq_v] using (tendsto_const_nhds (x := wR)).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htend_val : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (A / (1 + seq_v n) + seq_ε n)) atTop
      (𝓝 (ENNReal.ofReal (A / (1 + wR)))) :=
    ENNReal.tendsto_ofReal <| by
      have h1 : Tendsto (fun n : ℕ ↦ A / (1 + seq_v n)) atTop (𝓝 (A / (1 + wR))) :=
        (tendsto_const_nhds (x := A)).div ((tendsto_const_nhds (x := (1 : ℝ))).add htend_v)
          (by linarith)
      have h2 : Tendsto seq_ε atTop (𝓝 (0 : ℝ)) := by
        simpa [seq_ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [add_zero] using h1.add h2
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_val fun n ↦ ?_
  have hv0 : 0 < seq_v n := by
    dsimp [seq_v]
    have hlt : wR / ((n : ℝ) + 2) < wR :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [show (0 : ℝ) ≤ n by positivity])
    linarith
  have hvw : seq_v n < wR := by
    dsimp [seq_v]; linarith [div_pos hwR_pos (by positivity : (0 : ℝ) < n + 2)]
  exact hbound_vε (seq_v n) hv0 hvw (seq_ε n) (by dsimp [seq_ε]; positivity)

private lemma liminf_kimLiaoSup_ge_of_superexponential {α wR r τ : ℝ} (hα : Irrational α)
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal wR)
    (hr1 : 1 < r) (hrw : r ≤ wR) (hτ_lo : 1 < τ) (hτ_hi : τ < r)
    (hev_r : ∀ᶠ k : ℕ in atTop,
      2 ≤ (α.convergent k).den ∧
        r * Real.log (α.convergent k).den < Real.log (α.convergent (k + 1)).den) :
    ENNReal.ofReal ((1 / τ + (1 / τ - 1) / (r - 1)) / (1 + wR)) ≤
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (-Real.log (∏ j ∈ Finset.range k, (kimLiaoSubseqSup α τ j : ℝ) *
            Real.distInt ((kimLiaoSubseqSup α τ j : ℝ) * α) ^ (1 / τ)) /
          Real.log ((kimLiaoSubseqSup α τ k : ℝ) *
            (Real.distInt ((kimLiaoSubseqSup α τ k : ℝ) * α))⁻¹)))
        Filter.atTop := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ_lo
  have hτw : ENNReal.ofReal τ < TauCeti.simultaneousExponent ![α] := by
    rw [hw_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (hr1.trans_le hrw))).mpr
      (hτ_hi.trans_le hrw)
  obtain ⟨K₀', hK₀'⟩ := Filter.eventually_atTop.mp hev_r
  let K₀ : ℕ := max K₀' 1
  let q : ℕ → ℕ := fun k ↦ (α.convergent k).den
  let x : ℕ → ℝ := fun k ↦ Real.log (q k : ℝ)
  let y : ℕ → ℝ := fun k ↦ -Real.log (Real.distInt ((q k : ℝ) * α))
  have hK₀ : ∀ j, K₀ ≤ j → 2 ≤ q j ∧ r * x j < x (j + 1) := fun j hj ↦
    hK₀' j ((le_max_left _ _).trans hj)
  have hx_pos : ∀ j, K₀ ≤ j → 0 < x j := fun j hj ↦
    Real.log_pos (by exact_mod_cast (show 1 < q j by have := (hK₀ j hj).1; omega))
  have hq_strict : ∀ j, K₀ ≤ j → q j < q (j + 1) := fun j hj ↦ by
    have h1 := (hK₀ j hj).2
    have h2 : x j < x (j + 1) := by nlinarith [hx_pos j hj]
    have hpos : (0 : ℝ) < q j := by exact_mod_cast (α.convergent j).pos
    exact_mod_cast (Real.log_lt_log_iff hpos (by exact_mod_cast (α.convergent (j + 1)).pos)).mp h2
  have hmem_sup : ∀ j, K₀ ≤ j → q j ∈ kimLiaoSubseqSetSup α τ := fun j hj ↦ by
    rw [mem_kimLiaoSubseqSetSup]
    refine ⟨⟨j, by omega, rfl⟩, ?_⟩
    have hqj_pos : (0 : ℝ) < q j := by exact_mod_cast (α.convergent j).pos
    have hqj1_pos : (0 : ℝ) < q (j + 1) := by exact_mod_cast (α.convergent (j + 1)).pos
    have hlt_exp : τ * x j < x (j + 1) := by nlinarith [(hK₀ j hj).2, hx_pos j hj]
    have hq_lt : (q j : ℝ) ^ τ < (q (j + 1) : ℝ) := by
      rw [← Real.exp_log hqj1_pos, Real.rpow_def_of_pos hqj_pos, mul_comm]
      exact Real.exp_lt_exp.mpr hlt_exp
    calc (q j : ℝ) ^ τ * Real.distInt ((q j : ℝ) * α)
        ≤ (q j : ℝ) ^ τ * (1 / (q (j + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (distInt_convergent_den_le_inv α j) (by positivity)
      _ < (q (j + 1) : ℝ) * (1 / (q (j + 1) : ℝ)) :=
          mul_lt_mul_of_pos_right hq_lt (one_div_pos.mpr hqj1_pos)
      _ = 1 := mul_one_div_cancel hqj1_pos.ne'
      _ < 2 := one_lt_two
  obtain ⟨M, K, hKK₀, halign⟩ := nth_add_eq_convergent_den_add
    (infinite_kimLiaoSubseqSetSup hα hτw)
    (fun _ hn ↦ (mem_kimLiaoSubseqSetSup.mp hn).1) hq_strict hmem_sup
  let seq : ℕ → ℕ := kimLiaoSubseqSup α τ
  have hseq_tM : ∀ i : ℕ, seq (i + M) = q (i + K) := fun i ↦ by
    dsimp only [seq]; rw [kimLiaoSubseqSup_def]; exact halign i
  have hseq_pos : ∀ j, 1 ≤ seq j := fun j ↦ by
    obtain ⟨m, _, hm⟩ := (mem_kimLiaoSubseqSetSup.mp (kimLiaoSubseqSup_mem hα hτw j)).1
    change 1 ≤ kimLiaoSubseqSup α τ j; rw [hm]; exact (α.convergent m).pos
  have hd_pos : ∀ j, 0 < Real.distInt ((seq j : ℝ) * α) := fun j ↦
    distInt_natMul_pos_of_irrational hα (hseq_pos j)
  have hy_ge : ∀ j, x (j + 1) ≤ y j := fun j ↦ by
    have hqj_pos : 1 ≤ q j := (α.convergent j).pos
    have hlog := Real.log_le_log (distInt_natMul_pos_of_irrational hα hqj_pos)
      (distInt_convergent_den_le_inv α j)
    rw [one_div, Real.log_inv] at hlog; dsimp [x, y]; linarith
  have hy_lt : ∀ j, K₀ ≤ j → y j < x (j + 1) + Real.log 2 := fun j hj ↦ by
    have hqj1_2 : 2 ≤ q (j + 1) := (hK₀ j hj).1.trans (Real.monotone_den_convergent α j.le_succ)
    have hqj1_pos : (0 : ℝ) < q (j + 1) := by exact_mod_cast (α.convergent (j + 1)).pos
    have hgt := one_div_two_mul_lt_distInt_convergent_den hα hqj1_2
    have hlog := Real.log_lt_log (by positivity) hgt
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hqj1_pos.ne'] at hlog
    dsimp [x, y]; linarith
  let A : ℝ := 1 / τ + (1 / τ - 1) / (r - 1)
  have hA_pos : 0 < A := by
    have heq : A = (r / τ - 1) / (r - 1) := by
      dsimp [A]; field_simp [hτ_pos.ne', (sub_pos.mpr hr1).ne']; ring
    rw [heq]; exact div_pos (sub_pos.mpr ((one_lt_div hτ_pos).mpr hτ_hi)) (sub_pos.mpr hr1)
  let S₀ : ℝ := ∑ j ∈ Finset.range M,
    (-(Real.log (seq j : ℝ) + (1 / τ) * Real.log (Real.distInt ((seq j : ℝ) * α))))
  let C : ℝ := S₀ - (1 / τ) * x K
  have hx_top : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα))
  have hbound_uε : ∀ u : ℝ, wR < u → ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (A / (1 + u) - ε) ≤
        Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
          (-Real.log (∏ j ∈ Finset.range k, (seq j : ℝ) *
              Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) /
            Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹)))
          Filter.atTop := fun u hwu ε hε ↦ by
    have hu1 : 1 < u := (hr1.trans_le hrw).trans hwu
    have hev_u : ∀ᶠ k : ℕ in atTop, x (k + 1) / x k < u := by
      have hLu : Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (x (k + 1) / x k)) atTop <
          ENNReal.ofReal u := by
        rw [← simultaneousExponent_eq_limsup_log_den hα, hw_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu1)).mpr hwu
      exact (Filter.eventually_lt_of_limsup_lt hLu (by isBoundedDefault)).mono fun k hk ↦
        (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu1)).mp hk
    have htend_num : Tendsto (fun k : ℕ ↦ A + C / x k) atTop (𝓝 A) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := A)).add (tendsto_const_nhds.div_atTop hx_top)
    have htend_den : Tendsto (fun k : ℕ ↦ 1 + u + Real.log 2 / x k) atTop (𝓝 (1 + u)) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := 1 + u)).add (tendsto_const_nhds.div_atTop hx_top)
    have htend_q : Tendsto (fun k : ℕ ↦
        (A + C / x k) / (1 + u + Real.log 2 / x k)) atTop (𝓝 (A / (1 + u))) :=
      htend_num.div htend_den (by linarith)
    have hev_k : ∀ᶠ k : ℕ in atTop, K ≤ k ∧ x (k + 1) / x k < u ∧
        A / (1 + u) - ε ≤ (A + C / x k) / (1 + u + Real.log 2 / x k) ∧ 0 ≤ A + C / x k :=
      (Filter.eventually_ge_atTop K).and <| hev_u.and <|
        (htend_q.eventually (le_mem_nhds (by linarith))).and
          (htend_num.eventually (le_mem_nhds hA_pos))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hev_k
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (M + K₁)] with n hn
    let t : ℕ := n - M
    have hn_eq : t + M = n := Nat.sub_add_cancel (by omega)
    let k : ℕ := t + K
    have hk_ge : K₁ ≤ k := by omega
    obtain ⟨hKk, hku, hq_ge, hnum_nn⟩ := hK₁ k hk_ge
    have hqk_pos : (0 : ℝ) < seq n := by exact_mod_cast hseq_pos n
    have hnum_eq : -Real.log (∏ j ∈ Finset.range n,
        (seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) =
        S₀ + ∑ i ∈ Finset.range t, ((1 / τ) * y (i + K) - x (i + K)) := by
      rw [Real.log_prod fun j _ ↦
            (mul_pos (by exact_mod_cast hseq_pos j) (Real.rpow_pos_of_pos (hd_pos j) _)).ne',
        ← Finset.sum_neg_distrib, ← hn_eq, add_comm t M, Finset.sum_range_add]
      have hpref : ∑ j ∈ Finset.range M,
          -Real.log ((seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) = S₀ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hqj : (0 : ℝ) < seq j := by exact_mod_cast hseq_pos j
        rw [Real.log_mul hqj.ne' (Real.rpow_pos_of_pos (hd_pos j) _).ne',
          Real.log_rpow (hd_pos j)]
      have htail : ∑ i ∈ Finset.range t,
          -Real.log ((seq (M + i) : ℝ) * Real.distInt ((seq (M + i) : ℝ) * α) ^ (1 / τ)) =
          ∑ i ∈ Finset.range t, ((1 / τ) * y (i + K) - x (i + K)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hqi : (0 : ℝ) < seq (M + i) := by exact_mod_cast hseq_pos (M + i)
        rw [Real.log_mul hqi.ne' (Real.rpow_pos_of_pos (hd_pos (M + i)) _).ne',
          Real.log_rpow (hd_pos (M + i)), add_comm M i, hseq_tM i]
        dsimp [x, y]; ring
      rw [hpref, htail]
    have hden_eq : Real.log ((seq n : ℝ) * (Real.distInt ((seq n : ℝ) * α))⁻¹) = x k + y k := by
      rw [Real.log_mul hqk_pos.ne' (inv_pos.mpr (hd_pos n)).ne', Real.log_inv, ← hn_eq, hseq_tM t]
    have hsum_ico : ∑ j ∈ Finset.Ico K k, ((1 / τ) * x (j + 1) - x j) ≤
        ∑ i ∈ Finset.range t, ((1 / τ) * y (i + K) - x (i + K)) := by
      have h1 : ∑ j ∈ Finset.Ico K k, ((1 / τ) * x (j + 1) - x j) =
          ∑ i ∈ Finset.range t, ((1 / τ) * x (i + K + 1) - x (i + K)) := by
        have hs := Finset.sum_Ico_add' (fun j ↦ (1 / τ) * x (j + 1) - x j) 0 t K
        rw [zero_add, Nat.Ico_zero_eq_range] at hs
        exact hs.symm
      rw [h1]
      exact Finset.sum_le_sum fun i _ ↦ by
        have := mul_le_mul_of_nonneg_left (hy_ge (i + K)) (one_div_nonneg.mpr hτ_pos.le)
        linarith
    have htele : ∑ j ∈ Finset.Ico K k, ((1 / τ) * x (j + 1) - x j) =
        (1 / τ) * (x k - x K) + (1 / τ - 1) * ∑ j ∈ Finset.Ico K k, x j := by
      have hsub := sum_Ico_sub_succ x hKk
      rw [Finset.mul_sum]
      have h2 : (1 / τ) * (x k - x K) =
          ∑ j ∈ Finset.Ico K k, (1 / τ) * (x (j + 1) - x j) := by
        rw [← Finset.mul_sum, show ∑ j ∈ Finset.Ico K k, (x (j + 1) - x j) =
          -(∑ j ∈ Finset.Ico K k, (x j - x (j + 1))) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsub]
        ring
      rw [h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hgeom : ∑ j ∈ Finset.Ico K k, x j ≤ (1 / (r - 1)) * x k := by
      have hsub : Finset.Ico K k ⊆ Finset.Ico K₀ k := Finset.Ico_subset_Ico_left (by omega)
      calc ∑ j ∈ Finset.Ico K k, x j
          ≤ ∑ j ∈ Finset.Ico K₀ k, x j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
              (hx_pos j (Finset.mem_Ico.mp hj).1).le
        _ ≤ (1 / (r - 1)) * x k := sum_Ico_le_div_sub_one_of_mul_le hr1
            (hx_pos K₀ le_rfl).le (fun j hj ↦ (hK₀ j hj).2.le) k (by omega)
    have h1t_neg : 1 / τ - 1 ≤ 0 := by
      have : 1 / τ < 1 := (div_lt_one hτ_pos).mpr hτ_lo
      linarith
    have hxk_pos : 0 < x k := hx_pos k (by omega)
    have hnum_ge : (A + C / x k) * x k ≤
        -Real.log (∏ j ∈ Finset.range n,
          (seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) := by
      have hgm := mul_le_mul_of_nonpos_left hgeom h1t_neg
      have hdiv_eq : (1 / τ - 1) * (1 / (r - 1) * x k) = (1 / τ - 1) / (r - 1) * x k := by ring
      have hmul : (A + C / x k) * x k = A * x k + C := by field_simp [hxk_pos.ne']
      rw [hmul, hnum_eq]
      dsimp [A, C] at hgm ⊢
      linarith
    have hden_pos : 0 < x k + y k := by
      have hyk_pos : 0 < y k := lt_of_lt_of_le (hx_pos (k + 1) (by omega)) (hy_ge k)
      linarith
    have hden_le : x k + y k ≤ (1 + u + Real.log 2 / x k) * x k := by
      have hxk1 : x (k + 1) < u * x k := (div_lt_iff₀ hxk_pos).mp hku
      have hyk : y k < x (k + 1) + Real.log 2 := hy_lt k (by omega)
      have hmul : (1 + u + Real.log 2 / x k) * x k = (1 + u) * x k + Real.log 2 := by
        field_simp [hxk_pos.ne']
      linarith
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hden_eq]
    calc A / (1 + u) - ε
        ≤ (A + C / x k) / (1 + u + Real.log 2 / x k) := hq_ge
      _ = ((A + C / x k) * x k) / ((1 + u + Real.log 2 / x k) * x k) := by
          field_simp [hxk_pos.ne']
      _ ≤ ((A + C / x k) * x k) / (x k + y k) :=
          div_le_div_of_nonneg_left (mul_nonneg hnum_nn hxk_pos.le) hden_pos hden_le
      _ ≤ (-Real.log _) / (x k + y k) := div_le_div_of_nonneg_right hnum_ge hden_pos.le
  let seq_u : ℕ → ℝ := fun n ↦ wR + 1 / ((n : ℝ) + 1)
  let seq_ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htend_u : Tendsto seq_u atTop (𝓝 wR) := by
    simpa [seq_u, one_div] using
      (tendsto_const_nhds (x := wR)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_val : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (A / (1 + seq_u n) - seq_ε n)) atTop
      (𝓝 (ENNReal.ofReal (A / (1 + wR)))) :=
    ENNReal.tendsto_ofReal <| by
      have h1 : Tendsto (fun n : ℕ ↦ A / (1 + seq_u n)) atTop (𝓝 (A / (1 + wR))) :=
        (tendsto_const_nhds (x := A)).div ((tendsto_const_nhds (x := (1 : ℝ))).add htend_u)
          (by linarith)
      have h2 : Tendsto seq_ε atTop (𝓝 (0 : ℝ)) := by
        simpa [seq_ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [sub_zero] using h1.sub h2
  refine le_of_tendsto_of_tendsto' htend_val tendsto_const_nhds fun n ↦ ?_
  exact hbound_uε (seq_u n)
    (by dsimp [seq_u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    (seq_ε n) (by dsimp [seq_ε]; positivity)

/-! ### Superexponential Uniform Rotation Dimension Identity -/

/-- For every irrational $\alpha \in [0, 1)$ satisfying
$\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} > 1$, one has
$\dim_{\mathrm{H}}\bigl(\bigcup_{\tau > 1} \mathcal{U}_\tau[\alpha]\bigr) =
\dim_{\mathrm{H}}(\mathcal{U}_1[\alpha]) = \frac{1}{w(\alpha) + 1}$.
Uses the Kim–Liao pillar `PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet`. -/
theorem dimH_uniformInhomApproxSet_of_superexponential {α : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hliminf : 1 < Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop) :
    dimH (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) =
        1 / (TauCeti.simultaneousExponent ![α] + 1) ∧
      dimH (uniformInhomApproxSet α 1) =
        1 / (TauCeti.simultaneousExponent ![α] + 1) := by
  set w : ℝ≥0∞ := TauCeti.simultaneousExponent ![α]
  set w' : ℝ≥0∞ := Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
    (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop
  have hsub_u1 : (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) ⊆
      uniformInhomApproxSet α 1 :=
    iUnion₂_subset fun _ hτ ↦ uniformInhomApproxSet_anti α hτ.le
  rcases eq_or_ne w ⊤ with hw_top | hw_fin
  · have hle : dimH (uniformInhomApproxSet α 1) ≤ 0 := by
      have h := dimH_uniformInhomApproxSet_one_le hα
      change dimH (uniformInhomApproxSet α 1) ≤ 2 / (w + 1) at h
      rw [hw_top] at h; simpa using h
    have hU1 : dimH (uniformInhomApproxSet α 1) = 0 := nonpos_iff_eq_zero.mp hle
    have hUnion : dimH (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) = 0 :=
      nonpos_iff_eq_zero.mp ((dimH_mono hsub_u1).trans hle)
    simp [w, hw_top, hU1, hUnion]
  · have hw'_le_w : w' ≤ w := by
      change w' ≤ TauCeti.simultaneousExponent ![α]
      rw [simultaneousExponent_eq_limsup_log_den hα]
      exact Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    have hw_gt1 : 1 < w := hliminf.trans_le hw'_le_w
    have hw'_fin : w' ≠ ⊤ := ne_top_of_le_ne_top hw_fin hw'_le_w
    set wR : ℝ := w.toReal
    set w'R : ℝ := w'.toReal
    have hw_eq : w = ENNReal.ofReal wR := (ENNReal.ofReal_toReal hw_fin).symm
    have hw'_gt1 : 1 < w'R := by simpa [w'R] using ENNReal.toReal_strict_mono hw'_fin hliminf
    have hw'w : w'R ≤ wR := ENNReal.toReal_mono hw_fin hw'_le_w
    let r : ℝ := (1 + w'R) / 2
    have hr1 : 1 < r := by dsimp [r]; linarith
    have hr_lt_w' : r < w'R := by dsimp [r]; linarith
    have hrw : r ≤ wR := hr_lt_w'.le.trans hw'w
    have hev_r : ∀ᶠ k : ℕ in atTop,
        2 ≤ (α.convergent k).den ∧
          r * Real.log (α.convergent k).den < Real.log (α.convergent (k + 1)).den := by
      have hr_enn : ENNReal.ofReal r < w' := by
        rw [← ENNReal.ofReal_toReal hw'_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw'_gt1)).mpr hr_lt_w'
      have h1 := Filter.eventually_lt_of_lt_liminf hr_enn (by isBoundedDefault)
      have h2 := (Real.tendsto_den_convergent hα).eventually_ge_atTop 2
      filter_upwards [h1, h2] with k hk1 hk2
      have hlog_pos : 0 < Real.log ((α.convergent k).den : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < (α.convergent k).den))
      have hdiv : r < Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den :=
        (ENNReal.ofReal_lt_ofReal_iff'.mp hk1).1
      exact ⟨hk2, (lt_div_iff₀ hlog_pos).mp hdiv⟩
    have htarget : ENNReal.ofReal (1 / (1 + wR)) = 1 / (w + 1) := by
      rw [ENNReal.ofReal_div_of_pos (by linarith : 0 < 1 + wR), ENNReal.ofReal_one,
        ENNReal.ofReal_add zero_le_one (by linarith : 0 ≤ wR), ENNReal.ofReal_one, ← hw_eq,
        add_comm]
    have hupper : dimH (uniformInhomApproxSet α 1) ≤ 1 / (w + 1) := by
      rw [← htarget]
      let seq_τ : ℕ → ℝ := fun n ↦ 1 - (1 - 1 / r) / ((n : ℝ) + 2)
      have h1r_lt1 : 1 / r < 1 := (div_lt_one (zero_lt_one.trans hr1)).mpr hr1
      have htend_τ : Tendsto seq_τ atTop (𝓝 (1 : ℝ)) := by
        simpa [seq_τ] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have htend_val : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal ((1 / seq_τ n + (1 / seq_τ n - 1) / (r - 1)) / (1 + wR))) atTop
          (𝓝 (ENNReal.ofReal (1 / (1 + wR)))) :=
        ENNReal.tendsto_ofReal <| by
          have hinv : Tendsto (fun n : ℕ ↦ 1 / seq_τ n) atTop (𝓝 (1 : ℝ)) := by
            simpa [one_div] using htend_τ.inv₀ one_ne_zero
          have hsub : Tendsto (fun n : ℕ ↦ 1 / seq_τ n - 1) atTop (𝓝 (0 : ℝ)) := by
            simpa [sub_self] using hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))
          have hnum : Tendsto (fun n : ℕ ↦ 1 / seq_τ n + (1 / seq_τ n - 1) / (r - 1)) atTop
              (𝓝 (1 : ℝ)) := by
            simpa [zero_div, add_zero] using hinv.add (hsub.div_const (r - 1))
          exact hnum.div_const (1 + wR)
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_val fun n ↦ ?_
      have hlo_n : 1 / r < seq_τ n := by
        dsimp [seq_τ]
        have hlt : (1 - 1 / r) / ((n : ℝ) + 2) < 1 - 1 / r :=
          (div_lt_iff₀ (by positivity)).mpr
            (by nlinarith [sub_pos.mpr h1r_lt1, show (0 : ℝ) ≤ n by positivity])
        linarith
      have hhi_n : seq_τ n < 1 := by
        dsimp [seq_τ]
        linarith [div_pos (sub_pos.mpr h1r_lt1) (by positivity : (0 : ℝ) < n + 2)]
      have hτn_pos : 0 < seq_τ n := (one_div_pos.mpr (zero_lt_one.trans hr1)).trans hlo_n
      have hwinv : w⁻¹ < ENNReal.ofReal (seq_τ n) := by
        rw [hw_eq, ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans (hr1.trans_le hrw))]
        refine (ENNReal.ofReal_lt_ofReal_iff hτn_pos).mpr ?_
        rw [← one_div]
        exact (one_div_le_one_div_of_le (zero_lt_one.trans hr1) hrw).trans_lt hlo_n
      calc dimH (uniformInhomApproxSet α 1)
          ≤ dimH (uniformInhomApproxSet α (seq_τ n)) :=
            dimH_mono (uniformInhomApproxSet_anti α hhi_n.le)
        _ ≤ ENNReal.ofReal ((1 / seq_τ n + (1 / seq_τ n - 1) / (r - 1)) / (1 + wR)) := by
            rw [(PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet
              hα_mem hα hw_gt1 hτn_pos).2.1 hwinv hhi_n]
            exact liminf_kimLiaoSub_le_of_superexponential hα hw_eq hr1 hrw hlo_n hhi_n hev_r
    have hlower : 1 / (w + 1) ≤ dimH (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) := by
      rw [← htarget]
      let seq_τ : ℕ → ℝ := fun n ↦ 1 + (r - 1) / ((n : ℝ) + 2)
      have htend_τ : Tendsto seq_τ atTop (𝓝 (1 : ℝ)) := by
        simpa [seq_τ] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have htend_val : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal ((1 / seq_τ n + (1 / seq_τ n - 1) / (r - 1)) / (1 + wR))) atTop
          (𝓝 (ENNReal.ofReal (1 / (1 + wR)))) :=
        ENNReal.tendsto_ofReal <| by
          have hinv : Tendsto (fun n : ℕ ↦ 1 / seq_τ n) atTop (𝓝 (1 : ℝ)) := by
            simpa [one_div] using htend_τ.inv₀ one_ne_zero
          have hsub : Tendsto (fun n : ℕ ↦ 1 / seq_τ n - 1) atTop (𝓝 (0 : ℝ)) := by
            simpa [sub_self] using hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))
          have hnum : Tendsto (fun n : ℕ ↦ 1 / seq_τ n + (1 / seq_τ n - 1) / (r - 1)) atTop
              (𝓝 (1 : ℝ)) := by
            simpa [zero_div, add_zero] using hinv.add (hsub.div_const (r - 1))
          exact hnum.div_const (1 + wR)
      refine le_of_tendsto_of_tendsto' htend_val tendsto_const_nhds fun n ↦ ?_
      have hlo_n : 1 < seq_τ n := by
        dsimp [seq_τ]
        linarith [div_pos (sub_pos.mpr hr1) (by positivity : (0 : ℝ) < n + 2)]
      have hhi_n : seq_τ n < r := by
        dsimp [seq_τ]
        have hlt : (r - 1) / ((n : ℝ) + 2) < r - 1 :=
          (div_lt_iff₀ (by positivity)).mpr
            (by nlinarith [sub_pos.mpr hr1, show (0 : ℝ) ≤ n by positivity])
        linarith
      have hτn_pos : 0 < seq_τ n := zero_lt_one.trans hlo_n
      have hτn_w : ENNReal.ofReal (seq_τ n) < w := by
        rw [hw_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (hr1.trans_le hrw))).mpr
          (hhi_n.trans_le hrw)
      calc ENNReal.ofReal ((1 / seq_τ n + (1 / seq_τ n - 1) / (r - 1)) / (1 + wR))
          ≤ dimH (uniformInhomApproxSet α (seq_τ n)) := by
            rw [(PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet
              hα_mem hα hw_gt1 hτn_pos).2.2.1 hlo_n hτn_w]
            exact liminf_kimLiaoSup_ge_of_superexponential hα hw_eq hr1 hrw hlo_n hhi_n hev_r
        _ ≤ dimH (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) :=
            dimH_mono
              (Set.subset_iUnion₂ (s := fun τ (_ : 1 < τ) ↦ uniformInhomApproxSet α τ)
                (seq_τ n) hlo_n)
    have hmid : dimH (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) ≤
        dimH (uniformInhomApproxSet α 1) := dimH_mono hsub_u1
    exact ⟨le_antisymm (hmid.trans hupper) hlower, le_antisymm hupper (hlower.trans hmid)⟩

end Papers.arxiv_2504_02583
