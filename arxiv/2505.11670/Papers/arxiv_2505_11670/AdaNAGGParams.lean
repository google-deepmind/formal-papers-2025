module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.AdaNAGG
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Generalized AdaNAG (`AdaNAG-G`) Parameter Families

Formalizes Appendix D.2–D.4 (`appendix/appendix_sec6_adanag_g.tex`) of Suh and Ma
(`arXiv:2505.11670v1`) on real inner product spaces, specializing `AdaNAGG.lean` to the
polynomial (`p > 2`, including `p = 12`) and square-root (`τ_k = 2 * √(k + 3)`, `α_k = 1 / 2`)
parameter families, including their `O(L / k^2)` / `O(L / k)` and `liminf s_k ≥ 1 / (3 * L)`
guarantees. All results use standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section PolyParameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Polynomial `AdaNAG-G` sequence `τ_k = ((k + 2) + p) / p` via
`TauCeti.chambolleDossalWeight`. -/
def adaNAGGPolyTau (p : ℝ) (k : ℕ) : ℝ := TauCeti.chambolleDossalWeight p (k + 2)
/-- Definitional unfolding of `adaNAGGPolyTau`. -/
theorem adaNAGGPolyTau_def (p : ℝ) (k : ℕ) : adaNAGGPolyTau p k = ((k : ℝ) + p + 2) / p := by
  rw [adaNAGGPolyTau, TauCeti.chambolleDossalWeight_def]; push_cast; ring
/-- Polynomial `AdaNAG-G` parameter `α_k = (1 / 2) * (τ_{k+1} - 1)^2 / τ_k^2`. -/
def adaNAGGPolyAlpha (p : ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * (adaNAGGPolyTau p (k + 1) - 1) ^ 2 / adaNAGGPolyTau p k ^ 2
/-- Definitional unfolding of `adaNAGGPolyAlpha`. -/
theorem adaNAGGPolyAlpha_def (p : ℝ) (k : ℕ) : adaNAGGPolyAlpha p k =
    (1 / 2) * (adaNAGGPolyTau p (k + 1) - 1) ^ 2 / adaNAGGPolyTau p k ^ 2 := by rfl
/-- Closed-form expression `α_k = (k + 3)^2 / (2 * (k + p + 2)^2)`. -/
theorem adaNAGGPolyAlpha_eq {p : ℝ} (hp : 0 < p) (k : ℕ) :
    adaNAGGPolyAlpha p k = ((k : ℝ) + 3) ^ 2 / (2 * ((k : ℝ) + p + 2) ^ 2) := by
  rw [adaNAGGPolyAlpha_def, adaNAGGPolyTau_def, adaNAGGPolyTau_def]; push_cast; field_simp; ring
/-- Initial weight `B_0 = α_0^2 * τ_0^2` for the polynomial parameter family. -/
def adaNAGGPolyB0 (p : ℝ) : ℝ := adaNAGGPolyAlpha p 0 ^ 2 * adaNAGGPolyTau p 0 ^ 2
/-- Definitional unfolding of `adaNAGGPolyB0`. -/
theorem adaNAGGPolyB0_def (p : ℝ) :
    adaNAGGPolyB0 p = adaNAGGPolyAlpha p 0 ^ 2 * adaNAGGPolyTau p 0 ^ 2 := by rfl
/-- Agreement of `adaNAGGPolyB0 p` with the `k = -1` recurrence formula. -/
theorem adaNAGGPolyB0_eq_init {p : ℝ} (hp : 0 < p) :
    let τm1 := ((p + 1) / p : ℝ); let αm1 := (1 / 2 : ℝ) * (adaNAGGPolyTau p 0 - 1) ^ 2 / τm1 ^ 2
    adaNAGGPolyB0 p = adaNAGGPolyAlpha p 0 ^ 2 * adaNAGGPolyTau p 0 ^ 2 *
      ((adaNAGGPolyTau p 0 - 1) ^ 2 / (αm1 * τm1 ^ 2) - 1) := by
  intro τm1 αm1; dsimp [αm1, τm1]; rw [adaNAGGPolyB0_def, adaNAGGPolyTau_def]; push_cast
  field_simp; ring
/-- Uniform admissibility constant `r = 27 / (2 * (p + 3) * (2 * p^2 + 8 * p + 17))`. -/
def adaNAGGPolyR (p : ℝ) : ℝ := 27 / (2 * (p + 3) * (2 * p ^ 2 + 8 * p + 17))
/-- Definitional unfolding of `adaNAGGPolyR`. -/
theorem adaNAGGPolyR_def (p : ℝ) :
    adaNAGGPolyR p = 27 / (2 * (p + 3) * (2 * p ^ 2 + 8 * p + 17)) := by rfl
private theorem tendsto_nat_add_div (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) / ((k : ℝ) + b)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (a - b) / ((k : ℝ) + b)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [add_zero] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨Nat.ceil |b| + 1, fun k hk ↦ ?_⟩)
  have h2 : ((⌈|b|⌉₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
  have hne : (k : ℝ) + b ≠ 0 := by
    have hb := (abs_le.mp (by linarith [Nat.le_ceil |b|, h2] : |b| ≤ (k : ℝ) - 1)).1; linarith
  field_simp [hne]; ring
private theorem poly_B_eq {p : ℝ} (hp : 0 < p) (k : ℕ) :
    adaNAGGB (adaNAGGPolyTau p) (adaNAGGPolyAlpha p) (adaNAGGPolyB0 p) k =
      adaNAGGPolyAlpha p k ^ 2 * adaNAGGPolyTau p k ^ 2 := by
  cases k with
  | zero => rw [adaNAGGB_zero, adaNAGGPolyB0_def]
  | succ m =>
    rw [adaNAGGB_succ, adaNAGGPolyAlpha_eq hp, adaNAGGPolyAlpha_eq hp,
      adaNAGGPolyTau_def, adaNAGGPolyTau_def]; push_cast; field_simp; ring
private theorem poly_A_eq {p : ℝ} (hp : 0 < p) (k : ℕ) :
    adaNAGGA (adaNAGGPolyTau p) (adaNAGGPolyAlpha p) k =
      ((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 2 / (2 * p ^ 2 * ((k : ℝ) + p + 3)) := by
  rw [adaNAGGA_def, adaNAGGPolyAlpha_eq hp, adaNAGGPolyTau_def]; push_cast; field_simp; ring
private theorem poly_alpha_tau_sq {p : ℝ} (hp : 0 < p) (k : ℕ) :
    adaNAGGPolyAlpha p k * adaNAGGPolyTau p k ^ 2 = ((k : ℝ) + 3) ^ 2 / (2 * p ^ 2) := by
  rw [adaNAGGPolyAlpha_eq hp, adaNAGGPolyTau_def]; field_simp
private theorem poly_rL_eq {p : ℝ} (hp : 0 < p) (k : ℕ) :
    adaNAGGRL (adaNAGGPolyTau p) (adaNAGGPolyAlpha p) (adaNAGGPolyB0 p) k =
      (((k : ℝ) + p + 3) / ((k : ℝ) + 4) * (((k : ℝ) + 3) / ((k : ℝ) + 4))) /
        (2 * (((k : ℝ) + p + 2) / ((k : ℝ) + 3)) ^ 2 + 1) := by
  have ha : adaNAGGPolyAlpha p k ≠ 0 := by rw [adaNAGGPolyAlpha_eq hp]; positivity
  have ht : adaNAGGPolyTau p k ≠ 0 := by rw [adaNAGGPolyTau_def]; positivity
  rw [adaNAGGRL_def, adaNAGGRho_eq ha ht, poly_B_eq hp, poly_A_eq hp, poly_alpha_tau_sq hp,
    adaNAGGPolyAlpha_eq hp, adaNAGGPolyTau_def]; field_simp
/-- Admissibility of the polynomial parameter family for `2 < p`. -/
theorem adaNAGGPolyAdmissible {p : ℝ} (hp : 2 < p) :
    AdaNAGGAdmissible (adaNAGGPolyTau p) (adaNAGGPolyAlpha p)
      (adaNAGGPolyB0 p) (adaNAGGPolyR p) := by
  have hp0 : 0 < p := by linarith
  rw [adaNAGGAdmissible_iff]
  refine ⟨by rw [adaNAGGPolyR_def]; positivity, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · rw [adaNAGGPolyAlpha_eq hp0]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hp])⟩
  · rw [adaNAGGPolyTau_def, one_lt_div hp0]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [poly_B_eq hp0, adaNAGGPolyAlpha_eq hp0, adaNAGGPolyTau_def]; positivity
  · have hnum : (0 : ℝ) ≤ (p - 2) * ((k : ℝ) + 2 + p + 1) + 1 := by
      have : 0 ≤ (p - 2) * ((k : ℝ) + 2 + p + 1) := by positivity
      linarith
    have hden : (0 : ℝ) ≤ ((k : ℝ) + 2 + 1) * ((k : ℝ) + 2 + p + 1) := by positivity
    exact (le_add_of_nonneg_right (div_nonneg hnum hden)).trans_eq
      (chambolleDossalWeight_ratio_eq hp0 2 k).symm
  · rw [poly_rL_eq hp0, adaNAGGPolyAlpha_eq hp0, adaNAGGPolyR_def]; push_cast
    have hm1 : 3 / (2 * (p + 3)) ≤ ((k : ℝ) + 3) / (2 * ((k : ℝ) + p + 3)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hp])
    have hm2 : ((k : ℝ) + p + 2) / ((k : ℝ) + 3) ≤ (p + 2) / 3 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hp])
    have hm3 : 2 * (((k : ℝ) + p + 2) / ((k : ℝ) + 3)) ^ 2 + 1 ≤ 2 * ((p + 2) / 3) ^ 2 + 1 := by
      have := pow_le_pow_left₀ (by positivity) hm2 2; linarith
    calc 27 / (2 * (p + 3) * (2 * p ^ 2 + 8 * p + 17)) /
          (((k : ℝ) + 1 + 3) ^ 2 / (2 * ((k : ℝ) + 1 + p + 2) ^ 2))
        = (3 / (2 * (p + 3))) / (2 * ((p + 2) / 3) ^ 2 + 1) *
            (2 * (((k : ℝ) + p + 3) / ((k : ℝ) + 4)) ^ 2) := by field_simp; ring
      _ ≤ (((k : ℝ) + 3) / (2 * ((k : ℝ) + p + 3))) /
            (2 * (((k : ℝ) + p + 2) / ((k : ℝ) + 3)) ^ 2 + 1) *
            (2 * (((k : ℝ) + p + 3) / ((k : ℝ) + 4)) ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hm1 (by positivity) hm3)
            (by positivity)
      _ = _ := by field_simp
private theorem poly_rL_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (adaNAGGRL (adaNAGGPolyTau p) (adaNAGGPolyAlpha p) (adaNAGGPolyB0 p))
      atTop (𝓝 (1 / 3)) := by
  have h1 := (tendsto_nat_add_div (p + 3) 4).mul (tendsto_nat_add_div 3 4)
  have h2 : Tendsto (fun k : ℕ ↦ 2 * (((k : ℝ) + (p + 2)) / ((k : ℝ) + 3)) ^ 2 + (1 : ℝ))
      atTop (𝓝 (2 * 1 ^ 2 + 1)) :=
    (((tendsto_nat_add_div (p + 2) 3).pow 2).const_mul 2).add tendsto_const_nhds
  have hlim0 := h1.div h2 (by norm_num)
  rw [show ((1 : ℝ) * 1) / (2 * 1 ^ 2 + 1) = 1 / 3 by norm_num] at hlim0
  exact hlim0.congr fun k ↦ by simp only [Pi.div_apply]; rw [poly_rL_eq hp k]; ring
private theorem poly_rs_eventually_ge_one {p : ℝ} (hp : 2 < p) :
    ∃ N : ℕ, ∀ k ≥ N, 1 ≤ adaNAGGRs (adaNAGGPolyTau p) (adaNAGGPolyAlpha p) k := by
  have hp0 : 0 < p := by linarith
  refine ⟨Nat.ceil (1 / (p - 2)) + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 1 / (p - 2) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.succ_le_succ_iff.mp hk))
  have hpm : 1 ≤ (p - 2) * ((m : ℝ) + 4) := by
    have := (div_le_iff₀ (by linarith : 0 < p - 2)).mp hm; nlinarith
  have heq : adaNAGGRs (adaNAGGPolyTau p) (adaNAGGPolyAlpha p) (m + 1) =
      1 + ((p - 2) * ((m : ℝ) + 4) - 1) / ((m : ℝ) + 5) ^ 2 := by
    rw [adaNAGGRs_succ, poly_A_eq hp0, poly_A_eq hp0, adaNAGGPolyAlpha_eq hp0,
      adaNAGGPolyTau_def]; push_cast
    field_simp [hp0.ne', (by positivity : (m : ℝ) + 4 ≠ 0), (by positivity : (m : ℝ) + 5 ≠ 0)]
    ring
  rw [heq]; linarith [div_nonneg (sub_nonneg.mpr hpm) (sq_nonneg ((m : ℝ) + 5))]
private theorem sum_Icc_sq_ge_cube_div_three (k : ℕ) :
    (k : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; push_cast
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
/-- Generalized convergence rates, step-size lower bound, and `liminf s_k ≥ 1 / (3 * L)`
for polynomial `AdaNAG-G` (`p > 2`, `0 < L₀ ≤ L`). -/
theorem adaNAGG_poly_convergence_of_le {p L L₀ : ℝ} (hp : 2 < p) (hL : 0 < L) (hL₀ : 0 < L₀)
    (hL₀L : L₀ ≤ L) {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) :
    let τ := adaNAGGPolyTau p; let α := adaNAGGPolyAlpha p; let B₀ := adaNAGGPolyB0 p
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (adaNAGGPolyR p / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (p ^ 2 * ((k : ℝ) + p + 3) / (((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 2)) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) ∧
    (∀ k : ℕ, 27 / ((p + 3) * (2 * p ^ 2 + 8 * p + 17)) * (1 / L) ≤ s k) ∧
    ((1 / (3 * L) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop ∧
    (IsCoboundedUnder (· ≥ ·) atTop s → 1 / (3 * L) ≤ Filter.liminf s atTop) := by
  intro τ α B₀ s₀ x s R; have hp0 : 0 < p := by linarith
  have hadm : AdaNAGGAdmissible τ α B₀ (adaNAGGPolyR p) := adaNAGGPolyAdmissible hp
  have hs₀ : 0 < s₀ := hadm.s0_pos hL₀
  obtain ⟨hsa, hsub, hf_bigO, _, hgrad_bigO⟩ :=
    adaNAGG_convergence_of_le hL hL₀ hL₀L hconv hsmooth hadm x₀ hmin
  have hsub' : ∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (p ^ 2 * ((k : ℝ) + p + 3) / (((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 2)) * R :=
    fun k ↦ (hsub k).trans_eq (by
      change (1 / (2 * s (k + 1) * adaNAGGA τ α k)) * R = _
      have := (adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau
        hadm.B_pos x₀ (k + 1)).ne'
      rw [poly_A_eq hp0 k]; field_simp)
  have hf_k2 : (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) := by
    refine hf_bigO.trans (IsBigO.of_bound (2 * p ^ 2) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    change ‖L / (α k * τ k ^ 2)‖ ≤ _
    rw [poly_alpha_tau_sq hp0 k, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hinv := one_div_le_one_div_of_le (sq_pos_of_pos hk_pos)
      (by nlinarith : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 3) ^ 2)
    exact (by field_simp : L / (((k : ℝ) + 3) ^ 2 / (2 * p ^ 2)) =
      2 * p ^ 2 * L * (1 / ((k : ℝ) + 3) ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_left hinv
        (by positivity : (0 : ℝ) ≤ 2 * p ^ 2 * L)).trans_eq (by ring))
  have hg_k3 :
      (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) := by
    refine hgrad_bigO.trans
      (IsBigO.of_bound (6 * p ^ 2) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsum_lb : (k : ℝ) ^ 3 / (6 * p ^ 2) ≤ ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ poly_alpha_tau_sq hp0 i, ← Finset.sum_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2 ≤ ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) + 3) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      nlinarith [sum_Icc_sq_ge_cube_div_three k, sq_pos_of_pos hp0]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg L)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hadm.alpha_pos i).le (sq_nonneg _))),
      Real.norm_of_nonneg (by positivity)]
    exact (by ring : L ^ 2 / ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2 =
      L ^ 2 * (1 / ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsum_lb)
        (sq_nonneg L)).trans_eq (by field_simp))
  have hs_all : ∀ k : ℕ, 27 / ((p + 3) * (2 * p ^ 2 + 8 * p + 17)) * (1 / L) ≤ s k := by
    intro k; cases k with
    | zero =>
      have hs0_eq : s 0 = 9 * (p + 2) / (p * (2 * p ^ 2 + 8 * p + 17)) * (1 / L₀) := by
        dsimp [s, s₀, τ, α]; rw [adaNAGGS_zero, poly_A_eq hp0 0, adaNAGGPolyAlpha_eq hp0 0,
          adaNAGGPolyAlpha_eq hp0 1, adaNAGGPolyTau_def, adaNAGGPolyR_def]; push_cast
        field_simp; ring
      have hnum : 27 / ((p + 3) * (2 * p ^ 2 + 8 * p + 17)) ≤
          9 * (p + 2) / (p * (2 * p ^ 2 + 8 * p + 17)) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      exact hs0_eq ▸ mul_le_mul hnum (one_div_le_one_div_of_le hL₀ hL₀L)
        (one_div_nonneg.mpr hL.le) (by positivity)
    | succ m =>
      have hα_le : α (m + 1) ≤ 1 / 2 := by
        dsimp [α]; rw [adaNAGGPolyAlpha_eq hp0]; push_cast
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), hp])
      have h1 := hsa m; change adaNAGGPolyR p / L ≤ s (m + 1) * α (m + 1) at h1
      have h2 := mul_le_mul_of_nonneg_left hα_le (adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀
        hadm.alpha_pos hadm.one_lt_tau hadm.B_pos x₀ (m + 1)).le
      rw [adaNAGGPolyR_def] at h1
      linarith only [h1, h2, (by field_simp [hL.ne'] :
        27 / ((p + 3) * (2 * p ^ 2 + 8 * p + 17)) * (1 / L) =
          2 * (27 / (2 * (p + 3) * (2 * p ^ 2 + 8 * p + 17)) / L))]
  obtain ⟨helim, hrlim⟩ := asymptotic_liminf_one_third hL hconv hsmooth hs₀ hadm x₀
    (poly_rL_tendsto hp0) (poly_rs_eventually_ge_one hp)
    (chambolleDossalWeight_prod_tendsto_atTop hp 2)
  exact ⟨hsub', hf_k2, hg_k3, hs_all, helim, hrlim⟩
/-- Polynomial `AdaNAG-G` (`p > 2`) with `L₀ = initialGuessL0 g x₀ x₀Tilde`. -/
theorem adaNAGG_poly_convergence {p L : ℝ} (hp : 2 < p) (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let τ := adaNAGGPolyTau p; let α := adaNAGGPolyAlpha p; let B₀ := adaNAGGPolyB0 p
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (adaNAGGPolyR p / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (p ^ 2 * ((k : ℝ) + p + 3) / (((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 2)) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) ∧
    (∀ k : ℕ, 27 / ((p + 3) * (2 * p ^ 2 + 8 * p + 17)) * (1 / L) ≤ s k) ∧
    ((1 / (3 * L) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop ∧
    (IsCoboundedUnder (· ≥ ·) atTop s → 1 / (3 * L) ≤ Filter.liminf s atTop) :=
  adaNAGG_poly_convergence_of_le hp hL hL₀
    (initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde) hconv hsmooth x₀ hmin
/-- Specialization of polynomial `AdaNAG-G` to `p = 12` (AdaNAG-Practice), giving
`s_k ≥ 1 / (250 * L)` and `liminf s_k ≥ 1 / (3 * L)`. -/
theorem adaNAGG_12_convergence {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let τ := adaNAGGPolyTau 12; let α := adaNAGGPolyAlpha 12; let B₀ := adaNAGGPolyB0 12
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (adaNAGGPolyR 12 / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (144 * ((k : ℝ) + 15) / (((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 2)) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) ∧
    (∀ k : ℕ, 1 / (250 * L) ≤ s k) ∧
    ((1 / (3 * L) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop ∧
    (IsCoboundedUnder (· ≥ ·) atTop s → 1 / (3 * L) ≤ Filter.liminf s atTop) := by
  intro τ α B₀ L₀ s₀ x s R
  obtain ⟨hsub, hfk2, hgk3, hs_lb, helim, hrlim⟩ :=
    adaNAGG_poly_convergence (by norm_num : (2 : ℝ) < 12) hL hconv hsmooth hmin hL₀
  have hnum : (1 / 250 : ℝ) ≤ 27 / ((12 + 3) * (2 * 12 ^ 2 + 8 * 12 + 17)) := by norm_num
  exact ⟨fun k ↦ (hsub k).trans_eq (by ring), hfk2, hgk3, fun k ↦
    ((mul_le_mul_of_nonneg_right hnum (one_div_nonneg.mpr hL.le)).trans_eq' (by ring)).trans
      (hs_lb k), helim, hrlim⟩
end PolyParameters

section SqrtParameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Square-root `AdaNAG-G` sequence `τ_k = 2 * √(k + 3)`. -/
def adaNAGGSqrtTau (k : ℕ) : ℝ := 2 * Real.sqrt ((k : ℝ) + 3)
/-- Definitional unfolding of `adaNAGGSqrtTau`. -/
theorem adaNAGGSqrtTau_def (k : ℕ) : adaNAGGSqrtTau k = 2 * Real.sqrt ((k : ℝ) + 3) := by rfl
/-- Square-root `AdaNAG-G` weight `α_k = 1 / 2`. -/
def adaNAGGSqrtAlpha (_ : ℕ) : ℝ := 1 / 2
/-- Definitional unfolding of `adaNAGGSqrtAlpha`. -/
theorem adaNAGGSqrtAlpha_def (k : ℕ) : adaNAGGSqrtAlpha k = 1 / 2 := by rfl
/-- Initial weight `B_0 = (27 - 12 * √3) / 4`. -/
def adaNAGGSqrtB0 : ℝ := (27 - 12 * Real.sqrt 3) / 4
/-- Definitional unfolding of `adaNAGGSqrtB0`. -/
theorem adaNAGGSqrtB0_def : adaNAGGSqrtB0 = (27 - 12 * Real.sqrt 3) / 4 := by rfl
/-- Agreement of `adaNAGGSqrtB0` with the `k = -1` recurrence formula. -/
theorem adaNAGGSqrtB0_eq_init :
    let τm1 := (2 * Real.sqrt 2 : ℝ); let αm1 := (1 / 2 : ℝ)
    adaNAGGSqrtB0 = adaNAGGSqrtAlpha 0 ^ 2 * adaNAGGSqrtTau 0 ^ 2 *
      ((adaNAGGSqrtTau 0 - 1) ^ 2 / (αm1 * τm1 ^ 2) - 1) := by
  intro τm1 αm1; rw [adaNAGGSqrtB0_def, adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def]; push_cast
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [τm1, αm1]; norm_num; field_simp; nlinarith [hs2, hs3]
private theorem two_lt_sqrt_tau (k : ℕ) : 2 < adaNAGGSqrtTau k := by
  rw [adaNAGGSqrtTau_def]
  have h1 : (1 : ℝ) ^ 2 < (k : ℝ) + 3 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  linarith [Real.lt_sqrt_of_sq_lt h1]
private theorem sqrt_A_eq (k : ℕ) :
    adaNAGGA adaNAGGSqrtTau adaNAGGSqrtAlpha k = 2 * ((k : ℝ) + 4) - Real.sqrt ((k : ℝ) + 4) := by
  rw [adaNAGGA_def, adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def]; push_cast
  rw [show (k : ℝ) + 1 + 3 = (k : ℝ) + 4 by ring]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 4)]
private theorem sqrt_B_eq (k : ℕ) :
    adaNAGGB adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0 k =
      ((k : ℝ) + 3) * (2 * (k : ℝ) + 9 - 4 * Real.sqrt ((k : ℝ) + 3)) / (2 * ((k : ℝ) + 2)) := by
  cases k with
  | zero =>
    rw [adaNAGGB_zero, adaNAGGSqrtB0_def]; push_cast; norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  | succ m =>
    rw [adaNAGGB_succ, adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def, adaNAGGSqrtTau_def]; push_cast
    rw [show (m : ℝ) + 1 + 3 = (m : ℝ) + 4 by ring]; dsimp only [adaNAGGSqrtAlpha]
    have hsm : Real.sqrt ((m : ℝ) + 3) ^ 2 = (m : ℝ) + 3 := Real.sq_sqrt (by positivity)
    have hsm1' : Real.sqrt (4 + (m : ℝ)) ^ 2 = 4 + (m : ℝ) := Real.sq_sqrt (by positivity)
    have hsm1_4' : Real.sqrt (4 + (m : ℝ)) ^ 4 = (4 + (m : ℝ)) ^ 2 := by
      linear_combination (Real.sqrt (4 + (m : ℝ)) ^ 2 + (4 + (m : ℝ))) * hsm1'
    have hsm1_3' : Real.sqrt (4 + (m : ℝ)) ^ 3 = (4 + (m : ℝ)) * Real.sqrt (4 + (m : ℝ)) := by
      linear_combination Real.sqrt (4 + (m : ℝ)) * hsm1'
    field_simp; rw [hsm]; ring_nf; rw [hsm1_4', hsm1_3', hsm1']; ring
private theorem sqrt_B_pos (k : ℕ) :
    0 < adaNAGGB adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0 k := by
  rw [sqrt_B_eq]
  have h1 : Real.sqrt ((k : ℝ) + 3) < (2 * (k : ℝ) + 9) / 4 :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
private theorem sqrt_rL_ge_fifth (k : ℕ) :
    1 / 5 ≤ adaNAGGRL adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0 k := by
  have ha : adaNAGGSqrtAlpha k ≠ 0 := by rw [adaNAGGSqrtAlpha_def]; norm_num
  have ht : adaNAGGSqrtTau k ≠ 0 := (zero_lt_two.trans (two_lt_sqrt_tau k)).ne'
  have ht1 : ∀ j, 1 < adaNAGGSqrtTau j := fun j ↦ one_lt_two.trans (two_lt_sqrt_tau j)
  have ha_pos : ∀ j, 0 < adaNAGGSqrtAlpha j := fun _ ↦ by rw [adaNAGGSqrtAlpha_def]; norm_num
  rw [adaNAGGRL_def, adaNAGGRho_eq ha ht]
  refine (le_inv_comm₀ (by norm_num) (add_pos
    (div_pos (adaNAGGA_pos (ha_pos (k + 1)) (ht1 (k + 1)))
    (sqrt_B_pos k)) (adaNAGGRho_eq (B₀ := adaNAGGSqrtB0) ha ht ▸
      adaNAGGRho_pos ha_pos ht1 k))).mpr ?_
  have h4 : 2 ≤ Real.sqrt ((k : ℝ) + 4) :=
    Real.le_sqrt_of_sq_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h3 : 4 * Real.sqrt ((k : ℝ) + 3) ≤ (k : ℝ) + 7 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq_le : (k : ℝ) + 3 ≤ (((k : ℝ) + 7) / 4) ^ 2 := by
      linarith [sq_nonneg ((k : ℝ) - 1),
        show (((k : ℝ) + 7) / 4) ^ 2 - ((k : ℝ) + 3) = ((k : ℝ) - 1) ^ 2 / 16 by ring]
    linarith [Real.sqrt_le_iff.mpr ⟨by linarith, hsq_le⟩]
  have hAB : adaNAGGA adaNAGGSqrtTau adaNAGGSqrtAlpha k /
      adaNAGGB adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0 k ≤ 4 := by
    rw [sqrt_A_eq, sqrt_B_eq, div_div_eq_mul_div, div_le_iff₀ (by
      have := sqrt_B_pos k; rw [sqrt_B_eq] at this
      exact (div_pos_iff_of_pos_right (by positivity)).mp this)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), h4, h3]
  have hρ : adaNAGGA adaNAGGSqrtTau adaNAGGSqrtAlpha k /
      (adaNAGGSqrtAlpha k * adaNAGGSqrtTau k ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos (ha_pos k) (sq_pos_of_pos (zero_lt_one.trans (ht1 k)))),
      sqrt_A_eq, adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 3), h4]
  linarith only [hAB, hρ, (show ((1 / 5 : ℝ))⁻¹ = 5 by norm_num)]
/-- Admissibility of the square-root parameter family with `r = 1 / 10`. -/
theorem adaNAGGSqrtAdmissible :
    AdaNAGGAdmissible adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0 (1 / 10) := by
  rw [adaNAGGAdmissible_iff]
  refine ⟨by norm_num, fun k ↦ by rw [adaNAGGSqrtAlpha_def]; norm_num,
    fun k ↦ one_lt_two.trans (two_lt_sqrt_tau k), sqrt_B_pos, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h4 : 2 ≤ Real.sqrt ((k : ℝ) + 4) :=
      Real.le_sqrt_of_sq_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hsq3 : Real.sqrt ((k : ℝ) + 3) ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt ((k : ℝ) + 4) ^ 2 = (k : ℝ) + 4 := Real.sq_sqrt (by positivity)
    rw [adaNAGGSqrtTau_def, adaNAGGSqrtTau_def]; push_cast
    rw [show (k : ℝ) + 1 + 3 = (k : ℝ) + 4 by ring, one_le_div (by nlinarith [hsq4, h4])]
    nlinarith [hsq3, hsq4, h4]
  · rw [adaNAGGSqrtAlpha_def]; norm_num; exact sqrt_rL_ge_fifth k
private theorem sqrt_prod_tendsto_atTop :
    Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico 1 M,
      adaNAGGSqrtTau k ^ 2 /
        (adaNAGGSqrtTau (k + 1) * (adaNAGGSqrtTau (k + 1) - 1))) atTop atTop := by
  let a : ℕ → ℝ := fun k ↦ (1 / 10 : ℝ) / ((k : ℝ) + 4)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
  have hterm : ∀ k ∈ Finset.Ico 1 (k + 1), 1 + a k ≤
      adaNAGGSqrtTau k ^ 2 / (adaNAGGSqrtTau (k + 1) * (adaNAGGSqrtTau (k + 1) - 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have h11 : (11 / 5 : ℝ) ≤ Real.sqrt ((k : ℝ) + 4) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hsq3 : Real.sqrt ((k : ℝ) + 3) ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt ((k : ℝ) + 4) ^ 2 = (k : ℝ) + 4 := Real.sq_sqrt (by positivity)
    rw [adaNAGGSqrtTau_def, adaNAGGSqrtTau_def]; push_cast
    rw [show (k : ℝ) + 1 + 3 = (k : ℝ) + 4 by ring,
      one_add_div (by positivity : (k : ℝ) + 4 ≠ 0),
      div_le_div_iff₀ (by positivity) (by nlinarith [hsq4, h11])]
    nlinarith [hsq3, hsq4, h11, hk1]
  have hprod_lb : ∀ N : ℕ, 1 ≤ N →
      1 + (1 / 10 : ℝ) * ((∑ i ∈ Finset.range (N + 3), (1 : ℝ) / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range 4, (1 : ℝ) / ((i : ℝ) + 1)) ≤
        ∏ k ∈ Finset.Ico 1 N,
          adaNAGGSqrtTau k ^ 2 / (adaNAGGSqrtTau (k + 1) * (adaNAGGSqrtTau (k + 1) - 1)) := by
    intro N hN
    have h1 := (one_add_sum_le_prod_one_add ha_nn (Finset.Ico 1 N)).trans
      (Finset.prod_le_prod₀ (fun k _ ↦ by linarith [ha_nn k]) fun k hk ↦
        hterm k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, Nat.lt_succ_self k⟩))
    have hcon : ∑ k ∈ Finset.Ico 1 N, a k =
        (1 / 10 : ℝ) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + ↑(3 : ℕ) + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [a]; norm_num; ring
    linarith [h1, hcon, sum_range_one_div_eq_add_Ico 3 N hN]
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hprod_lb⟩)
    (tendsto_const_nhds.add_atTop
      (((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 3)).atTop_add
        tendsto_const_nhds).const_mul_atTop (by norm_num)))
private theorem tendsto_one_div_sqrt_add (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / Real.sqrt ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
private theorem sqrt_rL_tendsto :
    Tendsto (adaNAGGRL adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0) atTop (𝓝 (1 / 3)) := by
  have ha : ∀ k, adaNAGGSqrtAlpha k ≠ 0 := fun k ↦ by rw [adaNAGGSqrtAlpha_def]; norm_num
  have ht : ∀ k, adaNAGGSqrtTau k ≠ 0 := fun k ↦ (zero_lt_two.trans (two_lt_sqrt_tau k)).ne'
  have h1 :
      Tendsto (fun k : ℕ ↦ 1 - (1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) + 4))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_one_div_sqrt_add 4).const_mul (1 / 2 : ℝ))
  have h2 : Tendsto (fun k : ℕ ↦ 1 + (3 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 3)) -
      2 * (1 / Real.sqrt ((k : ℝ) + 3))) atTop (𝓝 1) := by
    have hz1 : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 3)))
        atTop (𝓝 ((3 / 2 : ℝ) * 0)) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (3 / 2 : ℝ)
    simpa using (tendsto_const_nhds.add hz1).sub ((tendsto_one_div_sqrt_add 3).const_mul 2)
  have hAB : Tendsto (fun k : ℕ ↦ adaNAGGA adaNAGGSqrtTau adaNAGGSqrtAlpha k /
      adaNAGGB adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0 k) atTop (𝓝 2) := by
    have hq := (((tendsto_nat_add_div 2 3).mul (tendsto_nat_add_div 4 3)).mul
      (h1.div h2 one_ne_zero)).const_mul 2
    rw [show (2 : ℝ) * ((1 * 1) * (1 / 1)) = 2 by norm_num] at hq
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    simp only [Pi.div_apply]; rw [sqrt_A_eq, sqrt_B_eq]
    have hsq3 : Real.sqrt ((k : ℝ) + 3) ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
    have hsq3' : Real.sqrt (3 + (k : ℝ)) ^ 2 = 3 + (k : ℝ) := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt (4 + (k : ℝ)) ^ 2 = 4 + (k : ℝ) := Real.sq_sqrt (by positivity)
    have hden : 2 * (k : ℝ) + 9 - 4 * Real.sqrt ((k : ℝ) + 3) ≠ 0 := by
      have := (Real.sqrt_lt' (by positivity : 0 < (2 * (k : ℝ) + 9) / 4)).mpr
        (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)] : (k : ℝ) + 3 < _)
      linarith
    have hden2 :
        (2 * ((k : ℝ) + 3) + 3) * Real.sqrt ((k : ℝ) + 3) - 2 ^ 2 * ((k : ℝ) + 3) ≠ 0 := by
      nlinarith [hsq3, Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 3)]
    field_simp [hden, hden2]; ring_nf; rw [hsq3', hsq4]; ring
  have hρ : Tendsto (adaNAGGRho adaNAGGSqrtTau adaNAGGSqrtAlpha adaNAGGSqrtB0) atTop (𝓝 1) := by
    have hq := (tendsto_nat_add_div 4 3).sub ((tendsto_one_div_sqrt_add 4).const_mul (1 / 2 : ℝ)
      |>.mul (tendsto_nat_add_div 4 3))
    rw [show (1 - (1 / 2) * 0 * 1 : ℝ) = 1 by norm_num] at hq
    refine hq.congr fun k ↦ ?_
    rw [adaNAGGRho_eq (ha k) (ht k), sqrt_A_eq, adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def]
    have hsq3 : Real.sqrt ((k : ℝ) + 3) ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt ((k : ℝ) + 4) ^ 2 = (k : ℝ) + 4 := Real.sq_sqrt (by positivity)
    field_simp; rw [hsq3]; nlinarith [hsq4]
  have hinv := (hAB.add hρ).inv₀ (by norm_num)
  rw [show ((2 + 1 : ℝ))⁻¹ = 1 / 3 by norm_num] at hinv
  exact hinv.congr fun k ↦ by rw [adaNAGGRL_def, adaNAGGRho_eq (ha k) (ht k)]
private theorem sum_Icc_two_mul_ge_sq (k : ℕ) :
    (k : ℝ) ^ 2 ≤ ∑ i ∈ Finset.Icc 1 k, 2 * (i : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; linarith
/-- Generalized convergence rates, global bound `s_k ≥ 1 / (5 * L)`, and
`liminf s_k ≥ 1 / (3 * L)` for square-root `AdaNAG-G` (`0 < L₀ ≤ L`). -/
theorem adaNAGG_sqrt_convergence_of_le {L L₀ : ℝ} (hL : 0 < L) (hL₀ : 0 < L₀) (hL₀L : L₀ ≤ L)
    {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) :
    let τ := adaNAGGSqrtTau; let α := adaNAGGSqrtAlpha; let B₀ := adaNAGGSqrtB0
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * ((1 / 10) / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (1 / (4 * ((k : ℝ) + 4 - Real.sqrt ((k : ℝ) + 4) / 2))) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ)) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 2) ∧
    (∀ k : ℕ, 1 / (5 * L) ≤ s k) ∧
    ((1 / (3 * L) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop ∧
    (IsCoboundedUnder (· ≥ ·) atTop s → 1 / (3 * L) ≤ Filter.liminf s atTop) := by
  intro τ α B₀ s₀ x s R
  have hadm : AdaNAGGAdmissible τ α B₀ (1 / 10) := adaNAGGSqrtAdmissible
  have hs₀ : 0 < s₀ := hadm.s0_pos hL₀
  obtain ⟨hsa, hsub, hf_bigO, _, hgrad_bigO⟩ :=
    adaNAGG_convergence_of_le hL hL₀ hL₀L hconv hsmooth hadm x₀ hmin
  have hsub' : ∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (1 / (4 * ((k : ℝ) + 4 - Real.sqrt ((k : ℝ) + 4) / 2))) * R := fun k ↦
    (hsub k).trans_eq (by
      change (1 / (2 * s (k + 1) * adaNAGGA τ α k)) * R = _
      have := (adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau
        hadm.B_pos x₀ (k + 1)).ne'
      rw [sqrt_A_eq k]; field_simp; ring)
  have hf_k : (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ)) := by
    refine hf_bigO.trans (IsBigO.of_bound (1 / 2) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsq3 : Real.sqrt ((k : ℝ) + 3) ^ 2 = (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
    dsimp [α, τ]
    rw [adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have hinv := one_div_le_one_div_of_le (mul_pos two_pos hk_pos)
      (by nlinarith [hsq3] : 2 * (k : ℝ) ≤ (1 / 2 : ℝ) * (2 * Real.sqrt ((k : ℝ) + 3)) ^ 2)
    exact (by ring : L / ((1 / 2 : ℝ) * (2 * Real.sqrt ((k : ℝ) + 3)) ^ 2) =
      L * (1 / ((1 / 2 : ℝ) * (2 * Real.sqrt ((k : ℝ) + 3)) ^ 2))).trans_le
      ((mul_le_mul_of_nonneg_left hinv hL.le).trans_eq (by ring))
  have hg_k2 :
      (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 2) := by
    refine hgrad_bigO.trans (IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsum_lb : (k : ℝ) ^ 2 ≤ ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2 := by
      have hcon : ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2 = ∑ i ∈ Finset.Icc 1 k, (2 * (i : ℝ) + 6) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp [α, τ]; rw [adaNAGGSqrtAlpha_def, adaNAGGSqrtTau_def]
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 3)]
      rw [hcon]; exact (sum_Icc_two_mul_ge_sq k).trans (Finset.sum_le_sum fun i _ ↦ by linarith)
    rw [one_mul, Real.norm_of_nonneg (div_nonneg (sq_nonneg L)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hadm.alpha_pos i).le (sq_nonneg _))),
      Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg L) (sq_pos_of_pos hk_pos) hsum_lb
  have hs_all : ∀ k : ℕ, 1 / (5 * L) ≤ s k := by
    intro k; cases k with
    | zero =>
      have hs0_eq : s 0 = (2 * Real.sqrt 3) / 5 * (1 / L₀) := by
        dsimp [s, s₀, τ, α]; rw [sqrt_A_eq 0, adaNAGGSqrtAlpha_def, adaNAGGSqrtAlpha_def,
          adaNAGGSqrtTau_def]; norm_num
        have h4 : Real.sqrt 4 = 2 :=
          (show (4 : ℝ) = 2 ^ 2 by norm_num) ▸ Real.sqrt_sq (by norm_num)
        rw [h4]; field_simp; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h1 : 1 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      exact hs0_eq ▸ (show 1 / (5 * L) = (1 / 5) * (1 / L) by ring) ▸ mul_le_mul (by linarith)
        (one_div_le_one_div_of_le hL₀ hL₀L) (one_div_nonneg.mpr hL.le) (by linarith)
    | succ m =>
      have h1 := hsa m; dsimp [s] at h1 ⊢; dsimp [s₀, τ, α, B₀] at h1 ⊢
      rw [adaNAGGSqrtAlpha_def (m + 1),
        show (1 / 10 : ℝ) / L = 1 / (5 * L) * (1 / 2) by ring] at h1
      linarith only [h1]
  have hrs_ev : ∃ N : ℕ, ∀ k ≥ N, 1 ≤ adaNAGGRs adaNAGGSqrtTau adaNAGGSqrtAlpha k :=
    ⟨1, fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [adaNAGGRs_succ_eq, adaNAGGSqrtAlpha_def, adaNAGGSqrtAlpha_def, div_self (by norm_num),
        one_mul]; exact hadm.tau_growth (m + 1)⟩
  obtain ⟨helim, hrlim⟩ := asymptotic_liminf_one_third hL hconv hsmooth hs₀ hadm x₀
    sqrt_rL_tendsto hrs_ev sqrt_prod_tendsto_atTop
  exact ⟨hsub', hf_k, hg_k2, hs_all, helim, hrlim⟩
/-- Square-root `AdaNAG-G` (`τ_k = 2 * √(k + 3)`, `α_k = 1 / 2`) with
`L₀ = initialGuessL0 g x₀ x₀Tilde`. -/
theorem adaNAGG_sqrt_convergence {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let τ := adaNAGGSqrtTau; let α := adaNAGGSqrtAlpha; let B₀ := adaNAGGSqrtB0
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * ((1 / 10) / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, f (x k) - f xStar ≤
      (1 / s (k + 1)) * (1 / (4 * ((k : ℝ) + 4 - Real.sqrt ((k : ℝ) + 4) / 2))) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ)) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 2) ∧
    (∀ k : ℕ, 1 / (5 * L) ≤ s k) ∧
    ((1 / (3 * L) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop ∧
    (IsCoboundedUnder (· ≥ ·) atTop s → 1 / (3 * L) ≤ Filter.liminf s atTop) :=
  adaNAGG_sqrt_convergence_of_le hL hL₀
    (initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde) hconv hsmooth x₀ hmin
end SqrtParameters

end Papers.arxiv_2505_11670
