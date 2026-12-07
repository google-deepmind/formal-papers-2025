module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import TauCeti.Order.Lattice.Submodular
public import Papers.arxiv_2504_12944.DOP
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supermodularity of `ε`-`δ`-DOP and Tighter Copy-Count Upper Bounds

Formalizes Appendix B.1 of `arXiv:2504.12944v2`: single-component
convexity (`singleTypeContObj`, `singleTypeOptReal`, Lemma 1 `\label{lemma:convex}`, Corollary 1),
lexicographic copy-element supermodularity (`CopyElement`, `copySetOfDesign`, `fSetWith`, `fSet`,
`gSet`, `edopGObj_eq_gSet`, Lemma 2 `\label{lemma:supermodular}` `gSet_supermodular`,
`tauCeti_isSubmodular_neg_gSet`), and copy-count bounds (`noKnapCopyBound`, `tighterCopyBound`,
Proposition 2 `\label{proposition}` `edopG_optimal_le_tighterCopyBound`,
`edopBin_optimal_copyCount_le`, `isMinOn_edopGObj_dopCopyCount_of_isMinOn_edopObjBin`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. Single-Component Convexity and Real/Integer Minimizers (Lemma 1 & Corollary 1) -/

/-- Continuous single-component relaxation `g_i(x)` of `edopGObj` for component type `i`. -/
noncomputable def singleTypeContObj {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (x : ℝ) : ℝ :=
  fullyActiveFailProb P i * P.repairCost i * x +
    P.usageCost i * (1 - fullyActiveFailProb P i ^ x) +
    (1 + δ) * dopLastUsageCost P * fullyActiveFailProb P i ^ x

/-- Definitional equality for `singleTypeContObj`. -/
lemma singleTypeContObj_def {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N) (x : ℝ) :
    singleTypeContObj P δ i x = fullyActiveFailProb P i * P.repairCost i * x +
      P.usageCost i * (1 - fullyActiveFailProb P i ^ x) +
      (1 + δ) * dopLastUsageCost P * fullyActiveFailProb P i ^ x := by
  dsimp only [singleTypeContObj]

/-- At `k : ℕ`, `singleTypeContObj P δ i k` equals `edopGObj` at `k` copies of type `i`. -/
theorem singleTypeContObj_nat_eq {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N) (k : ℕ) :
    singleTypeContObj P δ i (k : ℝ) = edopGObj P δ (fun j ↦ if j = i then k else 0) := by
  rw [singleTypeContObj_def, edopGObj_def, bodopOpObjInt_def, bodopFailObjInt_def,
    Real.rpow_natCast]
  have hu := Finset.mem_univ i
  rw [Finset.prod_eq_single i (fun _ _ h ↦ by simp [h]) (absurd hu),
    Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (absurd hu),
    Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (absurd hu),
    Finset.prod_eq_one fun l hl ↦ by simp [ne_of_lt (Finset.mem_filter.mp hl).2]]
  simp only [↓reduceIte]; ring

private lemma log_fullyActiveFailProb_neg {N : ℕ} (P : DMPParams N) (i : Fin N) :
    Real.log (fullyActiveFailProb P i) < 0 :=
  Real.log_neg (fullyActiveFailProb_pos P i) (fullyActiveFailProb_lt_one P i)

private lemma hasDerivAt_failProb_rpow {N : ℕ} (P : DMPParams N) (i : Fin N) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ fullyActiveFailProb P i ^ y)
      (Real.log (fullyActiveFailProb P i) * fullyActiveFailProb P i ^ x) x := by
  simpa using (hasDerivAt_id x).const_rpow (fullyActiveFailProb_pos P i)

/-- Exact first derivative `g_i'(x)` of `singleTypeContObj P δ i` for every `x : ℝ`. -/
theorem hasDerivAt_singleTypeContObj {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N) (x : ℝ) :
    HasDerivAt (singleTypeContObj P δ i) (fullyActiveFailProb P i * P.repairCost i +
      ((1 + δ) * dopLastUsageCost P - P.usageCost i) *
        Real.log (fullyActiveFailProb P i) * fullyActiveFailProb P i ^ x) x := by
  have hpow := hasDerivAt_failProb_rpow P i x
  have hlin : HasDerivAt (fun y : ℝ ↦ fullyActiveFailProb P i * P.repairCost i * y)
      (fullyActiveFailProb P i * P.repairCost i) x := by
    simpa using (hasDerivAt_id x).const_mul (fullyActiveFailProb P i * P.repairCost i)
  rw [funext (singleTypeContObj_def P δ i)]
  convert (hlin.add (((hasDerivAt_const x 1).sub hpow).const_mul (P.usageCost i))).add
    (hpow.const_mul ((1 + δ) * dopLastUsageCost P)) using 1; ring

private lemma deriv_singleTypeContObj_apply {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (x : ℝ) : deriv (singleTypeContObj P δ i) x = fullyActiveFailProb P i * P.repairCost i +
      ((1 + δ) * dopLastUsageCost P - P.usageCost i) *
        Real.log (fullyActiveFailProb P i) * fullyActiveFailProb P i ^ x :=
  (hasDerivAt_singleTypeContObj P δ i x).deriv

private lemma continuous_singleTypeContObj {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N) :
    Continuous (singleTypeContObj P δ i) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_singleTypeContObj P δ i x).continuousAt

/-- Exact second derivative `g_i''(x)` of `singleTypeContObj P δ i` for every `x : ℝ`. -/
theorem hasDerivAt_singleTypeContObj_deriv {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (x : ℝ) : HasDerivAt (deriv (singleTypeContObj P δ i))
      (((1 + δ) * dopLastUsageCost P - P.usageCost i) *
        Real.log (fullyActiveFailProb P i) ^ 2 * fullyActiveFailProb P i ^ x) x := by
  rw [funext (deriv_singleTypeContObj_apply P δ i)]
  convert (hasDerivAt_const x (fullyActiveFailProb P i * P.repairCost i)).add
    ((hasDerivAt_failProb_rpow P i x).const_mul (((1 + δ) * dopLastUsageCost P - P.usageCost i) *
      Real.log (fullyActiveFailProb P i))) using 1; ring

/-- Global convexity of `singleTypeContObj P δ i` when `c_i ≤ (1 + δ) c_N`. -/
theorem singleTypeContObj_convexOn {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i ≤ (1 + δ) * dopLastUsageCost P) :
    ConvexOn ℝ Set.univ (singleTypeContObj P δ i) := by
  refine convexOn_univ_of_deriv2_nonneg
    (fun x ↦ (hasDerivAt_singleTypeContObj P δ i x).differentiableAt)
    (fun x ↦ (hasDerivAt_singleTypeContObj_deriv P δ i x).differentiableAt) fun x ↦ ?_
  change 0 ≤ deriv (deriv (singleTypeContObj P δ i)) x
  rw [(hasDerivAt_singleTypeContObj_deriv P δ i x).deriv]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
    (Real.rpow_pos_of_pos (fullyActiveFailProb_pos P i) x).le

/-- Global strict convexity of `singleTypeContObj P δ i` when `c_i < (1 + δ) c_N`. -/
theorem singleTypeContObj_strictConvexOn {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) :
    StrictConvexOn ℝ Set.univ (singleTypeContObj P δ i) := by
  refine strictConvexOn_univ_of_deriv2_pos (continuous_singleTypeContObj P δ i) fun x ↦ ?_
  change 0 < deriv (deriv (singleTypeContObj P δ i)) x
  rw [(hasDerivAt_singleTypeContObj_deriv P δ i x).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr hc)
    (sq_pos_of_ne_zero (log_fullyActiveFailProb_neg P i).ne))
    (Real.rpow_pos_of_pos (fullyActiveFailProb_pos P i) x)

/-- Closed-form continuous stationary point `x_i^*` minimizing `singleTypeContObj P δ i`. -/
noncomputable def singleTypeOptReal {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N) : ℝ :=
  (Real.log (fullyActiveFailProb P i))⁻¹ * Real.log (-(fullyActiveFailProb P i * P.repairCost i) /
    (((1 + δ) * dopLastUsageCost P - P.usageCost i) * Real.log (fullyActiveFailProb P i)))

/-- Definitional equality for `singleTypeOptReal`. -/
lemma singleTypeOptReal_def {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N) :
    singleTypeOptReal P δ i = (Real.log (fullyActiveFailProb P i))⁻¹ *
      Real.log (-(fullyActiveFailProb P i * P.repairCost i) /
        (((1 + δ) * dopLastUsageCost P - P.usageCost i) *
          Real.log (fullyActiveFailProb P i))) := by dsimp only [singleTypeOptReal]

/-- Boundary behavior when `c_i = (1 + δ) c_N`: `singleTypeOptReal` evaluates to `0`. -/
theorem singleTypeOptReal_of_eq {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i = (1 + δ) * dopLastUsageCost P) : singleTypeOptReal P δ i = 0 := by
  rw [singleTypeOptReal_def, hc, sub_self, zero_mul, div_zero, Real.log_zero, mul_zero]

/-- Boundary strict monotonicity when `c_i = (1 + δ) c_N` and `r_i > 0`. -/
theorem singleTypeContObj_strictMono_of_eq {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i = (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i) :
    StrictMono (singleTypeContObj P δ i) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_singleTypeContObj P δ i) fun x ↦ ?_
  rw [hc, sub_self, zero_mul, zero_mul, add_zero]; exact mul_pos (fullyActiveFailProb_pos P i) hr

/-- At `singleTypeOptReal P δ i`, the first derivative of `singleTypeContObj P δ i` vanishes. -/
theorem deriv_singleTypeContObj_singleTypeOptReal {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i) :
    deriv (singleTypeContObj P δ i) (singleTypeOptReal P δ i) = 0 := by
  rw [deriv_singleTypeContObj_apply, singleTypeOptReal_def]
  have hq := fullyActiveFailProb_pos P i; have hlog := log_fullyActiveFailProb_neg P i
  have hc_pos : 0 < (1 + δ) * dopLastUsageCost P - P.usageCost i := sub_pos.mpr hc
  have hu : 0 < -(fullyActiveFailProb P i * P.repairCost i) /
      (((1 + δ) * dopLastUsageCost P - P.usageCost i) * Real.log (fullyActiveFailProb P i)) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos hq hr)) (mul_neg_of_pos_of_neg hc_pos hlog)
  rw [Real.rpow_def_of_pos hq, ← mul_assoc, mul_inv_cancel₀ hlog.ne, one_mul, Real.exp_log hu]
  field_simp [hc_pos.ne', hlog.ne]; ring

private lemma deriv_singleTypeContObj_strictMono {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) :
    StrictMono (deriv (singleTypeContObj P δ i)) := fun x y hxy ↦ by
  rw [deriv_singleTypeContObj_apply, deriv_singleTypeContObj_apply]
  have hq := fullyActiveFailProb_pos P i; have hlog := log_fullyActiveFailProb_neg P i
  have hpow : fullyActiveFailProb P i ^ y < fullyActiveFailProb P i ^ x := by
    rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_left hxy hlog
  linarith [mul_lt_mul_of_neg_left hpow (mul_neg_of_pos_of_neg (sub_pos.mpr hc) hlog)]

/-- Corollary 1 (decreasing branch): `singleTypeContObj P δ i` is strictly antitone on
`(-∞, x_i^*]`. -/
theorem singleTypeContObj_strictAntiOn_Iic {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i) :
    StrictAntiOn (singleTypeContObj P δ i) (Set.Iic (singleTypeOptReal P δ i)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic _)
    (continuous_singleTypeContObj P δ i).continuousOn
    (fun x _ ↦ (hasDerivAt_singleTypeContObj P δ i x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [← (hasDerivAt_singleTypeContObj P δ i x).deriv,
    ← deriv_singleTypeContObj_singleTypeOptReal P δ i hc hr]
  exact deriv_singleTypeContObj_strictMono P δ i hc (by simpa using hx)

/-- Corollary 1 (increasing branch): `singleTypeContObj P δ i` is strictly monotone on
`[x_i^*, +∞)`. -/
theorem singleTypeContObj_strictMonoOn_Ici {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i) :
    StrictMonoOn (singleTypeContObj P δ i) (Set.Ici (singleTypeOptReal P δ i)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (continuous_singleTypeContObj P δ i).continuousOn
    (fun x _ ↦ (hasDerivAt_singleTypeContObj P δ i x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [← (hasDerivAt_singleTypeContObj P δ i x).deriv,
    ← deriv_singleTypeContObj_singleTypeOptReal P δ i hc hr]
  exact deriv_singleTypeContObj_strictMono P δ i hc (by simpa using hx)

/-- Global optimality of `singleTypeOptReal P δ i` over `ℝ`. -/
theorem singleTypeContObj_optReal_le {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i) (x : ℝ) :
    singleTypeContObj P δ i (singleTypeOptReal P δ i) ≤ singleTypeContObj P δ i x := by
  rcases le_total x (singleTypeOptReal P δ i) with hx | hx
  · exact (singleTypeContObj_strictAntiOn_Iic P δ i hc hr).antitoneOn hx le_rfl hx
  · exact (singleTypeContObj_strictMonoOn_Ici P δ i hc hr).monotoneOn le_rfl hx hx

/-- Lemma 1: every integer minimizer of `singleTypeContObj` lies in `{⌊x_i^*⌋, ⌈x_i^*⌉}`. -/
theorem singleTypeContObj_int_min_mem_floor_ceil {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (i : Fin N) (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i)
    {k : ℤ} (hk : IsMinOn (fun m : ℤ ↦ singleTypeContObj P δ i (m : ℝ)) Set.univ k) :
    k = ⌊singleTypeOptReal P δ i⌋ ∨ k = ⌈singleTypeOptReal P δ i⌉ := by
  set xstar := singleTypeOptReal P δ i
  have hge : ⌊xstar⌋ ≤ k := by_contra fun hlt ↦ by
    have h1 : (k : ℝ) < ⌊xstar⌋ := Int.cast_lt.mpr (lt_of_not_ge hlt)
    exact not_le_of_gt (singleTypeContObj_strictAntiOn_Iic P δ i hc hr
      (le_trans h1.le (Int.floor_le xstar)) (Int.floor_le xstar) h1) (hk (Set.mem_univ _))
  have hle : k ≤ ⌈xstar⌉ := by_contra fun hlt ↦ by
    have h1 : (⌈xstar⌉ : ℝ) < k := Int.cast_lt.mpr (lt_of_not_ge hlt)
    exact not_le_of_gt (singleTypeContObj_strictMonoOn_Ici P δ i hc hr
      (Int.le_ceil xstar) (le_trans (Int.le_ceil xstar) h1.le) h1) (hk (Set.mem_univ _))
  have := Int.ceil_le_floor_add_one xstar; omega

/-- Existence of an integer minimizer in `{⌊x_i^*⌋, ⌈x_i^*⌉}`. -/
theorem singleTypeContObj_exists_int_min_floor_ceil {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (i : Fin N) (hc : P.usageCost i < (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i) :
    ∃ k : ℤ, (k = ⌊singleTypeOptReal P δ i⌋ ∨ k = ⌈singleTypeOptReal P δ i⌉) ∧
      IsMinOn (fun m : ℤ ↦ singleTypeContObj P δ i (m : ℝ)) Set.univ k := by
  set xstar := singleTypeOptReal P δ i
  have hmin : ∀ m : ℤ, min (singleTypeContObj P δ i ⌊xstar⌋) (singleTypeContObj P δ i ⌈xstar⌉) ≤
      singleTypeContObj P δ i m := fun m ↦ by
    rcases le_or_gt m ⌊xstar⌋ with hm | hm
    · exact min_le_of_left_le ((singleTypeContObj_strictAntiOn_Iic P δ i hc hr).antitoneOn
        (le_trans (Int.cast_le.mpr hm) (Int.floor_le xstar)) (Int.floor_le xstar)
        (Int.cast_le.mpr hm))
    · have hc' : ⌈xstar⌉ ≤ m := by have := Int.ceil_le_floor_add_one xstar; omega
      exact min_le_of_right_le ((singleTypeContObj_strictMonoOn_Ici P δ i hc hr).monotoneOn
        (Int.le_ceil xstar) (le_trans (Int.le_ceil xstar) (Int.cast_le.mpr hc'))
        (Int.cast_le.mpr hc'))
  rcases le_total (singleTypeContObj P δ i ⌊xstar⌋) (singleTypeContObj P δ i ⌈xstar⌉) with h | h
  · exact ⟨⌊xstar⌋, Or.inl rfl, fun m _ ↦ by simpa [min_eq_left h] using hmin m⟩
  · exact ⟨⌈xstar⌉, Or.inr rfl, fun m _ ↦ by simpa [min_eq_right h] using hmin m⟩

/-- Uniform natural-number tail strict monotonicity under `c_i ≤ (1 + δ) c_N` and `r_i > 0`. -/
theorem singleTypeContObj_nat_lt_succ {N : ℕ} (P : DMPParams N) (δ : ℝ) (i : Fin N)
    (hc : P.usageCost i ≤ (1 + δ) * dopLastUsageCost P) (hr : 0 < P.repairCost i)
    {n : ℕ} (hn : Int.toNat ⌈singleTypeOptReal P δ i⌉ ≤ n) :
    singleTypeContObj P δ i (n : ℝ) < singleTypeContObj P δ i ((n + 1 : ℕ) : ℝ) := by
  have hlt_real : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  rcases lt_or_eq_of_le hc with hlt | heq
  · have hle : singleTypeOptReal P δ i ≤ (n : ℝ) :=
      (Int.le_ceil _).trans (by exact_mod_cast Int.toNat_le.mp hn)
    exact singleTypeContObj_strictMonoOn_Ici P δ i hlt hr hle (le_trans hle hlt_real.le) hlt_real
  · exact singleTypeContObj_strictMono_of_eq P δ i heq hr hlt_real

/-! ### 2. Lexicographic Copy Elements, Set Functions, and Supermodularity (Lemma 2) -/

/-- Lexicographic copy ground set `\mathrm{Fin}\,N \times_{\mathrm{lex}} \mathbb{N}`. -/
abbrev CopyElement (N : ℕ) := Fin N ×ₗ ℕ

/-- Finite copy subset `K(x) = \{ (i, n) \mid n < x_i \}` corresponding to `x : Fin N → ℕ`. -/
def copySetOfDesign {N : ℕ} (x : Fin N → ℕ) : Finset (CopyElement N) :=
  Finset.univ.biUnion fun i : Fin N ↦ (Finset.range (x i)).image fun n ↦ toLex (i, n)

/-- Definitional equality for `copySetOfDesign`. -/
lemma copySetOfDesign_def {N : ℕ} (x : Fin N → ℕ) :
    copySetOfDesign x = Finset.univ.biUnion fun i : Fin N ↦
      (Finset.range (x i)).image fun n ↦ toLex (i, n) := by dsimp only [copySetOfDesign]

/-- Membership characterization for `copySetOfDesign` at an arbitrary `CopyElement`. -/
lemma mem_copySetOfDesign_iff' {N : ℕ} {x : Fin N → ℕ} {e : CopyElement N} :
    e ∈ copySetOfDesign x ↔ (ofLex e).2 < x (ofLex e).1 := by
  rw [copySetOfDesign_def, Finset.mem_biUnion]
  refine ⟨fun ⟨i, _, he⟩ ↦ ?_, fun hlt ↦ ⟨(ofLex e).1, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨(ofLex e).2, Finset.mem_range.mpr hlt, toLex_ofLex e⟩⟩⟩
  rcases Finset.mem_image.mp he with ⟨n, hn, rfl⟩; exact Finset.mem_range.mp hn

/-- Membership characterization for `copySetOfDesign` at `toLex (i, n)`. -/
@[simp] lemma mem_copySetOfDesign_iff {N : ℕ} {x : Fin N → ℕ} {i : Fin N} {n : ℕ} :
    toLex (i, n) ∈ copySetOfDesign x ↔ n < x i := mem_copySetOfDesign_iff'

/-- `toLex (i, x i)` is not yet in `copySetOfDesign x`. -/
lemma toLex_notMem_copySetOfDesign {N : ℕ} (x : Fin N → ℕ) (i : Fin N) :
    toLex (i, x i) ∉ copySetOfDesign x := by simp

/-- Incrementing `x i` by `1` inserts `toLex (i, x i)` into `copySetOfDesign x`. -/
lemma copySetOfDesign_update_succ {N : ℕ} (x : Fin N → ℕ) (i : Fin N) :
    copySetOfDesign (Function.update x i (x i + 1)) =
      insert (toLex (i, x i)) (copySetOfDesign x) := by
  ext e; obtain ⟨⟨j, m⟩, rfl⟩ : ∃ p, e = toLex p := ⟨ofLex e, (toLex_ofLex e).symm⟩
  simp only [mem_copySetOfDesign_iff, Finset.mem_insert, toLex_inj, Prod.mk.injEq]
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; omega
  · rw [Function.update_of_ne hj]; exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hj) id⟩

/-- Componentwise dominance of integer designs yields subset inclusion of copy sets. -/
lemma copySetOfDesign_mono {N : ℕ} {x y : Fin N → ℕ} (hxy : ∀ i, x i ≤ y i) :
    copySetOfDesign x ⊆ copySetOfDesign y := fun e he ↦ by
  rw [mem_copySetOfDesign_iff'] at he ⊢; exact lt_of_lt_of_le he (hxy (ofLex e).1)

/-- Set-function supermodularity (Definition 3). -/
def IsSetFnSupermodular {E : Type*} [DecidableEq E] (f : Finset E → ℝ) : Prop :=
  ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T → marginalReturn f e S ≤ marginalReturn f e T

/-- Definitional equality for `IsSetFnSupermodular`. -/
lemma isSetFnSupermodular_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) :
    IsSetFnSupermodular f = (∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
      marginalReturn f e S ≤ marginalReturn f e T) := by dsimp only [IsSetFnSupermodular]

@[simp] lemma isSetFnSupermodular_iff {E : Type*} [DecidableEq E] {f : Finset E → ℝ} :
    IsSetFnSupermodular f ↔ ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
      marginalReturn f e S ≤ marginalReturn f e T := by rw [isSetFnSupermodular_def]

/-- A real set function `f` is supermodular iff `-f` is submodular (`TauCeti.IsSubmodular`). -/
theorem isSetFnSupermodular_iff_isSubmodular_neg {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) : IsSetFnSupermodular f ↔ TauCeti.IsSubmodular (fun S ↦ -f S) := by
  rw [isSetFnSupermodular_iff, isSubmodular_iff_marginalReturn_antitone]
  simp only [marginalReturn_neg, neg_le_neg_iff]

/-- Auxiliary set function `f(K; α)` with final failure-penalty cost parameter `α`. -/
noncomputable def fSetWith {N : ℕ} (P : DMPParams N) (α : ℝ) (K : Finset (CopyElement N)) : ℝ :=
  (∑ j ∈ K, P.usageCost (ofLex j).1 * fullyActiveProb P (ofLex j).1 *
    ∏ k ∈ K.filter (· < j), fullyActiveFailProb P (ofLex k).1) +
    α * ∏ j ∈ K, fullyActiveFailProb P (ofLex j).1

/-- Definitional equality for `fSetWith`. -/
lemma fSetWith_def {N : ℕ} (P : DMPParams N) (α : ℝ) (K : Finset (CopyElement N)) :
    fSetWith P α K = (∑ j ∈ K, P.usageCost (ofLex j).1 * fullyActiveProb P (ofLex j).1 *
      ∏ k ∈ K.filter (· < j), fullyActiveFailProb P (ofLex k).1) +
      α * ∏ j ∈ K, fullyActiveFailProb P (ofLex j).1 := by dsimp only [fSetWith]

@[simp] lemma fSetWith_empty {N : ℕ} (P : DMPParams N) (α : ℝ) : fSetWith P α ∅ = α := by
  simp [fSetWith_def]

/-- Expected usage plus augmented failure penalty `f(K)` on `CopyElement N`. -/
noncomputable def fSet {N : ℕ} (P : DMPParams N) (δ : ℝ) (K : Finset (CopyElement N)) : ℝ :=
  fSetWith P ((1 + δ) * dopLastUsageCost P) K

/-- Definitional equality for `fSet`. -/
lemma fSet_def {N : ℕ} (P : DMPParams N) (δ : ℝ) (K : Finset (CopyElement N)) :
    fSet P δ K = fSetWith P ((1 + δ) * dopLastUsageCost P) K := by dsimp only [fSet]

@[simp] lemma fSet_empty {N : ℕ} (P : DMPParams N) (δ : ℝ) :
    fSet P δ ∅ = (1 + δ) * dopLastUsageCost P := by simp [fSet_def]

/-- Set-function counterpart `g^{SET}(K)` of the `ε`-`δ`-DOP-G objective. -/
noncomputable def gSet {N : ℕ} (P : DMPParams N) (δ : ℝ) (K : Finset (CopyElement N)) : ℝ :=
  (∑ e ∈ K, fullyActiveFailProb P (ofLex e).1 * P.repairCost (ofLex e).1) + fSet P δ K

/-- Definitional equality for `gSet`. -/
lemma gSet_def {N : ℕ} (P : DMPParams N) (δ : ℝ) (K : Finset (CopyElement N)) :
    gSet P δ K = (∑ e ∈ K, fullyActiveFailProb P (ofLex e).1 * P.repairCost (ofLex e).1) +
      fSet P δ K := by dsimp only [gSet]

private lemma copySetOfDesign_pairwiseDisjoint {N : ℕ} (x : Fin N → ℕ) :
    ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun i ↦
      (Finset.range (x i)).image fun n ↦ toLex (i, n) := fun i _ j _ hij ↦
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ hij <| by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    simpa using congrArg (fun u : CopyElement N ↦ (ofLex u).1) h.symm

private lemma toLex_mk_inj {N : ℕ} (i : Fin N) :
    Function.Injective (fun n : ℕ ↦ toLex (i, n)) := fun _ _ h ↦
  congrArg (fun u : CopyElement N ↦ (ofLex u).2) h

private lemma prod_image_toLex {N : ℕ} (P : DMPParams N) (i : Fin N) (m : ℕ) :
    (∏ k ∈ (Finset.range m).image fun n ↦ toLex (i, n),
      fullyActiveFailProb P (ofLex k).1) = fullyActiveFailProb P i ^ m := by
  rw [Finset.prod_image (fun _ _ _ _ h ↦ toLex_mk_inj i h)]
  simp only [ofLex_toLex, Finset.prod_const, Finset.card_range]

private lemma sum_range_one_sub_mul_pow (q : ℝ) :
    ∀ m : ℕ, ∑ n ∈ Finset.range m, (1 - q) * q ^ n = 1 - q ^ m
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, sum_range_one_sub_mul_pow q m, pow_succ]; ring

private lemma copySetOfDesign_filter_lt {N : ℕ} (x : Fin N → ℕ) (i : Fin N) {n : ℕ}
    (hn : n < x i) : (copySetOfDesign x).filter (· < toLex (i, n)) =
      ((Finset.univ.filter (· < i)).biUnion fun l ↦
        (Finset.range (x l)).image fun m ↦ toLex (l, m)) ∪
        (Finset.range n).image fun m ↦ toLex (i, m) := by
  ext e; obtain ⟨⟨l, m⟩, rfl⟩ : ∃ p : Fin N × ℕ, e = toLex p := ⟨ofLex e, (toLex_ofLex e).symm⟩
  simp only [Finset.mem_filter, mem_copySetOfDesign_iff, Prod.Lex.toLex_lt_toLex,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, toLex_inj, Prod.mk.injEq]
  constructor
  · rintro ⟨hm, hlt | ⟨rfl, hmn⟩⟩
    exacts [Or.inl ⟨l, hlt, m, hm, rfl, rfl⟩, Or.inr ⟨m, hmn, rfl, rfl⟩]
  · rintro (⟨k, hk, a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
    exacts [⟨ha, Or.inl hk⟩, ⟨lt_trans ha hn, Or.inr ⟨rfl, ha⟩⟩]

/-- Exact equivalence between `edopGObj P δ x` and `gSet P δ (copySetOfDesign x)`. -/
theorem edopGObj_eq_gSet {N : ℕ} (P : DMPParams N) (δ : ℝ) (x : Fin N → ℕ) :
    edopGObj P δ x = gSet P δ (copySetOfDesign x) := by
  rw [edopGObj_def, bodopOpObjInt_def, bodopFailObjInt_def, gSet_def, fSet_def, fSetWith_def]
  have hdisj := copySetOfDesign_pairwiseDisjoint x
  have hrep : (∑ e ∈ copySetOfDesign x,
      fullyActiveFailProb P (ofLex e).1 * P.repairCost (ofLex e).1) =
      ∑ i : Fin N, P.repairCost i * fullyActiveFailProb P i * (x i : ℝ) := by
    rw [copySetOfDesign_def, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ toLex_mk_inj i h]; simp [mul_comm]
  have hfail : (∏ j ∈ copySetOfDesign x, fullyActiveFailProb P (ofLex j).1) =
      ∏ i : Fin N, fullyActiveFailProb P i ^ x i := by
    rw [copySetOfDesign_def, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl fun i _ ↦ prod_image_toLex P i (x i)
  have husage : (∑ j ∈ copySetOfDesign x, P.usageCost (ofLex j).1 *
      fullyActiveProb P (ofLex j).1 * ∏ k ∈ (copySetOfDesign x).filter (· < j),
        fullyActiveFailProb P (ofLex k).1) =
      ∑ i : Fin N, P.usageCost i * (1 - fullyActiveFailProb P i ^ x i) *
        ∏ k ∈ Finset.univ.filter (· < i), fullyActiveFailProb P k ^ x k := by
    nth_rw 1 [copySetOfDesign_def]; rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ toLex_mk_inj i h]
    have hinner : ∀ n ∈ Finset.range (x i), P.usageCost (ofLex (toLex (i, n))).1 *
        fullyActiveProb P (ofLex (toLex (i, n))).1 * (∏ k ∈ (copySetOfDesign x).filter
          (· < toLex (i, n)), fullyActiveFailProb P (ofLex k).1) =
        P.usageCost i * (∏ l ∈ Finset.univ.filter (· < i), fullyActiveFailProb P l ^ x l) *
          ((1 - fullyActiveFailProb P i) * fullyActiveFailProb P i ^ n) := fun n hn ↦ by
      rw [copySetOfDesign_filter_lt x i (Finset.mem_range.mp hn), Finset.prod_union
        (Finset.disjoint_left.mpr fun e h1 h2 ↦ by
          rcases Finset.mem_biUnion.mp h1 with ⟨l, hl, hel⟩
          rcases Finset.mem_image.mp hel with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact absurd (congrArg (fun u : CopyElement N ↦ (ofLex u).1) heq.symm)
            (ne_of_lt (Finset.mem_filter.mp hl).2)),
        Finset.prod_biUnion (fun a _ b _ hab ↦ hdisj (Finset.mem_univ a) (Finset.mem_univ b)
          hab), Finset.prod_congr rfl (fun l _ ↦ prod_image_toLex P l (x l)),
        prod_image_toLex P i n, ofLex_toLex, one_sub_fullyActiveFailProb]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_range_one_sub_mul_pow]; ring
  rw [hrep, hfail, husage]; ring

private lemma filter_lt_union_filter_gt_eq {E : Type*} [LinearOrder E] [DecidableEq E]
    {K : Finset E} {e : E} (he : e ∉ K) : K.filter (· < e) ∪ K.filter (e < ·) = K := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (lt_trichotomy x e).elim
    (fun h ↦ Or.inl ⟨hx, h⟩) fun h ↦ h.elim (fun h1 ↦ absurd (h1 ▸ hx) he)
      fun h ↦ Or.inr ⟨hx, h⟩⟩

private lemma disjoint_filter_lt_filter_gt {E : Type*} [LinearOrder E]
    (K : Finset E) (e : E) : Disjoint (K.filter (· < e)) (K.filter (e < ·)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    absurd ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2) (lt_irrefl _)

private lemma filter_lt_of_lt {E : Type*} [LinearOrder E] (K : Finset E) {e j : E}
    (hje : j < e) : K.filter (· < j) = (K.filter (· < e)).filter (· < j) := by
  ext k; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hk, hkj⟩ ↦ ⟨⟨hk, lt_trans hkj hje⟩, hkj⟩, fun ⟨⟨hk, _⟩, hkj⟩ ↦ ⟨hk, hkj⟩⟩

private lemma filter_lt_split_of_gt {E : Type*} [LinearOrder E] [DecidableEq E]
    {K : Finset E} {e j : E} (he : e ∉ K) (hej : e < j) :
    K.filter (· < j) = K.filter (· < e) ∪ (K.filter (e < ·)).filter (· < j) := by
  ext k; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun ⟨hk, hkj⟩ ↦ (lt_trichotomy k e).elim (fun h ↦ Or.inl ⟨hk, h⟩) fun h ↦
      h.elim (fun h1 ↦ absurd (h1 ▸ hk) he) fun h ↦ Or.inr ⟨⟨hk, h⟩, hkj⟩,
    fun h ↦ h.elim (fun ⟨hk, hke⟩ ↦ ⟨hk, lt_trans hke hej⟩) fun ⟨⟨hk, _⟩, hkj⟩ ↦ ⟨hk, hkj⟩⟩

/-- Exact decomposition `f(K ∪ {e}; α) = p_e f(K^{<e}; c_e) + q_e f(K; α)` for `e ∉ K`. -/
theorem fSetWith_insert {N : ℕ} (P : DMPParams N) (α : ℝ)
    {e : CopyElement N} {K : Finset (CopyElement N)} (he : e ∉ K) :
    fSetWith P α (insert e K) = fullyActiveProb P (ofLex e).1 *
        fSetWith P (P.usageCost (ofLex e).1) (K.filter (· < e)) +
      fullyActiveFailProb P (ofLex e).1 * fSetWith P α K := by
  let Klt := K.filter (· < e); let Kgt := K.filter (e < ·)
  let term (S : Finset (CopyElement N)) (j : CopyElement N) :=
    P.usageCost (ofLex j).1 * fullyActiveProb P (ofLex j).1 *
      ∏ k ∈ S.filter (· < j), fullyActiveFailProb P (ofLex k).1
  have hsplit : ∀ g : CopyElement N → ℝ, ∑ j ∈ K, g j = (∑ j ∈ Klt, g j) + ∑ j ∈ Kgt, g j :=
    fun g ↦ by rw [← filter_lt_union_filter_gt_eq he,
      Finset.sum_union (disjoint_filter_lt_filter_gt K e)]
  have hfilt : (insert e K).filter (· < e) = Klt := by
    rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl e)]
  have hsum_ins : (∑ j ∈ K, term (insert e K) j) =
      (∑ j ∈ Klt, term Klt j) + fullyActiveFailProb P (ofLex e).1 * ∑ j ∈ Kgt, term K j := by
    rw [hsplit]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hje := (Finset.mem_filter.mp hj).2; dsimp only [term]
      rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hje),
        ← filter_lt_of_lt K hje]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hej := (Finset.mem_filter.mp hj).2; dsimp only [term]
      rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hej h,
        Finset.prod_insert fun h1 ↦ he (Finset.mem_filter.mp h1).1]; ring
  have hsum_K : (∑ j ∈ K, term K j) = (∑ j ∈ Klt, term Klt j) + ∑ j ∈ Kgt, term K j := by
    rw [hsplit]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [term]; rw [← filter_lt_of_lt K (Finset.mem_filter.mp hj).2]
  dsimp only [term] at hsum_ins hsum_K
  rw [fSetWith_def, fSetWith_def, fSetWith_def, Finset.prod_insert he, Finset.sum_insert he,
    hfilt, hsum_ins, hsum_K, eq_sub_of_add_eq (fullyActiveProb_add_failProb P (ofLex e).1)]; ring

/-- Exact decomposition `f(K ∪ {e}) = p_e f(K^{<e}; c_e) + q_e f(K)` for `e ∉ K`. -/
theorem fSet_insert {N : ℕ} (P : DMPParams N) (δ : ℝ)
    {e : CopyElement N} {K : Finset (CopyElement N)} (he : e ∉ K) :
    fSet P δ (insert e K) = fullyActiveProb P (ofLex e).1 *
        fSetWith P (P.usageCost (ofLex e).1) (K.filter (· < e)) +
      fullyActiveFailProb P (ofLex e).1 * fSet P δ K :=
  fSetWith_insert P ((1 + δ) * dopLastUsageCost P) he

private lemma fSetWith_split {N : ℕ} (P : DMPParams N) (α c : ℝ)
    {e : CopyElement N} {K : Finset (CopyElement N)} (he : e ∉ K) :
    fSetWith P α K = fSetWith P c (K.filter (· < e)) +
      (∏ k ∈ K.filter (· < e), fullyActiveFailProb P (ofLex k).1) *
        (fSetWith P α (K.filter (e < ·)) - c) := by
  have hsplit := filter_lt_union_filter_gt_eq he; have hdisj := disjoint_filter_lt_filter_gt K e
  have hprod : (∏ j ∈ K, fullyActiveFailProb P (ofLex j).1) =
      (∏ k ∈ K.filter (· < e), fullyActiveFailProb P (ofLex k).1) *
        ∏ j ∈ K.filter (e < ·), fullyActiveFailProb P (ofLex j).1 := by
    nth_rw 1 [← hsplit]; exact Finset.prod_union hdisj
  have hsum : (∑ j ∈ K, P.usageCost (ofLex j).1 * fullyActiveProb P (ofLex j).1 *
      ∏ k ∈ K.filter (· < j), fullyActiveFailProb P (ofLex k).1) =
      (∑ j ∈ K.filter (· < e), P.usageCost (ofLex j).1 * fullyActiveProb P (ofLex j).1 *
        ∏ k ∈ (K.filter (· < e)).filter (· < j), fullyActiveFailProb P (ofLex k).1) +
        (∏ k ∈ K.filter (· < e), fullyActiveFailProb P (ofLex k).1) *
          (∑ j ∈ K.filter (e < ·), P.usageCost (ofLex j).1 * fullyActiveProb P (ofLex j).1 *
            ∏ k ∈ (K.filter (e < ·)).filter (· < j), fullyActiveFailProb P (ofLex k).1) := by
    nth_rw 1 [← hsplit]; rw [Finset.sum_union hdisj]; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦
        by rw [← filter_lt_of_lt K (Finset.mem_filter.mp hj).2]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [filter_lt_split_of_gt he (Finset.mem_filter.mp hj).2,
        Finset.prod_union (hdisj.mono_right (Finset.filter_subset _ _))]; ring
  rw [fSetWith_def, fSetWith_def, fSetWith_def, hsum, hprod]; ring

/-- Exact marginal return formula for `fSetWith` at `e ∉ K`. -/
theorem marginalReturn_fSetWith {N : ℕ} (P : DMPParams N) (α : ℝ)
    {e : CopyElement N} {K : Finset (CopyElement N)} (he : e ∉ K) :
    marginalReturn (fSetWith P α) e K = -fullyActiveProb P (ofLex e).1 *
      (∏ k ∈ K.filter (· < e), fullyActiveFailProb P (ofLex k).1) *
      (fSetWith P α (K.filter (e < ·)) - P.usageCost (ofLex e).1) := by
  rw [marginalReturn_def, fSetWith_insert P α he, fSetWith_split P α (P.usageCost (ofLex e).1) he,
    eq_sub_of_add_eq' (fullyActiveProb_add_failProb P (ofLex e).1)]; ring

/-- Exact marginal return formula for `fSet` at `e ∉ K`. -/
theorem marginalReturn_fSet {N : ℕ} (P : DMPParams N) (δ : ℝ)
    {e : CopyElement N} {K : Finset (CopyElement N)} (he : e ∉ K) :
    marginalReturn (fSet P δ) e K = -fullyActiveProb P (ofLex e).1 *
      (∏ k ∈ K.filter (· < e), fullyActiveFailProb P (ofLex k).1) *
      (fSet P δ (K.filter (e < ·)) - P.usageCost (ofLex e).1) :=
  marginalReturn_fSetWith P ((1 + δ) * dopLastUsageCost P) he

private lemma le_fSetWith_of_forall_le {N : ℕ} (P : DMPParams N) {α a : ℝ} :
    ∀ n : ℕ, ∀ L : Finset (CopyElement N), L.card = n →
      (∀ k ∈ L, a ≤ P.usageCost (ofLex k).1) → a ≤ α → a ≤ fSetWith P α L
  | 0, L, hcard, _, hα => by rw [Finset.card_eq_zero.mp hcard, fSetWith_empty]; exact hα
  | n + 1, L, hcard, hL, hα => by
    have hne : L.Nonempty := Finset.card_pos.mp (by omega)
    let e₀ := L.min' hne; let L' := L.erase e₀; have he₀ := Finset.min'_mem L hne
    have hIH := le_fSetWith_of_forall_le P n L'
      ((Finset.card_erase_of_mem he₀).trans (by rw [hcard]; rfl))
      (fun k hk ↦ hL k (Finset.erase_subset e₀ L hk)) hα
    have hfilt : L'.filter (· < e₀) = ∅ := Finset.filter_eq_empty_iff.mpr fun k hk ↦
      not_lt_of_ge (Finset.min'_le L k (Finset.erase_subset e₀ L hk))
    have heq := fSetWith_insert P α (Finset.notMem_erase e₀ L)
    rw [Finset.insert_erase he₀, hfilt, fSetWith_empty] at heq; rw [heq]
    calc a = fullyActiveProb P (ofLex e₀).1 * a + fullyActiveFailProb P (ofLex e₀).1 * a := by
          rw [← add_mul, fullyActiveProb_add_failProb, one_mul]
      _ ≤ fullyActiveProb P (ofLex e₀).1 * P.usageCost (ofLex e₀).1 +
            fullyActiveFailProb P (ofLex e₀).1 * fSetWith P α L' := add_le_add
          (mul_le_mul_of_nonneg_left (hL e₀ he₀) (fullyActiveProb_pos P _).le)
          (mul_le_mul_of_nonneg_left hIH (fullyActiveFailProb_pos P _).le)

private lemma usageCost_le_augmentedLast {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) (i : Fin N) : P.usageCost i ≤ (1 + δ) * dopLastUsageCost P := by
  have hN := Fin.pos i; rw [dopLastUsageCost_of_pos P hN]
  exact le_trans (hc_mono (Nat.le_sub_one_of_lt i.isLt))
    (le_mul_of_one_le_left (hc_nonneg ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) (by linarith))

/-- Under `Monotone P.usageCost`, `P.usageCost ≥ 0`, and `δ ≥ 0`, `c_e ≤ f(K^{>e})`. -/
theorem usageCost_le_fSet_gt {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) (e : CopyElement N) (K : Finset (CopyElement N)) :
    P.usageCost (ofLex e).1 ≤ fSet P δ (K.filter (e < ·)) := by
  rw [fSet_def]
  exact le_fSetWith_of_forall_le P _ (K.filter (e < ·)) rfl
    (fun k hk ↦ hc_mono (Prod.Lex.monotone_fst _ _ (le_of_lt (Finset.mem_filter.mp hk).2)))
    (usageCost_le_augmentedLast P δ hc_mono hc_nonneg hδ (ofLex e).1)

/-- Adding any copy element does not increase `fSet P δ`. -/
theorem marginalReturn_fSet_nonpos {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) (e : CopyElement N) (K : Finset (CopyElement N)) :
    marginalReturn (fSet P δ) e K ≤ 0 := by
  by_cases he : e ∈ K
  · rw [marginalReturn_of_mem (fSet P δ) he]
  · rw [marginalReturn_fSet P δ he, neg_mul, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg (fullyActiveProb_pos P _).le
      (Finset.prod_nonneg fun _ _ ↦ (fullyActiveFailProb_pos P _).le))
      (sub_nonneg.mpr (usageCost_le_fSet_gt P δ hc_mono hc_nonneg hδ e K))

/-- `fSet P δ` is antitone with respect to finite subset inclusion. -/
theorem fSet_antitone {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) : Antitone (fSet P δ) := fun _ _ hST ↦ by
  have hmono : Monotone (fun K ↦ -fSet P δ K) :=
    monotone_iff_marginalReturn_nonneg.mpr fun K e _ ↦ by
      rw [marginalReturn_neg, neg_nonneg]
      exact marginalReturn_fSet_nonpos P δ hc_mono hc_nonneg hδ e K
  exact neg_le_neg_iff.mp (hmono hST)

private lemma prod_le_prod_of_subset_of_nonneg_of_le_one {E : Type*} {w : E → ℝ}
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) {S T : Finset E} (hST : S ⊆ T) :
    ∏ x ∈ T, w x ≤ ∏ x ∈ S, w x := by
  classical
  rw [← Finset.prod_sdiff hST]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun x _ ↦ h0 x)
    (Finset.prod_le_one₀ (fun x _ ↦ h0 x) fun x _ ↦ h1 x)

/-- Supermodularity of `fSet P δ`. -/
theorem fSet_supermodular {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) : IsSetFnSupermodular (fSet P δ) := by
  rw [isSetFnSupermodular_iff]; intro S T hST e heT
  rw [marginalReturn_fSet P δ (fun h ↦ heT (hST h)), marginalReturn_fSet P δ heT,
    neg_mul, neg_mul, neg_mul, neg_mul, neg_le_neg_iff, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (prod_le_prod_of_subset_of_nonneg_of_le_one
      (fun k ↦ (fullyActiveFailProb_pos P (ofLex k).1).le)
      (fun k ↦ (fullyActiveFailProb_lt_one P (ofLex k).1).le)
      (Finset.filter_subset_filter (· < e) hST))
    (sub_le_sub_right
      (fSet_antitone P δ hc_mono hc_nonneg hδ (Finset.filter_subset_filter (e < ·) hST))
      (P.usageCost (ofLex e).1))
    (sub_nonneg.mpr (usageCost_le_fSet_gt P δ hc_mono hc_nonneg hδ e T))
    (Finset.prod_nonneg fun _ _ ↦ (fullyActiveFailProb_pos P _).le))
    (fullyActiveProb_pos P _).le

/-- Lemma 2: `gSet P δ` is a supermodular set function. -/
theorem gSet_supermodular {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) : IsSetFnSupermodular (gSet P δ) := by
  rw [isSetFnSupermodular_iff]; intro S T hST e heT
  rw [funext (gSet_def P δ), marginalReturn_add, marginalReturn_add,
    marginalReturn_finsetSum_of_notMem _ (fun h ↦ heT (hST h)),
    marginalReturn_finsetSum_of_notMem _ heT]
  exact add_le_add le_rfl (fSet_supermodular P δ hc_mono hc_nonneg hδ hST heT)

/-- Equivalently, `-gSet P δ` is submodular in the sense of `TauCeti.IsSubmodular`. -/
theorem tauCeti_isSubmodular_neg_gSet {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hδ : 0 ≤ δ) : TauCeti.IsSubmodular (fun K ↦ -gSet P δ K) :=
  (isSetFnSupermodular_iff_isSubmodular_neg (gSet P δ)).mp
    (gSet_supermodular P δ hc_mono hc_nonneg hδ)

/-! ### 3. Tighter Copy-Count Upper Bound (Proposition 2) -/

/-- Unconstrained copy-count upper bound `M_i^{\mathrm{NO-KNAP}}`. -/
noncomputable def noKnapCopyBound {N : ℕ} (P : DMPParams N) (δ ε : ℝ) (i : Fin N) : ℕ :=
  max (Int.toNat ⌈singleTypeOptReal P δ i⌉)
    (Int.toNat ⌈ε / Real.log (fullyActiveFailProb P i)⌉)

/-- Definitional equality for `noKnapCopyBound`. -/
lemma noKnapCopyBound_def {N : ℕ} (P : DMPParams N) (δ ε : ℝ) (i : Fin N) :
    noKnapCopyBound P δ ε i = max (Int.toNat ⌈singleTypeOptReal P δ i⌉)
      (Int.toNat ⌈ε / Real.log (fullyActiveFailProb P i)⌉) := by dsimp only [noKnapCopyBound]

/-- Tighter copy-count bound `M_i` incorporating active knapsack constraints `A_{ji} > 0`. -/
noncomputable def tighterCopyBound {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) (δ ε : ℝ) (i : Fin N) : ℕ :=
  if hS : (Finset.univ.filter fun j : Fin K ↦ 0 < kc.A j i).Nonempty then
    min (noKnapCopyBound P δ ε i) (Nat.floor ((Finset.univ.filter fun j : Fin K ↦
      0 < kc.A j i).inf' hS fun j ↦ kc.b j / kc.A j i))
  else noKnapCopyBound P δ ε i

/-- Definitional equality for `tighterCopyBound`. -/
lemma tighterCopyBound_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (δ ε : ℝ) (i : Fin N) : tighterCopyBound P kc δ ε i =
      if hS : (Finset.univ.filter fun j : Fin K ↦ 0 < kc.A j i).Nonempty then
        min (noKnapCopyBound P δ ε i) (Nat.floor ((Finset.univ.filter fun j : Fin K ↦
          0 < kc.A j i).inf' hS fun j ↦ kc.b j / kc.A j i))
      else noKnapCopyBound P δ ε i := by dsimp only [tighterCopyBound]

/-- `tighterCopyBound` is always bounded above by `noKnapCopyBound`. -/
lemma tighterCopyBound_le_noKnapCopyBound {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) (δ ε : ℝ) (i : Fin N) :
    tighterCopyBound P kc δ ε i ≤ noKnapCopyBound P δ ε i := by
  rw [tighterCopyBound_def]; split_ifs <;> simp

private lemma le_knapFloor_of_satisfies {N K : ℕ} {kc : KnapsackConstraint K N}
    {x : Fin N → ℕ} (hx : kc.Satisfies x) (i : Fin N)
    (hS : (Finset.univ.filter fun j : Fin K ↦ 0 < kc.A j i).Nonempty) :
    x i ≤ Nat.floor ((Finset.univ.filter fun j : Fin K ↦ 0 < kc.A j i).inf' hS
      fun j ↦ kc.b j / kc.A j i) := by
  refine Nat.le_floor ((Finset.le_inf'_iff hS _).mpr fun j hj ↦ ?_)
  rw [le_div_iff₀ (Finset.mem_filter.mp hj).2, mul_comm]
  exact le_trans (Finset.single_le_sum (fun l _ ↦ mul_nonneg (kc.A_nonneg j l)
    (Nat.cast_nonneg _)) (Finset.mem_univ i)) ((KnapsackConstraint.satisfies_iff.mp hx) j)

private lemma noKnapCopyBound_lt_of_tighterCopyBound_lt {N K : ℕ} (P : DMPParams N)
    {kc : KnapsackConstraint K N} {δ ε : ℝ} {x : Fin N → ℕ} (hx : kc.Satisfies x)
    {i : Fin N} (hlt : tighterCopyBound P kc δ ε i < x i) :
    noKnapCopyBound P δ ε i < x i := by
  rw [tighterCopyBound_def] at hlt; split_ifs at hlt with hS
  · have := le_knapFloor_of_satisfies hx i hS; exact lt_of_le_of_lt (by omega) hlt
  · exact hlt

private lemma fdopObj_update_le_of_bound {N : ℕ} (P : DMPParams N) {ε : ℝ}
    (x : Fin N → ℕ) (i : Fin N)
    (hm : Int.toNat ⌈ε / Real.log (fullyActiveFailProb P i)⌉ ≤ x i) : fdopObj P x ≤ ε := by
  rw [fdopObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hlog := log_fullyActiveFailProb_neg P i
  have hle : ε / Real.log (fullyActiveFailProb P i) ≤ (x i : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast Int.toNat_le.mp hm)
  have hterm := (mul_le_mul_of_nonpos_left hle hlog.le).trans_eq (mul_div_cancel₀ _ hlog.ne)
  have hrest : ∑ l ∈ Finset.univ.erase i, Real.log (fullyActiveFailProb P l) * (x l : ℝ) ≤ 0 :=
    Finset.sum_nonpos fun l _ ↦
      mul_nonpos_of_nonpos_of_nonneg (log_fullyActiveFailProb_neg P l).le (Nat.cast_nonneg _)
  linarith

private lemma edopG_update_pred_lt {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {δ ε : ℝ} (hc_mono : Monotone P.usageCost) (hc_nonneg : ∀ k, 0 ≤ P.usageCost k)
    (hr : ∀ k, 0 < P.repairCost k) (hδ : 0 ≤ δ) {x : Fin N → ℕ} (hx_kc : kc.Satisfies x)
    {i : Fin N} (hgt : noKnapCopyBound P δ ε i < x i) :
    IsEDOPGFeasible P kc ε (Function.update x i (x i - 1)) ∧
      edopGObj P δ (Function.update x i (x i - 1)) < edopGObj P δ x := by
  let m := x i - 1; let x' := Function.update x i m
  have hxm : x i = m + 1 := by dsimp [m]; omega
  have hbound : noKnapCopyBound P δ ε i ≤ m := by dsimp [m]; omega
  have hx'_feas : IsEDOPGFeasible P kc ε x' :=
    isEDOPGFeasible_iff.mpr ⟨hx_kc.anti fun l ↦ by dsimp [x']; by_cases hl : l = i <;>
        simp [hl, hxm],
      fdopObj_update_le_of_bound P x' i
        (by simpa [x'] using le_trans (le_max_right _ _) hbound)⟩
  refine ⟨hx'_feas, ?_⟩
  let e : CopyElement N := toLex (i, m)
  let base : Fin N → ℕ := fun j ↦ if j = i then m else 0
  have hKi_sub : copySetOfDesign base ⊆ copySetOfDesign x' := fun u hu ↦ by
    rw [mem_copySetOfDesign_iff'] at hu ⊢; by_cases hui : (ofLex u).1 = i
    · rw [hui]; simp only [x', Function.update_self]; simpa [base, hui] using hu
    · simp only [base, hui, ↓reduceIte] at hu; exact absurd hu (Nat.not_lt_zero _)
  have hcopy_x : copySetOfDesign x = insert e (copySetOfDesign x') := by
    rw [show e = toLex (i, x' i) by simp [e, x'], ← copySetOfDesign_update_succ]
    congr 1; ext l; by_cases hl : l = i <;> simp [x', hl, hxm]
  have hcopy_Ki :
      insert e (copySetOfDesign base) = copySetOfDesign (fun j ↦ if j = i then m + 1 else 0) := by
    rw [show e = toLex (i, base i) by simp [e, base], ← copySetOfDesign_update_succ]
    congr 1; ext j; by_cases hj : j = i <;> simp [base, hj]
  have hsuper := gSet_supermodular P δ hc_mono hc_nonneg hδ hKi_sub (e := e) (by simp [e, x'])
  rw [marginalReturn_def, marginalReturn_def, hcopy_Ki, ← hcopy_x, ← edopGObj_eq_gSet P δ x,
    ← edopGObj_eq_gSet P δ x', ← edopGObj_eq_gSet P δ (fun j ↦ if j = i then m + 1 else 0),
    ← edopGObj_eq_gSet P δ base, ← singleTypeContObj_nat_eq P δ i (m + 1),
    ← singleTypeContObj_nat_eq P δ i m] at hsuper
  linarith [singleTypeContObj_nat_lt_succ P δ i
    (usageCost_le_augmentedLast P δ hc_mono hc_nonneg hδ i) (hr i)
    (le_trans (le_max_left _ _) hbound)]

private lemma isEDOPBinFeasible_dopCanonicalBin {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {ε : ℝ} {d : Fin N → ℕ}
    (hd : IsEDOPGFeasible P kc ε d) (hle : ∀ i, d i ≤ P.copies i) :
    IsEDOPBinFeasible P kc ε (dopCanonicalBin (M := P.copies) d) :=
  isEDOPBinFeasible_iff.mpr ⟨isDOPSymmetryBroken_dopCanonicalBin d, by
    rw [dopCopyCount_dopCanonicalBin hle]; exact isEDOPGFeasible_iff.mp hd⟩

/-- Proposition 2: every optimal solution `x` of `ε`-`δ`-DOP-G satisfies
`x i ≤ tighterCopyBound P kc δ ε i` for all component types `i`. -/
theorem edopG_optimal_le_tighterCopyBound {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ} (hc_mono : Monotone P.usageCost)
    (hc_nonneg : ∀ k, 0 ≤ P.usageCost k) (hr : ∀ k, 0 < P.repairCost k) (hδ : 0 ≤ δ)
    {x : Fin N → ℕ} (hx_feas : IsEDOPGFeasible P kc ε x)
    (hx_min : IsMinOn (edopGObj P δ) {x' | IsEDOPGFeasible P kc ε x'} x) :
    ∀ i : Fin N, x i ≤ tighterCopyBound P kc δ ε i := fun i ↦ by
  by_contra hlt; have hx_kc := (isEDOPGFeasible_iff.mp hx_feas).1
  obtain ⟨hx'_feas, hx'_lt⟩ := edopG_update_pred_lt P kc hc_mono hc_nonneg hr hδ hx_kc
    (noKnapCopyBound_lt_of_tighterCopyBound_lt P hx_kc (lt_of_not_ge hlt))
  exact absurd (hx_min hx'_feas) (not_le_of_gt hx'_lt)

/-- Binary `ε`-`δ`-DOP corollary: every optimal binary design `x` has copy counts bounded above
by `tighterCopyBound P kc δ ε i`. -/
theorem edopBin_optimal_copyCount_le {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ} (hc_mono : Monotone P.usageCost)
    (hc_nonneg : ∀ k, 0 ≤ P.usageCost k) (hr : ∀ k, 0 < P.repairCost k) (hδ : 0 ≤ δ)
    {x : (i : Fin N) → Fin (P.copies i) → Bool} (hx_feas : IsEDOPBinFeasible P kc ε x)
    (hx_min : IsMinOn (edopObjBin P δ) {x' | IsEDOPBinFeasible P kc ε x'} x) :
    ∀ i : Fin N, dopCopyCount x i ≤ tighterCopyBound P kc δ ε i := fun i ↦ by
  by_contra hlt
  have hx_kc : kc.Satisfies (dopCopyCount x) := (isEDOPBinFeasible_iff.mp hx_feas).2.1
  obtain ⟨hd'_feas, hd'_lt⟩ := edopG_update_pred_lt P kc hc_mono hc_nonneg hr hδ hx_kc
    (noKnapCopyBound_lt_of_tighterCopyBound_lt P hx_kc (lt_of_not_ge hlt))
  let d' := Function.update (dopCopyCount x) i (dopCopyCount x i - 1)
  have hd'_le : ∀ l, d' l ≤ P.copies l := fun l ↦ by
    by_cases hl : l = i
    · subst hl; simp only [d', Function.update_self]
      exact le_trans (Nat.sub_le _ _) (dopCopyCount_le x l)
    · simp only [d', Function.update_of_ne hl]; exact dopCopyCount_le x l
  have hmin : edopObjBin P δ x ≤ edopObjBin P δ (dopCanonicalBin (M := P.copies) d') :=
    hx_min (isEDOPBinFeasible_dopCanonicalBin hd'_feas hd'_le)
  rw [edopObjBin_eq_edopGObj, edopObjBin_eq_edopGObj, dopCopyCount_dopCanonicalBin hd'_le] at hmin
  exact absurd hmin (not_le_of_gt hd'_lt)

private lemma exists_bounded_le_edopGObj {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ} (hc_mono : Monotone P.usageCost)
    (hc_nonneg : ∀ k, 0 ≤ P.usageCost k) (hr : ∀ k, 0 < P.repairCost k) (hδ : 0 ≤ δ) :
    ∀ n : ℕ, ∀ y : Fin N → ℕ, (∑ j : Fin N, (y j - tighterCopyBound P kc δ ε j)) = n →
      IsEDOPGFeasible P kc ε y → ∃ z : Fin N → ℕ, IsEDOPGFeasible P kc ε z ∧
        (∀ j, z j ≤ tighterCopyBound P kc δ ε j) ∧ edopGObj P δ z ≤ edopGObj P δ y
  | 0, y, hn, hy => ⟨y, hy, fun j ↦ by
      have := (Finset.sum_eq_zero_iff.mp hn) j (Finset.mem_univ j); omega, le_rfl⟩
  | n + 1, y, hn, hy => by
    by_cases hle : ∀ j, y j ≤ tighterCopyBound P kc δ ε j
    · exact ⟨y, hy, hle, le_rfl⟩
    · push Not at hle; rcases hle with ⟨i, hlt⟩
      have hy_kc := (isEDOPGFeasible_iff.mp hy).1
      obtain ⟨hy'_feas, hy'_lt⟩ := edopG_update_pred_lt P kc hc_mono hc_nonneg hr hδ hy_kc
        (noKnapCopyBound_lt_of_tighterCopyBound_lt P hy_kc hlt)
      let y' := Function.update y i (y i - 1)
      have hsum_eq : (∑ j : Fin N, (y' j - tighterCopyBound P kc δ ε j)) = n := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun j ↦ y j - tighterCopyBound P kc δ ε j) (Finset.mem_univ i)
        have hi : y' i = y i - 1 := Function.update_self ..
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_congr rfl
          fun (j : Fin N) hj ↦ show y' j - tighterCopyBound P kc δ ε j =
            y j - tighterCopyBound P kc δ ε j from by simp [y', (Finset.mem_erase.mp hj).1]]
        omega
      obtain ⟨z, hz_feas, hz_bound, hz_le⟩ :=
        exists_bounded_le_edopGObj P kc hc_mono hc_nonneg hr hδ n y' hsum_eq hy'_feas
      exact ⟨z, hz_feas, hz_bound, le_trans hz_le hy'_lt.le⟩

/-- Whenever `P.copies i ≥ tighterCopyBound P kc δ ε i` for all `i`, every optimal binary
`ε`-`δ`-DOP solution `x` induces a globally optimal integer design `dopCopyCount x` for
`ε`-`δ`-DOP-G. -/
theorem isMinOn_edopGObj_dopCopyCount_of_isMinOn_edopObjBin {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ} (hc_mono : Monotone P.usageCost)
    (hc_nonneg : ∀ k, 0 ≤ P.usageCost k) (hr : ∀ k, 0 < P.repairCost k) (hδ : 0 ≤ δ)
    (hcap : ∀ i : Fin N, tighterCopyBound P kc δ ε i ≤ P.copies i)
    {x : (i : Fin N) → Fin (P.copies i) → Bool} (hx_feas : IsEDOPBinFeasible P kc ε x)
    (hx_min : IsMinOn (edopObjBin P δ) {x' | IsEDOPBinFeasible P kc ε x'} x) :
    IsEDOPGFeasible P kc ε (dopCopyCount x) ∧
      IsMinOn (edopGObj P δ) {y | IsEDOPGFeasible P kc ε y} (dopCopyCount x) := by
  rw [isEDOPBinFeasible_iff] at hx_feas
  refine ⟨isEDOPGFeasible_iff.mpr hx_feas.2, fun y hy ↦ ?_⟩
  obtain ⟨z, hz_feas, hz_bound, hz_le⟩ :=
    exists_bounded_le_edopGObj P kc hc_mono hc_nonneg hr hδ _ y rfl hy
  have hle : ∀ i, z i ≤ P.copies i := fun i ↦ le_trans (hz_bound i) (hcap i)
  have hmin : edopObjBin P δ x ≤ edopObjBin P δ (dopCanonicalBin (M := P.copies) z) :=
    hx_min (isEDOPBinFeasible_dopCanonicalBin hz_feas hle)
  rw [edopObjBin_eq_edopGObj, edopObjBin_eq_edopGObj, dopCopyCount_dopCanonicalBin hle] at hmin
  exact le_trans hmin hz_le

end Papers.arxiv_2504_12944
