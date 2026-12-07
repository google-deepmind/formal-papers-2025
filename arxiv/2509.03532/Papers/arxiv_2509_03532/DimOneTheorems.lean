/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, Rajesh
   Hossain, "The Bohr inequality for vector-valued holomorphic functions with lacunary series in
   complex Banach spaces", arXiv:2509.03532, https://arxiv.org/abs/2509.03532. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03532.Defs
public import Papers.arxiv_2509_03532.Lemmas

import Papers.arxiv_2509_03532.MainTheorems
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Specializations for `arxiv-2509.03532`

Formalizes the surviving one-dimensional (`n = 1`) positive specializations of the claims from
Section 2.1 of Sabir Ahammed, Molla Basir Ahamed, and Rajesh Hossain, *The Bohr inequality for
vector-valued holomorphic functions with lacunary series in complex Banach spaces*
(`arXiv:2509.03532`), proved via `lemma_3_1_dim_one_repaired` under standard Lean axioms
(whereas the multi-dimensional versions for `n ≥ 2` are disproved in `Refutations.lean`):

* Theorem 2.2 (`Thm-1.2`, `n = 1`): `thm22Eq_strictMonoOn`, `existsUnique_root_thm22Eq`,
  `thm22Eq_nonpos_of_le_root`, `thm22Eq_pos_of_root_lt`, `theorem_2_2_dim_one`,
  `theorem_2_2_dim_one_sharp`.
* Theorem 2.3 (`Thm-2.1`, `n = 1`): `theorem_2_3_dim_one`, `theorem_2_3_dim_one_sharp`.
* Corollary 2.2 (`n = 1`): `corollary_2_2_dim_one`, `corollary_2_2_dim_one_sharp`.
* Theorem 2.4 (`Thm-1.4`, `n = 1`): `thm24Eq_strictAntiOn`, `existsUnique_root_thm24Eq`,
  `thm24Eq_nonneg_of_le_root`, `thm24Eq_neg_of_root_lt`, `theorem_2_4_dim_one`,
  `theorem_2_4_dim_one_sharp`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_03532

section DimOneHelpers

private theorem strictMonoOn_pow_div_one_sub_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    StrictMonoOn (fun r : ℝ ↦ r ^ a / (1 - r ^ b)) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have ha0 : a ≠ 0 := Nat.one_le_iff_ne_zero.mp ha
  have hb0 : b ≠ 0 := Nat.one_le_iff_ne_zero.mp hb
  have hden₁ : 0 < 1 - r₁ ^ b := sub_pos.mpr (pow_lt_one₀ hr₁.1 hr₁.2 hb0)
  have hden₂ : 0 < 1 - r₂ ^ b := sub_pos.mpr (pow_lt_one₀ hr₂.1 hr₂.2 hb0)
  have hpow_a : r₁ ^ a < r₂ ^ a := pow_lt_pow_left₀ hlt hr₁.1 ha0
  have hpow_b : r₁ ^ b < r₂ ^ b := pow_lt_pow_left₀ hlt hr₁.1 hb0
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have h1 : r₁ ^ a * (1 - r₂ ^ b) < r₂ ^ a * (1 - r₂ ^ b) :=
    mul_lt_mul_of_pos_right hpow_a hden₂
  have h2 : r₂ ^ a * (1 - r₂ ^ b) ≤ r₂ ^ a * (1 - r₁ ^ b) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr₂.1 a)
  exact h1.trans_le h2

private theorem tendsto_pow_div_one_sub_pow_seq {a b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun k : ℕ ↦
      (1 - 1 / ((k : ℝ) + 2)) ^ a / (1 - (1 - 1 / ((k : ℝ) + 2)) ^ b)) atTop atTop := by
  let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor <;> dsimp only [u]
    · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk
      linarith
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hshift : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) + 1)) atTop (nhds 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    exact hshift.congr fun k ↦ by push_cast; ring_nf
  have hu1 : Tendsto u atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
    simpa [u] using h
  have hnum : Tendsto (fun k : ℕ ↦ (u k) ^ a) atTop (nhds 1) := by
    simpa using hu1.pow a
  have hden0 : Tendsto (fun k : ℕ ↦ 1 - (u k) ^ b) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hu1.pow b)
    simpa using h
  have hden_pos : ∀ k : ℕ, 1 - (u k) ^ b ∈ Ioi (0 : ℝ) := fun k ↦
    sub_pos.mpr (pow_lt_one₀ (hu_mem k).1.le (hu_mem k).2 (Nat.one_le_iff_ne_zero.mp hb))
  have hden_gt : Tendsto (fun k : ℕ ↦ 1 - (u k) ^ b) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      (Eventually.of_forall hden_pos)
  have hinv_top : Tendsto (fun k : ℕ ↦ (1 - (u k) ^ b)⁻¹) atTop atTop :=
    hden_gt.inv_tendsto_nhdsGT_zero
  exact (hnum.pos_mul_atTop zero_lt_one hinv_top).congr fun k ↦ (div_eq_mul_inv _ _).symm

private theorem hasDerivAt_moebius_rpow {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun b : ℝ ↦ ((b + x) / (1 + b * x)) ^ p)
      (p * ((1 - x) / (1 + x))) 1 := by
  have hd_pos : 0 < 1 + x := by linarith
  have hnum : HasDerivAt (fun b : ℝ ↦ b + x) 1 1 := (hasDerivAt_id 1).add_const x
  have hden : HasDerivAt (fun b : ℝ ↦ 1 + b * x) x 1 := by
    simpa using ((hasDerivAt_id 1).mul_const x).const_add 1
  have hquo : HasDerivAt (fun b : ℝ ↦ (b + x) / (1 + b * x))
      ((1 * (1 + 1 * x) - (1 + x) * x) / (1 + 1 * x) ^ 2) 1 :=
    hnum.div hden (by linarith)
  have hval : ((1 : ℝ) + x) / (1 + 1 * x) = 1 := by
    rw [one_mul, div_self hd_pos.ne']
  have hderiv_eq : (1 * (1 + 1 * x) - (1 + x) * x) / (1 + 1 * x) ^ 2 = (1 - x) / (1 + x) := by
    field_simp [hd_pos.ne']
  rw [hderiv_eq] at hquo
  have hrpow := hquo.rpow_const (p := p) (Or.inl (by rw [hval]; norm_num))
  convert hrpow using 1
  rw [one_mul, div_self hd_pos.ne', Real.one_rpow, mul_one, mul_comm]

private theorem norm_const_pi {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    ‖(fun _ : Fin n ↦ c)‖ = ‖c‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg c)]
    intro _
    exact le_rfl
  · exact norm_le_pi_norm (fun _ : Fin n ↦ c) ⟨0, hn⟩

private theorem norm_fin_one (y : Fin 1 → ℂ) : ‖y‖ = ‖y 0‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (y 0))]
    intro i
    rw [Fin.eq_zero i]
  · exact norm_le_pi_norm y 0

private theorem isBalancedConstantTerm_dim_one {t : ℝ≥0∞}
    (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)) :
    IsBalancedConstantTerm f := by
  rw [isBalancedConstantTerm_iff]
  intro j
  rw [Fin.eq_zero j, norm_fin_one]

private noncomputable def dimOneSlice {t : ℝ≥0∞} [Fact (1 ≤ t)]
    (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)) : ℂ → ℂ :=
  fun ζ ↦ f (coordSingleCLM 1 le_rfl t ζ) 0

private theorem isBoundedHolomorphic_dimOneSlice {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)} (hf : IsBoundedHolomorphic f) :
    IsBoundedHolomorphic (dimOneSlice f) := by
  rw [isBoundedHolomorphic_iff]
  let proj0 : (Fin 1 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  have hmaps_ball : MapsTo (coordSingleCLM 1 le_rfl t) (ball (0 : ℂ) 1) (ball 0 1) :=
    fun ζ hζ ↦ by
      rw [mem_ball_zero_iff, coordSingleCLM_apply, norm_coordSingle]
      exact mem_ball_zero_iff.mp hζ
  refine ⟨?_, ?_⟩
  · exact proj0.differentiable.comp_differentiableOn
      (hf.differentiableOn.comp (coordSingleCLM 1 le_rfl t).differentiable.differentiableOn
        hmaps_ball)
  · intro ζ hζ
    rw [mem_closedBall_zero_iff]
    exact (norm_le_pi_norm (f (coordSingleCLM 1 le_rfl t ζ)) 0).trans
      (hf.norm_le_one (hmaps_ball hζ))

private theorem norm_dimOneSlice_zero {t : ℝ≥0∞} [Fact (1 ≤ t)]
    (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)) :
    ‖f 0‖ = ‖dimOneSlice f 0‖ := by
  rw [norm_fin_one (f 0)]
  simp only [dimOneSlice, map_zero]

private theorem norm_taylorHomogPoly_dimOneSlice {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (z : PiLp t (fun _ : Fin 1 ↦ ℂ)) (s : ℕ) :
    ‖Complex.taylorHomogPoly f s z‖ =
      ‖Complex.taylorCoeffAtZero (dimOneSlice f) s‖ * ‖z‖ ^ s := by
  let e₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) := coordSingle 1 le_rfl t 1
  have hsmul_e₁ : ∀ ζ : ℂ, ζ • e₁ = coordSingleCLM 1 le_rfl t ζ := fun ζ ↦ by
    rw [coordSingleCLM_apply]
    ext i
    rw [Fin.eq_zero i]
    simp [e₁, coordSingle_def]
  have hz_eq : z = (z 0) • e₁ := by
    ext i
    rw [Fin.eq_zero i]
    simp [e₁, coordSingle_def]
  have hz_norm : ‖z‖ = ‖z 0‖ := by
    conv_lhs => rw [hz_eq]
    rw [norm_smul, norm_coordSingle, norm_one, mul_one]
  have h1 : Complex.taylorHomogPoly f s z = (z 0) ^ s • Complex.taylorHomogPoly f s e₁ := by
    conv_lhs => rw [hz_eq]
    exact Complex.taylorHomogPoly_smul f s (z 0) e₁
  have h2 : ‖Complex.taylorHomogPoly f s z‖ = ‖z‖ ^ s * ‖Complex.taylorHomogPoly f s e₁‖ := by
    rw [h1, norm_smul, norm_pow, hz_norm]
  have h3 : ‖Complex.taylorHomogPoly f s e₁‖ = ‖Complex.taylorHomogPoly f s e₁ 0‖ :=
    norm_fin_one _
  have h4 : Complex.taylorHomogPoly f s e₁ 0 = Complex.taylorCoeffAtZero (dimOneSlice f) s := by
    rw [taylorHomogPoly_apply_coord_eq hf e₁ s 0]
    congr 1
    funext ζ
    simp only [dimOneSlice, hsmul_e₁]
  rw [h2, h3, h4, mul_comm]

private theorem bohrFunctionalN1_bohrExtremal_dim_one {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ) :=
      oneDimLift 1 le_rfl t (fun _ ↦ Complex.bohrExtremal b)
    let z : PiLp t (fun _ : Fin 1 ↦ ℂ) := coordSingle 1 le_rfl t (r : ℂ)
    bohrFunctionalN1 f z = (1 - b ^ 2) * r / (1 - r) := by
  intro f z
  have hb_abs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  have hdiff : DifferentiableOn ℂ (Complex.bohrExtremal b) (ball 0 1) :=
    (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).differentiableOn
  have hz_norm : ‖z‖ = r := by
    rw [norm_coordSingle, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hz_ball : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr1
  have hz0 : z ⟨0, Nat.zero_lt_one⟩ = (r : ℂ) := coordSingle_apply_zero 1 le_rfl t (r : ℂ)
  have hf0_norm : ‖f 0‖ = b := by
    have h0 : f 0 = fun _ : Fin 1 ↦ (b : ℂ) := by
      ext i
      simp [f, oneDimLift_apply, Complex.bohrExtremal_apply]
    rw [h0, norm_const_pi le_rfl, Complex.norm_real, Real.norm_of_nonneg hb0]
  have hterm : ∀ s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ =
      ((1 - b ^ 2) * r) * (b * r) ^ s := fun s ↦ by
    have hvec : Complex.taylorHomogPoly f (s + 1) z =
        fun _ : Fin 1 ↦ Complex.taylorCoeffAtZero (Complex.bohrExtremal b) (s + 1) *
          (r : ℂ) ^ (s + 1) := by
      ext j
      rw [taylorHomogPoly_oneDimLift 1 le_rfl t (fun _ ↦ hdiff) z hz_ball (s + 1) j, hz0]
    rw [hvec, norm_const_pi le_rfl, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0, Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨hb0, hb1⟩,
      pow_succ, mul_pow]
    ring
  have hbr_lt : b * r < 1 := by nlinarith
  have hsum1 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖) =
      (1 - b ^ 2) * r / (1 - b * r) := by
    rw [show (fun s : ℕ ↦ ‖Complex.taylorHomogPoly f (s + 1) z‖) =
        fun s : ℕ ↦ ((1 - b ^ 2) * r) * (b * r) ^ s from funext hterm,
      tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hb0 hr0) hbr_lt, div_eq_mul_inv]
  have hsum2 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2) =
      (1 - b ^ 2) ^ 2 * r ^ 2 / (1 - (b * r) ^ 2) := by
    have hterm2 : (fun s : ℕ ↦ ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2) =
        fun s : ℕ ↦ ((1 - b ^ 2) ^ 2 * r ^ 2) * ((b * r) ^ 2) ^ s := funext fun s ↦ by
      rw [hterm s, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2]
    have hbr2_lt : (b * r) ^ 2 < 1 := pow_lt_one₀ (mul_nonneg hb0 hr0) hbr_lt two_ne_zero
    rw [hterm2, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hbr2_lt, div_eq_mul_inv]
  rw [bohrFunctionalN1_def, hz_norm, hf0_norm, hsum1, hsum2,
    show 1 - (b * r) ^ 2 = (1 - b * r) * (1 + b * r) by ring]
  have h1r : 1 - r ≠ 0 := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  have h1br : 1 - b * r ≠ 0 := by nlinarith
  have h1brp : 1 + b * r ≠ 0 := by positivity
  field_simp [h1r, h1b, h1br, h1brp]
  ring

private noncomputable def seqOneSubInv (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

private theorem seqOneSubInv_mem_Ioo (k : ℕ) : seqOneSubInv k ∈ Ioo (0 : ℝ) 1 := by
  have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  constructor <;> dsimp only [seqOneSubInv]
  · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    linarith
  · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith

private theorem tendsto_seqOneSubInv : Tendsto seqOneSubInv atTop (nhds 1) := by
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply]
        push_cast
        ring_nf
  have h : Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
  exact h

private theorem tendsto_seqOneSubInv_nhdsWithin :
    Tendsto seqOneSubInv atTop (nhdsWithin 1 ({1}ᶜ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_seqOneSubInv
    (Eventually.of_forall fun k ↦ (seqOneSubInv_mem_Ioo k).2.ne)

private theorem tendsto_seqOneSubInv_pow_slope (p : ℝ) :
    Tendsto (fun k : ℕ ↦ ((seqOneSubInv k) ^ p - 1) / (1 - seqOneSubInv k)) atTop (nhds (-p)) := by
  have hderiv : HasDerivAt (fun b : ℝ ↦ b ^ p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (p := p) (Or.inl zero_lt_one.ne')
  have hs := ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp tendsto_seqOneSubInv_nhdsWithin).neg
  refine hs.congr fun k ↦ ?_
  simp only [Function.comp_apply, slope_def_field, Real.one_rpow]
  have hne : 1 - seqOneSubInv k ≠ 0 := sub_ne_zero.mpr (seqOneSubInv_mem_Ioo k).2.ne'
  have hne' : seqOneSubInv k - 1 ≠ 0 := sub_ne_zero.mpr (seqOneSubInv_mem_Ioo k).2.ne
  field_simp [hne, hne']
  ring

private noncomputable def extremalWitnessDimOne (t : ℝ≥0∞) (b : ℝ) :
    PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ) :=
  oneDimLift 1 le_rfl t (fun _ ↦ Complex.bohrExtremal b)

private theorem isBoundedHolomorphic_extremalWitnessDimOne {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    IsBoundedHolomorphic (extremalWitnessDimOne t b) :=
  isBoundedHolomorphic_oneDimLift 1 le_rfl t fun _ ↦
    (Complex.isUnitDiscSelfMap_bohrExtremal
      (abs_lt.mpr ⟨by linarith [hb.1], hb.2⟩)).isBoundedByOneOnDisc

private theorem norm_extremalWitnessDimOne_zero {t : ℝ≥0∞} {b : ℝ} (hb0 : 0 ≤ b) :
    ‖extremalWitnessDimOne t b 0‖ = b := by
  have h0 : extremalWitnessDimOne t b 0 = fun _ : Fin 1 ↦ (b : ℂ) := by
    ext i
    simp [extremalWitnessDimOne, oneDimLift_apply, Complex.bohrExtremal_apply]
  rw [h0, norm_const_pi le_rfl, Complex.norm_real, Real.norm_of_nonneg hb0]

private theorem norm_coordSingle_real_dim_one {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {r : ℝ} (hr0 : 0 ≤ r) :
    ‖coordSingle 1 le_rfl t (r : ℂ)‖ = r := by
  rw [norm_coordSingle, Complex.norm_real, Real.norm_of_nonneg hr0]

end DimOneHelpers

section Theorem22DimOne

/-- The characteristic function `thm22Eq p m₁` of Theorem 2.2 is strictly increasing on `[0, 1)`. -/
theorem thm22Eq_strictMonoOn (p : ℝ) {m₁ : ℕ} (hm₁ : 1 ≤ m₁) :
    StrictMonoOn (thm22Eq p m₁) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [thm22Eq_def, thm22Eq_def]
  have h1 : r₁ / (1 - r₁) < r₂ / (1 - r₂) := by
    simpa using strictMonoOn_pow_div_one_sub_pow (a := 1) (b := 1) le_rfl le_rfl hr₁ hr₂ hlt
  have h2 : r₁ ^ m₁ / (1 - r₁ ^ m₁) < r₂ ^ m₁ / (1 - r₂ ^ m₁) :=
    strictMonoOn_pow_div_one_sub_pow hm₁ hm₁ hr₁ hr₂ hlt
  linarith

/-- Existence and uniqueness of the root `R₂ ∈ (0, 1)` of `thm22Eq` in Theorem 2.2. -/
theorem existsUnique_root_thm22Eq {p : ℝ} (hp0 : 0 < p) {m₁ : ℕ} (hm₁ : 1 ≤ m₁) :
    ∃! r ∈ Ioo (0 : ℝ) 1, thm22Eq p m₁ r = 0 := by
  have hzero : thm22Eq p m₁ 0 = -p / 2 := by
    rw [thm22Eq_def, zero_pow (Nat.one_le_iff_ne_zero.mp hm₁)]
    ring
  let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor <;> dsimp only [u]
    · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have htop : Tendsto (fun k : ℕ ↦ (u k) ^ 1 / (1 - (u k) ^ 1)) atTop atTop :=
    tendsto_pow_div_one_sub_pow_seq (a := 1) (b := 1) le_rfl
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop (p / 2)).exists
  let r₀ : ℝ := u k
  have hr₀ : r₀ ∈ Ioo (0 : ℝ) 1 := hu_mem k
  have hthm_r₀ : 0 ≤ thm22Eq p m₁ r₀ := by
    rw [thm22Eq_def]
    have h1 : p / 2 ≤ r₀ / (1 - r₀) := by simpa [r₀] using hk
    have h2 : 0 ≤ r₀ ^ m₁ / (1 - r₀ ^ m₁) := by
      have hden : 0 < 1 - r₀ ^ m₁ :=
        sub_pos.mpr (pow_lt_one₀ hr₀.1.le hr₀.2 (Nat.one_le_iff_ne_zero.mp hm₁))
      exact div_nonneg (pow_nonneg hr₀.1.le m₁) hden.le
    linarith
  have hcont : ContinuousOn (thm22Eq p m₁) (Icc 0 r₀) := by
    have heq : EqOn (thm22Eq p m₁) (fun r ↦ r / (1 - r) + r ^ m₁ / (1 - r ^ m₁) - p / 2)
        (Icc 0 r₀) := fun r _ ↦ thm22Eq_def ..
    refine ContinuousOn.congr ?_ heq
    have h1_ne : ∀ r ∈ Icc 0 r₀, 1 - r ≠ 0 := fun r hr ↦ by
      linarith [hr.2.trans_lt hr₀.2]
    have hm_ne : ∀ r ∈ Icc 0 r₀, 1 - r ^ m₁ ≠ 0 := fun r hr ↦
      (sub_pos.mpr (pow_lt_one₀ hr.1 (hr.2.trans_lt hr₀.2)
        (Nat.one_le_iff_ne_zero.mp hm₁))).ne'
    have hc1 : ContinuousOn (fun r : ℝ ↦ r / (1 - r)) (Icc 0 r₀) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) h1_ne
    have hc2 : ContinuousOn (fun r : ℝ ↦ r ^ m₁ / (1 - r ^ m₁)) (Icc 0 r₀) :=
      (continuousOn_pow m₁).div (continuousOn_const.sub (continuousOn_pow m₁)) hm_ne
    exact (hc1.add hc2).sub continuousOn_const
  have h0_mem : (0 : ℝ) ∈ Icc (thm22Eq p m₁ 0) (thm22Eq p m₁ r₀) :=
    ⟨by linarith, hthm_r₀⟩
  obtain ⟨R₂, hR₂_icc, hR₂_eq⟩ := intermediate_value_Icc hr₀.1.le hcont h0_mem
  have hR₂_pos : 0 < R₂ :=
    lt_of_le_of_ne hR₂_icc.1 (fun h0 ↦ by rw [← h0, hzero] at hR₂_eq; linarith)
  have hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1 := ⟨hR₂_pos, hR₂_icc.2.trans_lt hr₀.2⟩
  refine ⟨R₂, ⟨hR₂_mem, hR₂_eq⟩, ?_⟩
  intro r ⟨hr_mem, hr_eq⟩
  have hmono := thm22Eq_strictMonoOn p hm₁
  rcases lt_trichotomy r R₂ with hlt | heq | hgt
  · exfalso
    have := hmono ⟨hr_mem.1.le, hr_mem.2⟩ ⟨hR₂_mem.1.le, hR₂_mem.2⟩ hlt
    linarith
  · exact heq
  · exfalso
    have := hmono ⟨hR₂_mem.1.le, hR₂_mem.2⟩ ⟨hr_mem.1.le, hr_mem.2⟩ hgt
    linarith

/-- For `r ∈ [0, R₂]`, the characteristic function `thm22Eq` is nonpositive. -/
theorem thm22Eq_nonpos_of_le_root {p : ℝ} {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    {R₂ : ℝ} (hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1) (hR₂ : thm22Eq p m₁ R₂ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R₂) :
    thm22Eq p m₁ r ≤ 0 := by
  have hmono := thm22Eq_strictMonoOn p hm₁
  rw [← hR₂]
  exact hmono.monotoneOn ⟨hr0, hr.trans_lt hR₂_mem.2⟩ ⟨hR₂_mem.1.le, hR₂_mem.2⟩ hr

/-- For `r ∈ (R₂, 1)`, the characteristic function `thm22Eq` is strictly positive. -/
theorem thm22Eq_pos_of_root_lt {p : ℝ} {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    {R₂ : ℝ} (hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1) (hR₂ : thm22Eq p m₁ R₂ = 0)
    {r : ℝ} (hr1 : R₂ < r) (hr2 : r < 1) :
    0 < thm22Eq p m₁ r := by
  have hmono := thm22Eq_strictMonoOn p hm₁
  rw [← hR₂]
  exact hmono ⟨hR₂_mem.1.le, hR₂_mem.2⟩ ⟨(hR₂_mem.1.trans hr1).le, hr2⟩ hr1

/-- One-dimensional (`n = 1`) specialization of **Theorem 2.2** (`Thm-1.2`, lines 560–570):
for `f ∈ ℋ(B_{ℓ_t^1}, D̄^1)`, a Schwarz mapping `v₁` of order `m₁ ≥ 1`, `p ∈ (0, 2]`, and
`‖z‖ ≤ R₂`, we have `‖f 0‖ ^ p + 𝒩_f^1(‖z‖) + ‖f (v₁ z) - f 0‖ ≤ 1`. -/
theorem theorem_2_2_dim_one {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)}
    (hf : IsBoundedHolomorphic f)
    {v₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) → PiLp t (fun _ : Fin 1 ↦ ℂ)}
    {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    (hv₁ : Complex.IsBanachSchwarzMap v₁) (hord₁ : Complex.HasZeroOrderAt v₁ m₁)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    {R₂ : ℝ} (hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1) (hR₂ : thm22Eq p m₁ R₂ = 0)
    {z : PiLp t (fun _ : Fin 1 ↦ ℂ)} (hz : ‖z‖ ≤ R₂) :
    ‖f 0‖ ^ p + bohrFunctionalN1 f z + ‖f (v₁ z) - f 0‖ ≤ 1 := by
  set r : ℝ := ‖z‖
  set b : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz.trans_lt hR₂_mem.2
  have hz_ball : z ∈ ball 0 1 := mem_ball_zero_iff.mpr hr1
  have hb0 : 0 ≤ b := norm_nonneg (f 0)
  have hb1 : b ≤ 1 := hf.norm_zero_le_one
  have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hN1 : bohrFunctionalN1 f z ≤ (1 - b ^ 2) * (r / (1 - r)) := by
    have h := lemma_3_1_dim_one_repaired hf le_rfl hz_ball
    rw [bohrFunctionalMN_one] at h
    simpa only [pow_one, mul_div_assoc] using h
  have hdiff : ‖f (v₁ z) - f 0‖ ≤ (1 - b ^ 2) * (r ^ m₁ / (1 - r ^ m₁)) := by
    have h := norm_comp_sub_zero_le hf (isBalancedConstantTerm_dim_one f) hm₁ hv₁ hord₁ hz_ball
    simpa only [mul_div_assoc] using h
  have hthm := thm22Eq_nonpos_of_le_root hm₁ hR₂_mem hR₂ hr0 hz
  rw [thm22Eq_def] at hthm
  have hcomb : r / (1 - r) + r ^ m₁ / (1 - r ^ m₁) ≤ p / 2 := by linarith
  have htail : bohrFunctionalN1 f z + ‖f (v₁ z) - f 0‖ ≤ (1 - b ^ 2) * (p / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb h1b2
    linarith
  have hbp : b ^ p ≤ 1 - (p / 2) * (1 - b ^ 2) := by
    have hpow : (b ^ 2) ^ (p / 2) = b ^ p := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0]
      ring_nf
    rw [← hpow]
    exact rpow_le_one_sub_mul (by linarith) (by linarith) (sq_nonneg b)
  linarith

/-- Sharpness of the one-dimensional **Theorem 2.2**: for every `1 ≤ t ≤ ∞`, `m₁ ≥ 1`, `p > 0`,
and `r ∈ (R₂, 1)`, the radius `R₂` cannot be improved. -/
theorem theorem_2_2_dim_one_sharp {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {m₁ : ℕ} (hm₁ : 1 ≤ m₁) {p : ℝ} (_hp0 : 0 < p)
    {R₂ : ℝ} (hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1) (hR₂ : thm22Eq p m₁ R₂ = 0)
    {r : ℝ} (hr1 : R₂ < r) (hr2 : r < 1) :
    ∃ (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ))
      (v₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) → PiLp t (fun _ : Fin 1 ↦ ℂ))
      (z : PiLp t (fun _ : Fin 1 ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      Complex.IsBanachSchwarzMap v₁ ∧ Complex.HasZeroOrderAt v₁ m₁ ∧
      ‖z‖ = r ∧
      1 < ‖f 0‖ ^ p + bohrFunctionalN1 f z + ‖f (v₁ z) - f 0‖ := by
  have hr0 : 0 < r := hR₂_mem.1.trans hr1
  have hthm_pos : 0 < thm22Eq p m₁ r := thm22Eq_pos_of_root_lt hm₁ hR₂_mem hR₂ hr1 hr2
  let u : ℕ → ℝ := seqOneSubInv
  have hu_mem := seqOneSubInv_mem_Ioo
  have hu1 : Tendsto u atTop (nhds 1) := tendsto_seqOneSubInv
  have hpow_slope := tendsto_seqOneSubInv_pow_slope p
  have ht1 : Tendsto (fun k : ℕ ↦ (1 + u k) * r / (1 - r)) atTop (nhds (2 * r / (1 - r))) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hu1).mul
      (tendsto_const_nhds (x := r))).div_const (1 - r)
    convert h1 using 2
    ring
  have ht2 : Tendsto (fun k : ℕ ↦ (1 + u k) * r ^ m₁ / (1 - u k * r ^ m₁)) atTop
      (nhds (2 * r ^ m₁ / (1 - r ^ m₁))) := by
    have hden : 1 - 1 * r ^ m₁ ≠ 0 := by
      rw [one_mul]
      exact (sub_pos.mpr (pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hm₁))).ne'
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hu1).mul
      (tendsto_const_nhds (x := r ^ m₁))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu1.mul (tendsto_const_nhds (x := r ^ m₁)))) hden
    convert h1 using 2
    ring
  have htot : Tendsto (fun k : ℕ ↦
      ((u k) ^ p - 1) / (1 - u k) + (1 + u k) * r / (1 - r) +
        (1 + u k) * r ^ m₁ / (1 - u k * r ^ m₁)) atTop
      (nhds (2 * thm22Eq p m₁ r)) := by
    have hsum := (hpow_slope.add ht1).add ht2
    convert hsum using 2
    rw [thm22Eq_def]
    ring
  have hpos2 : 0 < 2 * thm22Eq p m₁ r := by linarith
  obtain ⟨k, hk_pos⟩ := (htot.eventually (Ioi_mem_nhds hpos2)).exists
  set b : ℝ := u k
  have hb : b ∈ Ioo (0 : ℝ) 1 := hu_mem k
  let f := extremalWitnessDimOne t b
  let v₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) → PiLp t (fun _ : Fin 1 ↦ ℂ) :=
    coordPowSchwarz 1 le_rfl t m₁ 1
  let z : PiLp t (fun _ : Fin 1 ↦ ℂ) := coordSingle 1 le_rfl t (r : ℂ)
  have hz_norm : ‖z‖ = r := norm_coordSingle_real_dim_one hr0.le
  have hf_holo : IsBoundedHolomorphic f := isBoundedHolomorphic_extremalWitnessDimOne hb
  have hf0_norm : ‖f 0‖ = b := norm_extremalWitnessDimOne_zero hb.1.le
  have hN1_eq : bohrFunctionalN1 f z = (1 - b ^ 2) * r / (1 - r) :=
    bohrFunctionalN1_bohrExtremal_dim_one hb.1.le hb.2 hr0.le hr2
  have hv₁_norm : ‖f (v₁ z) - f 0‖ = (1 - b ^ 2) * r ^ m₁ / (1 - b * r ^ m₁) := by
    have hden_pos : 0 < 1 - b * r ^ m₁ := by
      have : r ^ m₁ < 1 := pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hm₁)
      nlinarith [hb.1, hb.2]
    have hden_c : (1 : ℂ) - (b : ℂ) * (r : ℂ) ^ m₁ ≠ 0 := by
      have : ((1 - b * r ^ m₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      simpa using this
    have hval : f (v₁ z) - f 0 =
        fun _ : Fin 1 ↦ -(((1 - b ^ 2) * r ^ m₁ / (1 - b * r ^ m₁) : ℝ) : ℂ) := by
      ext j
      simp only [Pi.sub_apply, f, extremalWitnessDimOne, v₁, z, oneDimLift_apply,
        coordPowSchwarz_def, coordSingle_apply_zero, Complex.bohrExtremal_apply, one_mul,
        PiLp.zero_apply]
      push_cast
      field_simp [hden_c]
      ring
    have hnum_nn : 0 ≤ (1 - b ^ 2) * r ^ m₁ :=
      mul_nonneg (by nlinarith [hb.1, hb.2]) (pow_nonneg hr0.le m₁)
    rw [hval, norm_const_pi le_rfl, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  refine ⟨f, v₁, z, hf_holo, isBalancedConstantTerm_dim_one f,
    isBanachSchwarzMap_coordPowSchwarz 1 le_rfl t hm₁ norm_one,
    hasZeroOrderAt_coordPowSchwarz 1 le_rfl t hm₁ norm_one,
    hz_norm, ?_⟩
  rw [hf0_norm, hN1_eq, hv₁_norm]
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have hmul_pos := mul_pos h1b_pos hk_pos
  have hid : (1 - b) * ((b ^ p - 1) / (1 - b) + (1 + b) * r / (1 - r) +
      (1 + b) * r ^ m₁ / (1 - b * r ^ m₁)) =
      b ^ p + (1 - b ^ 2) * r / (1 - r) + (1 - b ^ 2) * r ^ m₁ / (1 - b * r ^ m₁) - 1 := by
    field_simp [h1b_pos.ne']
    ring
  linarith

end Theorem22DimOne

section Theorem23AndCorollary22DimOne

private theorem thm23CoeffC_bddAbove (k : ℕ) :
    BddAbove ((fun u : ℝ ↦ u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * k)) '' Icc 0 1) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 : 0 ≤ u := hu.1
  have h2 : u ≤ 1 := hu.2
  have h3 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h4 : 1 - u ^ 2 ≤ 1 := by nlinarith
  have hpow : (1 - u ^ 2) ^ (2 * k) ≤ 1 := pow_le_one₀ h3 h4
  have hsq : (1 + u) ^ 2 ≤ 4 := by nlinarith
  calc u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * k)
      ≤ u * (1 + u) ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 1 * 4 * 1 := by nlinarith
    _ = 4 := by ring

/-- One-dimensional (`n = 1`) specialization of **Theorem 2.3** (`Thm-2.1`, lines 581–597):
for `f ∈ ℋ(B_{ℓ_t^1}, D̄^1)`, `p ∈ (0, 1]`, and polynomial coefficients `d` satisfying
`SatisfiesThm23CoeffCond p N d`, we have
`‖f 0‖ ^ p + 𝒩_f^1(‖z‖) + W_N(S_z) ≤ 1` for `‖z‖ ≤ p / (2 + p)`. -/
theorem theorem_2_3_dim_one {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)}
    (hf : IsBoundedHolomorphic f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {N : ℕ} {d : Fin N → ℝ} (hd : SatisfiesThm23CoeffCond p N d)
    {z : PiLp t (fun _ : Fin 1 ↦ ℂ)} (hz : ‖z‖ ≤ p / (2 + p)) :
    ‖f 0‖ ^ p + bohrFunctionalN1 f z + weightPolyW N d (areaFunctionalS f z) ≤ 1 := by
  obtain ⟨hd_nn, hd_sum⟩ := (satisfiesThm23CoeffCond_def p N d).mp hd
  set r : ℝ := ‖z‖
  set b : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hp2_pos : 0 < 2 + p := by linarith
  have hR₃_lt : p / (2 + p) < 1 := by
    rw [div_lt_one hp2_pos]
    linarith
  have hr1 : r < 1 := hz.trans_lt hR₃_lt
  have hz_ball : z ∈ ball 0 1 := mem_ball_zero_iff.mpr hr1
  have hb0 : 0 ≤ b := norm_nonneg (f 0)
  have hb1 : b ≤ 1 := hf.norm_zero_le_one
  have hN1 : bohrFunctionalN1 f z ≤ (1 - b ^ 2) * (p / 2) := by
    have h1 := lemma_3_1_dim_one_repaired hf le_rfl hz_ball
    rw [bohrFunctionalMN_one] at h1
    have h2 : r / (1 - r) ≤ p / 2 := by
      have hden1 : 0 < 1 - r := sub_pos.mpr hr1
      rw [div_le_div_iff₀ hden1 (by norm_num : (0 : ℝ) < 2)]
      have hmul := (le_div_iff₀ hp2_pos).mp hz
      linarith
    have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
    have h1' : bohrFunctionalN1 f z ≤ (1 - b ^ 2) * (r / (1 - r)) := by
      simpa only [pow_one, mul_div_assoc] using h1
    exact h1'.trans (mul_le_mul_of_nonneg_left h2 h1b2)
  have hS_nn : 0 ≤ areaFunctionalS f z := by
    rw [areaFunctionalS_def]
    exact tsum_nonneg fun s ↦ by positivity
  have hS_le : areaFunctionalS f z ≤ ((1 - b ^ 2) * thm23M p) ^ 2 := by
    have hg := isBoundedHolomorphic_dimOneSlice hf
    have hg0 : b = ‖dimOneSlice f 0‖ := norm_dimOneSlice_zero f
    have hS_eq : areaFunctionalS f z = Complex.discSubdiskArea (dimOneSlice f) r / Real.pi := by
      rw [areaFunctionalS_def, Complex.discSubdiskArea_div_pi_eq_tsum_succ hg.differentiableOn hr0
        hr1]
      refine tsum_congr fun s ↦ ?_
      rw [norm_taylorHomogPoly_dimOneSlice hf.differentiableOn z (s + 1), mul_pow, ← pow_mul,
        mul_comm (s + 1) 2]
      push_cast
      ring
    have hS_disc : areaFunctionalS f z ≤ (1 - b ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 := by
      rw [hS_eq, hg0]
      exact (Complex.isBoundedByOneOnDisc_iff.mpr
        (isBoundedHolomorphic_iff.mp hg)).discSubdiskArea_div_pi_le hr0 hr1
    have hr_ratio : r / (1 - r ^ 2) ≤ thm23M p := by
      have hR₃_nonneg : 0 ≤ p / (2 + p) := div_nonneg hp0.le hp2_pos.le
      have hmono := strictMonoOn_pow_div_one_sub_pow (a := 1) (b := 2) le_rfl (by decide)
      have hstep : r ^ 1 / (1 - r ^ 2) ≤ (p / (2 + p)) ^ 1 / (1 - (p / (2 + p)) ^ 2) :=
        hmono.monotoneOn ⟨hr0, hr1⟩ ⟨hR₃_nonneg, hR₃_lt⟩ hz
      have hM_eq : (p / (2 + p)) ^ 1 / (1 - (p / (2 + p)) ^ 2) = thm23M p := by
        rw [thm23M_def, pow_one]
        have hden1 : 1 - (p / (2 + p)) ^ 2 = (4 * p + 4) / (2 + p) ^ 2 := by
          field_simp [hp2_pos.ne']
          ring
        have h4p : 4 * p + 4 ≠ 0 := by linarith
        rw [hden1, div_div_eq_mul_div]
        field_simp [hp2_pos.ne', h4p]
      simpa only [pow_one] using hstep.trans_eq hM_eq
    have hM_nn : 0 ≤ thm23M p := by
      rw [thm23M_def]
      positivity
    have hsq : r ^ 2 / (1 - r ^ 2) ^ 2 ≤ (thm23M p) ^ 2 := by
      rw [← div_pow]
      have hden_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
      exact pow_le_pow_left₀ (div_nonneg hr0 hden_pos.le) hr_ratio 2
    have h1b2_sq : 0 ≤ (1 - b ^ 2) ^ 2 := sq_nonneg _
    calc areaFunctionalS f z
        ≤ (1 - b ^ 2) ^ 2 * (r ^ 2 / (1 - r ^ 2) ^ 2) := by
          simpa only [mul_div_assoc] using hS_disc
      _ ≤ (1 - b ^ 2) ^ 2 * (thm23M p) ^ 2 := mul_le_mul_of_nonneg_left hsq h1b2_sq
      _ = ((1 - b ^ 2) * thm23M p) ^ 2 := by ring
  have hW_le : weightPolyW N d (areaFunctionalS f z) ≤
      ∑ i : Fin N, d i * ((1 - b ^ 2) ^ 2 * (thm23M p) ^ 2) ^ (i.val + 1) := by
    rw [weightPolyW_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow := pow_le_pow_left₀ hS_nn (by simpa only [mul_pow] using hS_le) (i.val + 1)
    exact mul_le_mul_of_nonneg_left hpow (hd_nn i)
  have hbp : b ^ p ≤ 1 - p * (1 - b) := rpow_le_one_sub_mul hp0 hp1 hb0
  rcases eq_or_lt_of_le hb1 with hb_eq | hb_lt
  · have hW0 : ∑ i : Fin N, d i * ((1 - b ^ 2) ^ 2 * (thm23M p) ^ 2) ^ (i.val + 1) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hb_eq]
      simp
    have hN1_0 : bohrFunctionalN1 f z ≤ 0 := by
      rw [hb_eq] at hN1
      linarith
    have hbp_1 : b ^ p ≤ 1 := by
      rw [hb_eq, Real.one_rpow]
    linarith
  · have h1b2_pos : 0 < 1 - b ^ 2 := by nlinarith
    have hM_nn : 0 ≤ thm23M p := by
      rw [thm23M_def]
      positivity
    let φ : ℝ → ℝ := fun u ↦ p - 2 * p / (1 + u) +
      2 * ∑ i : Fin N, d i * (1 - u ^ 2) ^ (2 * i.val + 1) * (thm23M p) ^ (2 * (i.val + 1))
    have hφ_deriv : ∀ u ∈ Icc (0 : ℝ) 1, ∃ φ' : ℝ, HasDerivAt φ φ' u ∧ 0 ≤ φ' := by
      intro u hu
      have hu1_pos : 0 < 1 + u := by linarith [hu.1]
      have hterm0 : HasDerivAt (fun x : ℝ ↦ p - 2 * p / (1 + x)) (2 * p / (1 + u) ^ 2) u := by
        have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add 1
        have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * p / (1 + x))
            ((0 * (1 + u) - 2 * p * 1) / (1 + u) ^ 2) u :=
          (hasDerivAt_const u (2 * p)).div hd1 hu1_pos.ne'
        have hd3 := hd2.const_sub p
        convert hd3 using 1
        ring
      have hterm_sum : ∀ i : Fin N, HasDerivAt
          (fun x : ℝ ↦ d i * (1 - x ^ 2) ^ (2 * i.val + 1) * (thm23M p) ^ (2 * (i.val + 1)))
          (d i * (((2 * i.val + 1 : ℕ) : ℝ) * (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) *
            (thm23M p) ^ (2 * (i.val + 1))) u := fun i ↦ by
        have hsq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
          have h := (hasDerivAt_pow 2 u).const_sub 1
          convert h using 1
          ring
        have hpow := hsq.pow (2 * i.val + 1)
        convert ((hpow.const_mul (d i)).mul_const ((thm23M p) ^ (2 * (i.val + 1)))) using 1
        simp
      have hsum_deriv : HasDerivAt φ
          (2 * p / (1 + u) ^ 2 + 2 * ∑ i : Fin N,
            d i * (((2 * i.val + 1 : ℕ) : ℝ) * (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) *
              (thm23M p) ^ (2 * (i.val + 1))) u := by
        have hs := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm_sum i).const_mul 2
        convert hterm0.add hs using 1
        ext x
        simp [φ]
      refine ⟨_, hsum_deriv, ?_⟩
      have hbound : ∑ i : Fin N, -(2 * (d i * (((2 * i.val + 1 : ℕ) : ℝ) *
          (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) * (thm23M p) ^ (2 * (i.val + 1)))) ≤
          2 * p / (1 + u) ^ 2 := by
        have hle_sum : ∑ i : Fin N, -(2 * (d i * (((2 * i.val + 1 : ℕ) : ℝ) *
            (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) * (thm23M p) ^ (2 * (i.val + 1)))) ≤
            (2 / (1 + u) ^ 2) * ∑ i : Fin N, (2 * (2 * (i.val + 1) - 1) : ℝ) *
              thm23CoeffC (i.val + 1) * d i * (thm23M p) ^ (2 * (i.val + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hci : u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * i.val) ≤ thm23CoeffC (i.val + 1) := by
            rw [thm23CoeffC_def]
            have hexp : 2 * (i.val + 1) - 2 = 2 * i.val := by omega
            rw [hexp]
            exact le_csSup (thm23CoeffC_bddAbove i.val) ⟨u, hu, rfl⟩
          have hnn : 0 ≤ (2 / (1 + u) ^ 2) * (2 * (2 * (i.val : ℝ) + 1) * d i *
              (thm23M p) ^ (2 * (i.val + 1))) := by
            have hdi := hd_nn i
            positivity
          have hstep := mul_le_mul_of_nonneg_left hci hnn
          have hlhs : (2 / (1 + u) ^ 2) * (2 * (2 * (i.val : ℝ) + 1) * d i *
              (thm23M p) ^ (2 * (i.val + 1))) *
              (u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * i.val)) =
              -(2 * (d i * (((2 * i.val + 1 : ℕ) : ℝ) * (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) *
                (thm23M p) ^ (2 * (i.val + 1)))) := by
            push_cast
            field_simp [hu1_pos.ne']
          have hrhs : (2 / (1 + u) ^ 2) * (2 * (2 * (i.val : ℝ) + 1) * d i *
              (thm23M p) ^ (2 * (i.val + 1))) * thm23CoeffC (i.val + 1) =
              2 / (1 + u) ^ 2 * ((2 * (2 * (i.val + 1) - 1) : ℝ) * thm23CoeffC (i.val + 1) *
                d i * (thm23M p) ^ (2 * (i.val + 1))) := by
            ring
          linarith
        have hhd2 := mul_le_mul_of_nonneg_left hd_sum (by positivity : 0 ≤ 2 / (1 + u) ^ 2)
        have hp_eq : 2 / (1 + u) ^ 2 * p = 2 * p / (1 + u) ^ 2 := by ring
        linarith
      have hneg_sum : -∑ i : Fin N, 2 * (d i * (((2 * i.val + 1 : ℕ) : ℝ) *
          (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) * (thm23M p) ^ (2 * (i.val + 1))) =
          ∑ i : Fin N, -(2 * (d i * (((2 * i.val + 1 : ℕ) : ℝ) *
            (1 - u ^ 2) ^ (2 * i.val) * (-2 * u)) * (thm23M p) ^ (2 * (i.val + 1)))) := by
        rw [Finset.sum_neg_distrib]
      rw [Finset.mul_sum]
      linarith
    have hφ_diffOn : DifferentiableOn ℝ φ (Icc 0 1) := fun u hu ↦
      let ⟨_, hd, _⟩ := hφ_deriv u hu
      hd.differentiableAt.differentiableWithinAt
    have hφ_mono : MonotoneOn φ (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hφ_diffOn.continuousOn
        (hφ_diffOn.mono interior_subset) fun x hx ↦ ?_
      obtain ⟨_, hd, hnn⟩ := hφ_deriv x (interior_subset hx)
      rwa [hd.deriv]
    have hφ_1 : φ 1 = 0 := by
      have hsum0 : ∑ i : Fin N, d i * (1 - (1 : ℝ) ^ 2) ^ (2 * i.val + 1) *
          (thm23M p) ^ (2 * (i.val + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp
      simp only [φ, hsum0, mul_zero, add_zero]
      ring
    have hφ_b : φ b ≤ 0 := by
      have hle := hφ_mono ⟨hb0, hb_lt.le⟩ ⟨zero_le_one, le_rfl⟩ hb_lt.le
      linarith
    have hid : 1 - p * (1 - b) + (1 - b ^ 2) * (p / 2) +
        ∑ i : Fin N, d i * ((1 - b ^ 2) ^ 2 * (thm23M p) ^ 2) ^ (i.val + 1) =
        1 + ((1 - b ^ 2) / 2) * φ b := by
      have h1b_ne : 1 + b ≠ 0 := by linarith
      have hsum_eq : ∑ i : Fin N, d i * ((1 - b ^ 2) ^ 2 * (thm23M p) ^ 2) ^ (i.val + 1) =
          (1 - b ^ 2) * ∑ i : Fin N, d i * (1 - b ^ 2) ^ (2 * i.val + 1) *
            (thm23M p) ^ (2 * (i.val + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have hpow_split : (1 - b ^ 2) ^ (2 * (i.val + 1)) =
            (1 - b ^ 2) * (1 - b ^ 2) ^ (2 * i.val + 1) := by
          rw [← pow_succ']
          congr 1
        rw [hpow_split]
        ring
      rw [hsum_eq]
      dsimp only [φ]
      field_simp [h1b_ne]
      ring
    have hnonpos : ((1 - b ^ 2) / 2) * φ b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hφ_b
    linarith

/-- Sharpness of the one-dimensional **Theorem 2.3**: for every `1 ≤ t ≤ ∞`, `p > 0`,
nonnegative coefficients `d`, and `r ∈ (p / (2 + p), 1)`, the radius `p / (2 + p)` cannot be
improved. -/
theorem theorem_2_3_dim_one_sharp {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {p : ℝ} (hp0 : 0 < p)
    {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i : Fin N, 0 ≤ d i)
    {r : ℝ} (hr1 : p / (2 + p) < r) (hr2 : r < 1) :
    ∃ (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ))
      (z : PiLp t (fun _ : Fin 1 ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      ‖z‖ = r ∧
      1 < ‖f 0‖ ^ p + bohrFunctionalN1 f z + weightPolyW N d (areaFunctionalS f z) := by
  have hp2_pos : 0 < 2 + p := by linarith
  have hr0 : 0 < r := (div_nonneg hp0.le hp2_pos.le).trans_lt hr1
  have hlim_pos : 0 < 2 * r / (1 - r) - p := by
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr2
    have hmul := (div_lt_iff₀ hp2_pos).mp hr1
    rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ h1r_pos]
    linarith
  let u : ℕ → ℝ := seqOneSubInv
  have hu_mem := seqOneSubInv_mem_Ioo
  have hu1 : Tendsto u atTop (nhds 1) := tendsto_seqOneSubInv
  have hpow_slope := tendsto_seqOneSubInv_pow_slope p
  have ht1 : Tendsto (fun k : ℕ ↦ (1 + u k) * r / (1 - r)) atTop (nhds (2 * r / (1 - r))) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hu1).mul
      (tendsto_const_nhds (x := r))).div_const (1 - r)
    convert h1 using 2
    ring
  have htot : Tendsto (fun k : ℕ ↦ ((u k) ^ p - 1) / (1 - u k) + (1 + u k) * r / (1 - r)) atTop
      (nhds (2 * r / (1 - r) - p)) := by
    convert hpow_slope.add ht1 using 2
    ring
  obtain ⟨k, hk_pos⟩ := (htot.eventually (Ioi_mem_nhds hlim_pos)).exists
  set b : ℝ := u k
  have hb : b ∈ Ioo (0 : ℝ) 1 := hu_mem k
  let f := extremalWitnessDimOne t b
  let z : PiLp t (fun _ : Fin 1 ↦ ℂ) := coordSingle 1 le_rfl t (r : ℂ)
  have hz_norm : ‖z‖ = r := norm_coordSingle_real_dim_one hr0.le
  have hf_holo : IsBoundedHolomorphic f := isBoundedHolomorphic_extremalWitnessDimOne hb
  have hf0_norm : ‖f 0‖ = b := norm_extremalWitnessDimOne_zero hb.1.le
  have hN1_eq : bohrFunctionalN1 f z = (1 - b ^ 2) * r / (1 - r) :=
    bohrFunctionalN1_bohrExtremal_dim_one hb.1.le hb.2 hr0.le hr2
  have hW_nn : 0 ≤ weightPolyW N d (areaFunctionalS f z) := by
    rw [weightPolyW_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hS_nn : 0 ≤ areaFunctionalS f z := by
      rw [areaFunctionalS_def]
      exact tsum_nonneg fun s ↦ by positivity
    exact mul_nonneg (hd i) (pow_nonneg hS_nn _)
  refine ⟨f, z, hf_holo, isBalancedConstantTerm_dim_one f, hz_norm, ?_⟩
  rw [hf0_norm, hN1_eq]
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have hmul_pos := mul_pos h1b_pos hk_pos
  have hid : (1 - b) * ((b ^ p - 1) / (1 - b) + (1 + b) * r / (1 - r)) =
      b ^ p + (1 - b ^ 2) * r / (1 - r) - 1 := by
    field_simp [h1b_pos.ne']
    ring
  linarith

/-- One-dimensional (`n = 1`) specialization of **Corollary 2.2** (lines 610–615):
for `f ∈ ℋ(B_{ℓ_t^1}, D̄^1)` and `‖z‖ ≤ 1 / 3`,
`‖f 0‖ + 𝒩_f^1(‖z‖) + (8 / 9) S_z ≤ 1`. -/
theorem corollary_2_2_dim_one {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)}
    (hf : IsBoundedHolomorphic f)
    {z : PiLp t (fun _ : Fin 1 ↦ ℂ)} (hz : ‖z‖ ≤ 1 / 3) :
    ‖f 0‖ + bohrFunctionalN1 f z + (8 / 9 : ℝ) * areaFunctionalS f z ≤ 1 := by
  have hc1 : thm23CoeffC 1 = 4 := by
    rw [thm23CoeffC_def]
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      simp only [Nat.sub_self, pow_zero, mul_one]
      nlinarith [hu.1, hu.2]
    · exact le_csSup (thm23CoeffC_bddAbove 0) ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
  have hcond : SatisfiesThm23CoeffCond 1 1 (fun _ : Fin 1 ↦ (8 / 9 : ℝ)) := by
    rw [satisfiesThm23CoeffCond_def]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp [hc1, thm23M_def]
    norm_num
  have hz' : ‖z‖ ≤ (1 : ℝ) / (2 + 1) := by linarith
  have h := theorem_2_3_dim_one hf zero_lt_one le_rfl hcond hz'
  simpa [weightPolyW_def] using h

/-- Sharpness of the one-dimensional **Corollary 2.2**: the radius `1 / 3` cannot be improved. -/
theorem corollary_2_2_dim_one_sharp {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {r : ℝ} (hr1 : 1 / 3 < r) (hr2 : r < 1) :
    ∃ (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ))
      (z : PiLp t (fun _ : Fin 1 ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      ‖z‖ = r ∧
      1 < ‖f 0‖ + bohrFunctionalN1 f z + (8 / 9 : ℝ) * areaFunctionalS f z := by
  have hr1' : (1 : ℝ) / (2 + 1) < r := by linarith
  have h := theorem_2_3_dim_one_sharp (t := t) zero_lt_one
    (N := 1) (d := fun _ ↦ (8 / 9 : ℝ)) (fun _ ↦ by norm_num) hr1' hr2
  simpa [weightPolyW_def] using h

end Theorem23AndCorollary22DimOne

section Theorem24DimOne

private theorem thm24Eq_eq_neg_xiEq {p : ℝ} {m₁ N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    thm24Eq p m₁ N r = -xiEq p (N - 1) 1 m₁ 1 1 0 r := by
  rw [thm24Eq_def, xiEq_def]
  have hexp : 1 + (N - 1) = N := by omega
  rw [hexp, pow_one]
  ring

/-- The characteristic function `thm24Eq p m₁ N` of Theorem 2.4 is strictly decreasing on
`[0, 1)`. -/
theorem thm24Eq_strictAntiOn {p : ℝ} (hp0 : 0 < p) {m₁ N : ℕ} (hm₁ : 1 ≤ m₁) (hN : 1 ≤ N) :
    StrictAntiOn (thm24Eq p m₁ N) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [thm24Eq_eq_neg_xiEq hN, thm24Eq_eq_neg_xiEq hN]
  have hmono := xiEq_strictMonoOn hp0 (N - 1) le_rfl hm₁ le_rfl zero_le_one le_rfl
    (by norm_num : (0 : ℝ) < 1 + 0)
  linarith [hmono hr₁ hr₂ hlt]

/-- Existence and uniqueness of the root `R^p_{m₁, N} ∈ (0, 1)` of `thm24Eq` in Theorem 2.4. -/
theorem existsUnique_root_thm24Eq {p : ℝ} (hp0 : 0 < p) {m₁ N : ℕ} (hm₁ : 1 ≤ m₁) (hN : 1 ≤ N) :
    ∃! r ∈ Ioo (0 : ℝ) 1, thm24Eq p m₁ N r = 0 := by
  convert existsUnique_root_xiEq hp0 (N - 1) le_rfl hm₁ le_rfl zero_le_one le_rfl
    (by norm_num : (0 : ℝ) < 1 + 0) using 3 with r
  simp [thm24Eq_eq_neg_xiEq hN]

/-- For `r ∈ [0, R]`, the characteristic function `thm24Eq` is nonnegative. -/
theorem thm24Eq_nonneg_of_le_root {p : ℝ} (hp0 : 0 < p) {m₁ N : ℕ} (hm₁ : 1 ≤ m₁) (hN : 1 ≤ N)
    {R : ℝ} (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hR : thm24Eq p m₁ N R = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R) :
    0 ≤ thm24Eq p m₁ N r := by
  rw [thm24Eq_eq_neg_xiEq hN] at hR ⊢
  have hle := xiEq_nonpos_of_le_root hp0 (N - 1) le_rfl hm₁ le_rfl zero_le_one le_rfl
    (by norm_num : (0 : ℝ) < 1 + 0) hR_mem (by linarith) hr0 hr
  linarith

/-- For `r ∈ (R, 1)`, the characteristic function `thm24Eq` is strictly negative. -/
theorem thm24Eq_neg_of_root_lt {p : ℝ} (hp0 : 0 < p) {m₁ N : ℕ} (hm₁ : 1 ≤ m₁) (hN : 1 ≤ N)
    {R : ℝ} (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hR : thm24Eq p m₁ N R = 0)
    {r : ℝ} (hr1 : R < r) (hr2 : r < 1) :
    thm24Eq p m₁ N r < 0 := by
  rw [thm24Eq_eq_neg_xiEq hN] at hR ⊢
  have hpos := xiEq_pos_of_root_lt hp0 (N - 1) le_rfl hm₁ le_rfl zero_le_one le_rfl
    (by norm_num : (0 : ℝ) < 1 + 0) hR_mem (by linarith) hr1 hr2
  linarith

/-- One-dimensional (`n = 1`) specialization of **Theorem 2.4** (`Thm-1.4`, lines 618–628):
for `f ∈ ℋ(B_{ℓ_t^1}, D̄^1)`, a Schwarz mapping `v₁` of order `m₁ ≥ 1`, `N ≥ 1`, `p ∈ (0, 2]`, and
`‖z‖ ≤ R`, we have `‖f (v₁ z)‖ ^ p + ℳ_f^N(‖z‖) ≤ 1`. -/
theorem theorem_2_4_dim_one {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)}
    (hf : IsBoundedHolomorphic f)
    {v₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) → PiLp t (fun _ : Fin 1 ↦ ℂ)}
    {m₁ N : ℕ} (hm₁ : 1 ≤ m₁) (hN : 1 ≤ N)
    (hv₁ : Complex.IsBanachSchwarzMap v₁) (hord₁ : Complex.HasZeroOrderAt v₁ m₁)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    {R : ℝ} (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hR : thm24Eq p m₁ N R = 0)
    {z : PiLp t (fun _ : Fin 1 ↦ ℂ)} (hz : ‖z‖ ≤ R) :
    ‖f (v₁ z)‖ ^ p + bohrFunctionalMN f N z ≤ 1 := by
  set r : ℝ := ‖z‖
  set b : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz.trans_lt hR_mem.2
  have hz_ball : z ∈ ball 0 1 := mem_ball_zero_iff.mpr hr1
  have hb0 : 0 ≤ b := norm_nonneg (f 0)
  have hb1 : b ≤ 1 := hf.norm_zero_le_one
  have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hv₁z : v₁ z ∈ ball 0 1 := hv₁.mapsTo hz_ball
  have hterm1 : ‖f (v₁ z)‖ ^ p ≤ ((b + r ^ m₁) / (1 + b * r ^ m₁)) ^ p := by
    have h1a : ‖f (v₁ z)‖ ≤ (b + ‖v₁ z‖) / (1 + b * ‖v₁ z‖) := lemma_A hf hv₁z
    have h1b : ‖v₁ z‖ ≤ r ^ m₁ := schwarz_order_bound hv₁ hord₁ hz_ball
    have h1c : (b + ‖v₁ z‖) / (1 + b * ‖v₁ z‖) ≤ (b + r ^ m₁) / (1 + b * r ^ m₁) :=
      Complex.add_div_one_add_mul_le_of_le_right hb0 hb1 (norm_nonneg _) h1b
    exact Real.rpow_le_rpow (norm_nonneg _) (h1a.trans h1c) hp0.le
  have hterm2 : bohrFunctionalMN f N z ≤ (1 - b ^ 2) * (r ^ N / (1 - r)) := by
    have h := lemma_3_1_dim_one_repaired hf hN hz_ball
    simpa only [mul_div_assoc] using h
  have hthm := thm24Eq_nonneg_of_le_root hp0 hm₁ hN hR_mem hR hr0 hz
  rw [thm24Eq_def, mul_div_assoc 2 (r ^ N)] at hthm
  have hcomb : r ^ N / (1 - r) ≤ (p / 2) * ((1 - r ^ m₁) / (1 + r ^ m₁)) := by linarith
  have htail : bohrFunctionalMN f N z ≤
      (1 - b ^ 2) * (p / 2) * ((1 - r ^ m₁) / (1 + r ^ m₁)) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb h1b2
    linarith
  have haux := real_aux_bound hp0 hp2 hb0 hb1 (pow_nonneg hr0 m₁)
    (pow_lt_one₀ hr0 hr1 (Nat.one_le_iff_ne_zero.mp hm₁))
  linarith

/-- Sharpness of the one-dimensional **Theorem 2.4**: for every `1 ≤ t ≤ ∞`, `m₁ ≥ 1`, `N ≥ 1`,
`p > 0`, and `r ∈ (R, 1)`, the radius `R` cannot be improved. -/
theorem theorem_2_4_dim_one_sharp {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {m₁ N : ℕ} (hm₁ : 1 ≤ m₁) (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p)
    {R : ℝ} (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hR : thm24Eq p m₁ N R = 0)
    {r : ℝ} (hr1 : R < r) (hr2 : r < 1) :
    ∃ (f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ))
      (v₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) → PiLp t (fun _ : Fin 1 ↦ ℂ))
      (z : PiLp t (fun _ : Fin 1 ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      Complex.IsBanachSchwarzMap v₁ ∧ Complex.HasZeroOrderAt v₁ m₁ ∧
      ‖z‖ = r ∧
      1 < ‖f (v₁ z)‖ ^ p + bohrFunctionalMN f N z := by
  have hr0 : 0 < r := hR_mem.1.trans hr1
  have hthm_neg : thm24Eq p m₁ N r < 0 := thm24Eq_neg_of_root_lt hp0 hm₁ hN hR_mem hR hr1 hr2
  let u : ℕ → ℝ := seqOneSubInv
  have hu_mem := seqOneSubInv_mem_Ioo
  have hu1 : Tendsto u atTop (nhds 1) := tendsto_seqOneSubInv
  have hu_ne1 : Tendsto u atTop (nhdsWithin 1 ({1}ᶜ)) := tendsto_seqOneSubInv_nhdsWithin
  let g : ℝ → ℝ := fun b ↦ ((b + r ^ m₁) / (1 + b * r ^ m₁)) ^ p
  have hg_deriv : HasDerivAt g (p * ((1 - r ^ m₁) / (1 + r ^ m₁))) 1 :=
    hasDerivAt_moebius_rpow (pow_nonneg hr0.le m₁)
      (pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hm₁))
  have hg_slope : Tendsto (fun k : ℕ ↦ (g (u k) - 1) / (1 - u k)) atTop
      (nhds (-(p * ((1 - r ^ m₁) / (1 + r ^ m₁))))) := by
    have hs := ((hasDerivAt_iff_tendsto_slope.mp hg_deriv).comp hu_ne1).neg
    have hg1 : g 1 = 1 := by
      have hd : (1 : ℝ) + r ^ m₁ ≠ 0 := by positivity
      simp [g, div_self hd]
    refine hs.congr fun k ↦ ?_
    simp only [Function.comp_apply, slope_def_field, hg1]
    have hne : 1 - u k ≠ 0 := sub_ne_zero.mpr (hu_mem k).2.ne'
    have hne' : u k - 1 ≠ 0 := sub_ne_zero.mpr (hu_mem k).2.ne
    field_simp [hne, hne']
    ring
  have ht2 : Tendsto (fun k : ℕ ↦
      (1 + u k) * (u k) ^ (N - 1) * r ^ N / (1 - u k * r)) atTop
      (nhds (2 * r ^ N / (1 - r))) := by
    have hden : 1 - 1 * r ≠ 0 := by linarith
    have h1 := ((((tendsto_const_nhds (x := (1 : ℝ))).add hu1).mul (hu1.pow (N - 1))).mul
      (tendsto_const_nhds (x := r ^ N))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu1.mul (tendsto_const_nhds (x := r)))) hden
    convert h1 using 2
    simp only [one_pow, mul_one, one_mul]
    ring
  have htot : Tendsto (fun k : ℕ ↦
      (g (u k) - 1) / (1 - u k) + (1 + u k) * (u k) ^ (N - 1) * r ^ N / (1 - u k * r)) atTop
      (nhds (-thm24Eq p m₁ N r)) := by
    convert hg_slope.add ht2 using 2
    rw [thm24Eq_def]
    ring
  have hneg_pos : 0 < -thm24Eq p m₁ N r := by linarith
  obtain ⟨k, hk_pos⟩ := (htot.eventually (Ioi_mem_nhds hneg_pos)).exists
  set b : ℝ := u k
  have hb : b ∈ Ioo (0 : ℝ) 1 := hu_mem k
  have hb_abs : |b| < 1 := abs_lt.mpr ⟨by linarith [hb.1], hb.2⟩
  let f := extremalWitnessDimOne t b
  let v₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) → PiLp t (fun _ : Fin 1 ↦ ℂ) :=
    coordPowSchwarz 1 le_rfl t m₁ (-1)
  let z : PiLp t (fun _ : Fin 1 ↦ ℂ) := coordSingle 1 le_rfl t (r : ℂ)
  have hz_norm : ‖z‖ = r := norm_coordSingle_real_dim_one hr0.le
  have hz_ball : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr2
  have hz0 : z ⟨0, Nat.zero_lt_one⟩ = (r : ℂ) := coordSingle_apply_zero 1 le_rfl t (r : ℂ)
  have hf_holo : IsBoundedHolomorphic f := isBoundedHolomorphic_extremalWitnessDimOne hb
  have hv₁_norm : ‖f (v₁ z)‖ = (b + r ^ m₁) / (1 + b * r ^ m₁) := by
    have hden_pos : 0 < 1 + b * r ^ m₁ :=
      add_pos zero_lt_one (mul_pos hb.1 (pow_pos hr0 m₁))
    have hval : f (v₁ z) = fun _ : Fin 1 ↦ (((b + r ^ m₁) / (1 + b * r ^ m₁) : ℝ) : ℂ) := by
      ext j
      simp only [f, extremalWitnessDimOne, v₁, z, oneDimLift_apply, coordPowSchwarz_def,
        coordSingle_apply_zero, Complex.bohrExtremal_apply, neg_one_mul]
      push_cast
      ring
    have hnum_nn : 0 ≤ b + r ^ m₁ := add_nonneg hb.1.le (pow_nonneg hr0.le m₁)
    rw [hval, norm_const_pi le_rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  have hMN_ge : (1 - b ^ 2) * b ^ (N - 1) * r ^ N / (1 - b * r) ≤ bohrFunctionalMN f N z := by
    have hdiff : DifferentiableOn ℂ (Complex.bohrExtremal b) (ball 0 1) :=
      (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).differentiableOn
    have htsum : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + N) z‖) =
        (1 - b ^ 2) * b ^ (N - 1) * r ^ N / (1 - b * r) := by
      have hterm : ∀ s : ℕ, ‖Complex.taylorHomogPoly f (s + N) z‖ =
          ((1 - b ^ 2) * b ^ (N - 1) * r ^ N) * (b * r) ^ s := fun s ↦ by
        have hsN_pos : 1 ≤ s + N := by omega
        have hexp : s + N = (s + N - 1) + 1 := (Nat.sub_add_cancel hsN_pos).symm
        have hvec : Complex.taylorHomogPoly f (s + N) z =
            fun _ : Fin 1 ↦ Complex.taylorCoeffAtZero (Complex.bohrExtremal b) (s + N) *
              (r : ℂ) ^ (s + N) := by
          ext j
          dsimp only [f, extremalWitnessDimOne]
          rw [taylorHomogPoly_oneDimLift 1 le_rfl t (fun _ ↦ hdiff) z hz_ball (s + N) j, hz0]
        rw [hvec, norm_const_pi le_rfl, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, hexp,
          Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨hb.1.le, hb.2⟩]
        have h1 : s + N - 1 = (N - 1) + s := by omega
        have h2 : N - 1 + s + 1 = N + s := by omega
        rw [h1, h2, pow_add, pow_add (r : ℝ) N s, mul_pow]
        ring
      have hbr_lt : b * r < 1 := by nlinarith [hb.1, hb.2]
      rw [show (fun s : ℕ ↦ ‖Complex.taylorHomogPoly f (s + N) z‖) =
          fun s : ℕ ↦ ((1 - b ^ 2) * b ^ (N - 1) * r ^ N) * (b * r) ^ s from funext hterm,
        tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hb.1.le hr0.le) hbr_lt,
        div_eq_mul_inv]
    rw [bohrFunctionalMN_def, htsum]
    have h1z : 0 < 1 - ‖z‖ := by linarith [hz_norm]
    have h2_nn : 0 ≤ (if (N - 1) / 2 = 0 then (0 : ℝ) else
        ∑ s ∈ Finset.Icc 1 ((N - 1) / 2),
          ‖Complex.taylorHomogPoly f s z‖ ^ 2 * (‖z‖ ^ (N - 2 * s) / (1 - ‖z‖))) := by
      split_ifs
      · exact le_rfl
      · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (sq_nonneg _)
          (div_nonneg (pow_nonneg (norm_nonneg z) _) h1z.le)
    have h3_nn : 0 ≤ (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + (N - 1) / 2 + 1) z‖ ^ 2) :=
      mul_nonneg (add_nonneg (by positivity) (div_nonneg (norm_nonneg z) h1z.le))
        (tsum_nonneg fun s ↦ sq_nonneg _)
    linarith
  refine ⟨f, v₁, z, hf_holo, isBalancedConstantTerm_dim_one f,
    isBanachSchwarzMap_coordPowSchwarz 1 le_rfl t hm₁ (by simp),
    hasZeroOrderAt_coordPowSchwarz 1 le_rfl t hm₁ (by simp),
    hz_norm, ?_⟩
  rw [hv₁_norm]
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have hmul_pos := mul_pos h1b_pos hk_pos
  have hid : (1 - b) * ((g b - 1) / (1 - b) + (1 + b) * b ^ (N - 1) * r ^ N / (1 - b * r)) =
      ((b + r ^ m₁) / (1 + b * r ^ m₁)) ^ p +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ N / (1 - b * r) - 1 := by
    dsimp only [g]
    field_simp [h1b_pos.ne']
    ring
  linarith

end Theorem24DimOne

end Papers.arxiv_2509_03532
