module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2503_00446.EquivariantPolar

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Equivariant Calculus: Derivatives and $C^1$ Real Extension (`arXiv:2503.00446`, Lemma 4.5(2)-(3))

Formalizes Parts (2) and (3) of Lemma 4.5 (`\label{RPl2}`) on top of `EquivariantPolar.lean`:
- Continuity and boundary positivity/vanishing of `partialG D.f k l` on `nonnegSlice D.A`;
- Right-hand coordinate partial derivatives `hasDerivWithinAt_radiusMap_Ici` and interior two-sided
  derivatives `hasDerivAt_radiusMap_of_pos`;
- `(Fin n → ℤˣ)`-equivariant `C^1` diffeomorphism `signedRadiusMap D.f : realSlice D.A →
  realSlice D.B`, `C^1` regularity `contDiffOn_radiusMap` on `nonnegSlice D.A`, and manifold bridges
  `contMDiffOn_euclideanSignedMap` (`𝓡 n`) and `contMDiffOn_quadrantRadiusMap` (`𝓡c n`).

## Formalization notes

Parts (2) and (3) of Lemma 4.5 (`\label{RPl2}`) hold unconditionally for every open
`(Fin n → Circle)`-invariant `A, B ⊆ Fin n → ℂ` containing `0`, using the `Circle`-valued phase
`phaseUnit` from `EquivariantPolar.lean`; see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TorusEquivC1Diffeo

variable {n : ℕ} (D : TorusEquivC1Diffeo n)


/-- Continuity of the unified partial derivative `partialG D.f k l` on `nonnegSlice D.A`. -/
theorem continuousOn_partialG (k l : Fin n) :
    ContinuousOn (partialG D.f k l) (nonnegSlice D.A) := by
  have hph : ContinuousOn (fun R ↦ (phaseUnit D.f R k : ℂ)) (nonnegSlice D.A) :=
    continuous_subtype_val.comp_continuousOn (D.continuousOn_phaseUnit k)
  have hconj : ContinuousOn (fun R ↦ starRingEnd ℂ (phaseUnit D.f R k : ℂ)) (nonnegSlice D.A) :=
    Complex.continuous_conj.comp_continuousOn hph
  have hdf : ContinuousOn (fun R ↦ dfDu D.f k l (complexOfReal R)) (nonnegSlice D.A) :=
    (D.continuousOn_dfDu k l).comp continuous_complexOfReal.continuousOn
      fun _ h ↦ ((mem_nonnegSlice_iff _ _).mp h).2
  have heq : partialG D.f k l =
      fun R ↦ (starRingEnd ℂ (phaseUnit D.f R k : ℂ) * dfDu D.f k l (complexOfReal R)).re :=
    funext fun R ↦ partialG_def D.f k l R
  rw [heq]
  exact Complex.continuous_re.comp_continuousOn (hconj.mul hdf)

/-- Diagonal positivity on the boundary: if `R k = 0`, then
`partialG D.f k k R = ‖∂f_k/∂u_k(R)‖ > 0`. -/
theorem partialG_diag_of_zero {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) {k : Fin n}
    (hRk : R k = 0) :
    partialG D.f k k R = ‖dfDu D.f k k (complexOfReal R)‖ := by
  have hmem : complexOfReal R ∈ D.A := ((mem_nonnegSlice_iff _ _).mp hR).2
  have hne : dfDu D.f k k (complexOfReal R) ≠ 0 :=
    D.dfDu_ne_zero_of_zero hmem (by simp [hRk])
  have hnorm_pos : 0 < ‖dfDu D.f k k (complexOfReal R)‖ := norm_pos_iff.mpr hne
  have hnormC : ((‖dfDu D.f k k (complexOfReal R)‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  simp only [partialG_def, phaseUnit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hRk h),
    coe_normalizeCircle hne]
  rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
  have hsq : ((‖dfDu D.f k k (complexOfReal R)‖ : ℂ) ^ 2) /
      (‖dfDu D.f k k (complexOfReal R)‖ : ℂ) = (‖dfDu D.f k k (complexOfReal R)‖ : ℂ) := by
    rw [sq, mul_div_cancel_right₀ _ hnormC]
  rw [hsq, Complex.ofReal_re]

theorem partialG_diag_pos_of_zero {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) {k : Fin n}
    (hRk : R k = 0) : 0 < partialG D.f k k R := by
  rw [D.partialG_diag_of_zero hR hRk]
  exact norm_pos_iff.mpr
    (D.dfDu_ne_zero_of_zero ((mem_nonnegSlice_iff _ _).mp hR).2 (by simp [hRk]))

/-- Off-diagonal vanishing when `R l = 0` (`k ≠ l`): `partialG D.f k l R = 0`. -/
theorem partialG_eq_zero_of_ne_of_right_zero {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A)
    {k l : Fin n} (hkl : k ≠ l) (hRl : R l = 0) : partialG D.f k l R = 0 := by
  rw [partialG_def, D.dfDu_eq_zero_of_other_coord_zero ((mem_nonnegSlice_iff _ _).mp hR).2
    (by simp [hRl]) hkl, mul_zero, Complex.zero_re]

/-- Off-diagonal vanishing when `R k = 0` (`k ≠ l`): `partialG D.f k l R = 0`. -/
theorem partialG_eq_zero_of_ne_of_left_zero {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A)
    {k l : Fin n} (hkl : k ≠ l) (hRk : R k = 0) : partialG D.f k l R = 0 := by
  rw [partialG_def, D.dfDu_eq_zero_of_coord_zero_ne ((mem_nonnegSlice_iff _ _).mp hR).2
    (by simp [hRk]) hkl.symm, mul_zero, Complex.zero_re]

/-- Differentiability of `t ↦ g_k(Function.update R l t)` at `t = R l` when `R k ≠ 0`. -/
theorem hasDerivAt_radiusMap_of_pos_coord {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A)
    {k : Fin n} (hRk : R k ≠ 0) (l : Fin n) :
    HasDerivAt (fun t : ℝ ↦ ‖D.f (complexOfReal (Function.update R l t)) k‖)
      (partialG D.f k l R) (R l) := by
  have hmem : complexOfReal R ∈ D.A := ((mem_nonnegSlice_iff _ _).mp hR).2
  have hfk : D.f (complexOfReal R) k ≠ 0 := by
    intro h0
    exact hRk (Complex.ofReal_eq_zero.mp (by simpa using (D.apply_eq_zero_iff hmem k).mp h0))
  have hnorm : HasFDerivAt (fun w : ℂ ↦ ‖w‖)
      (‖D.f (complexOfReal R) k‖⁻¹ • innerSL ℝ (D.f (complexOfReal R) k))
      (D.f (complexOfReal (Function.update R l (R l))) k) := by
    rw [Function.update_eq_self]
    exact TauCeti.hasFDerivAt_norm_of_ne hfk
  have hpath : HasDerivAt (fun t : ℝ ↦ D.f (complexOfReal (Function.update R l t)) k)
      (dfDu D.f k l (complexOfReal R)) (R l) := by
    have hshift : (fun t : ℝ ↦ D.f (complexOfReal (Function.update R l t)) k) =
        fun t : ℝ ↦ D.f (complexOfReal R + (t - R l) • eRe l) k := by
      ext t; rw [update_eq_add_sub_smul, complexOfReal_add_smul_eRe]
    rw [hshift]
    have hcomp := HasDerivAt.scomp_of_eq (R l) (D.hasDerivAt_f_eRe hmem k l)
      ((hasDerivAt_id (R l)).sub_const (R l)) (sub_self (R l)).symm
    simpa [Function.comp_def] using hcomp
  have hcomp := hnorm.comp_hasDerivAt (R l) hpath
  convert hcomp using 1
  · rfl
  · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      partialG_def, phaseUnit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hRk),
      coe_normalizeCircle hfk]
    rw [Complex.inner, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.div_ofReal_re, mul_comm (dfDu D.f k l (complexOfReal R)), div_eq_inv_mul]

/-- Right-hand derivative of `g_k` along coordinate `l` at `R ∈ nonnegSlice D.A` (and two-sided
when `R l > 0`). -/
theorem hasDerivWithinAt_radiusMap_Ici {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) (k l : Fin n) :
    HasDerivWithinAt (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k)
      (partialG D.f k l R) (Set.Ici (0 : ℝ)) (R l) := by
  have hmem : complexOfReal R ∈ D.A := ((mem_nonnegSlice_iff _ _).mp hR).2
  by_cases hRk : R k = 0
  · by_cases hkl : k = l
    · subst hkl
      rw [hRk, D.partialG_diag_of_zero hR hRk, hasDerivWithinAt_iff_tendsto_slope,
        Ici_zero_diff_singleton]
      have hfd0 := (D.hasDerivAt_f_eRe hmem k k).tendsto_slope_zero_right
      have hfd : Tendsto (fun t : ℝ ↦ t⁻¹ • (D.f (complexOfReal R + t • eRe k) k -
          D.f (complexOfReal R) k)) (𝓝[>] (0 : ℝ)) (𝓝 (dfDu D.f k k (complexOfReal R))) := by
        simpa only [zero_add, zero_smul, add_zero] using hfd0
      refine hfd.norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hfk0 : D.f (complexOfReal R) k = 0 :=
        (D.apply_eq_zero_iff hmem k).mpr (by simp [hRk])
      have hupd0 : Function.update R k 0 = R := by rw [← hRk, Function.update_eq_self]
      simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, radiusMap_apply, hupd0]
      rw [update_eq_add_smul hRk, complexOfReal_add_smul_eRe, hfk0, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), norm_zero, sub_zero]
    · rw [D.partialG_eq_zero_of_ne_of_left_zero hR hkl hRk]
      have hcont : ContinuousAt (fun t : ℝ ↦ complexOfReal (Function.update R l t)) (R l) := by
        have h1 : (fun t : ℝ ↦ complexOfReal (Function.update R l t)) =
            fun t : ℝ ↦ complexOfReal R + (t - R l) • eRe l := by
          ext t; rw [update_eq_add_sub_smul, complexOfReal_add_smul_eRe]
        rw [h1]; fun_prop
      have hev : (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k) =ᶠ[𝓝 (R l)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hcont.preimage_mem_nhds (by simpa using D.isOpen_A.mem_nhds hmem)] with t ht
        have h0 : D.f (complexOfReal (Function.update R l t)) k = 0 :=
          D.apply_eq_zero_of_eq_zero ht (by simp [Function.update_of_ne hkl, hRk])
        simp [radiusMap_apply, h0]
      exact ((hasDerivAt_const (R l) (0 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hd :=
      (D.hasDerivAt_radiusMap_of_pos_coord hR hRk l).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    simp_rw [radiusMap_apply]
    exact hd

/-- When `0 < R l`, the full two-sided partial derivative of `radiusMap D.f` along coordinate `l`
exists and equals `partialG D.f k l R`. -/
theorem hasDerivAt_radiusMap_of_pos {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) (k l : Fin n)
    (hRl : 0 < R l) :
    HasDerivAt (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k)
      (partialG D.f k l R) (R l) :=
  (D.hasDerivWithinAt_radiusMap_Ici hR k l).hasDerivAt (Ici_mem_nhds hRl)

theorem derivWithin_radiusMap_Ici {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) (k l : Fin n) :
    derivWithin (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k) (Set.Ici (0 : ℝ)) (R l) =
      partialG D.f k l R :=
  (D.hasDerivWithinAt_radiusMap_Ici hR k l).derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) (R l) (((mem_nonnegSlice_iff _ _).mp hR).1 l))

theorem deriv_radiusMap_of_pos {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) (k l : Fin n)
    (hRl : 0 < R l) :
    deriv (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k) (R l) = partialG D.f k l R :=
  (D.hasDerivAt_radiusMap_of_pos hR k l hRl).deriv

/-! #### Part (3): `(Fin n → ℤˣ)`-equivariant `C^1` diffeomorphism `signedRadiusMap D.f` -/

theorem signedRadiusMap_eqOn_nonnegSlice :
    Set.EqOn (radiusMap D.f) (signedRadiusMap D.f) (nonnegSlice D.A) := by
  intro R hR; ext k
  have hnonneg : ∀ j, 0 ≤ R j := ((mem_nonnegSlice_iff _ _).mp hR).1
  have habs : (fun j ↦ |R j|) = R := by ext j; exact abs_of_nonneg (hnonneg j)
  simp only [signedRadiusMap_apply, habs]
  rcases eq_or_lt_of_le (hnonneg k) with h0 | hpos
  · rw [← h0, Real.sign_zero, zero_mul]
    exact (D.radiusMap_eq_zero_iff hR k).mpr h0.symm
  · rw [Real.sign_of_pos hpos, one_mul]

theorem signedRadiusMap_equivariant (ε : Fin n → ℤˣ) (u : Fin n → ℝ) :
    signedRadiusMap D.f (signSmul ε u) = signSmul ε (signedRadiusMap D.f u) := by
  ext k
  have habs : (fun j ↦ |signSmul ε u j|) = fun j ↦ |u j| := by
    ext j; simp only [signSmul_apply, abs_mul]
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
  rw [signedRadiusMap_apply, habs, signSmul_apply, signSmul_apply, signedRadiusMap_apply]
  rcases Int.units_eq_one_or (ε k) with h | h
  · simp [h]
  · simp [h, Real.sign_neg]

theorem abs_signedRadiusMap {u : Fin n → ℝ} (hu : u ∈ realSlice D.A) (k : Fin n) :
    |signedRadiusMap D.f u k| = radiusMap D.f (fun j ↦ |u j|) k := by
  rw [signedRadiusMap_apply, abs_mul, abs_of_nonneg (D.radiusMap_nonneg _ k)]
  by_cases huk : u k = 0
  · have h0 : radiusMap D.f (fun j ↦ |u j|) k = 0 :=
      (D.radiusMap_eq_zero_iff (D.abs_mem_nonnegSlice hu) k).mpr (by simp [huk])
    rw [h0, mul_zero]
  · rcases lt_or_gt_of_ne huk with hneg | hpos
    · simp [Real.sign_of_neg hneg]
    · simp [Real.sign_of_pos hpos]

theorem signedRadiusMap_mapsTo :
    Set.MapsTo (signedRadiusMap D.f) (realSlice D.A) (realSlice D.B) := by
  intro u hu
  let ε : Fin n → ℤˣ := fun k ↦ if u k < 0 then -1 else 1
  have hu_eq : u = signSmul ε (fun k ↦ |u k|) := by
    ext k
    by_cases hneg : u k < 0
    · simp [ε, hneg, signSmul_apply, abs_of_neg hneg]
    · simp [ε, hneg, signSmul_apply, abs_of_nonneg (not_lt.mp hneg)]
  have hR_mem : (fun k ↦ |u k|) ∈ nonnegSlice D.A := D.abs_mem_nonnegSlice hu
  have hg_mem : radiusMap D.f (fun k ↦ |u k|) ∈ realSlice D.B :=
    nonnegSlice_subset_realSlice D.B (D.radiusMap_mapsTo hR_mem)
  have h1 : signedRadiusMap D.f u = signSmul ε (radiusMap D.f (fun k ↦ |u k|)) := by
    conv_lhs => rw [hu_eq]
    rw [D.signedRadiusMap_equivariant, ← D.signedRadiusMap_eqOn_nonnegSlice hR_mem]
  rw [h1]
  simpa [symm_A] using D.symm.realSlice_sign_inv ε (by simpa [symm_A] using hg_mem)

theorem signedRadiusMap_leftInvOn :
    Set.LeftInvOn (signedRadiusMap D.fInv) (signedRadiusMap D.f) (realSlice D.A) := by
  intro u hu; ext k
  have hR : (fun j ↦ |u j|) ∈ nonnegSlice D.A := D.abs_mem_nonnegSlice hu
  have habs : (fun j ↦ |signedRadiusMap D.f u j|) = radiusMap D.f (fun j ↦ |u j|) := by
    ext j; exact D.abs_signedRadiusMap hu j
  rw [signedRadiusMap_apply, habs, congrFun (D.radiusMap_leftInvOn hR) k, signedRadiusMap_apply]
  rcases lt_trichotomy (u k) 0 with hneg | h0 | hpos
  · have hgpos : 0 < radiusMap D.f (fun j ↦ |u j|) k :=
      lt_of_le_of_ne (D.radiusMap_nonneg _ k)
        (Ne.symm fun h0' ↦ hneg.ne (abs_eq_zero.mp ((D.radiusMap_eq_zero_iff hR k).mp h0')))
    rw [Real.sign_of_neg hneg, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hgpos),
      abs_of_neg hneg]; ring
  · rw [h0, Real.sign_zero, zero_mul, Real.sign_zero, zero_mul]
  · have hgpos : 0 < radiusMap D.f (fun j ↦ |u j|) k :=
      lt_of_le_of_ne (D.radiusMap_nonneg _ k)
        (Ne.symm fun h0' ↦ hpos.ne' (abs_eq_zero.mp ((D.radiusMap_eq_zero_iff hR k).mp h0')))
    rw [Real.sign_of_pos hpos, one_mul, Real.sign_of_pos hgpos, one_mul, abs_of_pos hpos]

theorem signedRadiusMap_rightInvOn :
    Set.RightInvOn (signedRadiusMap D.fInv) (signedRadiusMap D.f) (realSlice D.B) := by
  simpa using D.symm.signedRadiusMap_leftInvOn

/-- Continuity of the partial derivatives `partialSigned D.f k l` on `realSlice D.A`. -/
theorem continuousOn_partialSigned (k l : Fin n) :
    ContinuousOn (partialSigned D.f k l) (realSlice D.A) := by
  have habs_cont : Continuous (fun u : Fin n → ℝ ↦ fun j ↦ |u j|) :=
    continuous_pi fun j ↦ continuous_abs.comp (continuous_apply j)
  have hpg_cont : ContinuousOn (fun u ↦ partialG D.f k l (fun j ↦ |u j|)) (realSlice D.A) :=
    (D.continuousOn_partialG k l).comp habs_cont.continuousOn fun _ hu ↦ D.abs_mem_nonnegSlice hu
  by_cases hkl : k = l
  · subst hkl; exact hpg_cont.congr fun u _ ↦ partialSigned_diag D.f k u
  · intro u₀ hu₀
    have heq : partialSigned D.f k l =
        fun u ↦ Real.sign (u k) * Real.sign (u l) * partialG D.f k l (fun j ↦ |u j|) := by
      ext u; exact partialSigned_of_ne D.f hkl u
    rw [heq]
    by_cases hzero : u₀ k = 0 ∨ u₀ l = 0
    · have hpg0 : partialG D.f k l (fun j ↦ |u₀ j|) = 0 := by
        rcases hzero with hk0 | hl0
        · exact D.partialG_eq_zero_of_ne_of_left_zero (D.abs_mem_nonnegSlice hu₀) hkl
            (by simp [hk0])
        · exact D.partialG_eq_zero_of_ne_of_right_zero (D.abs_mem_nonnegSlice hu₀) hkl
            (by simp [hl0])
      rw [ContinuousWithinAt, hpg0, mul_zero]
      have htend : Tendsto (fun u ↦ partialG D.f k l (fun j ↦ |u j|))
          (𝓝[realSlice D.A] u₀) (𝓝 0) := by
        simpa [hpg0] using (hpg_cont u₀ hu₀).tendsto
      refine squeeze_zero_norm (a := fun u ↦ |partialG D.f k l (fun j ↦ |u j|)|) ?_ ?_
      · intro u
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hsk : |Real.sign (u k)| ≤ 1 := by
          rcases lt_trichotomy (u k) 0 with h | h | h <;>
            simp [h, Real.sign_of_neg, Real.sign_of_pos]
        have hsl : |Real.sign (u l)| ≤ 1 := by
          rcases lt_trichotomy (u l) 0 with h | h | h <;>
            simp [h, Real.sign_of_neg, Real.sign_of_pos]
        have hprod : |Real.sign (u k)| * |Real.sign (u l)| ≤ 1 := by
          nlinarith [abs_nonneg (Real.sign (u k)), abs_nonneg (Real.sign (u l))]
        nlinarith [abs_nonneg (partialG D.f k l (fun j ↦ |u j|))]
      · simpa using htend.abs
    · push Not at hzero
      have hsign_const : ∀ m : Fin n, u₀ m ≠ 0 →
          (fun u : Fin n → ℝ ↦ Real.sign (u m)) =ᶠ[𝓝 u₀] fun _ ↦ Real.sign (u₀ m) := by
        intro m hm
        rcases lt_or_gt_of_ne hm with hneg | hpos
        · filter_upwards [(isOpen_lt (continuous_apply m) continuous_const).mem_nhds hneg] with u hu
          rw [Real.sign_of_neg hu, Real.sign_of_neg hneg]
        · filter_upwards [(isOpen_lt continuous_const (continuous_apply m)).mem_nhds hpos] with u hu
          rw [Real.sign_of_pos hu, Real.sign_of_pos hpos]
      have hev : (fun u ↦ Real.sign (u k) * Real.sign (u l) * partialG D.f k l (fun j ↦ |u j|))
          =ᶠ[𝓝[realSlice D.A] u₀]
          fun u ↦ (Real.sign (u₀ k) * Real.sign (u₀ l)) * partialG D.f k l (fun j ↦ |u j|) := by
        filter_upwards [nhdsWithin_le_nhds (hsign_const k hzero.1),
          nhdsWithin_le_nhds (hsign_const l hzero.2)] with u h1 h2
        rw [h1, h2]
      have hconst_mul : ContinuousWithinAt
          (fun u ↦ (Real.sign (u₀ k) * Real.sign (u₀ l)) * partialG D.f k l (fun j ↦ |u j|))
          (realSlice D.A) u₀ :=
        continuousWithinAt_const.mul (hpg_cont u₀ hu₀)
      exact hconst_mul.congr_of_eventuallyEq hev rfl

/-- Exact two-sided coordinate partial derivative of `signedRadiusMap D.f` at every
`u ∈ realSlice D.A`. -/
theorem hasDerivAt_signedRadiusMap_coord {u : Fin n → ℝ} (hu : u ∈ realSlice D.A) (k l : Fin n) :
    HasDerivAt (fun s : ℝ ↦ signedRadiusMap D.f (u + s • Pi.single l (1 : ℝ)) k)
      (partialSigned D.f k l u) 0 := by
  let R : Fin n → ℝ := fun j ↦ |u j|
  have hR : R ∈ nonnegSlice D.A := D.abs_mem_nonnegSlice hu
  have hupd : ∀ s : ℝ, u + s • Pi.single l (1 : ℝ) = Function.update u l (u l + s) := by
    intro s; ext j
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [Function.update_of_ne hjl, Pi.single_eq_of_ne hjl]
  by_cases hkl : k = l
  · subst hkl
    rw [partialSigned_diag]
    rcases lt_trichotomy (u k) 0 with hneg | h0 | hpos
    · have hev : (fun s : ℝ ↦ signedRadiusMap D.f (u + s • Pi.single k (1 : ℝ)) k) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ -radiusMap D.f (Function.update R k (-(u k + s))) k := by
        filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
          (by simpa using hneg)] with s hs
        have hs' : u k + s < 0 := hs
        rw [hupd s, signedRadiusMap_apply, Function.update_self, Real.sign_of_neg hs',
          abs_update_eq, abs_of_neg hs']; ring
      have hinner : HasDerivAt (fun s : ℝ ↦ -(u k + s)) (-1) 0 :=
        HasDerivAt.neg (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (u k))
      have hbase' : HasDerivAt (fun t : ℝ ↦ radiusMap D.f (Function.update R k t) k)
          (partialG D.f k k R) (-(u k + 0)) := by
        simpa [R, abs_of_neg hneg] using
          D.hasDerivAt_radiusMap_of_pos hR k k (abs_pos.mpr hneg.ne)
      simpa using (HasDerivAt.neg (hbase'.comp (0 : ℝ) hinner)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hRk0 : R k = 0 := by simp [R, h0]
      have hright := D.hasDerivWithinAt_radiusMap_Ici hR k k
      rw [hRk0, hasDerivWithinAt_iff_tendsto_slope, Ici_zero_diff_singleton] at hright
      refine (hright.comp tendsto_abs_nhdsWithin_ne_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h0val : signedRadiusMap D.f u k = 0 := by simp [signedRadiusMap_apply, h0]
      have hg0 : radiusMap D.f R k = 0 := (D.radiusMap_eq_zero_iff hR k).mpr hRk0
      have hRupd : Function.update R k 0 = R := by rw [← hRk0, Function.update_eq_self]
      have hz : u + (0 : ℝ) • Pi.single k (1 : ℝ) = u := by simp
      simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, smul_eq_mul, hRupd, hg0,
        hz, h0val, hupd s, signedRadiusMap_apply, Function.update_self, h0, zero_add, abs_update_eq]
      dsimp only [R]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; field_simp
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; field_simp
    · have hev : (fun s : ℝ ↦ signedRadiusMap D.f (u + s • Pi.single k (1 : ℝ)) k) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ radiusMap D.f (Function.update R k (u k + s)) k := by
        filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hpos)] with s hs
        have hs' : 0 < u k + s := hs
        rw [hupd s, signedRadiusMap_apply, Function.update_self, Real.sign_of_pos hs', one_mul,
          abs_update_eq, abs_of_pos hs']
      have hinner : HasDerivAt (fun s : ℝ ↦ u k + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (u k)
      have hbase' : HasDerivAt (fun t : ℝ ↦ radiusMap D.f (Function.update R k t) k)
          (partialG D.f k k R) (u k + 0) := by
        simpa [R, abs_of_pos hpos] using
          D.hasDerivAt_radiusMap_of_pos hR k k (abs_pos.mpr hpos.ne')
      simpa using (hbase'.comp (0 : ℝ) hinner).congr_of_eventuallyEq hev
  · rw [partialSigned_of_ne D.f hkl]
    have hfun : (fun s : ℝ ↦ signedRadiusMap D.f (u + s • Pi.single l (1 : ℝ)) k) =
        fun s : ℝ ↦ Real.sign (u k) * radiusMap D.f (Function.update R l |u l + s|) k := by
      ext s; rw [hupd s, signedRadiusMap_apply, Function.update_of_ne hkl, abs_update_eq]
    rw [hfun]
    rcases lt_trichotomy (u l) 0 with hneg | h0 | hpos
    · have hev : (fun s : ℝ ↦ Real.sign (u k) * radiusMap D.f (Function.update R l |u l + s|) k)
          =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ Real.sign (u k) * radiusMap D.f (Function.update R l (-(u l + s))) k := by
        filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
          (by simpa using hneg)] with s hs
        have hs' : u l + s < 0 := hs
        rw [abs_of_neg hs']
      have hinner : HasDerivAt (fun s : ℝ ↦ -(u l + s)) (-1) 0 :=
        HasDerivAt.neg (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (u l))
      have hbase' : HasDerivAt (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k)
          (partialG D.f k l R) (-(u l + 0)) := by
        simpa [R, abs_of_neg hneg] using
          D.hasDerivAt_radiusMap_of_pos hR k l (abs_pos.mpr hneg.ne)
      have hcomp := HasDerivAt.const_mul (Real.sign (u k)) (hbase'.comp (0 : ℝ) hinner)
      rw [Real.sign_of_neg hneg]
      convert hcomp.congr_of_eventuallyEq hev using 1; ring
    · rw [h0, Real.sign_zero, mul_zero, zero_mul]
      have hRl0 : R l = 0 := by simp [R, h0]
      have hpg0 : partialG D.f k l R = 0 :=
        D.partialG_eq_zero_of_ne_of_right_zero hR hkl hRl0
      have hright := D.hasDerivWithinAt_radiusMap_Ici hR k l
      rw [hRl0, hpg0, hasDerivWithinAt_iff_tendsto_slope, Ici_zero_diff_singleton] at hright
      have hcomp := hright.comp tendsto_abs_nhdsWithin_ne_zero
      have hderiv_g :
          HasDerivAt (fun s : ℝ ↦ radiusMap D.f (Function.update R l |0 + s|) k) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hRupd : Function.update R l 0 = R := by rw [← hRl0, Function.update_eq_self]
        let sl : ℝ → ℝ := fun t ↦ slope (fun r ↦ radiusMap D.f (Function.update R l r) k) 0 t
        refine squeeze_zero_norm' (a := fun s ↦ |sl (|s|)|) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s _
          simp only [sl, slope, vsub_eq_sub, sub_zero, zero_add, smul_eq_mul, abs_zero, hRupd,
            Real.norm_eq_abs, abs_mul, abs_inv]
          rw [abs_abs]
        · simpa [sl] using hcomp.abs
      have hmul := HasDerivAt.const_mul (Real.sign (u k)) hderiv_g
      rwa [mul_zero] at hmul
    · have hev : (fun s : ℝ ↦ Real.sign (u k) * radiusMap D.f (Function.update R l |u l + s|) k)
          =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ Real.sign (u k) * radiusMap D.f (Function.update R l (u l + s)) k := by
        filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hpos)] with s hs
        have hs' : 0 < u l + s := hs
        rw [abs_of_pos hs']
      have hinner : HasDerivAt (fun s : ℝ ↦ u l + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (u l)
      have hbase' : HasDerivAt (fun t : ℝ ↦ radiusMap D.f (Function.update R l t) k)
          (partialG D.f k l R) (u l + 0) := by
        simpa [R, abs_of_pos hpos] using
          D.hasDerivAt_radiusMap_of_pos hR k l (abs_pos.mpr hpos.ne')
      have hcomp := HasDerivAt.const_mul (Real.sign (u k)) (hbase'.comp (0 : ℝ) hinner)
      rw [Real.sign_of_pos hpos]
      convert hcomp.congr_of_eventuallyEq hev using 1; ring

/-- Euclidean real slice `{x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ realSlice D.A}`. -/
def euclideanRealSlice : Set (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (realSlice D.A)

/-- Euclidean quadrant slice `{x : EuclideanQuadrant n | x.1.ofLp ∈ nonnegSlice D.A}`. -/
def quadrantSlice : Set (EuclideanQuadrant n) :=
  {x | (EuclideanSpace.equiv (Fin n) ℝ x.1) ∈ nonnegSlice D.A}

/-- Signed real extension transported to `EuclideanSpace ℝ (Fin n)`. -/
def euclideanSignedMap (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (signedRadiusMap D.f (EuclideanSpace.equiv (Fin n) ℝ x))

/-- Radius map transported to `EuclideanQuadrant n`. -/
def quadrantRadiusMap (x : EuclideanQuadrant n) : EuclideanQuadrant n :=
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (radiusMap D.f (EuclideanSpace.equiv (Fin n) ℝ x.1)),
    fun k ↦ D.radiusMap_nonneg _ k⟩

theorem isOpen_euclideanRealSlice : IsOpen D.euclideanRealSlice :=
  (isOpen_realSlice D.isOpen_A).preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous

theorem isOpen_quadrantSlice : IsOpen D.quadrantSlice := by
  have hsub : D.quadrantSlice =
      {x : EuclideanQuadrant n | (EuclideanSpace.equiv (Fin n) ℝ x.1) ∈ realSlice D.A} := by
    ext x
    change (EuclideanSpace.equiv (Fin n) ℝ x.1) ∈ nonnegSlice D.A ↔
      (EuclideanSpace.equiv (Fin n) ℝ x.1) ∈ realSlice D.A
    rw [mem_nonnegSlice_iff, mem_realSlice_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
  rw [hsub]
  exact (isOpen_realSlice D.isOpen_A).preimage
    ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_subtype_val)

private lemma hasFDerivAt_of_coord_partialDerivs {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {df : Fin m → EuclideanSpace ℝ (Fin m) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hpart : ∀ i : Fin m, ∀ y ∈ U,
      HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1)) (df i y) 0)
    (hcont : ∀ i : Fin m, ContinuousAt (df i) x₀) :
    HasFDerivAt f (∑ i : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (df i x₀)) x₀ := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ∑ i : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (df i x₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let ε : ℝ := c / ((m : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hδ₂_ex : ∀ i : Fin m, ∃ δ > 0, ∀ y ∈ ball x₀ δ, ‖df i y - df i x₀‖ ≤ ε := fun i ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont i) ε hε_pos
    exact ⟨δ, hδ, fun y hy ↦ by rw [← dist_eq_norm]; exact (h hy).le⟩
  choose δ_f hδf_pos hδf_bd using hδ₂_ex
  let S_δ : Finset ℝ := insert δ₁ (Finset.univ.image δ_f)
  let δ : ℝ := S_δ.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hδ₁_pos
    · rcases Finset.mem_image.mp hr' with ⟨i, -, rfl⟩
      exact hδf_pos i
  have hδ_le₁ : δ ≤ δ₁ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_le_f : ∀ i : Fin m, δ ≤ δ_f i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hδ_pos) ?_
  intro h hh
  rw [mem_ball_zero_iff] at hh
  let b : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ EuclideanSpace.single i 1
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
    x₀ + ∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0
  have hz0 : z 0 = x₀ := by simp [z]
  have hzn : z m = x₀ + h := by
    dsimp only [z]
    congr 1
    have hsum : ∑ i : Fin m, (if (i : ℕ) < m then h i • b i else 0) =
        ∑ i : Fin m, h i • b i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hsum]
    ext j
    simp [b, Pi.single_apply]
  have hz_step : ∀ (k : ℕ) (hk : k < m),
      z (k + 1) = z k + h ⟨k, hk⟩ • b ⟨k, hk⟩ := fun k hk ↦ by
    dsimp only [z]
    rw [add_assoc]
    congr 1
    have hsing : h ⟨k, hk⟩ • b ⟨k, hk⟩ =
        ∑ i : Fin m, if i = ⟨k, hk⟩ then h i • b i else 0 := by simp
    rw [hsing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (i : ℕ) < k
    · have h1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
      have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      simp [hlt, h1, hne]
    · by_cases heq : (i : ℕ) = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq; subst hfin; simp
      · have h1 : ¬ (i : ℕ) < k + 1 := by omega
        have hne : i ≠ ⟨k, hk⟩ := fun h' ↦ heq (congrArg Fin.val h')
        simp [hlt, h1, hne]
  have hseg_ball : ∀ (k : ℕ) (hk : k < m) (s : ℝ), s ∈ Set.uIcc (0 : ℝ) (h ⟨k, hk⟩) →
      z k + s • b ⟨k, hk⟩ ∈ ball x₀ δ := fun k hk s hs ↦ by
    rw [mem_ball, dist_eq_norm]
    have hs_abs : |s| ≤ |h ⟨k, hk⟩| := by
      rcases le_total 0 (h ⟨k, hk⟩) with h0 | h0
      · rw [Set.uIcc_of_le h0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [Set.uIcc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have hsub : z k + s • b ⟨k, hk⟩ - x₀ =
        (∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0) + s • b ⟨k, hk⟩ := by
      dsimp only [z]; abel
    rw [hsub]
    have hcoord : ∀ j : Fin m,
        |((∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0) + s • b ⟨k, hk⟩) j| ≤ |h j| := by
      intro j
      have heval : ((∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0) + s • b ⟨k, hk⟩) j =
          (if (j : ℕ) < k then h j else 0) + (if j = ⟨k, hk⟩ then s else 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b]
        congr 1
        · rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · split_ifs <;> simp
          · intro j' _ hbj; split_ifs <;> simp [hbj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · simp [hj]
      rw [heval]
      by_cases hlt : (j : ℕ) < k
      · have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [hlt, hne]
      · by_cases hj : j = ⟨k, hk⟩
        · subst hj; simpa [hlt] using hs_abs
        · simp [hlt, hj]
    have hsq_le : ‖(∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0) + s • b ⟨k, hk⟩‖ ^ 2 ≤
        ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    have hnorm_le : ‖(∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0) + s • b ⟨k, hk⟩‖ ≤
        ‖h‖ := by
      nlinarith [norm_nonneg ((∑ i : Fin m, if (i : ℕ) < k then h i • b i else 0) +
        s • b ⟨k, hk⟩), norm_nonneg h]
    exact hnorm_le.trans_lt hh
  have hstep_bd : ∀ (k : ℕ) (hk : k < m),
      ‖f (z (k + 1)) - f (z k) - h ⟨k, hk⟩ • df ⟨k, hk⟩ x₀‖ ≤ ε * ‖h‖ := fun k hk ↦ by
    let g : ℝ → ℝ := fun s ↦ f (z k + s • b ⟨k, hk⟩) - s • df ⟨k, hk⟩ x₀
    have hg_diff : ∀ s ∈ Set.uIcc (0 : ℝ) (h ⟨k, hk⟩),
        HasDerivAt g (df ⟨k, hk⟩ (z k + s • b ⟨k, hk⟩) - df ⟨k, hk⟩ x₀) s := fun s hs ↦ by
      have hmemU : z k + s • b ⟨k, hk⟩ ∈ U :=
        hball₁ (Metric.ball_subset_ball hδ_le₁ (hseg_ball k hk s hs))
      have h1 := hpart ⟨k, hk⟩ (z k + s • b ⟨k, hk⟩) hmemU
      have hshift : HasDerivAt (fun r : ℝ ↦ f (z k + r • b ⟨k, hk⟩))
          (df ⟨k, hk⟩ (z k + s • b ⟨k, hk⟩)) s := by
        have hcomp := h1.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
        simpa [Function.comp_def, b, add_assoc, ← add_smul] using hcomp
      have hlin : HasDerivAt (fun r : ℝ ↦ r • df ⟨k, hk⟩ x₀) (df ⟨k, hk⟩ x₀) s := by
        simpa using (hasDerivAt_id s).smul_const (df ⟨k, hk⟩ x₀)
      exact hshift.sub hlin
    have hg_bd : ∀ s ∈ Set.uIcc (0 : ℝ) (h ⟨k, hk⟩),
        ‖df ⟨k, hk⟩ (z k + s • b ⟨k, hk⟩) - df ⟨k, hk⟩ x₀‖ ≤ ε := fun s hs ↦
      hδf_bd ⟨k, hk⟩ _ (Metric.ball_subset_ball (hδ_le_f ⟨k, hk⟩) (hseg_ball k hk s hs))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s ↦ df ⟨k, hk⟩ (z k + s • b ⟨k, hk⟩) - df ⟨k, hk⟩ x₀)
      (s := Set.uIcc (0 : ℝ) (h ⟨k, hk⟩)) (C := ε)
      (fun s hs ↦ (hg_diff s hs).hasDerivWithinAt) hg_bd
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    have hg_sub : g (h ⟨k, hk⟩) - g 0 =
        f (z (k + 1)) - f (z k) - h ⟨k, hk⟩ • df ⟨k, hk⟩ x₀ := by
      dsimp only [g]; rw [hz_step k hk, zero_smul, add_zero, zero_smul, sub_zero]; abel
    rw [hg_sub, sub_zero, Real.norm_eq_abs] at hmvt
    have habs_le : |h ⟨k, hk⟩| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h ⟨k, hk⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left habs_le hε_pos.le)
  have htele : f (x₀ + h) - f x₀ - L h =
      ∑ k : Fin m, (f (z (k.1 + 1)) - f (z k.1) - h k • df k x₀) := by
    have hL : L h = ∑ k : Fin m, h k • df k x₀ := by
      simp [L, ContinuousLinearMap.smulRight_apply]
    have hsum_f : ∑ k : Fin m, (f (z (k.1 + 1)) - f (z k.1)) = f (z m) - f (z 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (z (k + 1)) - f (z k)) m]
      exact Finset.sum_range_sub (fun k ↦ f (z k)) m
    rw [Finset.sum_sub_distrib, hsum_f, hzn, hz0, hL]
  rw [htele]
  calc ‖∑ k : Fin m, (f (z (k.1 + 1)) - f (z k.1) - h k • df k x₀)‖
      ≤ ∑ k : Fin m, ‖f (z (k.1 + 1)) - f (z k.1) - h k • df k x₀‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ε * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hstep_bd k.1 k.2
    _ = (m : ℝ) * ε * ‖h‖ := by simp [mul_assoc]
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        dsimp only [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        nlinarith

/-- `signedRadiusMap D.f` is `C^1` on the open set `realSlice D.A`, assembling continuous
coordinate partial derivatives on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiffOn_signedRadiusMap : ContDiffOn ℝ 1 (signedRadiusMap D.f) (realSlice D.A) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hE : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ signedRadiusMap D.f (e x))
      D.euclideanRealSlice := by
    rw [contDiffOn_pi]
    intro k
    let df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun l x ↦ partialSigned D.f k l (e x)
    have hdf_cont : ∀ l : Fin n, ContinuousOn (df l) D.euclideanRealSlice := fun l ↦
      (D.continuousOn_partialSigned k l).comp e.continuous.continuousOn fun _ hx ↦ hx
    have hpart : ∀ l : Fin n, ∀ y ∈ D.euclideanRealSlice,
        HasDerivAt (fun s : ℝ ↦ signedRadiusMap D.f (e (y + s • EuclideanSpace.single l 1)) k)
          (df l y) 0 := by
      intro l y hy
      have he : ∀ s : ℝ,
          e (y + s • EuclideanSpace.single l 1) = e y + s • Pi.single l (1 : ℝ) := by
        intro s; ext j
        by_cases hjl : j = l
        · subst hjl; simp [e]
        · simp [e, EuclideanSpace.single, hjl]
      have hfun : (fun s : ℝ ↦ signedRadiusMap D.f (e (y + s • EuclideanSpace.single l 1)) k) =
          fun s : ℝ ↦ signedRadiusMap D.f (e y + s • Pi.single l (1 : ℝ)) k :=
        funext fun s ↦ by rw [he s]
      rw [hfun]
      exact D.hasDerivAt_signedRadiusMap_coord hy k l
    let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun x ↦
      ∑ l : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (df l x)
    have hfderiv : ∀ x ∈ D.euclideanRealSlice,
        HasFDerivAt (fun y ↦ signedRadiusMap D.f (e y) k) (L x) x := fun x hx ↦
      hasFDerivAt_of_coord_partialDerivs D.isOpen_euclideanRealSlice hx hpart
        (fun l ↦ (hdf_cont l).continuousAt (D.isOpen_euclideanRealSlice.mem_nhds hx))
    have h1 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (fun y ↦ signedRadiusMap D.f (e y) k)
        D.euclideanRealSlice := by
      rw [contDiffOn_succ_iff_fderivWithin D.isOpen_euclideanRealSlice.uniqueDiffOn]
      refine ⟨fun x hx ↦ (hfderiv x hx).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      rw [contDiffOn_zero]
      have heq : Set.EqOn
          (fderivWithin ℝ (fun y ↦ signedRadiusMap D.f (e y) k) D.euclideanRealSlice) L
          D.euclideanRealSlice := fun x hx ↦ by
        rw [fderivWithin_of_isOpen D.isOpen_euclideanRealSlice hx]
        exact (hfderiv x hx).fderiv
      refine ContinuousOn.congr ?_ heq
      have hL_cont : ContinuousOn L D.euclideanRealSlice := by
        have heq_sum : L = ∑ l : Fin n, fun x ↦
            (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ
              (EuclideanSpace.proj (𝕜 := ℝ) l)) (df l x) := by
          ext x v; simp [L, Finset.sum_apply]
        rw [heq_sum]
        refine Finset.sum_induction _ (fun g ↦ ContinuousOn g D.euclideanRealSlice)
          (fun _ _ ha hb ↦ ha.add hb) continuousOn_const fun l _ ↦ ?_
        exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ
          (EuclideanSpace.proj (𝕜 := ℝ) l)).continuous.comp_continuousOn (hdf_cont l)
      exact hL_cont
    simpa using h1
  have hcomp := hE.comp e.symm.contDiff.contDiffOn
    (fun u hu ↦ by change e (e.symm u) ∈ realSlice D.A; rwa [e.apply_symm_apply])
  refine hcomp.congr fun u _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [e.apply_symm_apply]

theorem contDiffOn_signedRadiusMap_inv :
    ContDiffOn ℝ 1 (signedRadiusMap D.fInv) (realSlice D.B) := by
  simpa using D.symm.contDiffOn_signedRadiusMap

/-- `radiusMap D.f` is `C^1` on `nonnegSlice D.A` (being the restriction of the `C^1` map
`signedRadiusMap D.f` on the open set `realSlice D.A ⊇ nonnegSlice D.A`), and similarly for
`radiusMap D.fInv` on `nonnegSlice D.B`. -/
theorem contDiffOn_radiusMap : ContDiffOn ℝ 1 (radiusMap D.f) (nonnegSlice D.A) :=
  (D.contDiffOn_signedRadiusMap.mono (nonnegSlice_subset_realSlice D.A)).congr
    D.signedRadiusMap_eqOn_nonnegSlice

theorem contDiffOn_radiusMap_inv : ContDiffOn ℝ 1 (radiusMap D.fInv) (nonnegSlice D.B) := by
  simpa using D.symm.contDiffOn_radiusMap

/-- `signedRadiusMap D.f` and `signedRadiusMap D.fInv` form a `(Fin n → ℤˣ)`-equivariant `C^1`
diffeomorphism between `realSlice D.A` and `realSlice D.B`, agreeing with `radiusMap D.f` on
`nonnegSlice D.A`. -/
theorem signedRadiusMap_c1_equivariant_diffeo :
    Set.MapsTo (signedRadiusMap D.f) (realSlice D.A) (realSlice D.B) ∧
    Set.MapsTo (signedRadiusMap D.fInv) (realSlice D.B) (realSlice D.A) ∧
    Set.LeftInvOn (signedRadiusMap D.fInv) (signedRadiusMap D.f) (realSlice D.A) ∧
    Set.RightInvOn (signedRadiusMap D.fInv) (signedRadiusMap D.f) (realSlice D.B) ∧
    ContDiffOn ℝ 1 (signedRadiusMap D.f) (realSlice D.A) ∧
    ContDiffOn ℝ 1 (signedRadiusMap D.fInv) (realSlice D.B) ∧
    (∀ (ε : Fin n → ℤˣ) (u : Fin n → ℝ),
      signedRadiusMap D.f (signSmul ε u) = signSmul ε (signedRadiusMap D.f u)) ∧
    Set.EqOn (radiusMap D.f) (signedRadiusMap D.f) (nonnegSlice D.A) :=
  ⟨D.signedRadiusMap_mapsTo, by simpa using D.symm.signedRadiusMap_mapsTo,
    D.signedRadiusMap_leftInvOn, D.signedRadiusMap_rightInvOn, D.contDiffOn_signedRadiusMap,
    D.contDiffOn_signedRadiusMap_inv, D.signedRadiusMap_equivariant,
    D.signedRadiusMap_eqOn_nonnegSlice⟩

/-- Manifold `C^1` smoothness of `D.euclideanSignedMap` on `D.euclideanRealSlice` with respect to
the standard Euclidean model `𝓡 n`. -/
theorem contMDiffOn_euclideanSignedMap :
    ContMDiffOn (𝓡 n) (𝓡 n) 1 D.euclideanSignedMap D.euclideanRealSlice := by
  rw [contMDiffOn_iff_contDiffOn]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn
    (D.contDiffOn_signedRadiusMap.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contDiffOn
      (fun _ hx ↦ hx))

/-- Manifold-with-corners `C^1` smoothness of `D.quadrantRadiusMap` on the open quadrant subset
`D.quadrantSlice` with respect to `𝓡c n`. -/
theorem contMDiffOn_quadrantRadiusMap :
    ContMDiffOn (𝓡c n) (𝓡c n) 1 D.quadrantRadiusMap D.quadrantSlice := by
  rw [contMDiffOn_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · intro z hz
    change Tendsto D.quadrantRadiusMap (𝓝[D.quadrantSlice] z) (𝓝 (D.quadrantRadiusMap z))
    rw [tendsto_subtype_rng]
    have hcont : ContinuousOn (fun w : EuclideanQuadrant n ↦ (D.quadrantRadiusMap w).1)
        D.quadrantSlice :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn
        (D.continuousOn_radiusMap.comp
          ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_subtype_val).continuousOn
          fun _ h ↦ h)
    exact (hcont z hz).tendsto
  · have hcomp : ContDiffOn ℝ 1 D.euclideanSignedMap D.euclideanRealSlice :=
      (contMDiffOn_iff_contDiffOn).mp D.contMDiffOn_euclideanSignedMap
    have hsub :
        (extChartAt (𝓡c n) x).target ∩
          (extChartAt (𝓡c n) x).symm ⁻¹'
            (D.quadrantSlice ∩ D.quadrantRadiusMap ⁻¹' (extChartAt (𝓡c n) y).source) ⊆
          D.euclideanRealSlice := by
      intro v hv
      have hnonneg : ∀ i, 0 ≤ v i := by
        have hv' : v ∈ Set.range (𝓡c n) := by simpa using hv.1
        rwa [range_modelWithCornersEuclideanQuadrant] at hv'
      have hsymm : (extChartAt (𝓡c n) x).symm v = ⟨v, hnonneg⟩ := by
        simp [modelWithCornersEuclideanQuadrant_symm_apply_of_le hnonneg]
      have hmem : (extChartAt (𝓡c n) x).symm v ∈ D.quadrantSlice := hv.2.1
      rw [hsymm] at hmem
      exact nonnegSlice_subset_realSlice D.A hmem
    refine (hcomp.mono hsub).congr fun v hv ↦ ?_
    have hnonneg : ∀ i, 0 ≤ v i := by
      have hv' : v ∈ Set.range (𝓡c n) := by simpa using hv.1
      rwa [range_modelWithCornersEuclideanQuadrant] at hv'
    have hsymm : (extChartAt (𝓡c n) x).symm v = ⟨v, hnonneg⟩ := by
      simp [modelWithCornersEuclideanQuadrant_symm_apply_of_le hnonneg]
    have hmem : (⟨v, hnonneg⟩ : EuclideanQuadrant n) ∈ D.quadrantSlice := by
      have hv' : (extChartAt (𝓡c n) x).symm v ∈ D.quadrantSlice := hv.2.1
      rwa [hsymm] at hv'
    change (𝓡c n) (D.quadrantRadiusMap ((extChartAt (𝓡c n) x).symm v)) =
      D.euclideanSignedMap v
    rw [hsymm]
    change (D.quadrantRadiusMap ⟨v, hnonneg⟩).1 = D.euclideanSignedMap v
    simp only [quadrantRadiusMap, euclideanSignedMap]
    congr 1
    exact D.signedRadiusMap_eqOn_nonnegSlice hmem

end TorusEquivC1Diffeo

end Papers.arxiv_2503_00446
