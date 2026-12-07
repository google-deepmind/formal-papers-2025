module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15686.NormEquivalenceCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Norm Equivalence Examples, Topological Equality, and Cauchy Preservation

This module extends `NormEquivalenceCore` with Section 1 and Section 2 examples and corollaries of
Isneri, Baca, and Fernandes (*Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces*,
`arXiv:2508.15686`):
- Equivalent norms induce identical topologies (`normsEquivalent_topologicalSpace_eq`).
- The classic `C([0, 1], ℝ)` comparison between the uniform norm `‖·‖_∞` and the `L¹` integral norm
  `‖f‖₁ = ∫₀¹ |f(s)| ds`: `c01L1Norm`, `C01_L1Norm_le_supNorm`, `C01_supNorm_not_equiv_L1`, and
  incompleteness of `(C([0, 1], ℝ), ‖·‖₁)` (`C01_L1Norm_not_complete`) via `normsEquivalent_of_le`.
- Section 2 unnumbered Example on `C¹₀([0, 1], ℝ)` equipped with the derivative supremum norm
  `‖f'‖_∞` (`C1ZeroLeft.instAddCommGroup`, `C1ZeroLeft.instModule`, `C1ZeroLeft.supNorm`,
  `C1ZeroLeft.prim`, `C1ZeroLeft.derivEquiv`, `example2_2`).
- Section 2 unnumbered Corollary characterizing norm equivalence by preservation of Cauchy
  sequences (`normsEquivalent_iff_cauchySeq`).

## Source correspondence

- Section 1 (p. 2): `normsEquivalent_topologicalSpace_eq`, `c01L1Norm`, `C01_L1Norm_le_supNorm`,
  `C01_supNorm_not_equiv_L1`, `C01_L1Norm_not_complete`.
- Section 2 unnumbered Example (pp. 4–5): `C1ZeroLeft.supNorm`, `C1ZeroLeft.derivEquiv`,
  `example2_2`.
- Section 2 unnumbered Corollary (p. 5): `normsEquivalent_iff_cauchySeq`.
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal Interval

section Section1Examples

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Equivalent norms on a `𝕜`-vector space induce the same topology. -/
theorem normsEquivalent_topologicalSpace_eq (ν₁ ν₂ : VectorNorm 𝕜 E)
    (h : NormsEquivalent ν₁ ν₂) :
    ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace =
      ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  obtain ⟨h12, h21⟩ := (normsEquivalent_iff_continuous_id ν₁ ν₂).mp h
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ @Continuous.isOpen_preimage E E
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id h21 s hs,
      fun hs ↦ @Continuous.isOpen_preimage E E
        ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id h12 s hs⟩

private theorem eq_zero_of_intervalIntegral_abs_eq_zero (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf : ∫ s in (0 : ℝ)..1, |clampIcc01 f s| = 0) : f = 0 := by
  ext t
  by_contra hne
  let g : ℝ → ℝ := fun s ↦ |clampIcc01 f s|
  have hg_cont : Continuous g := (continuous_clampIcc01 f).abs
  have hgt_eq : g t.1 = |f t| := by
    simp only [g, clampIcc01_eq_extendIcc01 f t.2, extendIcc01_of_mem f t.2]
  have hgt_pos : 0 < g t.1 := by rw [hgt_eq]; exact abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g t.1 / 2)
    (half_pos hgt_pos)
  let a : ℝ := max 0 (t.1 - δ / 2)
  let b : ℝ := min 1 (t.1 + δ / 2)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb1 : b ≤ 1 := min_le_left 1 _
  have hab : a < b := by
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hge_on : ∀ s ∈ Set.Icc a b, g t.1 / 2 ≤ g s := by
    intro s hs
    have hdist : dist s t.1 < δ := by
      rw [Real.dist_eq, abs_lt]
      have hsa : t.1 - δ / 2 ≤ s := (le_max_right 0 _).trans hs.1
      have hsb : s ≤ t.1 + δ / 2 := hs.2.trans (min_le_right 1 _)
      constructor <;> linarith
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hsplit1 : (∫ s in (0 : ℝ)..a, g s) + (∫ s in a..b, g s) = ∫ s in (0 : ℝ)..b, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a b)
  have hsplit2 : (∫ s in (0 : ℝ)..b, g s) + (∫ s in b..1, g s) = ∫ s in (0 : ℝ)..1, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 b) (hg_cont.intervalIntegrable b 1)
  have h0a_nonneg : 0 ≤ ∫ s in (0 : ℝ)..a, g s :=
    intervalIntegral.integral_nonneg ha0 (fun _ _ ↦ abs_nonneg _)
  have hb1_nonneg : 0 ≤ ∫ s in b..1, g s :=
    intervalIntegral.integral_nonneg hb1 (fun _ _ ↦ abs_nonneg _)
  have hab_lower : (b - a) * (g t.1 / 2) ≤ ∫ s in a..b, g s := by
    have hmono : (∫ _ in a..b, g t.1 / 2) ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_mono_on hab.le
        intervalIntegrable_const (hg_cont.intervalIntegrable a b) hge_on
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hpos_lower : 0 < (b - a) * (g t.1 / 2) :=
    mul_pos (sub_pos.mpr hab) (half_pos hgt_pos)
  have htot : (∫ s in (0 : ℝ)..1, g s) = 0 := hf
  linarith

/-- The `L¹` integral norm `‖f‖₁ = ∫₀¹ |f(s)| ds` on `C([0, 1], ℝ)`. -/
noncomputable def c01L1Norm : VectorNorm ℝ C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun f := ∫ s in (0 : ℝ)..1, |clampIcc01 f s|
  map_zero' := by
    have h0 : ∀ s : ℝ, clampIcc01 0 s = 0 := fun _ ↦ rfl
    simp [h0]
  add_le' f g := by
    have hf : IntervalIntegrable (fun s ↦ |clampIcc01 f s|) MeasureTheory.volume 0 1 :=
      (continuous_clampIcc01 f).abs.intervalIntegrable 0 1
    have hg : IntervalIntegrable (fun s ↦ |clampIcc01 g s|) MeasureTheory.volume 0 1 :=
      (continuous_clampIcc01 g).abs.intervalIntegrable 0 1
    have hfg : IntervalIntegrable (fun s ↦ |clampIcc01 (f + g) s|) MeasureTheory.volume 0 1 :=
      (continuous_clampIcc01 (f + g)).abs.intervalIntegrable 0 1
    calc ∫ s in (0 : ℝ)..1, |clampIcc01 (f + g) s|
        ≤ ∫ s in (0 : ℝ)..1, (|clampIcc01 f s| + |clampIcc01 g s|) :=
          intervalIntegral.integral_mono_on zero_le_one hfg (hf.add hg) fun s _ ↦ abs_add_le _ _
      _ = (∫ s in (0 : ℝ)..1, |clampIcc01 f s|) + (∫ s in (0 : ℝ)..1, |clampIcc01 g s|) :=
          intervalIntegral.integral_add hf hg
  neg' f := by
    congr 1
    ext s
    exact abs_neg (clampIcc01 f s)
  eq_zero_of_map_eq_zero' := eq_zero_of_intervalIntegral_abs_eq_zero
  map_smul' c f := by
    have hrew : (fun s ↦ |clampIcc01 (c • f) s|) = fun s ↦ |c| * |clampIcc01 f s| := by
      ext s
      exact abs_mul c (clampIcc01 f s)
    rw [hrew, intervalIntegral.integral_const_mul, Real.norm_eq_abs]

@[simp]
theorem C01_L1Norm_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    c01L1Norm f = ∫ s in (0 : ℝ)..1, |clampIcc01 f s| := by
  rfl

/-- Every continuous function `f ∈ C([0, 1], ℝ)` satisfies `‖f‖₁ ≤ ‖f‖_∞`. -/
theorem C01_L1Norm_le_supNorm (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    c01L1Norm f ≤ ‖f‖ := by
  rw [C01_L1Norm_apply]
  have hf : IntervalIntegrable (fun s ↦ |clampIcc01 f s|) MeasureTheory.volume 0 1 :=
    (continuous_clampIcc01 f).abs.intervalIntegrable 0 1
  have hmono : ∫ s in (0 : ℝ)..1, |clampIcc01 f s| ≤ ∫ _s in (0 : ℝ)..1, ‖f‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one hf intervalIntegrable_const fun s hs ↦ ?_
    rw [clampIcc01_eq_extendIcc01 f hs, extendIcc01_of_mem f hs, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm f ⟨s, hs⟩
  simpa [intervalIntegral.integral_const] using hmono

private noncomputable def monoPow (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ t.1 ^ n, by fun_prop⟩

private theorem monoPow_supNorm (n : ℕ) : ‖monoPow n‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    have hval : monoPow n t = t.1 ^ n := rfl
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg t.2.1 _)]
    exact pow_le_one₀ t.2.1 t.2.2
  · have h1 := ContinuousMap.norm_coe_le_norm (monoPow n)
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have hval : monoPow n ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 := by
      change (1 : ℝ) ^ n = 1
      simp
    rwa [hval, Real.norm_eq_abs, abs_one] at h1

private theorem monoPow_L1Norm (n : ℕ) :
    c01L1Norm (monoPow n) = 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [C01_L1Norm_apply]
  have hcongr : ∫ s in (0 : ℝ)..1, |clampIcc01 (monoPow n) s| = ∫ s in (0 : ℝ)..1, s ^ n := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [clampIcc01_eq_extendIcc01 (monoPow n) hs, extendIcc01_of_mem (monoPow n) hs]
    change |s ^ n| = s ^ n
    exact abs_of_nonneg (pow_nonneg hs.1 n)
  rw [hcongr, integral_pow]
  simp

/-- The uniform norm `‖·‖_∞` and the integral norm `‖·‖₁` on `C([0, 1], ℝ)` are not equivalent. -/
theorem C01_supNorm_not_equiv_L1 :
    ¬ NormsEquivalent (VectorNorm.ofNormedSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) c01L1Norm := by
  rw [normsEquivalent_iff]
  rintro ⟨c₁, _, hc₁_pos, _, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt c₁⁻¹
  have h1 : c₁ * ‖monoPow N‖ ≤ c01L1Norm (monoPow N) := (hbound (monoPow N)).1
  rw [monoPow_supNorm N, mul_one, monoPow_L1Norm N] at h1
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [le_div_iff₀ hpos] at h1
  have h2 : 1 < c₁ * (N : ℝ) := by
    have := mul_lt_mul_of_pos_left hN hc₁_pos
    rwa [mul_inv_cancel₀ hc₁_pos.ne'] at this
  push_cast at h1
  nlinarith

/-- `(C([0, 1], ℝ), ‖·‖₁)` is not a Banach space, deduced via `normsEquivalent_of_le`. -/
theorem C01_L1Norm_not_complete :
    ¬ @CompleteSpace C(Set.Icc (0 : ℝ) 1, ℝ) c01L1Norm.toNormedAddCommGroup.toUniformSpace := by
  intro hL1
  have hsup : @CompleteSpace C(Set.Icc (0 : ℝ) 1, ℝ)
      (VectorNorm.ofNormedSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ)).toNormedAddCommGroup.toUniformSpace :=
    VectorNorm.completeSpace_ofNormedSpace
  have heq : NormsEquivalent c01L1Norm (VectorNorm.ofNormedSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    normsEquivalent_of_le c01L1Norm (VectorNorm.ofNormedSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ))
      hL1 hsup zero_lt_one (fun f ↦ by
        change c01L1Norm f ≤ 1 * ‖f‖
        rw [one_mul]
        exact C01_L1Norm_le_supNorm f)
  exact C01_supNorm_not_equiv_L1 (normsEquivalent_symm heq)

end Section1Examples

section Example22

/-- Zero element of `C1ZeroLeft`. -/
@[expose] noncomputable def C1ZeroLeft.zeroVal : C1ZeroLeft where
  val := 0
  derivFun := 0
  hasDeriv t := by
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc 0 1) t.1 :=
      hasDerivWithinAt_const t.1 _ 0
    refine h0.congr (fun s hs ↦ ?_) ?_
    · rw [extendIcc01_of_mem 0 hs]; rfl
    · rw [extendIcc01_of_mem 0 t.2]; rfl
  val_zero := rfl

/-- Addition on `C1ZeroLeft`. -/
@[expose] noncomputable def C1ZeroLeft.addVal (f g : C1ZeroLeft) : C1ZeroLeft where
  val := f.val + g.val
  derivFun := f.derivFun + g.derivFun
  hasDeriv t := by
    have hsum := (f.hasDeriv t).add (g.hasDeriv t)
    refine hsum.congr (fun s hs ↦ ?_) ?_
    · simp only [Pi.add_apply, extendIcc01_of_mem _ hs]; rfl
    · simp only [Pi.add_apply, extendIcc01_of_mem _ t.2]; rfl
  val_zero := by
    change f.val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ +
      g.val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : ℝ)
    rw [f.val_zero, g.val_zero, add_zero]

/-- Negation on `C1ZeroLeft`. -/
@[expose] noncomputable def C1ZeroLeft.negVal (f : C1ZeroLeft) : C1ZeroLeft where
  val := -f.val
  derivFun := -f.derivFun
  hasDeriv t := by
    have hneg := (f.hasDeriv t).neg
    refine hneg.congr (fun s hs ↦ ?_) ?_
    · simp only [Pi.neg_apply, extendIcc01_of_mem _ hs]; rfl
    · simp only [Pi.neg_apply, extendIcc01_of_mem _ t.2]; rfl
  val_zero := by
    change -f.val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : ℝ)
    rw [f.val_zero, neg_zero]

/-- Subtraction on `C1ZeroLeft`. -/
@[expose] noncomputable def C1ZeroLeft.subVal (f g : C1ZeroLeft) : C1ZeroLeft where
  val := f.val - g.val
  derivFun := f.derivFun - g.derivFun
  hasDeriv t := by
    have hsub := (f.hasDeriv t).sub (g.hasDeriv t)
    refine hsub.congr (fun s hs ↦ ?_) ?_
    · simp only [Pi.sub_apply, extendIcc01_of_mem _ hs]; rfl
    · simp only [Pi.sub_apply, extendIcc01_of_mem _ t.2]; rfl
  val_zero := by
    change f.val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ -
      g.val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : ℝ)
    rw [f.val_zero, g.val_zero, sub_self]

/-- Scalar multiplication on `C1ZeroLeft`. -/
@[expose] noncomputable def C1ZeroLeft.smulDef (c : ℝ) (f : C1ZeroLeft) : C1ZeroLeft where
  val := c • f.val
  derivFun := c • f.derivFun
  hasDeriv t := by
    have h1 : HasDerivWithinAt ((fun _ : ℝ ↦ c) * extendIcc01 f.val)
        (c * f.derivFun t) (Set.Icc 0 1) t.1 :=
      (_root_.HasDerivWithinAt.mul
        (hasDerivWithinAt_const t.1 (Set.Icc 0 1) c) (f.hasDeriv t)).congr_deriv (by ring)
    refine h1.congr (fun s hs ↦ ?_) ?_
    · change extendIcc01 (c • f.val) s = c * extendIcc01 f.val s
      rw [extendIcc01_of_mem _ hs, extendIcc01_of_mem _ hs]; rfl
    · change extendIcc01 (c • f.val) t.1 = c * extendIcc01 f.val t.1
      rw [extendIcc01_of_mem _ t.2, extendIcc01_of_mem _ t.2]; rfl
  val_zero := by
    change c * f.val ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (0 : ℝ)
    rw [f.val_zero, mul_zero]

noncomputable instance C1ZeroLeft.instAddCommGroup : AddCommGroup C1ZeroLeft :=
  let _ : Zero C1ZeroLeft := ⟨C1ZeroLeft.zeroVal⟩
  let _ : Add C1ZeroLeft := ⟨C1ZeroLeft.addVal⟩
  let _ : Neg C1ZeroLeft := ⟨C1ZeroLeft.negVal⟩
  let _ : Sub C1ZeroLeft := ⟨C1ZeroLeft.subVal⟩
  let _ : SMul ℕ C1ZeroLeft := ⟨fun n f ↦ C1ZeroLeft.smulDef (n : ℝ) f⟩
  let _ : SMul ℤ C1ZeroLeft := ⟨fun z f ↦ C1ZeroLeft.smulDef (z : ℝ) f⟩
  Function.Injective.addCommGroup C1ZeroLeft.val
    (fun _ _ h ↦ C1ZeroLeft.ext h)
    rfl
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f n ↦ by
      change (n : ℝ) • f.val = n • f.val
      exact Nat.cast_smul_eq_nsmul ℝ n f.val)
    (fun f z ↦ by
      change (z : ℝ) • f.val = z • f.val
      exact Int.cast_smul_eq_zsmul ℝ z f.val)

noncomputable instance C1ZeroLeft.instModule : Module ℝ C1ZeroLeft :=
  let _ : SMul ℝ C1ZeroLeft := ⟨C1ZeroLeft.smulDef⟩
  Function.Injective.module ℝ
    { toFun := C1ZeroLeft.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ C1ZeroLeft.ext h)
    (fun _ _ ↦ rfl)

/-- The supremum norm `‖f‖_∞` on `C1ZeroLeft`. -/
noncomputable def C1ZeroLeft.supNorm : VectorNorm ℝ C1ZeroLeft where
  toFun f := ‖f.val‖
  map_zero' := by exact norm_zero
  add_le' f g := by exact norm_add_le f.val g.val
  neg' f := by exact norm_neg f.val
  eq_zero_of_map_eq_zero' _ hf := C1ZeroLeft.ext (norm_eq_zero.mp hf)
  map_smul' c f := by exact norm_smul c f.val

@[simp]
theorem C1ZeroLeft.supNorm_apply (f : C1ZeroLeft) : C1ZeroLeft.supNorm f = ‖f.val‖ := by rfl

/-- The primitive `(T⁻¹ g)(t) = ∫₀ᵗ g(s) ds` in `C1ZeroLeft`. -/
noncomputable def C1ZeroLeft.prim (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : C1ZeroLeft :=
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, clampIcc01 g s
  have hcont_g : Continuous (clampIcc01 g) := continuous_clampIcc01 g
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (clampIcc01 g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
      (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
  let valC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ F t.1,
      (continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt).comp
        continuous_subtype_val⟩
  { val := valC
    derivFun := g
    hasDeriv := fun t ↦ by
      have hd : HasDerivWithinAt F (g t) (Set.Icc 0 1) t.1 := by
        simpa [clampIcc01_eq_extendIcc01 g t.2, extendIcc01_of_mem g t.2] using
          (hF_deriv t.1).hasDerivWithinAt
      refine hd.congr (fun s hs ↦ ?_) ?_
      · simp [extendIcc01_of_mem valC hs, valC]
      · simp [extendIcc01_of_mem valC t.2, valC]
    val_zero := by
      change F 0 = 0
      simp [F] }

/-- The derivative linear bijection `T : C1ZeroLeft ≃ₗ[ℝ] C([0, 1], ℝ)`, `f ↦ f'`, with inverse
`(T⁻¹ g)(t) = ∫₀ᵗ g(s) ds`. -/
noncomputable def C1ZeroLeft.derivEquiv : C1ZeroLeft ≃ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun := C1ZeroLeft.derivFun
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun := C1ZeroLeft.prim
  left_inv f := by
    apply C1ZeroLeft.ext
    ext t
    change ∫ s in (0 : ℝ)..t.1, clampIcc01 f.derivFun s = f.val t
    have hcont_val : ContinuousOn (extendIcc01 f.val) (Set.Icc 0 t.1) :=
      (continuousOn_extendIcc01 f.val).mono
        (Set.Icc_subset_Icc_right t.2.2)
    have hint_df : IntervalIntegrable (clampIcc01 f.derivFun) MeasureTheory.volume 0 t.1 :=
      (continuous_clampIcc01 f.derivFun).intervalIntegrable 0 t.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 hcont_val
      (fun x hx ↦ by
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans t.2.2⟩
        have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ioi x] x :=
          nhdsWithin_le_nhds (Icc_mem_nhds hx.1 (hx.2.trans_le t.2.2))
        have hd := (f.hasDeriv ⟨x, hx'⟩).mono_of_mem_nhdsWithin hnhds
        rwa [← extendIcc01_of_mem f.derivFun hx', ← clampIcc01_eq_extendIcc01 f.derivFun hx'] at hd)
      hint_df
    simp only [extendIcc01_of_mem f.val t.2,
      extendIcc01_of_mem f.val (Set.left_mem_Icc.mpr zero_le_one), f.val_zero, sub_zero] at hftc
    exact hftc
  right_inv _ := rfl

@[simp]
theorem C1ZeroLeft.derivEquiv_apply (f : C1ZeroLeft) :
    C1ZeroLeft.derivEquiv f = f.derivFun := by rfl

@[simp]
theorem C1ZeroLeft.derivEquiv_symm_apply (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C1ZeroLeft.derivEquiv.symm g = C1ZeroLeft.prim g := by
  rfl

/-- The sequence `f_n(t) = t^{n+1} / (n+1)` in `C1ZeroLeft`, witnessing discontinuity of `T`. -/
private noncomputable def example22Seq (n : ℕ) : C1ZeroLeft where
  val :=
    ⟨fun t ↦ (t.1 ^ (n + 1)) / ((n + 1 : ℕ) : ℝ), by fun_prop⟩
  derivFun := monoPow n
  hasDeriv := fun t ↦ by
    have h1 : HasDerivWithinAt ((fun _ : ℝ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) * fun s : ℝ ↦ s ^ (n + 1))
        (t.1 ^ n) (Set.Icc 0 1) t.1 :=
      (_root_.HasDerivAt.mul
        (hasDerivAt_const t.1 (((n + 1 : ℕ) : ℝ)⁻¹))
        (hasDerivAt_pow (n + 1) t.1)).hasDerivWithinAt.congr_deriv (by
          simp only [Nat.add_sub_cancel, zero_mul, zero_add]
          field_simp [Nat.cast_add_one_ne_zero n])
    refine h1.congr (fun s hs ↦ ?_) ?_
    · change extendIcc01 ⟨fun t ↦ (t.1 ^ (n + 1)) / ((n + 1 : ℕ) : ℝ), by fun_prop⟩ s =
        ((n + 1 : ℕ) : ℝ)⁻¹ * s ^ (n + 1)
      rw [extendIcc01_of_mem _ hs]
      change (s ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * s ^ (n + 1)
      rw [div_eq_mul_inv, mul_comm]
    · change extendIcc01 ⟨fun t ↦ (t.1 ^ (n + 1)) / ((n + 1 : ℕ) : ℝ), by fun_prop⟩ t.1 =
        ((n + 1 : ℕ) : ℝ)⁻¹ * t.1 ^ (n + 1)
      rw [extendIcc01_of_mem _ t.2]
      change (t.1 ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * t.1 ^ (n + 1)
      rw [div_eq_mul_inv, mul_comm]
  val_zero := by simp

private theorem example22Seq_supNorm_le (n : ℕ) :
    C1ZeroLeft.supNorm (example22Seq n) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [C1ZeroLeft.supNorm_apply, ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hval : (example22Seq n).val t = (t.1 ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := rfl
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg t.2.1 _) (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right (pow_le_one₀ t.2.1 t.2.2) (Nat.cast_nonneg _)

/-- On `E = {f ∈ C¹([0, 1], ℝ) : f(0) = 0}`, the derivative supremum norm `‖f‖ = ‖f'‖_∞` satisfies
all norm axioms, makes `(E, ‖·‖)` a Banach space, and is not equivalent to the supremum norm
`‖·‖_∞` on `E`. -/
theorem example2_2 :
    let derivNorm := VectorNorm.induced C1ZeroLeft.derivEquiv
    ((∀ u : C1ZeroLeft, derivNorm u = 0 ↔ u = 0) ∧
      (∀ (c : ℝ) (u : C1ZeroLeft), derivNorm (c • u) = ‖c‖ * derivNorm u) ∧
      (∀ u v : C1ZeroLeft, derivNorm (u + v) ≤ derivNorm u + derivNorm v)) ∧
    @CompleteSpace C1ZeroLeft (inducedNormedAddCommGroup C1ZeroLeft.derivEquiv).toUniformSpace ∧
    ¬ NormsEquivalent C1ZeroLeft.supNorm derivNorm := by
  intro derivNorm
  refine ⟨lemma3_1_a C1ZeroLeft.derivEquiv, lemma3_1_c C1ZeroLeft.derivEquiv, ?_⟩
  rw [lemma3_1_g C1ZeroLeft.supNorm C1ZeroLeft.derivEquiv]
  left
  have hbound := @linearMap_continuous_iff_bound ℝ _ C1ZeroLeft C(Set.Icc (0 : ℝ) 1, ℝ)
    C1ZeroLeft.supNorm.toNormedAddCommGroup C1ZeroLeft.supNorm.toNormedSpace
    inferInstance inferInstance C1ZeroLeft.derivEquiv.toLinearMap
  simp only [LinearEquiv.coe_coe] at hbound
  rw [hbound]
  rintro ⟨C, hC_pos, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have h1 := hC (example22Seq N)
  have h2 := example22Seq_supNorm_le N
  have hderiv : ‖C1ZeroLeft.derivEquiv (example22Seq N)‖ = 1 := by
    rw [C1ZeroLeft.derivEquiv_apply]
    exact monoPow_supNorm N
  rw [hderiv] at h1
  have h3 : (1 : ℝ) ≤ C * (1 / ((N + 1 : ℕ) : ℝ)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hC_pos.le)
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [mul_one_div, le_div_iff₀ hpos, one_mul] at h3
  push_cast at h3
  linarith

end Example22

section Corollary23

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Two norms `ν₁` and `ν₂` on a vector space `E` are equivalent if and only if Cauchy sequences in
`E` are preserved between them. -/
theorem normsEquivalent_iff_cauchySeq (ν₁ ν₂ : VectorNorm 𝕜 E) :
    NormsEquivalent ν₁ ν₂ ↔
      ∀ u : ℕ → E,
        @CauchySeq E ℕ ν₁.toNormedAddCommGroup.toUniformSpace _ u ↔
          @CauchySeq E ℕ ν₂.toNormedAddCommGroup.toUniformSpace _ u := by
  have hcauchy_of_le : ∀ (μ₁ μ₂ : VectorNorm 𝕜 E) {C : ℝ} (_ : 0 < C),
      (∀ x : E, μ₂ x ≤ C * μ₁ x) →
      ∀ u : ℕ → E,
        @CauchySeq E ℕ μ₁.toNormedAddCommGroup.toUniformSpace _ u →
          @CauchySeq E ℕ μ₂.toNormedAddCommGroup.toUniformSpace _ u := by
    intro μ₁ μ₂ C hC hle u hu
    rw [@Metric.cauchySeq_iff E ℕ μ₁.toNormedAddCommGroup.toPseudoMetricSpace _] at hu
    rw [@Metric.cauchySeq_iff E ℕ μ₂.toNormedAddCommGroup.toPseudoMetricSpace _]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : μ₁ (u m - u n) < ε / C := hN m hm n hn
    change μ₂ (u m - u n) < ε
    calc μ₂ (u m - u n) ≤ C * μ₁ (u m - u n) := hle (u m - u n)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left h1 hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  constructor
  · rw [normsEquivalent_iff]
    rintro ⟨c₁, c₂, hc₁, hc₂, hb⟩ u
    refine ⟨hcauchy_of_le ν₁ ν₂ hc₂ (fun x ↦ (hb x).2) u,
      hcauchy_of_le ν₂ ν₁ (inv_pos.mpr hc₁) (fun x ↦ ?_) u⟩
    rw [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm]
    exact (hb x).1
  · intro hcauchy
    have hcont_of_pres : ∀ (μ₁ μ₂ : VectorNorm 𝕜 E),
        (∀ u : ℕ → E,
          @CauchySeq E ℕ μ₁.toNormedAddCommGroup.toUniformSpace _ u →
            @CauchySeq E ℕ μ₂.toNormedAddCommGroup.toUniformSpace _ u) →
        @Continuous E E μ₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
          μ₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id := by
      intro μ₁ μ₂ hpres
      by_contra hnotcont
      let id12 : @LinearMap 𝕜 𝕜 _ _ (RingHom.id 𝕜) E E
          μ₁.toNormedAddCommGroup.toAddCommMonoid μ₂.toNormedAddCommGroup.toAddCommMonoid
          μ₁.toNormedSpace.toModule μ₂.toNormedSpace.toModule :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun c x ↦ show c • x = c • x from rfl }
      have hbound := @linearMap_continuous_iff_bound 𝕜 _ E E
        μ₁.toNormedAddCommGroup μ₁.toNormedSpace μ₂.toNormedAddCommGroup μ₂.toNormedSpace id12
      change ¬ @Continuous E E μ₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        μ₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id12 at hnotcont
      rw [hbound, not_exists] at hnotcont
      have hex : ∀ n : ℕ, ∃ u : E, μ₂ u > (2 : ℝ) ^ n * μ₁ u := by
        intro n
        have hn := hnotcont ((2 : ℝ) ^ n)
        push Not at hn
        obtain ⟨u, hu⟩ := hn (by positivity)
        exact ⟨u, hu⟩
      choose u hu using hex
      have hu_norm_pos : ∀ n : ℕ, 0 < μ₁ (u n) := by
        intro n
        by_contra hle
        push Not at hle
        have h0 : μ₁ (u n) = 0 := le_antisymm hle (μ₁.nonneg (u n))
        have hu0 : u n = 0 := μ₁.eq_zero_of_map_eq_zero' (u n) h0
        have hlt := hu n
        rw [hu0, μ₂.map_zero', μ₁.map_zero', mul_zero] at hlt
        exact lt_irrefl 0 hlt
      let term : ℕ → E := fun k ↦ (((2 : ℝ) ^ (k + 1) * μ₁ (u k) : ℝ) : 𝕜)⁻¹ • u k
      let v : ℕ → E := fun n ↦ ∑ k ∈ Finset.range (n + 1), term k
      have hterm_norm1 : ∀ k : ℕ, μ₁ (term k) = (1 / 2 : ℝ) ^ (k + 1) := by
        intro k
        have hden_pos : 0 < (2 : ℝ) ^ (k + 1) * μ₁ (u k) := mul_pos (by positivity) (hu_norm_pos k)
        simp only [term, μ₁.map_smul', norm_inv, RCLike.norm_ofReal, abs_of_pos hden_pos]
        have hpow : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by
          rw [← mul_pow]
          norm_num
        field_simp [(hu_norm_pos k).ne']
        linarith
      have hv_cauchy1 : @CauchySeq E ℕ μ₁.toNormedAddCommGroup.toUniformSpace _ v := by
        let _ := μ₁.toNormedAddCommGroup
        refine cauchySeq_of_summable_dist ?_
        have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            (fun _ _ h ↦ by omega)
        refine hsum.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        rw [dist_comm, dist_eq_norm]
        have hdiff : v (n + 1) - v n = term (n + 1) := by
          simp [v, Finset.sum_range_succ]
        change μ₁ (v (n + 1) - v n) ≤ (1 / 2 : ℝ) ^ (n + 2)
        rw [hdiff, hterm_norm1 (n + 1)]
      have hv_cauchy2 : @CauchySeq E ℕ μ₂.toNormedAddCommGroup.toUniformSpace _ v :=
        hpres v hv_cauchy1
      rw [@Metric.cauchySeq_iff E ℕ μ₂.toNormedAddCommGroup.toPseudoMetricSpace _] at hv_cauchy2
      obtain ⟨N, hN⟩ := hv_cauchy2 (1 / 2 : ℝ) (by norm_num)
      have hstep := hN (N + 1) (Nat.le_succ N) N le_rfl
      have hdiff : v (N + 1) - v N = term (N + 1) := by
        simp [v, Finset.sum_range_succ]
      change μ₂ (v (N + 1) - v N) < 1 / 2 at hstep
      rw [hdiff] at hstep
      have hden_pos : 0 < (2 : ℝ) ^ (N + 2) * μ₁ (u (N + 1)) :=
        mul_pos (by positivity) (hu_norm_pos (N + 1))
      have hterm2 : (1 / 2 : ℝ) < μ₂ (term (N + 1)) := by
        simp only [term, μ₂.map_smul', norm_inv, RCLike.norm_ofReal, abs_of_pos hden_pos,
          inv_mul_eq_div, lt_div_iff₀ hden_pos]
        have hgt := hu (N + 1)
        calc 1 / 2 * ((2 : ℝ) ^ (N + 2) * μ₁ (u (N + 1)))
          _ = (2 : ℝ) ^ (N + 1) * μ₁ (u (N + 1)) := by
            rw [pow_succ']
            ring
          _ < μ₂ (u (N + 1)) := hgt
      linarith
    rw [normsEquivalent_iff_continuous_id ν₁ ν₂]
    exact ⟨hcont_of_pres ν₁ ν₂ (fun u ↦ (hcauchy u).mp),
      hcont_of_pres ν₂ ν₁ (fun u ↦ (hcauchy u).mpr)⟩

end Corollary23

end Papers.arxiv_2508_15686
