module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14736.EnergySetup

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.SpecificLimits.FastGeometric
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Local `L²` to `L^∞` Boundedness for Bounded-Potential Energy Minimizers

This module formalizes the interior `L² → L^∞` De Giorgi boundedness estimate (Section 2.3,
Lemma 2.4 of *Borderline regularity in singular free boundary problems*, `arXiv:2508.14736v1`,
`ASTU4-FINAL.tex`), under standard Lean axioms.

Given a local minimizer `u ∈ W^{1,2}(Ω)` of
`J(v, Ω) = ∫_Ω ((1 / 2) ‖∇v‖² + σ(x, v(x))) dx` with jointly measurable potential `|σ(x, t)| ≤ M`,
we derive a Caccioppoli inequality for `w = (u - l)⁺` (`0 ≤ k < l`) via the competitor
`v = u - η² w`, and iterate on concentric balls `B_R(x₀) ⊆ Ω` to obtain

`‖u‖_{L^∞(B_{R/2}(x₀))} ≤ C (R^{-(n+1)/2} ‖u‖_{L²(B_R(x₀))} + √M · R)`,

with `C > 0` depending only on `n`.

## Main declarations

* `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_neg`: negation invariance under
  `(x, t) ↦ σ(x, -t)`.
* `Papers.«arxiv-2508.14736».exists_ae_value_le_sqrt_setIntegral_add_sqrt_of_ball`: one-sided bound.
* `Papers.«arxiv-2508.14736».exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_of_ball`: two-sided
  bound on arbitrary balls `B_R(x₀) ⊆ Ω`.
* `Papers.«arxiv-2508.14736».exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one`: unit-ball
  bound for spatially dependent potentials `σ(x, t)`.
* `Papers.«arxiv-2508.14736».exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_autonomous`: unit-ball
  bound for autonomous potentials `σ(t)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Negation invariance -/

section Negation

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Negating a Sobolev function reflects the potential argument in `dirichletPotentialEnergy`. -/
private theorem dirichletPotentialEnergy_neg
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ) (w : W1p volume Omega 2) :
    dirichletPotentialEnergy (fun x t ↦ σ x (-t)) (-w) = dirichletPotentialEnergy σ w := by
  rw [dirichletPotentialEnergy_def, dirichletPotentialEnergy_def]
  have hg : (W1p.gradient (-w) : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ -(W1p.gradient w x) := by
    rw [W1p.gradient_neg w]; exact Lp.coeFn_neg (W1p.gradient w)
  refine setIntegral_congr_ae Omega.isOpen.measurableSet
    ((ae_restrict_iff' Omega.isOpen.measurableSet).1
      (((W1p.value_neg_ae w).and hg).mono fun x ⟨hv, hg'⟩ ↦ ?_))
  rw [hv, hg', Pi.neg_apply, norm_neg, neg_neg]

/-- If `u` is a local energy minimizer for `σ`, then `-u` is a local energy minimizer for the
reflected potential `(x, t) ↦ σ x (-t)`. -/
theorem isLocalEnergyMinimizer_neg {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u) :
    IsLocalEnergyMinimizer (fun x t ↦ σ x (-t)) (-u) := by
  rw [isLocalEnergyMinimizer_iff]
  intro U hU
  rw [isEnergyMinimizer_iff]
  intro v hv
  have hres : W1p.restrictL hU (-u) = -W1p.restrictL hU u := map_neg (W1p.restrictL hU) u
  have hsub : (-v) - W1p.restrictL hU u ∈ w1p0Submodule volume U 2 := by
    have heq : (-v) - W1p.restrictL hU u = -(v - W1p.restrictL hU (-u)) := by rw [hres]; abel
    rw [heq]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume U 2).toSubmodule.neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hv))
  have hmin := (isEnergyMinimizer_iff _ _).1 ((isLocalEnergyMinimizer_iff _ _).1 hu U hU) (-v) hsub
  have hv_neg : dirichletPotentialEnergy (fun x t ↦ σ x (-t)) v =
      dirichletPotentialEnergy σ (-v) :=
    Eq.symm (by simpa only [neg_neg] using dirichletPotentialEnergy_neg (fun x t ↦ σ x (-t)) v)
  rw [hres, dirichletPotentialEnergy_neg, hv_neg]
  exact hmin

end Negation

/-! ### Caccioppoli energy inequality for bounded-potential minimizers -/

section Caccioppoli

variable {n : ℕ}

/-- Vector-space algebra for the iterated cutoff gradient
`g - (a • (a • g + s • ξ) + (a * s) • ξ)`. -/
private theorem sub_smul_add_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a s : ℝ) (g ξ : V) :
    g - (a • (a • g + s • ξ) + (a * s) • ξ) = (1 - a ^ 2) • g - (2 * a * s) • ξ := by
  rw [sq]; module

/-- Pointwise inner-product algebra for the quadratic competitor `∇v = (1 - a²) g - (2 a s) ξ`
when `0 ≤ a ≤ 1`. -/
private theorem sq_mul_norm_sq_le_two_mul_norm_sq_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a s : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (g ξ : V) :
    a ^ 2 * ‖g‖ ^ 2 ≤
      2 * (‖g‖ ^ 2 - ‖(1 - a ^ 2) • g - (2 * a * s) • ξ‖ ^ 2) + 24 * (‖ξ‖ ^ 2 * s ^ 2) := by
  have ha2_0 : 0 ≤ a ^ 2 := sq_nonneg a
  have ha2_1 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have hb0 : 0 ≤ 1 - a ^ 2 := sub_nonneg.2 ha2_1
  have hsq_abs : (|2 * a * s| * ‖ξ‖) ^ 2 = (2 * a * s) ^ 2 * ‖ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
  have hsub : ‖(1 - a ^ 2) • g - (2 * a * s) • ξ‖ ^ 2 =
      (1 - a ^ 2) ^ 2 * ‖g‖ ^ 2 - 2 * (1 - a ^ 2) * (2 * a * s) * ⟪g, ξ⟫_ℝ +
        4 * a ^ 2 * s ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_eq_abs,
      hsq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have hcross1 : -2 * (1 - a ^ 2) * (2 * a * s) * ⟪g, ξ⟫_ℝ ≤
      4 * (a * ‖g‖) * (|s| * ‖ξ‖) := by
    have h1 : -2 * (1 - a ^ 2) * (2 * a * s) * ⟪g, ξ⟫_ℝ =
        4 * (1 - a ^ 2) * a * (s * (-⟪g, ξ⟫_ℝ)) := by ring
    have h2 : s * (-⟪g, ξ⟫_ℝ) ≤ |s| * (‖g‖ * ‖ξ‖) := by
      calc s * (-⟪g, ξ⟫_ℝ) ≤ |s * (-⟪g, ξ⟫_ℝ)| := le_abs_self _
        _ = |s| * |⟪g, ξ⟫_ℝ| := by rw [abs_mul, abs_neg]
        _ ≤ |s| * (‖g‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm g ξ) (abs_nonneg s)
    have hX : 0 ≤ 4 * a * (|s| * (‖g‖ * ‖ξ‖)) := by positivity
    have h3 : (1 - a ^ 2) * (4 * a * (|s| * (‖g‖ * ‖ξ‖))) ≤
        1 * (4 * a * (|s| * (‖g‖ * ‖ξ‖))) := mul_le_mul_of_nonneg_right (by linarith) hX
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (1 - a ^ 2) * a)]
  have hcross2 : 4 * (a * ‖g‖) * (|s| * ‖ξ‖) ≤
      (1 / 2 : ℝ) * (a ^ 2 * ‖g‖ ^ 2) + 8 * (‖ξ‖ ^ 2 * s ^ 2) := by
    have hsq : 0 ≤ (a * ‖g‖ - 4 * (|s| * ‖ξ‖)) ^ 2 := sq_nonneg _
    have habs : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith
  have h1 : (1 - a ^ 2) ^ 2 * ‖g‖ ^ 2 ≤ (1 - a ^ 2) * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h2 : 4 * a ^ 2 * s ^ 2 * ‖ξ‖ ^ 2 ≤ 4 * (‖ξ‖ ^ 2 * s ^ 2) := by
    have : a ^ 2 * (s ^ 2 * ‖ξ‖ ^ 2) ≤ 1 * (s ^ 2 * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right ha2_1 (by positivity)
    linarith
  linarith

/-- Pure real-number algebra combining energy minimization, gradient Caccioppoli bound, and
Chebyshev level-set measure bound. -/
private theorem caccioppoli_real_combine {gu gv pu pv ig iw M vol I gap : ℝ} (hM : 0 ≤ M)
    (hmin : (1 / 2 : ℝ) * gu + pu ≤ (1 / 2 : ℝ) * gv + pv)
    (hgrad : ig ≤ 2 * (gu - gv) + 24 * iw) (hpot : pv - pu ≤ (2 * M) * vol)
    (hcheb : vol ≤ I / gap) : ig ≤ 24 * iw + (8 * M / gap) * I := by
  have h8M : (8 * M) * vol ≤ (8 * M / gap) * I := by
    calc (8 * M) * vol ≤ (8 * M) * (I / gap) := mul_le_mul_of_nonneg_left hcheb (by positivity)
      _ = (8 * M / gap) * I := by ring
  linarith

/-- Caccioppoli energy inequality for upper-level truncations `w = (u - l)⁺` of a global energy
minimizer on a finite-measure open domain `Ω` with bounded measurable potential `|σ(x, t)| ≤ M`. -/
private theorem caccioppoli_posPartAbove_of_isEnergyMinimizer
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M) (hM : 0 ≤ M)
    {u : W1p volume Omega 2} (hu : IsEnergyMinimizer σ u) {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l)
    {η : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hcpt : HasCompactSupport η)
    (hts : tsupport η ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hη01 : range η ⊆ Icc 0 1) :
    let w := W1p.posPartAbove (by norm_num) (le_trans hk hkl.le) u
    ∫ x in Omega, η x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ≤
      24 * (∫ x in Omega, ‖∇ η x‖ ^ 2 * W1p.value w x ^ 2) +
        (8 * M / (l - k) ^ 2) *
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ tsupport η,
            max (W1p.value u x - k) 0 ^ 2 := by
  intro w
  obtain ⟨Mη, hMη, hηM, hgradM⟩ := (hη.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hηM' : ∀ x ∈ Omega, |η x| ≤ Mη := fun x _ ↦ hηM x
  have hgradM' : ∀ x ∈ Omega, ‖∇ η x‖ ≤ Mη := fun x _ ↦ hgradM x
  obtain ⟨z, hz_def⟩ : ∃ z, z = W1p.contDiffSMul η hη hMη hηM' hgradM' w := ⟨_, rfl⟩
  obtain ⟨φ, hφ_def⟩ : ∃ φ, φ = W1p.contDiffSMul η hη hMη hηM' hgradM' z := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = u - φ := ⟨_, rfl⟩
  have hφ_mem : φ ∈ w1p0Submodule volume Omega 2 := by
    rw [hφ_def]
    exact W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
      (by norm_num) hη hMη hηM' hgradM' hcpt hts z
  have hv_sub : v - u ∈ w1p0Submodule volume Omega 2 := by
    have heq : v - u = -φ := by rw [hv_def]; abel
    rw [heq]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume Omega 2).toSubmodule.neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hφ_mem))
  have hmin := (dirichletPotentialEnergy_le_iff_integral
    (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ u)
    (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ v)).1
      ((isEnergyMinimizer_iff _ _).1 hu v hv_sub)
  let A' : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ tsupport η) ∩ {x | l < W1p.value u x}
  have hA'_meas : MeasurableSet A' :=
    (Omega.isOpen.measurableSet.inter (isClosed_tsupport η).measurableSet).inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable (W1p.value u)).measurable)
  have hA'_sub : A' ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    inter_subset_left.trans inter_subset_left
  have hv_val_ae : W1p.value v =ᵐ[volume.restrict Omega] fun x ↦ W1p.value u x - W1p.value φ x := by
    have hsub : W1p.value v = W1p.value u - W1p.value φ := by
      simp only [hv_def, ← W1p.valueL_apply, map_sub]
    rw [hsub]; exact Lp.coeFn_sub _ _
  have hv_grad_ae : W1p.gradient v =ᵐ[volume.restrict Omega]
      fun x ↦ W1p.gradient u x - W1p.gradient φ x := by
    have hsub : W1p.gradient v = W1p.gradient u - W1p.gradient φ := by
      simp only [hv_def, ← W1p.gradientL_apply, map_sub]
    rw [hsub]; exact Lp.coeFn_sub _ _
  have hae_ident : ∀ᵐ x ∂volume.restrict Omega,
      (x ∉ A' → W1p.value v x = W1p.value u x ∧ W1p.gradient v x = W1p.gradient u x ∧
        η x ^ 2 * ‖W1p.gradient w x‖ ^ 2 = 0) ∧
      (x ∈ A' → W1p.gradient w x = W1p.gradient u x ∧
        W1p.gradient v x =
          (1 - η x ^ 2) • W1p.gradient w x - (2 * η x * W1p.value w x) • ∇ η x) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
      W1p.value_posPartAbove_ae (by norm_num) (le_trans hk hkl.le) u,
      W1p.gradient_posPartAbove_ae (by norm_num) (le_trans hk hkl.le) u,
      hz_def ▸ W1p.value_contDiffSMul_ae hη hMη hηM' hgradM' w,
      hz_def ▸ W1p.gradient_contDiffSMul_ae hη hMη hηM' hgradM' w,
      hφ_def ▸ W1p.value_contDiffSMul_ae hη hMη hηM' hgradM' z,
      hφ_def ▸ W1p.gradient_contDiffSMul_ae hη hMη hηM' hgradM' z,
      hv_val_ae, hv_grad_ae] with x hxO hwv hwg hzv hgz hφv hφg hvv hvg
    refine ⟨fun hxA ↦ ?_, fun hxA ↦ ?_⟩
    · by_cases hxT : x ∈ tsupport η
      · have hxl : W1p.value u x ≤ l := le_of_not_gt fun hlt ↦ hxA ⟨⟨hxO, hxT⟩, hlt⟩
        have hwv0 : W1p.value w x = 0 := by rw [hwv, max_eq_right (sub_nonpos.2 hxl)]
        have hwg0 : W1p.gradient w x = 0 := by
          rw [hwg]; exact Set.indicator_of_notMem (not_lt.2 hxl) _
        have hzv0 : W1p.value z x = 0 := by rw [hzv, hwv0, smul_zero]
        have hgz0 : W1p.gradient z x = 0 := by rw [hgz, hwg0, hwv0, smul_zero, zero_smul, add_zero]
        have hφv0 : W1p.value φ x = 0 := by rw [hφv, hzv0, smul_zero]
        have hφg0 : W1p.gradient φ x = 0 := by rw [hφg, hgz0, hzv0, smul_zero, zero_smul, add_zero]
        exact ⟨by rw [hvv, hφv0, sub_zero], by rw [hvg, hφg0, sub_zero], by rw [hwg0]; simp⟩
      · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxT
        have hzv0 : W1p.value z x = 0 := by rw [hzv, hη0, zero_smul]
        have hφv0 : W1p.value φ x = 0 := by rw [hφv, hzv0, smul_zero]
        have hφg0 : W1p.gradient φ x = 0 := by rw [hφg, hη0, zero_smul, hzv0, zero_smul, add_zero]
        exact ⟨by rw [hvv, hφv0, sub_zero], by rw [hvg, hφg0, sub_zero], by rw [hη0]; simp⟩
    · have hwg_eq : W1p.gradient w x = W1p.gradient u x := by
        rw [hwg]; exact Set.indicator_of_mem hxA.2 _
      refine ⟨hwg_eq, ?_⟩
      rw [hvg, hφg, hgz, hzv, hwg_eq, smul_eq_mul]
      exact sub_smul_add_smul_eq (η x) (W1p.value w x) (W1p.gradient u x) (∇ η x)
  have hpt_cacc : ∀ᵐ x ∂volume.restrict Omega,
      η x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ≤
        2 * (‖W1p.gradient u x‖ ^ 2 - ‖W1p.gradient v x‖ ^ 2) +
          24 * (‖∇ η x‖ ^ 2 * W1p.value w x ^ 2) := by
    filter_upwards [hae_ident] with x ⟨hout, hin⟩
    by_cases hxA : x ∈ A'
    · obtain ⟨hwg_eq, hvg_eq⟩ := hin hxA
      obtain ⟨h0, h1⟩ := hη01 (mem_range_self x)
      rw [hwg_eq, hvg_eq, ← hwg_eq]
      exact sq_mul_norm_sq_le_two_mul_norm_sq_sub (η x) (W1p.value w x) h0 h1
        (W1p.gradient w x) (∇ η x)
    · obtain ⟨_, hvg_eq, hzero⟩ := hout hxA
      rw [hzero, hvg_eq, sub_self, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hint_g1 : Integrable (fun x ↦ η x ^ 2 * ‖W1p.gradient w x‖ ^ 2) (volume.restrict Omega) :=
    (integrable_norm_gradient_sq w).bdd_mul (hη.continuous.pow 2).aestronglyMeasurable
      (c := Mη ^ 2) ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hηM' x hx) 2)
  have hint_g2a : Integrable (fun x ↦ 2 * (‖W1p.gradient u x‖ ^ 2 - ‖W1p.gradient v x‖ ^ 2))
      (volume.restrict Omega) :=
    ((integrable_norm_gradient_sq u).sub (integrable_norm_gradient_sq v)).const_mul 2
  have hint_g2b : Integrable (fun x ↦ 24 * (‖∇ η x‖ ^ 2 * W1p.value w x ^ 2))
      (volume.restrict Omega) :=
    ((Lp.memLp (W1p.value w)).integrable_sq.bdd_mul
      ((ContDiff.continuous_gradient hη (by simp)).norm.pow 2).aestronglyMeasurable
      (c := Mη ^ 2) ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Pi.pow_apply, abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgradM' x hx) 2)).const_mul 24
  have hint_grad :
      (∫ x in Omega, η x ^ 2 * ‖W1p.gradient w x‖ ^ 2) ≤
        2 * ((∫ x in Omega, ‖W1p.gradient u x‖ ^ 2) - ∫ x in Omega, ‖W1p.gradient v x‖ ^ 2) +
          24 * ∫ x in Omega, ‖∇ η x‖ ^ 2 * W1p.value w x ^ 2 := by
    rw [← integral_sub (integrable_norm_gradient_sq u) (integrable_norm_gradient_sq v),
      ← integral_const_mul, ← integral_const_mul, ← integral_add hint_g2a hint_g2b]
    exact integral_mono_ae hint_g1 (hint_g2a.add hint_g2b) hpt_cacc
  have hpot_pt : ∀ᵐ x ∂volume.restrict Omega,
      σ x (W1p.value v x) - σ x (W1p.value u x) ≤ A'.indicator (fun _ ↦ 2 * M) x := by
    filter_upwards [hae_ident] with x ⟨hout, _⟩
    by_cases hxA : x ∈ A'
    · rw [Set.indicator_of_mem hxA]
      have h1 : σ x (W1p.value v x) ≤ M := (le_abs_self _).trans (hσ_bdd x _)
      have h2 : -σ x (W1p.value u x) ≤ M := (neg_le_abs _).trans (hσ_bdd x _)
      linarith
    · obtain ⟨hvv_eq, _, _⟩ := hout hxA
      rw [Set.indicator_of_notMem hxA, hvv_eq, sub_self]
  have hint_pot_lhs : Integrable (fun x ↦ σ x (W1p.value v x) - σ x (W1p.value u x))
      (volume.restrict Omega) :=
    (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ v).sub
      (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ u)
  have hint_pot_rhs : Integrable (A'.indicator (fun _ ↦ 2 * M)) (volume.restrict Omega) :=
    ((integrableOn_const (hs := ne_top_of_le_ne_top hΩ (measure_mono hA'_sub))).integrable_indicator
      hA'_meas).restrict
  have hpot_int :
      (∫ x in Omega, σ x (W1p.value v x)) - (∫ x in Omega, σ x (W1p.value u x)) ≤
        (2 * M) * volume.real A' := by
    rw [← integral_sub (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ v)
      (integrableOn_potential_of_bound hσ_meas hσ_bdd hΩ u)]
    calc ∫ x in Omega, (σ x (W1p.value v x) - σ x (W1p.value u x))
        ≤ ∫ x in Omega, A'.indicator (fun _ ↦ 2 * M) x :=
          integral_mono_ae hint_pot_lhs hint_pot_rhs hpot_pt
      _ = ∫ x in A', (2 * M : ℝ) := by
          rw [integral_indicator hA'_meas, Measure.restrict_restrict hA'_meas,
            inter_eq_left.2 hA'_sub]
      _ = (2 * M) * volume.real A' := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hcheb : volume.real A' ≤
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ tsupport η,
        max (W1p.value u x - k) 0 ^ 2) / (l - k) ^ 2 :=
    MeasureTheory.measureReal_inter_lt_le_setIntegral_max_sub_sq_div hkl
      ((W1p.memLp_posPartAbove hk u).integrable_sq.mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl))
  exact caccioppoli_real_combine hM hmin hint_grad hpot_int hcheb

end Caccioppoli

/-! ### De Giorgi iteration on Euclidean balls -/

section DeGiorgiIteration

variable {n : ℕ}

/-- Geometric algebra closing one step of De Giorgi's iteration with `α = 1 - 2/q`. -/
private theorem deGiorgi_step_algebra {C₀ S R Y K α : ℝ} {j : ℕ}
    (hY : 0 ≤ Y) (hK : 0 < K) (hα : 0 ≤ α) :
    2 * (C₀ * 4 ^ j * (R ^ 2)⁻¹) * S ^ 2 * Y * (Y / (K / 2 ^ (j + 1)) ^ 2) ^ α =
      (2 * C₀ * S ^ 2 * 4 ^ α * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α)) * (4 * 4 ^ α) ^ j * Y ^ (1 + α) := by
  have h4 : (4 : ℝ) ^ (j + 1) = (2 ^ (j + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hdiv : Y / (K / 2 ^ (j + 1)) ^ 2 = Y * (4 ^ (j + 1) * (K ^ 2)⁻¹) := by rw [h4]; field_simp
  have hpow : (Y * (4 ^ (j + 1) * (K ^ 2)⁻¹)) ^ α =
      Y ^ α * (4 ^ α * (4 ^ α) ^ j) * (K ^ 2) ^ (-α) := by
    rw [Real.mul_rpow hY (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_pow_comm (by norm_num), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), pow_succ]; ring
  have hYpow : Y * Y ^ α = Y ^ (1 + α) := by rw [Real.rpow_one_add' hY (by linarith)]
  rw [hdiv, hpow, ← hYpow, mul_pow]; ring

/-- Pure real-number bound on the combined gradient and potential Caccioppoli coefficient. -/
private theorem deGiorgi_coeff_bound {c R M l k K : ℝ} {j : ℕ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 ≤ M) (hMK : Real.sqrt M * R ≤ K)
    (hlk : l - k = K / 2 ^ (j + 1)) :
    (1 + 24) * (c / (R / 2 ^ (j + 3))) ^ 2 + 8 * M / (l - k) ^ 2 ≤
      (1600 * c ^ 2 + 32) * 4 ^ j * (R ^ 2)⁻¹ := by
  have h64 : ((2 : ℝ) ^ (j + 3)) ^ 2 = 64 * 4 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; ring
  have hcG : (1 + 24) * (c / (R / 2 ^ (j + 3))) ^ 2 = 1600 * c ^ 2 * 4 ^ j * (R ^ 2)⁻¹ := by
    rw [div_div_eq_mul_div, div_pow, mul_pow, h64]; field_simp; ring
  have h4j : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; ring
  have hMR : M * R ^ 2 ≤ K ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hMK 2; rwa [mul_pow, Real.sq_sqrt hM] at hsq
  have hB : 8 * M / (l - k) ^ 2 ≤ 32 * 4 ^ j * (R ^ 2)⁻¹ := by
    rw [hlk, div_pow, div_div_eq_mul_div, h4j, div_le_iff₀ (sq_pos_of_pos hK)]
    have hR2 : M * R ^ 2 * (R ^ 2)⁻¹ = M := by field_simp
    calc 8 * M * (4 * 4 ^ j) = 32 * 4 ^ j * (M * R ^ 2 * (R ^ 2)⁻¹) := by rw [hR2]; ring
      _ ≤ 32 * 4 ^ j * (K ^ 2 * (R ^ 2)⁻¹) := by gcongr
      _ = 32 * 4 ^ j * (R ^ 2)⁻¹ * K ^ 2 := by ring
  linarith

/-- Pure real-number combination of the Caccioppoli-Sobolev step with coefficient and algebraic
scaling bounds. -/
private theorem deGiorgi_step_combine {I Y c R M l k K S α : ℝ} {j : ℕ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 ≤ M) (hMK : Real.sqrt M * R ≤ K)
    (hlk : l - k = K / 2 ^ (j + 1)) (hkl : k < l) (hα0 : 0 ≤ α)
    (hI0 : 0 ≤ I) (hIY : I ≤ Y) :
    2 * ((1 + 24) * (c / (R / 2 ^ (j + 3))) ^ 2 + 8 * M / (l - k) ^ 2) *
        S ^ 2 * I * (I / (l - k) ^ 2) ^ α ≤
      (2 * (1600 * c ^ 2 + 32) * S ^ 2 * 4 ^ α * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α)) *
        (4 * 4 ^ α) ^ j * Y ^ (1 + α) := by
  have hY : 0 ≤ Y := hI0.trans hIY
  have hcoeff := deGiorgi_coeff_bound (c := c) hR hK hM hMK hlk
  have hlk_sq : 0 < (l - k) ^ 2 := sq_pos_of_pos (sub_pos.2 hkl)
  have hpow_le : (I / (l - k) ^ 2) ^ α ≤ (Y / (K / 2 ^ (j + 1)) ^ 2) ^ α := by
    refine Real.rpow_le_rpow (div_nonneg hI0 hlk_sq.le) ?_ hα0
    rw [hlk]; exact div_le_div_of_nonneg_right hIY (sq_nonneg _)
  have h1 : 2 * ((1 + 24) * (c / (R / 2 ^ (j + 3))) ^ 2 + 8 * M / (l - k) ^ 2) * S ^ 2 * I ≤
      2 * ((1600 * c ^ 2 + 32) * 4 ^ j * (R ^ 2)⁻¹) * S ^ 2 * Y := by
    calc 2 * ((1 + 24) * (c / (R / 2 ^ (j + 3))) ^ 2 + 8 * M / (l - k) ^ 2) * S ^ 2 * I
        ≤ 2 * ((1600 * c ^ 2 + 32) * 4 ^ j * (R ^ 2)⁻¹) * S ^ 2 * I := by gcongr
      _ ≤ 2 * ((1600 * c ^ 2 + 32) * 4 ^ j * (R ^ 2)⁻¹) * S ^ 2 * Y := by gcongr
  have hmain : 2 * ((1 + 24) * (c / (R / 2 ^ (j + 3))) ^ 2 + 8 * M / (l - k) ^ 2) * S ^ 2 * I *
      (I / (l - k) ^ 2) ^ α ≤
      2 * ((1600 * c ^ 2 + 32) * 4 ^ j * (R ^ 2)⁻¹) * S ^ 2 * Y *
        (Y / (K / 2 ^ (j + 1)) ^ 2) ^ α :=
    mul_le_mul h1 hpow_le (Real.rpow_nonneg (div_nonneg hI0 hlk_sq.le) _) (by positivity)
  exact hmain.trans (deGiorgi_step_algebra hY hK hα0).le

/-- One geometric step of De Giorgi's iteration on an open ball `U = B_R(x₀)` for an energy
minimizer with bounded potential `|σ(x, t)| ≤ M` when `√M · R ≤ K`. -/
private theorem setIntegral_ball_max_sub_sq_succ_le_of_minimizer
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M) (hM : 0 ≤ M)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.ball x₀ R)
    {u : W1p volume U 2} (hu : IsEnergyMinimizer σ u) {q : ℝ≥0∞} (hq : 2 ≤ q) {S : ℝ≥0}
    (hS : ∀ v ∈ w1p0Submodule volume U 2,
      eLpNorm (W1p.value v) q (volume.restrict U) ≤ S * ‖W1p.gradient v‖ₑ)
    {c : ℝ} (hc : ∀ (y₀ : EuclideanSpace ℝ (Fin (n + 1))) {r R' : ℝ}, 0 < r → r < R' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (Metric.closedBall y₀ r) ∧ tsupport ψ ⊆ Metric.closedBall y₀ R' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c / (R' - r))
    {K : ℝ} (hK : 0 < K) (hMK : Real.sqrt M * R ≤ K)
    {α : ℝ} (hα : α = 1 - 2 / q.toReal) (j : ℕ) :
    ∫ x in Metric.ball x₀ (R / 2 + R / 2 ^ (j + 2)),
        max (W1p.value u x - (K - K / 2 ^ (j + 1))) 0 ^ 2 ≤
      (2 * (1600 * c ^ 2 + 32) * (S : ℝ) ^ 2 * 4 ^ α * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α)) *
        (4 * 4 ^ α) ^ j *
        (∫ x in Metric.ball x₀ (R / 2 + R / 2 ^ (j + 1)),
          max (W1p.value u x - (K - K / 2 ^ j)) 0 ^ 2) ^ (1 + α) := by
  have hα0 : 0 ≤ α := hα ▸ one_sub_two_div_toReal_nonneg hq
  have hU_fin : volume (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := by
    rw [hU]; exact (isBounded_ballOpen x₀ R).measure_lt_top.ne
  let r₀ := R / 2 + R / 2 ^ (j + 1)
  let r₁ := R / 2 + R / 2 ^ (j + 2)
  let ρ := (r₀ + r₁) / 2
  let k := K - K / 2 ^ j
  let l := K - K / 2 ^ (j + 1)
  have hρr₁ : ρ - r₁ = R / 2 ^ (j + 3) := by dsimp [ρ, r₀, r₁]; rw [pow_succ]; field_simp; ring
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁ρ : r₁ < ρ := by linarith [show 0 < R / 2 ^ (j + 3) by positivity]
  have hρr₀ : ρ < r₀ := by
    have : ρ = r₀ - R / 2 ^ (j + 3) := by dsimp [ρ, r₀, r₁]; rw [pow_succ]; field_simp; ring
    linarith [show 0 < R / 2 ^ (j + 3) by positivity]
  have hr₀R : r₀ ≤ R := by
    have : R / 2 ^ (j + 1) ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos
      (le_self_pow₀ one_le_two (Nat.succ_ne_zero j))
    dsimp [r₀]; linarith
  have hlk : l - k = K / 2 ^ (j + 1) := by dsimp [l, k]; rw [pow_succ]; field_simp; ring
  have hk0 : 0 ≤ k := by
    have : K / 2 ^ j ≤ K := div_le_self hK.le (one_le_pow₀ one_le_two); dsimp [k]; linarith
  have hkl : k < l := by rw [← sub_pos, hlk]; positivity
  obtain ⟨ψ, hψ, hψ01, hψ1, hψts, hψG⟩ := hc x₀ hr₁_pos hr₁ρ
  have hts : tsupport ψ ⊆ (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [hU]
    exact hψts.trans ((Metric.closedBall_subset_ball hρr₀).trans (Metric.ball_subset_ball hr₀R))
  have hcpt : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ ρ).of_isClosed_subset (isClosed_tsupport ψ) hψts
  have hwk := W1p.memLp_posPartAbove_of_le u hk0
    (W1p.memLp_posPartAbove (p := 2) (Omega := U) (mu := volume) le_rfl u)
  have hcacc := caccioppoli_posPartAbove_of_isEnergyMinimizer hU_fin
    hσ_meas hσ_bdd hM hu hk0 hkl hψ hcpt hts hψ01
  have hcacc' :
      let w := W1p.posPartAboveOfMemLp (by norm_num) l u (W1p.memLp_posPartAbove_of_le u hkl.le hwk)
      ∫ x in U, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ≤
        24 * (∫ x in U, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2) +
          (8 * M / (l - k) ^ 2) *
            ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ tsupport ψ,
              max (W1p.value u x - k) 0 ^ 2 := by
    dsimp only
    rw [W1p.posPartAboveOfMemLp_eq_posPartAbove (by norm_num) (le_trans hk0 hkl.le) u]
    exact hcacc
  have hstep := TauCeti.PDE.setIntegral_sq_mul_max_sub_sq_le_of_caccioppoli hq hS hkl hwk
    hψ hcpt hts hψG (by norm_num : (0 : ℝ) ≤ 24) (B := 8 * M / (l - k) ^ 2) hcacc'
  have hint : ∀ m : ℝ, 0 ≤ m → IntegrableOn (fun x ↦ max (W1p.value u x - m) 0 ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    fun m hm ↦ (W1p.memLp_posPartAbove hm u).integrable_sq
  have hnn : ∀ m : ℝ, ∀ x, 0 ≤ max (W1p.value u x - m) 0 ^ 2 := fun _ _ ↦ sq_nonneg _
  have hsub_ball : Metric.ball x₀ r₁ ⊆ (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [hU]
    exact (Metric.ball_subset_ball (hr₁ρ.trans hρr₀).le).trans (Metric.ball_subset_ball hr₀R)
  have hlhs : ∫ x in Metric.ball x₀ r₁, max (W1p.value u x - l) 0 ^ 2 ≤
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ψ x ^ 2 * max (W1p.value u x - l) 0 ^ 2 :=
    MeasureTheory.setIntegral_le_setIntegral_sq_mul_of_ae_sq_eq_one (hint l (hk0.trans hkl.le))
      (ae_of_all _ (hnn l)) (hψ.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ abs_le.2 ⟨by linarith [(hψ01 (mem_range_self x)).1],
        (hψ01 (mem_range_self x)).2⟩)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
        simp [hψ1 (Metric.ball_subset_closedBall hx)])
      hsub_ball
  have hI : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ tsupport ψ,
      max (W1p.value u x - k) 0 ^ 2 ≤
      ∫ x in Metric.ball x₀ r₀, max (W1p.value u x - k) 0 ^ 2 :=
    setIntegral_mono_set ((hint k hk0).mono_set (by rw [hU]; exact Metric.ball_subset_ball hr₀R))
      (Eventually.of_forall (hnn k))
      (Eventually.of_forall fun _ hx ↦ Metric.closedBall_subset_ball hρr₀ (hψts hx.2))
  refine hlhs.trans (hstep.trans ?_)
  rw [hρr₁, ← hα]
  exact deGiorgi_step_combine hR hK hM hMK hlk hkl hα0 (integral_nonneg (hnn k)) hI

/-- Convergence of the De Giorgi iteration on `U = B_R(x₀)` above the threshold height `K > 0`. -/
private theorem ae_value_le_of_threshold
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M) (hM : 0 ≤ M)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hU : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.ball x₀ R)
    {u : W1p volume U 2} (hu : IsEnergyMinimizer σ u) {q : ℝ≥0∞} (hq : 2 ≤ q) {S : ℝ≥0}
    (hS : ∀ v ∈ w1p0Submodule volume U 2,
      eLpNorm (W1p.value v) q (volume.restrict U) ≤ S * ‖W1p.gradient v‖ₑ)
    {c : ℝ} (hc : ∀ (y₀ : EuclideanSpace ℝ (Fin (n + 1))) {r R' : ℝ}, 0 < r → r < R' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (Metric.closedBall y₀ r) ∧ tsupport ψ ⊆ Metric.closedBall y₀ R' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c / (R' - r))
    {K : ℝ} (hK : 0 < K) (hMK : Real.sqrt M * R ≤ K)
    {α : ℝ} (hα : α = 1 - 2 / q.toReal) (hα0 : 0 < α)
    {F : ℝ} (hF : F = 2 * (1600 * c ^ 2 + 32) * 4 ^ α) (_hF0 : 0 < F) (_hS0 : 0 < (S : ℝ))
    (hY0 : ∫ x in Metric.ball x₀ R, max (W1p.value u x) 0 ^ 2 ≤
      (F * (S : ℝ) ^ 2 * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α)) ^ (-α⁻¹) * (4 * 4 ^ α) ^ (-(α ^ 2)⁻¹)) :
    ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)), W1p.value u x ≤ K := by
  let Y : ℕ → ℝ := fun j ↦ ∫ x in Metric.ball x₀ (R / 2 + R / 2 ^ (j + 1)),
    max (W1p.value u x - (K - K / 2 ^ j)) 0 ^ 2
  have hlev : ∀ j : ℕ, 0 ≤ K - K / 2 ^ j := fun j ↦ by
    have : K / 2 ^ j ≤ K := div_le_self hK.le (one_le_pow₀ one_le_two); linarith
  have hnn : ∀ m : ℝ, ∀ x, 0 ≤ max (W1p.value u x - m) 0 ^ 2 := fun _ _ ↦ sq_nonneg _
  have hint : ∀ m : ℝ, 0 ≤ m → IntegrableOn (fun x ↦ max (W1p.value u x - m) 0 ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    fun m hm ↦ (W1p.memLp_posPartAbove hm u).integrable_sq
  have hb : (1 : ℝ) < 4 * 4 ^ α := by
    have := Real.one_le_rpow (x := (4 : ℝ)) (z := α) (by norm_num) hα0.le; linarith
  have hY0' : Y 0 = ∫ x in Metric.ball x₀ R, max (W1p.value u x) 0 ^ 2 := by
    simp only [Y, zero_add, pow_one, pow_zero, div_one, sub_self, sub_zero, add_halves]
  have hrec : ∀ j, Y (j + 1) ≤
      (F * (S : ℝ) ^ 2 * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α)) * (4 * 4 ^ α) ^ j * Y j ^ (1 + α) := fun j ↦ by
    have hstep := setIntegral_ball_max_sub_sq_succ_le_of_minimizer hσ_meas hσ_bdd hM hR hU hu
      hq hS hc hK hMK hα j
    have heq : 2 * (1600 * c ^ 2 + 32) * (S : ℝ) ^ 2 * 4 ^ α * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α) =
        F * (S : ℝ) ^ 2 * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α) := by rw [hF]; ring
    rwa [heq] at hstep
  have hlim := tendsto_atTop_zero_of_le_mul_pow_mul_rpow (Y := Y)
    (fun j ↦ integral_nonneg (hnn _)) hb hα0 (hY0'.trans_le hY0) hrec
  have hhalf : Metric.ball x₀ (R / 2) ⊆ (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [hU]; exact Metric.ball_subset_ball (half_le_self hR.le)
  have hZ : ∀ j, ∫ x in Metric.ball x₀ (R / 2), max (W1p.value u x - K) 0 ^ 2 ≤ Y j := fun j ↦ by
    have hr : R / 2 + R / 2 ^ (j + 1) ≤ R := by
      have : R / 2 ^ (j + 1) ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos
        (le_self_pow₀ one_le_two (Nat.succ_ne_zero j))
      linarith
    calc ∫ x in Metric.ball x₀ (R / 2), max (W1p.value u x - K) 0 ^ 2
        ≤ ∫ x in Metric.ball x₀ (R / 2), max (W1p.value u x - (K - K / 2 ^ j)) 0 ^ 2 :=
          setIntegral_mono ((hint K hK.le).mono_set hhalf) ((hint _ (hlev j)).mono_set hhalf)
            fun x ↦ pow_le_pow_left₀ (le_max_right _ _)
              (max_le_max (by have := div_nonneg hK.le (pow_nonneg zero_le_two j); linarith)
                le_rfl) 2
      _ ≤ Y j := setIntegral_mono_set ((hint _ (hlev j)).mono_set
            (by rw [hU]; exact Metric.ball_subset_ball hr)) (Eventually.of_forall (hnn _))
          (Metric.ball_subset_ball (le_add_of_nonneg_right (by positivity))).eventuallySubset
  exact MeasureTheory.ae_le_of_setIntegral_max_sub_sq_eq_zero ((hint K hK.le).mono_set hhalf)
    (le_antisymm (ge_of_tendsto' hlim hZ) (integral_nonneg (hnn _)))

/-- Pure real-number threshold monotonicity and upper bound for `K = max (√M · R) K₀`. -/
private theorem threshold_le_and_max_le_of_sobolev_level {α F b S R Y₀ K₀ D M : ℝ}
    (hα0 : 0 < α) (hF : 0 < F) (hb0 : 0 < b) (hS0 : 0 < S) (hR : 0 < R) (hY₀ : 0 ≤ Y₀)
    (hK₀ : K₀ = Real.sqrt (F ^ α⁻¹ * b ^ (α ^ 2)⁻¹) * S ^ α⁻¹ * R ^ (-α⁻¹) * Real.sqrt Y₀)
    (hK₀_eq : K₀ = D * R ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Y₀) (hK₀_pos : 0 < K₀) :
    let K := max (Real.sqrt M * R) K₀
    Y₀ ≤ (F * S ^ 2 * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α)) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹) ∧
      K ≤ max D 1 * (R ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Y₀ + Real.sqrt M * R) := by
  intro K
  have hαmul : -α * -α⁻¹ = 1 := by field_simp
  have hKpow : ((K₀ ^ 2) ^ (-α)) ^ (-α⁻¹) = K₀ ^ 2 := by
    rw [← Real.rpow_mul (by positivity), hαmul, Real.rpow_one]
  have hRpow : ((R ^ 2)⁻¹) ^ (-α⁻¹) = (R ^ α⁻¹) ^ 2 := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (x := R ^ 2) (by positivity),
      inv_inv, ← Real.rpow_pow_comm hR.le]
  have hfactor : (F * S ^ 2 * (R ^ 2)⁻¹ * (K₀ ^ 2) ^ (-α)) ^ (-α⁻¹) =
      F ^ (-α⁻¹) * (S ^ (-α⁻¹)) ^ 2 * (R ^ α⁻¹) ^ 2 * K₀ ^ 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hF.le (by positivity), ← Real.rpow_pow_comm hS0.le, hRpow, hKpow]
  have hKsq : K₀ ^ 2 = F ^ α⁻¹ * b ^ (α ^ 2)⁻¹ * (S ^ α⁻¹) ^ 2 * (R ^ (-α⁻¹)) ^ 2 * Y₀ := by
    rw [hK₀]
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ F ^ α⁻¹ * b ^ (α ^ 2)⁻¹),
      Real.sq_sqrt hY₀]
  have hthresh_eq : Y₀ =
      (F * S ^ 2 * (R ^ 2)⁻¹ * (K₀ ^ 2) ^ (-α)) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹) := by
    rw [hfactor, hKsq, Real.rpow_neg hF.le, Real.rpow_neg hb0.le,
      Real.rpow_neg hS0.le, Real.rpow_neg hR.le]; field_simp
  refine ⟨?_, ?_⟩
  · rw [hthresh_eq]
    have hK_rpow : (K ^ 2) ^ (-α) ≤ (K₀ ^ 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hK₀_pos)
        (pow_le_pow_left₀ hK₀_pos.le (le_max_right _ _) 2) (by linarith)
    have hbase_le : F * S ^ 2 * (R ^ 2)⁻¹ * (K ^ 2) ^ (-α) ≤
        F * S ^ 2 * (R ^ 2)⁻¹ * (K₀ ^ 2) ^ (-α) := by gcongr
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (neg_nonpos.2 (inv_nonneg.2 hα0.le)))
      (Real.rpow_nonneg hb0.le _)
  · have hmax_sum : K ≤ K₀ + Real.sqrt M * R :=
      max_le (le_add_of_nonneg_left hK₀_pos.le)
        (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg M) hR.le))
    have hD1 : D * (R ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Y₀) + 1 * (Real.sqrt M * R) ≤
        max D 1 * (R ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Y₀ + Real.sqrt M * R) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left D 1) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right D 1) (by positivity))
    linarith [hK₀_eq]

end DeGiorgiIteration

/-! ### Main `L² → L^∞` regularity theorems -/

section MainTheorems

/-- **One-sided interior `L² → L^∞` bound on balls.** There exists a constant `C > 0` depending
only on `n` such that for any local minimizer `u ∈ W^{1,2}(Ω)` with jointly measurable bounded
potential `|σ(x, t)| ≤ M` (`M ≥ 0`) and every ball `B_R(x₀) ⊆ Ω` (`R > 0`),
`u(x) ≤ C (R^{-(n+1)/2} (∫_{B_R(x₀)} (u⁺)²)^{1/2} + √M · R)` for a.e. `x ∈ B_{R/2}(x₀)`. -/
theorem exists_ae_value_le_sqrt_setIntegral_add_sqrt_of_ball (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume Omega 2}, IsLocalEnergyMinimizer σ u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
          0 < R → ballOpen x₀ R ≤ Omega →
          ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)),
            W1p.value u x ≤
              C * (R ^ (-(n + 1 : ℝ) / 2) *
                √(∫ y in Metric.ball x₀ R, max (W1p.value u y) 0 ^ 2) + √M * R) := by
  let d : ℕ := n + 1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_pos n
  have hd_pos : (0 : ℝ) < d := by linarith
  let δ : ℝ := (4 * (d : ℝ))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδd : δ < (d : ℝ)⁻¹ := (inv_lt_inv₀ (by positivity) hd_pos).2 (by linarith)
  have hδ2 : δ < 2⁻¹ := (inv_lt_inv₀ (by positivity) two_pos).2 (by linarith)
  let q : ℝ≥0 := Real.toNNReal (2⁻¹ - δ)⁻¹
  have hq : (q : ℝ) = (2⁻¹ - δ)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))
  have hq2 : (2 : ℝ≥0∞) < q := by
    have : (2 : ℝ) < q := by rw [hq, lt_inv_comm₀ two_pos (by linarith)]; linarith
    exact_mod_cast this
  have hα : 1 - 2 / ((q : ℝ≥0∞)).toReal = 2 * δ := by
    rw [ENNReal.coe_toReal, hq, div_inv_eq_mul]; ring
  have hα0 : 0 < 2 * δ := by positivity
  obtain ⟨c, hc0, hc⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin (n + 1)))
  let c₁ : ℝ := c + 1
  have hc₁ : ∀ (y₀ : EuclideanSpace ℝ (Fin (n + 1))) {r R' : ℝ}, 0 < r → r < R' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (Metric.closedBall y₀ r) ∧ tsupport ψ ⊆ Metric.closedBall y₀ R' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c₁ / (R' - r) := fun y₀ r R' hr hrR ↦ by
    obtain ⟨ψ, h1, h2, h3, h4, h5, -⟩ := hc y₀ hr.le hrR
    exact ⟨ψ, h1, h2, h3, h4, fun x ↦
      (h5 x).trans (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hrR).le)⟩
  let F : ℝ := 2 * (1600 * c₁ ^ 2 + 32) * 4 ^ (2 * δ)
  have hF0 : 0 < F := by positivity
  let b : ℝ := 4 * 4 ^ (2 * δ)
  have hb0 : 0 < b := by positivity
  let K_sob : ℝ := (d : ℝ)⁻¹ *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ^ (-δ) *
    ((1 - δ) / ((d : ℝ)⁻¹ - δ)) ^ (1 - δ)
  have hK_sob : 0 < K_sob := by
    have : 0 < (d : ℝ)⁻¹ - δ := sub_pos.2 hδd
    have : 0 < 1 - δ := by linarith
    have : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume
        (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos).ne' measure_ball_lt_top.ne
    positivity
  let D : ℝ := Real.sqrt (F ^ (2 * δ)⁻¹ * b ^ ((2 * δ) ^ 2)⁻¹) * K_sob ^ (2 * δ)⁻¹
  have hD : 0 < D := by positivity
  refine ⟨max D 1, lt_max_of_lt_right one_pos, ?_⟩
  intro Omega σ M hσ_meas hσ_bdd hM u hu x₀ R hR hball
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen x₀ R
  have hU_eq : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.ball x₀ R := coe_ballOpen x₀ R
  let uU : W1p volume U 2 := W1p.restrictL hball u
  have huU : IsEnergyMinimizer σ uU := (hu.mono hball).isEnergyMinimizer
  have hhalf_sub : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball (half_le_self hR.le)
  have hval_half : W1p.value uU =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] W1p.value u :=
    ae_restrict_of_ae_restrict_of_subset hhalf_sub (W1p.value_restrictL_ae hball u)
  have hint_eq : ∫ y in Metric.ball x₀ R, max (W1p.value uU y) 0 ^ 2 =
      ∫ y in Metric.ball x₀ R, max (W1p.value u y) 0 ^ 2 := by
    refine integral_congr_ae ?_; filter_upwards [W1p.value_restrictL_ae hball u] with y hy; rw [hy]
  let Y₀ : ℝ := ∫ y in Metric.ball x₀ R, max (W1p.value uU y) 0 ^ 2
  have hY₀ : 0 ≤ Y₀ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hY₀.eq_or_lt with hY₀_zero | hY₀_pos
  · have hw0 := W1p.memLp_posPartAbove (p := 2) (Omega := U) (mu := volume) le_rfl uU
    have hY₀_int0 : ∫ x in Metric.ball x₀ R, max (W1p.value uU x - 0) 0 ^ 2 = 0 := by
      simp only [sub_zero]; exact hY₀_zero.symm
    have hae_le0 := ae_restrict_of_ae_restrict_of_subset hhalf_sub
      (MeasureTheory.ae_le_of_setIntegral_max_sub_sq_eq_zero hw0.integrable_sq hY₀_int0)
    filter_upwards [hae_le0, hval_half] with x hx hxu
    rw [← hxu, ← hint_eq]
    exact hx.trans (mul_nonneg (lt_max_of_lt_right one_pos).le
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg M) hR.le)))
  · let S : ℝ≥0 := ⟨K_sob * R ^ (1 - (d : ℝ) * δ), by positivity⟩
    have hS : (S : ℝ) = K_sob * R ^ (1 - (d : ℝ) * δ) := NNReal.coe_mk _ _
    have hS0 : 0 < (S : ℝ) := by rw [hS]; positivity
    have hsob : ∀ v ∈ w1p0Submodule volume U 2,
        eLpNorm (W1p.value v) q (volume.restrict U) ≤ S * ‖W1p.gradient v‖ₑ := by
      intro v hv
      rw [← ENNReal.ofReal_coe_nnreal (p := S), hS]
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = d :=
        finrank_euclideanSpace_fin
      have h := W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball (mu := volume)
        ENNReal.ofNat_ne_top hR hU_eq hq2.le (δ := δ)
        (by rw [ENNReal.toReal_ofNat, hq, inv_inv]; ring) (by rwa [hfin]) hv
      rwa [hfin] at h
    let K₀ : ℝ := Real.sqrt (F ^ (2 * δ)⁻¹ * b ^ ((2 * δ) ^ 2)⁻¹) *
      (S : ℝ) ^ (2 * δ)⁻¹ * R ^ (-(2 * δ)⁻¹) * Real.sqrt Y₀
    have hK₀_eq : K₀ = D * R ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Y₀ := by
      have hexp : (1 - (d : ℝ) * δ) * (2 * δ)⁻¹ + -(2 * δ)⁻¹ = -(d : ℝ) / 2 := by
        simp only [δ]; field_simp; ring
      dsimp only [K₀, D]
      rw [hS, Real.mul_rpow hK_sob.le (by positivity), ← Real.rpow_mul hR.le]
      calc Real.sqrt (F ^ (2 * δ)⁻¹ * b ^ ((2 * δ) ^ 2)⁻¹) *
            (K_sob ^ (2 * δ)⁻¹ * R ^ ((1 - (d : ℝ) * δ) * (2 * δ)⁻¹)) *
            R ^ (-(2 * δ)⁻¹) * Real.sqrt Y₀
          = Real.sqrt (F ^ (2 * δ)⁻¹ * b ^ ((2 * δ) ^ 2)⁻¹) * K_sob ^ (2 * δ)⁻¹ *
              (R ^ ((1 - (d : ℝ) * δ) * (2 * δ)⁻¹) * R ^ (-(2 * δ)⁻¹)) * Real.sqrt Y₀ := by ring
        _ = Real.sqrt (F ^ (2 * δ)⁻¹ * b ^ ((2 * δ) ^ 2)⁻¹) * K_sob ^ (2 * δ)⁻¹ *
              R ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.sqrt Y₀ := by rw [← Real.rpow_add hR, hexp]
    have hK₀_pos : 0 < K₀ := by positivity
    let K : ℝ := max (Real.sqrt M * R) K₀
    obtain ⟨hthresh_le, hK_le_rhs⟩ := threshold_le_and_max_le_of_sobolev_level (n := n)
      hα0 hF0 hb0 hS0 hR hY₀ rfl hK₀_eq hK₀_pos
    have hae_K := ae_value_le_of_threshold (q := q) (S := S) (K := K) (α := 2 * δ) (F := F)
      hσ_meas hσ_bdd hM hR hU_eq huU hq2.le hsob hc₁ (lt_max_of_lt_right hK₀_pos)
      (le_max_left _ _) hα.symm hα0 rfl hF0 hS0 hthresh_le
    filter_upwards [hae_K, hval_half] with x hx hxu
    rw [← hxu, ← hint_eq]; simpa only [Nat.cast_add, Nat.cast_one] using hx.trans hK_le_rhs

/-- **Two-sided interior `L² → L^∞` bound on balls.** There exists a constant `C > 0` depending
only on `n` such that for any local minimizer `u ∈ W^{1,2}(Ω)` with jointly measurable bounded
potential `|σ(x, t)| ≤ M` (`M ≥ 0`) and every ball `B_R(x₀) ⊆ Ω` (`R > 0`),
`|u(x)| ≤ C (R^{-(n+1)/2} (∫_{B_R(x₀)} u²)^{1/2} + √M · R)` for a.e. `x ∈ B_{R/2}(x₀)`. -/
theorem exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_of_ball (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume Omega 2}, IsLocalEnergyMinimizer σ u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
          0 < R → ballOpen x₀ R ≤ Omega →
          ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)),
            |W1p.value u x| ≤
              C * (R ^ (-(n + 1 : ℝ) / 2) *
                √(∫ y in Metric.ball x₀ R, W1p.value u y ^ 2) + √M * R) := by
  obtain ⟨C, hC, hbound⟩ := exists_ae_value_le_sqrt_setIntegral_add_sqrt_of_ball n
  refine ⟨C, hC, ?_⟩
  intro Omega σ M hσ_meas hσ_bdd hM u hu x₀ R hR hball
  have hball_set : Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hball
  have hhalf_set : Metric.ball x₀ (R / 2) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (Metric.ball_subset_ball (half_le_self hR.le)).trans hball_set
  have hsq_le : ∀ w : W1p volume Omega 2,
      ∫ y in Metric.ball x₀ R, max (W1p.value w y) 0 ^ 2 ≤
        ∫ y in Metric.ball x₀ R, W1p.value w y ^ 2 := fun w ↦ by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Lp.memLp (W1p.value w)).mono_measure (Measure.restrict_mono hball_set le_rfl)).integrable_sq
      (ae_of_all _ fun y ↦ ?_)
    calc max (W1p.value w y) 0 ^ 2 ≤ |W1p.value w y| ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
      _ = W1p.value w y ^ 2 := sq_abs _
  have hneg_meas : Measurable (Function.uncurry (fun x t ↦ σ x (-t))) :=
    hσ_meas.comp (measurable_fst.prodMk measurable_snd.neg)
  have hpos := hbound hσ_meas hσ_bdd hM hu hR hball
  have hneg := hbound hneg_meas (fun x t ↦ hσ_bdd x (-t)) hM
    (isLocalEnergyMinimizer_neg hu) hR hball
  have hneg_ae := W1p.value_neg_ae u
  have hint_neg : ∫ y in Metric.ball x₀ R, W1p.value (-u) y ^ 2 =
      ∫ y in Metric.ball x₀ R, W1p.value u y ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_set hneg_ae] with y hy
    rw [hy, Pi.neg_apply, neg_sq]
  have h1 : C * (R ^ (-(n + 1 : ℝ) / 2) *
      √(∫ y in Metric.ball x₀ R, max (W1p.value u y) 0 ^ 2) + √M * R) ≤
      C * (R ^ (-(n + 1 : ℝ) / 2) *
        √(∫ y in Metric.ball x₀ R, W1p.value u y ^ 2) + √M * R) :=
    mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsq_le u)) (by positivity)) _) hC.le
  have h2 : C * (R ^ (-(n + 1 : ℝ) / 2) *
      √(∫ y in Metric.ball x₀ R, max (W1p.value (-u) y) 0 ^ 2) + √M * R) ≤
      C * (R ^ (-(n + 1 : ℝ) / 2) *
        √(∫ y in Metric.ball x₀ R, W1p.value u y ^ 2) + √M * R) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((hsq_le (-u)).trans_eq hint_neg)) (by positivity)) _) hC.le
  filter_upwards [hpos, hneg, ae_restrict_of_ae_restrict_of_subset hhalf_set hneg_ae]
    with x hxp hxn hx_eq
  rw [hx_eq, Pi.neg_apply] at hxn; rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Unit-ball `L² → L^∞` bound with spatially dependent bounded potential.** There exists a
universal constant `C > 0` depending only on `n` such that every local minimizer
`u ∈ W^{1,2}(B_1(0))` for a jointly measurable potential with `|σ(x, t)| ≤ M` (`M ≥ 0`) satisfies
`|u(x)| ≤ C (‖u‖_{L²(B_1(0))} + √M)` for almost every `x ∈ B_{1/2}(0)`. -/
theorem exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)),
            |W1p.value u x| ≤
              C * (√(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
                W1p.value u y ^ 2) + √M) := by
  obtain ⟨C, hC, hbound⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_of_ball n
  refine ⟨C, hC, ?_⟩
  intro σ M hσ_meas hσ_bdd hM u hu
  simpa only [Real.one_rpow, one_mul, mul_one] using hbound hσ_meas hσ_bdd hM hu zero_lt_one le_rfl

/-- **Unit-ball `L² → L^∞` bound with autonomous bounded potential.** There exists a universal
constant `C > 0` depending only on `n` such that every local minimizer `u ∈ W^{1,2}(B_1(0))` for a
measurable autonomous potential `σ : ℝ → ℝ` with `|σ(t)| ≤ M` (`M ≥ 0`) satisfies
`|u(x)| ≤ C (‖u‖_{L²(B_1(0))} + √M)` for almost every `x ∈ B_{1/2}(0)`. -/
theorem exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_autonomous (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ}, Measurable σ → (∀ t, |σ t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer (fun _ ↦ σ) u →
          ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)),
            |W1p.value u x| ≤
              C * (√(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
                W1p.value u y ^ 2) + √M) := by
  obtain ⟨C, hC, hbound⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one n
  refine ⟨C, hC, ?_⟩
  intro σ M hσ_meas hσ_bdd hM u hu
  exact hbound (σ := fun _ t ↦ σ t) (hσ_meas.comp measurable_snd) (fun _ t ↦ hσ_bdd t) hM hu

/-- Non-vacuity witness: the zero minimizer for the zero potential on `B_1(0)` satisfies the
hypotheses and conclusion of `exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one`. -/
theorem isLocalEnergyMinimizer_zero_zero_satisfies_L2ToLInfty (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)),
        |W1p.value (0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2) x| ≤
          C * (√(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            W1p.value (0 : W1p volume
              (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2) y ^ 2) + √(0 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one n
  exact ⟨C, hC, hbound (σ := fun _ _ ↦ (0 : ℝ)) (M := 0) measurable_const
    (fun _ _ ↦ by simp) le_rfl isLocalEnergyMinimizer_zero_zero⟩

end MainTheorems

end Papers.arxiv_2508_14736
