module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.ClusterProperties
public import Papers.arxiv_2509_05765.LqProximal

import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Verification of Proposition 5.2(i) and Conditions `(C1)` and `(C3)` for `ℓ_q^q`

Formalizes `Eq. (31)`(i), Proposition 5.2(i), and the
Section 5 Remark verifying `(C1)` and `(C3)` for `g(x) = λ ‖x‖_q^q` (`0 ≤ λ`, `0 < q < 1`,
including `q = 1/2, 2/3`) on `EuclideanSpace ℝ (Fin n)` from Yuqia Wu, Pengcheng Wu, Yaohua Hu,
Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular Optimization
Problems* (`arXiv:2509.05765v1`), under standard Lean axioms.

- Coordinatewise decomposition, `C²` smoothness away from `τ(γ, λ, q)`, and root equations
  (`q = 1/2, 2/3`): `mem_highOrderProxOp_lqQuasiNormReg_iff`, `proxSelection_lqQuasiNormReg_apply`,
  `contDiffAt_proxSelection_lqQuasiNormReg_of_abs_ne`,
  `proxSelection_lqQuasiNormReg_half_poly_root`,
  `proxSelection_lqQuasiNormReg_two_thirds_poly_root`.
- Unconditional modulus bound `r < L̃` and jump avoidance: `abs_coord_ge_lqJumpPoint_of_mem_pgMap`,
  `hasProxModulusLtAt_lqQuasiNormReg_of_mem_pgMap`, `isClusterProxModulusBounded_lqQuasiNormReg`,
  `abs_sub_smul_grad_ne_lqJumpThreshold`.
- Proposition 5.2(i) (`Final_version.tex:898-907`) and `(C1)`/`(C3)` (`Final_version.tex:885-894`):
  `prop_exam_proxmap_lqQuasiNormReg`, `hasCalmGenHessian_lqQuasiNormReg`,
  `hasOrderSemismoothResidual_lqQuasiNormReg`, and `_half` / `_two_thirds` specializations.
  Source clarifications: None.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Coordinatewise Proximal Decomposition and `C²` Smoothness -/

section CoordinatewiseProx

variable {n : ℕ}

private lemma lqQuasiNormReg_proxObj_eq_sum (lam q γ : ℝ) (u z : EuclideanSpace ℝ (Fin n)) :
    highOrderProxObj (lqQuasiNormReg lam q) 2 γ u z =
      ((∑ i : Fin n, ((z i - u i) ^ 2 / (2 * γ) + lam * |z i| ^ q) : ℝ) : EReal) := by
  rw [highOrderProxObj_apply, lqQuasiNormReg_apply, ← EReal.coe_add, Real.rpow_two,
    EuclideanSpace.norm_sq_eq]
  congr 1; simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_div]
  rw [add_comm, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring_nf

private lemma lqScalarReg_proxObj_eq (lam q γ a t : ℝ) :
    highOrderProxObj (lqScalarReg lam q) 2 γ a t =
      (((t - a) ^ 2 / (2 * γ) + lam * |t| ^ q : ℝ) : EReal) := by
  rw [highOrderProxObj_apply, lqScalarReg_apply, ← EReal.coe_add, Real.norm_eq_abs,
    Real.rpow_two, sq_abs]; congr 1; ring_nf

/-- Coordinatewise characterization of the proximal operator `𝒫_γ(λ ‖·‖_q^q)`. -/
theorem mem_highOrderProxOp_lqQuasiNormReg_iff {lam q γ : ℝ} {u p : EuclideanSpace ℝ (Fin n)} :
    p ∈ highOrderProxOp (lqQuasiNormReg lam q) 2 γ u ↔
      ∀ i : Fin n, p i ∈ highOrderProxOp (lqScalarReg lam q) 2 γ (u i) := by
  constructor
  · intro hp i
    have hmin := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp)
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [lqScalarReg_proxObj_eq]; exact EReal.coe_ne_bot _)
      (by rw [lqScalarReg_proxObj_eq]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun s ↦ ?_)
    let z : EuclideanSpace ℝ (Fin n) := p + (s - p i) • EuclideanSpace.single i (1 : ℝ)
    have hzc : ∀ j, z j = if j = i then s else p j := fun j ↦ by
      by_cases hji : j = i <;> simp [z, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hji]
    have hle := hmin z
    rw [lqQuasiNormReg_proxObj_eq_sum, lqQuasiNormReg_proxObj_eq_sum, EReal.coe_le_coe_iff] at hle
    let f₀ : ℝ → Fin n → ℝ := fun t j ↦ (t - u j) ^ 2 / (2 * γ) + lam * |t| ^ q
    have hrest : ∑ j ∈ Finset.univ.erase i, f₀ (z j) j = ∑ j ∈ Finset.univ.erase i, f₀ (p j) j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hzc j, ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.1 hj).1 h).elim]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f₀ (p j) j) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ f₀ (z j) j) (Finset.mem_univ i),
      hrest, hzc i, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hle
    rw [lqScalarReg_proxObj_eq, lqScalarReg_proxObj_eq, EReal.coe_le_coe_iff]
    exact le_of_add_le_add_right hle
  · intro hp
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [lqQuasiNormReg_proxObj_eq_sum]; exact EReal.coe_ne_bot _)
      (by rw [lqQuasiNormReg_proxObj_eq_sum]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun z ↦ ?_)
    rw [lqQuasiNormReg_proxObj_eq_sum, lqQuasiNormReg_proxObj_eq_sum, EReal.coe_le_coe_iff]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp (hp i)) (z i)
    rwa [lqScalarReg_proxObj_eq, lqScalarReg_proxObj_eq, EReal.coe_le_coe_iff] at hi

private lemma highOrderProxOp_lqQuasiNormReg_eq_singleton_of_coord {lam q γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, highOrderProxOp (lqScalarReg lam q) 2 γ (u i) = {p i}) :
    highOrderProxOp (lqQuasiNormReg lam q) 2 γ u = {WithLp.toLp 2 p} := by
  ext z; rw [mem_highOrderProxOp_lqQuasiNormReg_iff, Set.mem_singleton_iff]
  simp_rw [hp, Set.mem_singleton_iff]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (funext h), fun h i ↦ congrArg (fun w ↦ w i) h⟩

/-- For `λ = 0` and `γ > 0`, the scalar proximal operator reduces to `{a}`. -/
theorem highOrderProxOp_lqScalarReg_zero {q γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    highOrderProxOp (lqScalarReg 0 q) 2 γ a = {a} := by
  have ha : a ∈ highOrderProxOp (lqScalarReg 0 q) 2 γ a := mem_highOrderProxOp_of_isMinOn
    (by rw [lqScalarReg_proxObj_eq]; exact EReal.coe_ne_bot _)
    (by rw [lqScalarReg_proxObj_eq]; exact EReal.coe_ne_top _) (isMinOn_univ_iff.2 fun t ↦ by
      rw [lqScalarReg_proxObj_eq, lqScalarReg_proxObj_eq, EReal.coe_le_coe_iff]
      simp only [sub_self, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]
      exact div_nonneg (sq_nonneg _) (by positivity))
  ext t; rw [Set.mem_singleton_iff]; refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ ha⟩
  have hle := (mem_highOrderProxOp_iff.1 ht).2.2.le.trans (highOrderMoreauEnv_le _ _ _ a a)
  rw [lqScalarReg_proxObj_eq, lqScalarReg_proxObj_eq, EReal.coe_le_coe_iff] at hle
  simp only [zero_mul, add_zero, sub_self, zero_pow two_ne_zero, zero_div] at hle
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    ((div_nonpos_iff.1 hle).elim (fun h ↦ absurd h.2 (by linarith)) (fun h ↦ h.1)) (sq_nonneg _)))

/-- For `λ = 0` and `γ > 0`, `𝒫_γ(0)(u) = {u}`. -/
theorem highOrderProxOp_lqQuasiNormReg_zero {q γ : ℝ} (hγ : 0 < γ)
    (u : EuclideanSpace ℝ (Fin n)) :
    highOrderProxOp (lqQuasiNormReg (n := n) 0 q) 2 γ u = {u} := by
  simpa using highOrderProxOp_lqQuasiNormReg_eq_singleton_of_coord
    fun i ↦ highOrderProxOp_lqScalarReg_zero (q := q) hγ (u i)

@[simp]
theorem proxSelection_lqQuasiNormReg_zero {q γ : ℝ} (hγ : 0 < γ)
    (u : EuclideanSpace ℝ (Fin n)) : proxSelection (lqQuasiNormReg (n := n) 0 q) γ u = u :=
  proxSelection_eq_of_eq_singleton (highOrderProxOp_lqQuasiNormReg_zero hγ u)

/-- When `0 < λ`, `q ∈ (0, 1)`, `0 < γ`, and `|u_i| ≠ τ(γ, λ, q)` for all `i`, `𝒫_γ(λ‖·‖_q^q)(u)`
is the coordinatewise `proxSelection` singleton. -/
theorem highOrderProxOp_lqQuasiNormReg_eq_singleton_of_abs_ne {lam q γ : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i : Fin n, |u i| ≠ lqJumpThreshold γ lam q) :
    highOrderProxOp (lqQuasiNormReg lam q) 2 γ u =
      {WithLp.toLp 2 fun i ↦ proxSelection (lqScalarReg lam q) γ (u i)} := by
  refine highOrderProxOp_lqQuasiNormReg_eq_singleton_of_coord fun i ↦ ?_
  rcases lt_or_gt_of_ne (hu i) with hlt | hgt
  · rw [proxSelection_lqScalarReg_eq_zero_of_abs_lt hγ hlam hq hlt]
    exact highOrderProxOp_lqScalarReg_eq_zero_of_abs_lt hγ hlam hq hlt
  · obtain ⟨t, ⟨_, _, hp⟩, _⟩ := highOrderProxOp_lqScalarReg_eq_singleton_of_abs_gt hγ hlam hq hgt
    rw [hp, proxSelection_eq_of_eq_singleton hp]

/-- Coordinatewise representation of `proxSelection (lqQuasiNormReg lam q) γ u` whenever every
scalar proximal set is a singleton. -/
theorem proxSelection_lqQuasiNormReg_apply {lam q γ : ℝ} (hlam : 0 ≤ lam) (hq : 0 ≤ q)
    (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ i : Fin n, (highOrderProxOp (lqScalarReg lam q) 2 γ (u i)).Subsingleton) :
    proxSelection (lqQuasiNormReg lam q) γ u =
      WithLp.toLp 2 fun i ↦ proxSelection (lqScalarReg lam q) γ (u i) := by
  refine proxSelection_eq_of_eq_singleton
    (highOrderProxOp_lqQuasiNormReg_eq_singleton_of_coord fun i ↦ ?_)
  have hne : (highOrderProxOp (lqScalarReg lam q) 2 γ (u i)).Nonempty :=
    nonempty_highOrderProxOp (isProperPotential_lqScalarReg lam q)
      (lowerSemicontinuous_lqScalarReg lam hq) one_lt_two hγ
      (by rw [highOrderProxThreshold_lqScalarReg hlam q]; exact ENNReal.coe_lt_top) (u i)
  ext t; rw [Set.mem_singleton_iff]
  exact ⟨fun ht ↦ hsub i ht (proxSelection_mem hne), fun ht ↦ ht ▸ proxSelection_mem hne⟩

/-- Coordinatewise formula for `proxSelection (lqQuasiNormReg lam q) γ u` away from the jump
threshold. -/
theorem proxSelection_lqQuasiNormReg_eq_of_abs_ne {lam q γ : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i : Fin n, |u i| ≠ lqJumpThreshold γ lam q) :
    proxSelection (lqQuasiNormReg lam q) γ u =
      WithLp.toLp 2 fun i ↦ proxSelection (lqScalarReg lam q) γ (u i) :=
  proxSelection_eq_of_eq_singleton
    (highOrderProxOp_lqQuasiNormReg_eq_singleton_of_abs_ne hlam hq hγ hu)

/-- For `λ = 0` and `γ > 0`, `proxSelection (lqQuasiNormReg 0 q) γ` is `C²` everywhere. -/
theorem contDiffAt_proxSelection_lqQuasiNormReg_zero {q γ : ℝ} (hγ : 0 < γ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 2 (proxSelection (lqQuasiNormReg (n := n) 0 q) γ) u := by
  rw [show proxSelection (lqQuasiNormReg (n := n) 0 q) γ = id from
    funext (proxSelection_lqQuasiNormReg_zero hγ)]; exact contDiffAt_id

/-- Away from the jump thresholds `|u_i| = τ(γ, λ, q)`, `proxSelection (lqQuasiNormReg lam q) γ` is
locally `C²`. -/
theorem contDiffAt_proxSelection_lqQuasiNormReg_of_abs_ne {lam q γ : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i : Fin n, |u i| ≠ lqJumpThreshold γ lam q) :
    ContDiffAt ℝ 2 (proxSelection (lqQuasiNormReg lam q) γ) u := by
  have hU : IsOpen (⋂ i : Fin n,
      {w : EuclideanSpace ℝ (Fin n) | |w i| ≠ lqJumpThreshold γ lam q}) :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_ne.preimage (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i))
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  refine (e.toContinuousLinearMap.contDiff.contDiffAt.comp u (contDiffAt_pi.2 fun i ↦
    (contDiffAt_proxSelection_lqScalarReg_of_abs_ne hγ hlam hq (hu i)).comp u
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt)
    ).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds (Set.mem_iInter.2 hu)] with w hw
  exact proxSelection_lqQuasiNormReg_eq_of_abs_ne hlam hq hγ (Set.mem_iInter.1 hw)

private lemma lq_poly_root_aux {lam q γ : ℝ} (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ∀ i : Fin n, |u i| ≠ lqJumpThreshold γ lam q)
    {i : Fin n} (hi : lqJumpThreshold γ lam q < |u i|) :
    ∃ t : ℝ, lqJumpPoint γ lam q < t ∧ lqScalarPhi γ lam q t = |u i| ∧
      |proxSelection (lqQuasiNormReg lam q) γ u i| = t := by
  obtain ⟨t, ⟨ht_gt, ht_phi, ht_eq⟩, _⟩ := proxSelection_lqScalarReg_eq_of_abs_gt hγ hlam hq hi
  have hu_ne : u i ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hi; linarith [lqJumpThreshold_pos hγ hlam hq]
  refine ⟨t, ht_gt, ht_phi, ?_⟩
  rw [proxSelection_lqQuasiNormReg_eq_of_abs_ne hlam hq hγ hu,
    show (WithLp.toLp 2 (fun j ↦ proxSelection (lqScalarReg lam q) γ (u j)) :
      EuclideanSpace ℝ (Fin n)) i = proxSelection (lqScalarReg lam q) γ (u i) from rfl,
    ht_eq, abs_mul, abs_of_pos ((lqJumpPoint_pos hγ hlam hq).trans ht_gt)]
  rcases Real.sign_apply_eq_of_ne_zero (u i) hu_ne with hs | hs <;> simp [hs]

/-- Explicit cubic root equation for `q = 1 / 2` in Proposition 5.2(i). -/
theorem proxSelection_lqQuasiNormReg_half_poly_root {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ∀ i : Fin n, |u i| ≠ lqJumpThreshold γ lam (1 / 2))
    {i : Fin n} (hi : lqJumpThreshold γ lam (1 / 2) < |u i|) :
    let p := proxSelection (lqQuasiNormReg lam (1 / 2)) γ u
    let s : ℝ := Real.sqrt |p i|
    2 * s ^ 3 - 2 * |u i| * s + γ * lam = 0 := by
  obtain ⟨t, ht_gt, ht_phi, hp⟩ := lq_poly_root_aux hlam ⟨by norm_num, by norm_num⟩ hγ hu hi
  intro p s; change 2 * (Real.sqrt |p i|) ^ 3 - 2 * |u i| * Real.sqrt |p i| + γ * lam = 0
  rw [show |p i| = t from hp]; exact lqScalar_half_poly_root hγ hlam ht_gt ht_phi

/-- Explicit quartic root equation for `q = 2 / 3` in Proposition 5.2(i). -/
theorem proxSelection_lqQuasiNormReg_two_thirds_poly_root {lam γ : ℝ} (hlam : 0 < lam)
    (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i : Fin n, |u i| ≠ lqJumpThreshold γ lam (2 / 3))
    {i : Fin n} (hi : lqJumpThreshold γ lam (2 / 3) < |u i|) :
    let p := proxSelection (lqQuasiNormReg lam (2 / 3)) γ u
    let s : ℝ := |p i| ^ (1 / 3 : ℝ)
    3 * s ^ 4 - 3 * |u i| * s + 2 * γ * lam = 0 := by
  obtain ⟨t, ht_gt, ht_phi, hp⟩ := lq_poly_root_aux hlam ⟨by norm_num, by norm_num⟩ hγ hu hi
  intro p s
  change 3 * (|p i| ^ (1 / 3 : ℝ)) ^ 4 - 3 * |u i| * |p i| ^ (1 / 3 : ℝ) + 2 * γ * lam = 0
  rw [show |p i| = t from hp]; exact lqScalar_two_thirds_poly_root hγ hlam ht_gt ht_phi

end CoordinatewiseProx

/-! ### Cluster-Point Prox-Regularity Modulus and Jump-Threshold Separation -/

section ModulusAndJumpAvoidance

variable {n : ℕ}

private lemma abs_rpow_hasDerivAt_of_ne_zero (q : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * Real.sign t * |t| ^ (q - 1)) t := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · refine (((Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_ne_zero.2 ht))).comp t
      (hasDerivAt_neg t)).congr_deriv
      (by rw [Real.sign_of_neg hn, abs_of_neg hn]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hn] with s hs; simp [abs_of_neg hs]
  · refine ((Real.hasDerivAt_rpow_const (p := q) (Or.inl ht)).congr_deriv
      (by rw [Real.sign_of_pos hp, abs_of_pos hp]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with s hs; rw [abs_of_pos hs]

private lemma real_sign_mul_abs (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- At any fixed point `x ∈ 𝒯_γ(x)` (`0 < λ`, `q ∈ (0, 1)`, `γ > 0`), every nonzero coordinate
`x_i ≠ 0` satisfies the Euler–Lagrange identity, `t₀(γ, λ, q) ≤ |x_i|`, and the curvature bound
`λ q (1 - q) |x_i|^(q - 2) ≤ q / (2 γ)`. -/
theorem abs_coord_ge_lqJumpPoint_of_mem_pgMap {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam q γ : ℝ} (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ pgMap f (lqQuasiNormReg lam q) γ x)
    {i : Fin n} (hxi : x i ≠ 0) :
    -(gradient f x i) = lam * q * Real.sign (x i) * |x i| ^ (q - 1) ∧
      lqJumpPoint γ lam q ≤ |x i| ∧
      lam * q * (1 - q) * |x i| ^ (q - 2) ≤ q / (2 * γ) := by
  have hq0 : 0 < q := hq.1
  have h1q : 0 < 1 - q := sub_pos.2 hq.2; have h2q : 0 < 2 - q := by linarith [hq.2]
  have hx_i := mem_highOrderProxOp_lqQuasiNormReg_iff.1 (mem_pgMap_iff.1 hx) i
  let u : ℝ := (x - γ • gradient f x) i
  have hmin : IsMinOn (fun s : ℝ ↦ (s - u) ^ 2 / (2 * γ) + lam * |s| ^ q) Set.univ (x i) :=
    isMinOn_univ_iff.2 fun s ↦ by
      have hle := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx_i) s
      rwa [lqScalarReg_proxObj_eq, lqScalarReg_proxObj_eq, EReal.coe_le_coe_iff] at hle
  have hd_quad : HasDerivAt (fun s : ℝ ↦ (s - u) ^ 2 / (2 * γ)) ((x i - u) / γ) (x i) :=
    ((((hasDerivAt_id (x i)).sub_const u).pow 2).div_const (2 * γ)).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat]; field_simp [hγ.ne']; ring)
  have hd_pow : HasDerivAt (fun s : ℝ ↦ lam * |s| ^ q)
      (lam * q * Real.sign (x i) * |x i| ^ (q - 1)) (x i) := by
    simpa [mul_assoc] using (abs_rpow_hasDerivAt_of_ne_zero q hxi).const_mul lam
  have hd_zero :=
    IsLocalMin.hasDerivAt_eq_zero (hmin.isLocalMin Filter.univ_mem) (hd_quad.add hd_pow)
  have hgrad : -(gradient f x i) = lam * q * Real.sign (x i) * |x i| ^ (q - 1) := by
    have hud : (x i - u) / γ = gradient f x i := by
      dsimp only [u]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hγ.ne']; ring
    rw [hud] at hd_zero; linarith
  have habs_pos : 0 < |x i| := abs_pos.2 hxi
  have hu_eq : u = x i + γ * (lam * q * Real.sign (x i) * |x i| ^ (q - 1)) := by
    dsimp only [u]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rw [← hgrad]; ring
  have hmul : x i * u = |x i| ^ 2 + γ * lam * q * |x i| ^ q := by
    have hs1 : |x i| * |x i| ^ (q - 1) = |x i| ^ q := by
      calc |x i| * |x i| ^ (q - 1) = |x i| ^ (1 : ℝ) * |x i| ^ (q - 1) := by rw [Real.rpow_one]
        _ = |x i| ^ q := by rw [← Real.rpow_add habs_pos, add_sub_cancel]
    have hs2 : x i * Real.sign (x i) = |x i| := by
      rcases lt_or_gt_of_ne hxi with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [hu_eq, show x i * (x i + γ * (lam * q * Real.sign (x i) * |x i| ^ (q - 1))) =
      x i ^ 2 + γ * lam * q * (x i * Real.sign (x i) * |x i| ^ (q - 1)) by ring,
      sq_abs, hs2, hs1]
  have hpow : 2 * γ * lam * (1 - q) ≤ |x i| ^ (2 - q) := by
    have h1 : (x i - u) ^ 2 / (2 * γ) + lam * |x i| ^ q ≤ u ^ 2 / (2 * γ) := by
      simpa [abs_zero, Real.zero_rpow hq0.ne'] using isMinOn_univ_iff.1 hmin 0
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * γ by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at h2
    have hsq : |x i| ^ (2 - q) * |x i| ^ q = |x i| ^ 2 := by
      rw [← Real.rpow_add habs_pos, show (2 - q) + q = (2 : ℝ) by ring, Real.rpow_two]
    exact le_of_mul_le_mul_right (by linarith [hmul, (sq_abs (x i)).symm, hsq])
      (Real.rpow_pos_of_pos habs_pos q)
  have hjpt : lqJumpPoint γ lam q ≤ |x i| := by
    have h := Real.rpow_le_rpow (by positivity) hpow (one_div_pos.2 h2q).le
    rw [lqJumpPoint_def]
    rwa [← Real.rpow_mul habs_pos.le, mul_one_div_cancel h2q.ne', Real.rpow_one] at h
  have hcurv : lam * q * (1 - q) * |x i| ^ (q - 2) ≤ q / (2 * γ) := by
    have hneg : |x i| ^ (q - 2) ≤ (2 * γ * lam * (1 - q))⁻¹ := by
      rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg habs_pos.le,
        inv_le_inv₀ (Real.rpow_pos_of_pos habs_pos _) (by positivity)]; exact hpow
    calc lam * q * (1 - q) * |x i| ^ (q - 2)
        ≤ lam * q * (1 - q) * (2 * γ * lam * (1 - q))⁻¹ :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = q / (2 * γ) := by field_simp [hlam.ne', h1q.ne', hγ.ne']
  exact ⟨hgrad, hjpt, hcurv⟩

/-- Unconditional verification of `HasProxModulusLtAt` for `lqQuasiNormReg lam q` at any
fixed point `x ∈ 𝒯_γ(x)` with `γ > L̃⁻¹`. -/
theorem hasProxModulusLtAt_lqQuasiNormReg_of_mem_pgMap {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam q lTilde γ : ℝ} (hlam : 0 ≤ lam) (hq : q ∈ Set.Ioo 0 1) (hlTilde : 0 < lTilde)
    (hγ : lTilde⁻¹ < γ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ pgMap f (lqQuasiNormReg lam q) γ x) :
    HasProxModulusLtAt f (lqQuasiNormReg lam q) lTilde x := by
  rw [hasProxModulusLtAt_iff]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · refine ⟨1, zero_lt_one, 0, hlTilde, fun z _ z' _ _ v hv ↦ ?_⟩
    have hfun : lqQuasiNormReg (n := n) 0 q = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext w; simp [lqQuasiNormReg_apply]
    have hlim : innerSL ℝ v ∈
        limitingSubdiff (fun _ : EuclideanSpace ℝ (Fin n) ↦ ((0 : ℝ) : EReal)) z := by
      rw [← hfun]; exact mem_innerLimitingSubdiff_iff.1 hv.1
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const, fderiv_const_apply,
      Set.mem_singleton_iff] at hlim
    simp [innerSL_inj.1 (hlim.trans (map_zero (innerSL ℝ)).symm)]
  · have hγ_pos : 0 < γ := (inv_pos.2 hlTilde).trans hγ
    have hr_lt : ∀ i : Fin n, x i ≠ 0 → lam * q * (1 - q) * |x i| ^ (q - 2) < lTilde / 2 :=
      fun i hxi ↦ (abs_coord_ge_lqJumpPoint_of_mem_pgMap hlam_pos hq hγ_pos hx hxi).2.2.trans_lt
        ((div_lt_div_of_pos_right hq.2 (by positivity)).trans (by
          have h1 : γ⁻¹ < lTilde := by rwa [inv_lt_comm₀ hγ_pos hlTilde]
          linarith [show (1 : ℝ) / (2 * γ) = γ⁻¹ / 2 by ring]))
    obtain ⟨ε, hε, hmin⟩ := exists_quad_minorant_lqQuasiNormReg_of_pos hlam_pos hq
      x (-gradient f x) (half_pos hlTilde).le hr_lt
    refine ⟨ε, hε, lTilde / 2, half_lt_self hlTilde, fun z hz z' hz' _ v hv ↦ ?_⟩
    rw [← EReal.coe_toReal (lqQuasiNormReg_ne_top lam q z') (lqQuasiNormReg_ne_bot lam q z'),
      EReal.coe_le_coe_iff]; exact hmin z hz z' hz' v hv

/-- Unconditional verification of `IsClusterProxModulusBounded` for `g = λ ‖·‖_q^q` along any
bounded `PGSSN` run. -/
theorem isClusterProxModulusBounded_lqQuasiNormReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam q β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ}
    (hlam : 0 ≤ lam) (hq : q ∈ Set.Ioo 0 1)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam q) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam q) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    IsClusterProxModulusBounded f (lqQuasiNormReg lam q) lTilde x := by
  rw [isClusterProxModulusBounded_iff]; intro xStar hxStar
  obtain ⟨γStar, hγStar_mem, hres⟩ := mem_seqClusterSet_stationary hreg
    (isProxRegularObjective_lqQuasiNormReg (n := n) hlam hq L) hrun hbdd hxStar
  have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
  rcases isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1 with ⟨_, _, hα, _, hlTilde, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_lt : lTilde⁻¹ < γStar :=
    (inv_strictAnti₀ (by linarith) (by linarith : L + α < lTilde)).trans_le
      (by simpa [one_div] using hγStar_mem.1)
  exact hasProxModulusLtAt_lqQuasiNormReg_of_mem_pgMap hlam hq hlTilde_pos hinv_lt
    ((zero_mem_pgResidualSet_iff ((inv_pos.2 hlTilde_pos).trans hinv_lt).ne').1 hres)

/-- At any proximal-gradient fixed point `x ∈ 𝒯_γ(x)` with `γ > L̃⁻¹` and `0 < λ`, the asymptotic
gradient step `u_* = x - L̃⁻¹ ∇f(x)` avoids `τ(L̃⁻¹, λ, q)` in every coordinate. -/
theorem abs_sub_smul_grad_ne_lqJumpThreshold {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam q lTilde γ : ℝ} (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hlTilde : 0 < lTilde)
    (hγ : lTilde⁻¹ < γ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ pgMap f (lqQuasiNormReg lam q) γ x) (i : Fin n) :
    |(x - lTilde⁻¹ • gradient f x) i| ≠ lqJumpThreshold lTilde⁻¹ lam q := by
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde
  have hγ_pos : 0 < γ := hinv_pos.trans hγ
  have hq0 : 0 < q := hq.1
  have h1q : 0 < 1 - q := sub_pos.2 hq.2; have h2q : 0 < 2 - q := by linarith [hq.2]
  by_cases hxi : x i = 0
  · have hx_i : (0 : ℝ) ∈ highOrderProxOp (lqScalarReg lam q) 2 γ (-(γ * gradient f x i)) := by
      simpa [hxi, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
        mem_highOrderProxOp_lqQuasiNormReg_iff.1 (mem_pgMap_iff.1 hx) i
    have hle_thr : |-(γ * gradient f x i)| ≤ lqJumpThreshold γ lam q := by
      by_contra hgt; push Not at hgt
      obtain ⟨t, ⟨ht_gt, _, hsing⟩, _⟩ :=
        highOrderProxOp_lqScalarReg_eq_singleton_of_abs_gt hγ_pos hlam hq hgt
      rw [hsing, Set.mem_singleton_iff] at hx_i
      have ht_pos : 0 < t := (lqJumpPoint_pos hγ_pos hlam hq).trans ht_gt
      have hu_ne : -(γ * gradient f x i) ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hgt; linarith [lqJumpThreshold_pos hγ_pos hlam hq]
      rcases Real.sign_apply_eq_of_ne_zero _ hu_ne with hs | hs
      · rw [hs, neg_one_mul] at hx_i; linarith
      · rw [hs, one_mul] at hx_i; linarith
    have hu_eq : |(x - lTilde⁻¹ • gradient f x) i| = (lTilde⁻¹ / γ) * |-(γ * gradient f x i)| := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hxi, zero_sub]
      rw [← abs_of_pos (div_pos hinv_pos hγ_pos), ← abs_mul]; congr 1; field_simp [hγ_pos.ne']
    have hexp : 1 / (2 - q) < 1 := (div_lt_one h2q).2 (by linarith [hq.2])
    have hr_lt : lTilde⁻¹ / γ < (lTilde⁻¹ / γ) ^ (1 / (2 - q)) := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
        (div_pos hinv_pos hγ_pos) ((div_lt_one hγ_pos).2 hγ) hexp
    have hthr : lqJumpThreshold lTilde⁻¹ lam q =
        (lTilde⁻¹ / γ) ^ (1 / (2 - q)) * lqJumpThreshold γ lam q := by
      rw [lqJumpThreshold_def, lqJumpThreshold_def, lqJumpPoint_def, lqJumpPoint_def,
        show 2 * lTilde⁻¹ * lam * (1 - q) = (lTilde⁻¹ / γ) * (2 * γ * lam * (1 - q)) by
          field_simp [hγ_pos.ne'],
        Real.mul_rpow (div_nonneg hinv_pos.le hγ_pos.le) (by positivity)]; ring
    exact ((mul_le_mul_of_nonneg_left hle_thr (div_nonneg hinv_pos.le hγ_pos.le)).trans_lt
      (mul_lt_mul_of_pos_right hr_lt (lqJumpThreshold_pos hγ_pos hlam hq)) |>.trans_eq hthr.symm
      |> fun h ↦ (hu_eq ▸ h).ne)
  · obtain ⟨hgrad, hjpt, _⟩ := abs_coord_ge_lqJumpPoint_of_mem_pgMap hlam hq hγ_pos hx hxi
    have hjpt_lt : lqJumpPoint lTilde⁻¹ lam q < lqJumpPoint γ lam q := by
      rw [lqJumpPoint_def, lqJumpPoint_def]
      exact Real.rpow_lt_rpow (by positivity) (by nlinarith [mul_pos hlam h1q]) (one_div_pos.2 h2q)
    have hu_eq : (x - lTilde⁻¹ • gradient f x) i =
        Real.sign (x i) * lqScalarPhi lTilde⁻¹ lam q |x i| := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lqScalarPhi_apply]
      calc x i - lTilde⁻¹ * gradient f x i = Real.sign (x i) * |x i| + lTilde⁻¹ * -(gradient f x i)
            := by rw [real_sign_mul_abs]; ring
        _ = _ := by rw [hgrad]; ring
    have hphi_pos : 0 < lqScalarPhi lTilde⁻¹ lam q |x i| := by
      rw [lqScalarPhi_apply]
      have h2 : 0 ≤ lTilde⁻¹ * lam * q * |x i| ^ (q - 1) := by positivity
      linarith [abs_pos.2 hxi]
    have habs_u : |(x - lTilde⁻¹ • gradient f x) i| = lqScalarPhi lTilde⁻¹ lam q |x i| := by
      rw [hu_eq, abs_mul, abs_of_pos hphi_pos]
      rcases Real.sign_apply_eq_of_ne_zero (x i) hxi with hs | hs <;> simp [hs]
    rw [habs_u, ← lqScalarPhi_at_lqJumpPoint hinv_pos hlam hq]
    exact (lqScalarPhi_strictMonoOn hinv_pos hlam hq (mem_Ici.2 le_rfl)
      (mem_Ici.2 (hjpt_lt.trans_le hjpt).le) (hjpt_lt.trans_le hjpt)).ne'

end ModulusAndJumpAvoidance

/-! ### Proposition 5.2(i) and Verification of `(C1)` & `(C3)` -/

section PropExamProxmap

variable {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
  {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ}

private lemma lipschitzOnWith_clm_comp {E F G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [PseudoMetricSpace X] {S : Set X} {KA KB : ℝ≥0} {MA MB : ℝ}
    {A : X → F →L[ℝ] G} {B : X → E →L[ℝ] F} (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hA : LipschitzOnWith KA A S) (hB : LipschitzOnWith KB B S)
    (hA_bd : ∀ z ∈ S, ‖A z‖ ≤ MA) (hB_bd : ∀ z ∈ S, ‖B z‖ ≤ MB) :
    LipschitzOnWith (KA * MB.toNNReal + MA.toNNReal * KB) (fun z ↦ (A z).comp (B z)) S := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_; rw [dist_eq_norm]
  have hsplit : (A u).comp (B u) - (A v).comp (B v) =
      (A u - A v).comp (B u) + (A v).comp (B u - B v) := by ext w; simp [sub_eq_add_neg]
  calc ‖(A u).comp (B u) - (A v).comp (B v)‖
      ≤ ‖(A u - A v).comp (B u)‖ + ‖(A v).comp (B u - B v)‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ‖A u - A v‖ * ‖B u‖ + ‖A v‖ * ‖B u - B v‖ :=
        add_le_add ((A u - A v).opNorm_comp_le (B u)) ((A v).opNorm_comp_le (B u - B v))
    _ ≤ ((KA : ℝ) * dist u v) * MB + MA * ((KB : ℝ) * dist u v) := add_le_add
        (mul_le_mul (by simpa [dist_eq_norm] using hA.dist_le_mul u hu v hv) (hB_bd u hu)
          (norm_nonneg _) (by positivity))
        (mul_le_mul (hA_bd v hv) (by simpa [dist_eq_norm] using hB.dist_le_mul u hu v hv)
          (norm_nonneg _) hMA)
    _ = ((KA * MB.toNNReal + MA.toNNReal * KB : ℝ≥0) : ℝ) * dist u v := by
        push_cast [Real.coe_toNNReal _ hMA, Real.coe_toNNReal _ hMB]; ring

private lemma lipschitzOnWith_const_smul {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {S : Set X} {K : ℝ≥0} {c : ℝ} (hc : 0 ≤ c) {F : X → E}
    (hF : LipschitzOnWith K F S) : LipschitzOnWith (c.toNNReal * K) (fun z ↦ c • F z) S := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc, NNReal.coe_mul,
    Real.coe_toNNReal _ hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul u hu v hv) hc

/-- Proposition 5.2(i): around every cluster point `xBar ∈ ω(x⁰)` of a
bounded `PGSSN` sequence for `g(x) = λ ‖x‖_q^q` (`0 ≤ λ`, `0 < q < 1`), there exists an open ball
`B(xBar, ε) ⊆ O` on which `ℛ_*` is `C¹` with Lipschitz Jacobian and `∂² F_*` is single-valued and
Lipschitz continuous. -/
theorem prop_exam_proxmap_lqQuasiNormReg {lam q : ℝ}
    (hlam : 0 ≤ lam) (hq : q ∈ Set.Ioo 0 1)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam q) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam q) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ seqClusterSet x) :
    ∃ ε > (0 : ℝ), ∃ KH : ℝ≥0,
      Metric.ball xBar ε ⊆ O ∧
      ContDiffOn ℝ 1 (pgResidualStar f (lqQuasiNormReg lam q) lTilde) (Metric.ball xBar ε) ∧
      (∀ z ∈ Metric.ball xBar ε,
        clarkeJacobian (pgResidualStar f (lqQuasiNormReg lam q) lTilde) z =
          {fderiv ℝ (pgResidualStar f (lqQuasiNormReg lam q) lTilde) z} ∧
        ∃ HStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          fbeGenHessian f (lqQuasiNormReg lam q) lTilde⁻¹ z = {HStar} ∧
          HStar = lTilde • (hessianShift f lTilde⁻¹ z).comp
            (ContinuousLinearMap.id ℝ _ -
              (fderiv ℝ (proxSelection (lqQuasiNormReg lam q) lTilde⁻¹)
                (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z))) ∧
      ∃ KJ : ℝ≥0,
        LipschitzOnWith KJ (fderiv ℝ (pgResidualStar f (lqQuasiNormReg lam q) lTilde))
          (Metric.ball xBar ε) ∧
        LipschitzOnWith KH
          (fun z ↦ lTilde • (hessianShift f lTilde⁻¹ z).comp
            (ContinuousLinearMap.id ℝ _ -
              (fderiv ℝ (proxSelection (lqQuasiNormReg lam q) lTilde⁻¹)
                (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z)))
          (Metric.ball xBar ε) := by
  let g := lqQuasiNormReg (n := n) lam q
  have hreg_copy := hreg; have hprox := isProxRegularObjective_lqQuasiNormReg (n := n) hlam hq L
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, hdom, hL, _, hfc2, hlip, hlipH, _, _, _⟩
  rcases isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1 with ⟨_, _, hα, _, hlTilde, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde_pos
  obtain ⟨γStar, hγStar_mem, hres0⟩ := mem_seqClusterSet_stationary hreg_copy hprox hrun hbdd hxBar
  have hinv_lt : lTilde⁻¹ < γStar :=
    (inv_strictAnti₀ (by linarith) (by linarith : L + α < lTilde)).trans_le
      (by simpa [one_div] using hγStar_mem.1)
  have hxBar_pg : xBar ∈ pgMap f g γStar xBar :=
    (zero_mem_pgResidualSet_iff (hinv_pos.trans hinv_lt).ne').1 hres0
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - lTilde⁻¹ • gradient f z
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := proxSelection g lTilde⁻¹
  have hP_cd : ContDiffAt ℝ 2 P (φ xBar) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · exact contDiffAt_proxSelection_lqQuasiNormReg_zero hinv_pos (φ xBar)
    · exact contDiffAt_proxSelection_lqQuasiNormReg_of_abs_ne hlam_pos hq hinv_pos
        (abs_sub_smul_grad_ne_lqJumpThreshold hlam_pos hq hlTilde_pos hinv_lt hxBar_pg)
  obtain ⟨KW, U₁, hU₁, hKW⟩ := locallyLipschitzAt_iff.1
    ((hP_cd.fderiv_right (by norm_num)).hasStrictFDerivAt_fderiv one_ne_zero).locallyLipschitzAt
  obtain ⟨r₁, hr₁, hball_r₁⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (hP_cd.eventually (by decide)) hU₁)
  have hxBar_O : xBar ∈ O := hdom (seqClusterSet_subset_effDom hreg_copy hprox hrun hbdd hxBar)
  obtain ⟨r₀, _, hball_r₀⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hxBar_O)
  let Mφ : ℝ := 1 + lTilde⁻¹ * L; have hMφ_pos : 0 < Mφ := by dsimp [Mφ]; positivity
  let ε : ℝ := min (r₀ / 2) (r₁ / (2 * Mφ))
  have hε : 0 < ε := lt_min (by positivity) (div_pos hr₁ (by positivity))
  have hball_O : Metric.ball xBar ε ⊆ O :=
    (Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) (r₁ / (2 * Mφ))])).trans hball_r₀
  have hφ_lip : LipschitzOnWith Mφ.toNNReal φ O := LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hMφ_pos.le,
      show φ u - φ v = (u - v) - lTilde⁻¹ • (gradient f u - gradient f v) by
        dsimp [φ]; rw [smul_sub]; abel]
    have hns := norm_sub_le (u - v) (lTilde⁻¹ • (gradient f u - gradient f v))
    rw [norm_smul, Real.norm_of_nonneg hinv_pos.le] at hns
    linarith [mul_le_mul_of_nonneg_left (hlip u hu v hv) hinv_pos.le]
  have hφ_maps : ∀ z ∈ Metric.ball xBar ε, φ z ∈ Metric.ball (φ xBar) r₁ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hd := hφ_lip.dist_le_mul z (hball_O hz) xBar hxBar_O
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hMφ_pos.le] at hd
    have heq : Mφ * (r₁ / (2 * Mφ)) = r₁ / 2 := by field_simp [hMφ_pos.ne']
    nlinarith [min_le_right (r₀ / 2) (r₁ / (2 * Mφ)), mul_lt_mul_of_pos_left hz hMφ_pos]
  let Q := hessianShift f lTilde⁻¹; let Wφ : _ → _ →L[ℝ] _ := fun z ↦ fderiv ℝ P (φ z)
  have hR_cd : ∀ z ∈ Metric.ball xBar ε, ContDiffAt ℝ 1 (pgResidualStar f g lTilde) z ∧
      fderiv ℝ (pgResidualStar f g lTilde) z =
        lTilde • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (Wφ z).comp (Q z)) := by
    intro z hz
    have hP_z1 : ContDiffAt ℝ 1 P (φ z) := (hball_r₁ (hφ_maps z hz)).1.of_le one_le_two
    have hgc1 := (hfc2.contDiffAt (hO.mem_nhds (hball_O hz))).gradient_right (m := 1) le_rfl
    have hφ_fd : HasFDerivAt φ (Q z) z := by
      dsimp only [Q]; rw [hessianShift_def]
      exact (hasFDerivAt_id z).sub
        (((hgc1.differentiableAt one_ne_zero).hasFDerivAt.const_smul
          lTilde⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have hfun : pgResidualStar f g lTilde = fun w ↦ lTilde • (w - P (φ w)) :=
      funext fun w ↦ by rw [pgResidualStar_apply, pgResidual_def, pgSelection_def, inv_inv]
    rw [hfun]
    exact ⟨(contDiffAt_id.sub (hP_z1.comp z (contDiffAt_id.sub (hgc1.const_smul _)))).const_smul _,
      (((hasFDerivAt_id z).sub (((hP_z1.differentiableAt one_ne_zero).hasFDerivAt).comp z
        hφ_fd)).const_smul lTilde).fderiv⟩
  have hW_lip := (hKW.mono fun w hw ↦ (hball_r₁ hw).2).comp (hφ_lip.mono hball_O) hφ_maps
  have hQ_lip : LipschitzOnWith (lTilde⁻¹ * L₂).toNNReal Q (Metric.ball xBar ε) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have hdiff : Q u - Q v = -(lTilde⁻¹ • (fderiv ℝ (gradient f) u - fderiv ℝ (gradient f) v)) :=
        ContinuousLinearMap.ext fun w ↦ by
          simp only [Q, hessianShift_def, sub_apply, ContinuousLinearMap.id_apply, neg_apply,
            smul_apply]
          module
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hinv_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlipH u (hball_O hu) v (hball_O hv)) hinv_pos.le
  let MW : ℝ := ‖Wφ xBar‖ + (KW : ℝ) * r₁; have hMW_nn : 0 ≤ MW := by dsimp [MW]; positivity
  have hW_bd : ∀ z ∈ Metric.ball xBar ε, ‖Wφ z‖ ≤ MW := fun z hz ↦ by
    have hd : ‖Wφ z - Wφ xBar‖ ≤ (KW : ℝ) * ‖φ z - φ xBar‖ := by
      simpa [dist_eq_norm, Wφ] using (hKW.mono fun w hw ↦ (hball_r₁ hw).2).dist_le_mul
        (φ z) (hφ_maps z hz) (φ xBar) (Metric.mem_ball_self hr₁)
    have htri : ‖Wφ z‖ ≤ ‖Wφ xBar‖ + ‖Wφ z - Wφ xBar‖ := by
      simpa [add_sub_cancel] using norm_add_le (Wφ xBar) (Wφ z - Wφ xBar)
    dsimp [MW]; nlinarith [KW.coe_nonneg, (show ‖φ z - φ xBar‖ ≤ r₁ by
      simpa [Metric.mem_ball, dist_eq_norm] using (hφ_maps z hz).le)]
  have hQ_bd : ∀ z ∈ Metric.ball xBar ε, ‖Q z‖ ≤ Mφ := fun z hz ↦
    norm_hessianShift_le hO hL.le hinv_pos.le hlip (hball_O hz)
  let KWQ : ℝ≥0 := (KW * Mφ.toNNReal) * Mφ.toNNReal + MW.toNNReal * (lTilde⁻¹ * L₂).toNNReal
  have hWQ_lip : LipschitzOnWith KWQ (fun z ↦ (Wφ z).comp (Q z)) (Metric.ball xBar ε) :=
    lipschitzOnWith_clm_comp hMW_nn hMφ_pos.le hW_lip hQ_lip hW_bd hQ_bd
  let MIWQ : ℝ := 1 + MW * Mφ
  have hIWQ_bd : ∀ z ∈ Metric.ball xBar ε,
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (Wφ z).comp (Q z)‖ ≤ MIWQ :=
    fun z hz ↦ (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      (((Wφ z).opNorm_comp_le (Q z)).trans
        (mul_le_mul (hW_bd z hz) (hQ_bd z hz) (norm_nonneg _) hMW_nn)))
  have hIWQ_lip : LipschitzOnWith KWQ
      (fun z ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (Wφ z).comp (Q z))
      (Metric.ball xBar ε) := LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    rw [dist_eq_norm, show (ContinuousLinearMap.id ℝ _ - (Wφ u).comp (Q u)) -
      (ContinuousLinearMap.id ℝ _ - (Wφ v).comp (Q v)) =
      -((Wφ u).comp (Q u) - (Wφ v).comp (Q v)) by abel, norm_neg]
    simpa [dist_eq_norm] using hWQ_lip.dist_le_mul u hu v hv
  have hJ_lip : LipschitzOnWith (lTilde.toNNReal * KWQ)
      (fderiv ℝ (pgResidualStar f g lTilde)) (Metric.ball xBar ε) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [dist_eq_norm, (hR_cd u hu).2, (hR_cd v hv).2, ← dist_eq_norm]
      exact (lipschitzOnWith_const_smul hlTilde_pos.le hIWQ_lip).dist_le_mul u hu v hv
  refine ⟨ε, hε, _, hball_O, fun z hz ↦ (hR_cd z hz).1.contDiffWithinAt, fun z hz ↦ ?_, _, hJ_lip,
    lipschitzOnWith_const_smul hlTilde_pos.le (lipschitzOnWith_clm_comp hMφ_pos.le
      (by dsimp [MIWQ]; positivity) hQ_lip hIWQ_lip hQ_bd hIWQ_bd)⟩
  have hP_c1 : ContDiffAt ℝ 1 P (φ z) := (hball_r₁ (hφ_maps z hz)).1.of_le one_le_two
  refine ⟨(hR_cd z hz).1.clarkeJacobian_eq_singleton,
    lTilde • (Q z).comp (ContinuousLinearMap.id ℝ _ - (Wφ z).comp (Q z)), ?_, rfl⟩
  ext M; rw [mem_fbeGenHessian_iff, hP_c1.clarkeJacobian_eq_singleton, Set.mem_singleton_iff]
  exact ⟨fun ⟨W, hW, hM⟩ ↦ by rw [Set.mem_singleton_iff] at hW; rw [hM, hW, inv_inv],
    fun hM ↦ ⟨Wφ z, Set.mem_singleton _, by rw [hM, inv_inv]⟩⟩

/-- Condition `(C1)` (`HasCalmGenHessian`, `ρ₁ = 1`) for `g(x) = λ ‖x‖_q^q` (`0 ≤ λ`,
`q ∈ (0, 1)`) at every cluster point `x* ∈ ω(x⁰)` of a bounded `PGSSN` run. -/
theorem hasCalmGenHessian_lqQuasiNormReg {lam q : ℝ}
    (hlam : 0 ≤ lam) (hq : q ∈ Set.Ioo 0 1)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam q) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam q) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ seqClusterSet x) :
    HasCalmGenHessian O f (lqQuasiNormReg lam q) lTilde τ xStar := by
  obtain ⟨ε, hε, KH, _, _, hpt, _, _, hH_lip⟩ :=
    prop_exam_proxmap_lqQuasiNormReg hlam hq hreg hrun hbdd hxStar
  have hxStar_stat : xStar ∈ stationarySetStar f (lqQuasiNormReg lam q) lTilde := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstar_pg, _⟩ :=
      exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet hreg
        (isProxRegularObjective_lqQuasiNormReg (n := n) hlam hq L) hrun hbdd
        (isClusterProxModulusBounded_lqQuasiNormReg hlam hq hreg hrun hbdd) hxStar
    have hpg : pgMap f (lqQuasiNormReg lam q) lTilde⁻¹ xStar = {xStar} := by
      simpa [pgMapStar_apply] using hstar_pg
    rw [mem_stationarySetStar_iff, pgResidualSetStar_apply,
      pgResidualSet_eq_singleton_pgResidual hpg, Set.mem_singleton_iff, pgResidual_def,
      pgSelection_eq_of_eq_singleton hpg, sub_self, smul_zero]
  have hτ_lt : τ < 1 := (isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1).2.2.2.2.2.2.1
  rw [hasCalmGenHessian_iff]
  refine ⟨ε / 4, by positivity, (KH : ℝ) + 1, by positivity, 1, ⟨hτ_lt, le_rfl⟩,
    fun z hz zBar hzBar Hz hHz ↦ ?_⟩
  have hzx : dist z xStar ≤ ε / 4 := Metric.mem_closedBall.1 hz.1
  have hz_ball : z ∈ Metric.ball xStar ε := Metric.mem_ball.2 (by linarith)
  have hzBar_ball : zBar ∈ Metric.ball xStar ε := Metric.mem_ball.2 (by
    have hinf : dist z zBar ≤ dist z xStar :=
      (mem_metricProjSet_iff.1 hzBar).2 ▸ Metric.infDist_le_dist_of_mem hxStar_stat
    linarith [dist_comm zBar z ▸ dist_triangle zBar z xStar])
  obtain ⟨_, _, hHz_eq, rfl⟩ := hpt z hz_ball; obtain ⟨_, _, hHBar_eq, rfl⟩ := hpt zBar hzBar_ball
  rw [hHz_eq, Set.mem_singleton_iff] at hHz; subst hHz
  refine ⟨_, by rw [hHBar_eq, Set.mem_singleton_iff], ?_⟩
  have hdist := hH_lip.dist_le_mul z hz_ball zBar hzBar_ball
  rw [dist_eq_norm, dist_eq_norm] at hdist; rw [Real.rpow_one]; nlinarith [norm_nonneg (z - zBar)]

/-- Condition `(C3)` (`HasOrderSemismoothResidual`, `ρ₂ = 1`) for `g(x) = λ ‖x‖_q^q` (`0 ≤ λ`,
`q ∈ (0, 1)`) at every cluster point `x* ∈ ω(x⁰)` of a bounded `PGSSN` run. -/
theorem hasOrderSemismoothResidual_lqQuasiNormReg {lam q : ℝ}
    (hlam : 0 ≤ lam) (hq : q ∈ Set.Ioo 0 1)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam q) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam q) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ seqClusterSet x) :
    HasOrderSemismoothResidual O f (lqQuasiNormReg lam q) lTilde τ xStar := by
  obtain ⟨ε, hε, _, _, hcd, hpt, KJ, hJ_lip, _⟩ :=
    prop_exam_proxmap_lqQuasiNormReg hlam hq hreg hrun hbdd hxStar
  have hτ_lt : τ < 1 := (isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1).2.2.2.2.2.2.1
  let R := pgResidualStar f (lqQuasiNormReg lam q) lTilde
  rw [hasOrderSemismoothResidual_iff]
  refine ⟨ε / 2, half_pos hε, (KJ : ℝ) + 1, by positivity, 1, ⟨hτ_lt.le, le_rfl⟩,
    fun z hz w hw Jz hJz ↦ ?_⟩
  have hcb_sub : Metric.closedBall xStar (ε / 2) ⊆ Metric.ball xStar ε :=
    Metric.closedBall_subset_ball (by linarith)
  have hz_ball : z ∈ Metric.ball xStar ε := hcb_sub hz.1
  rw [(hpt z hz_ball).1, Set.mem_singleton_iff] at hJz; subst hJz
  let S := Metric.closedBall z ‖w - z‖ ∩ Metric.closedBall xStar (ε / 2)
  have hdiff : ∀ u ∈ S, DifferentiableAt ℝ R u := fun u hu ↦
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hcb_sub hu.2))).differentiableAt one_ne_zero
  have hbd : ∀ u ∈ S, ‖fderiv ℝ R u - fderiv ℝ R z‖ ≤ (KJ : ℝ) * ‖w - z‖ := fun u hu ↦ by
    have h1 := hJ_lip.dist_le_mul u (hcb_sub hu.2) z hz_ball
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) KJ.coe_nonneg)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' hdiff hbd
    ((convex_closedBall z ‖w - z‖).inter (convex_closedBall xStar (ε / 2)))
    ⟨Metric.mem_closedBall_self (norm_nonneg _), hz.1⟩
    ⟨by simp [Metric.mem_closedBall, dist_eq_norm], hw.1⟩
  rw [show ‖w - z‖ ^ (1 + (1 : ℝ)) = ‖w - z‖ ^ 2 by norm_num]; nlinarith [hmv, sq_nonneg ‖w - z‖]

/-- Proposition 5.2(i) specialized to `q = 1 / 2`. -/
theorem prop_exam_proxmap_lqQuasiNormReg_half {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam (1 / 2)) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam (1 / 2)) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l) (hbdd : Bornology.IsBounded (Set.range x))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ seqClusterSet x) :
    ∃ ε > (0 : ℝ), ∃ KH : ℝ≥0, Metric.ball xBar ε ⊆ O ∧
      ContDiffOn ℝ 1 (pgResidualStar f (lqQuasiNormReg lam (1 / 2)) lTilde) (Metric.ball xBar ε) ∧
      (∀ z ∈ Metric.ball xBar ε,
        clarkeJacobian (pgResidualStar f (lqQuasiNormReg lam (1 / 2)) lTilde) z =
          {fderiv ℝ (pgResidualStar f (lqQuasiNormReg lam (1 / 2)) lTilde) z} ∧
        ∃ HStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          fbeGenHessian f (lqQuasiNormReg lam (1 / 2)) lTilde⁻¹ z = {HStar} ∧
          HStar = lTilde • (hessianShift f lTilde⁻¹ z).comp (ContinuousLinearMap.id ℝ _ -
            (fderiv ℝ (proxSelection (lqQuasiNormReg lam (1 / 2)) lTilde⁻¹)
              (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z))) ∧
      ∃ KJ : ℝ≥0, LipschitzOnWith KJ
          (fderiv ℝ (pgResidualStar f (lqQuasiNormReg lam (1 / 2)) lTilde)) (Metric.ball xBar ε) ∧
        LipschitzOnWith KH (fun z ↦ lTilde • (hessianShift f lTilde⁻¹ z).comp
          (ContinuousLinearMap.id ℝ _ - (fderiv ℝ (proxSelection (lqQuasiNormReg lam (1 / 2))
            lTilde⁻¹) (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z)))
          (Metric.ball xBar ε) :=
  prop_exam_proxmap_lqQuasiNormReg hlam ⟨by norm_num, by norm_num⟩ hreg hrun hbdd hxBar

/-- Proposition 5.2(i) specialized to `q = 2 / 3`. -/
theorem prop_exam_proxmap_lqQuasiNormReg_two_thirds {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam (2 / 3)) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam (2 / 3)) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l) (hbdd : Bornology.IsBounded (Set.range x))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ seqClusterSet x) :
    ∃ ε > (0 : ℝ), ∃ KH : ℝ≥0, Metric.ball xBar ε ⊆ O ∧
      ContDiffOn ℝ 1 (pgResidualStar f (lqQuasiNormReg lam (2 / 3)) lTilde) (Metric.ball xBar ε) ∧
      (∀ z ∈ Metric.ball xBar ε,
        clarkeJacobian (pgResidualStar f (lqQuasiNormReg lam (2 / 3)) lTilde) z =
          {fderiv ℝ (pgResidualStar f (lqQuasiNormReg lam (2 / 3)) lTilde) z} ∧
        ∃ HStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          fbeGenHessian f (lqQuasiNormReg lam (2 / 3)) lTilde⁻¹ z = {HStar} ∧
          HStar = lTilde • (hessianShift f lTilde⁻¹ z).comp (ContinuousLinearMap.id ℝ _ -
            (fderiv ℝ (proxSelection (lqQuasiNormReg lam (2 / 3)) lTilde⁻¹)
              (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z))) ∧
      ∃ KJ : ℝ≥0, LipschitzOnWith KJ
          (fderiv ℝ (pgResidualStar f (lqQuasiNormReg lam (2 / 3)) lTilde)) (Metric.ball xBar ε) ∧
        LipschitzOnWith KH (fun z ↦ lTilde • (hessianShift f lTilde⁻¹ z).comp
          (ContinuousLinearMap.id ℝ _ - (fderiv ℝ (proxSelection (lqQuasiNormReg lam (2 / 3))
            lTilde⁻¹) (z - lTilde⁻¹ • gradient f z)).comp (hessianShift f lTilde⁻¹ z)))
          (Metric.ball xBar ε) :=
  prop_exam_proxmap_lqQuasiNormReg hlam ⟨by norm_num, by norm_num⟩ hreg hrun hbdd hxBar

/-- Condition `(C1)` specialized to `q = 1 / 2`. -/
theorem hasCalmGenHessian_lqQuasiNormReg_half {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam (1 / 2)) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam (1 / 2)) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l) (hbdd : Bornology.IsBounded (Set.range x))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seqClusterSet x) :
    HasCalmGenHessian O f (lqQuasiNormReg lam (1 / 2)) lTilde τ xStar :=
  hasCalmGenHessian_lqQuasiNormReg hlam ⟨by norm_num, by norm_num⟩ hreg hrun hbdd hxStar

/-- Condition `(C1)` specialized to `q = 2 / 3`. -/
theorem hasCalmGenHessian_lqQuasiNormReg_two_thirds {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam (2 / 3)) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam (2 / 3)) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l) (hbdd : Bornology.IsBounded (Set.range x))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seqClusterSet x) :
    HasCalmGenHessian O f (lqQuasiNormReg lam (2 / 3)) lTilde τ xStar :=
  hasCalmGenHessian_lqQuasiNormReg hlam ⟨by norm_num, by norm_num⟩ hreg hrun hbdd hxStar

/-- Condition `(C3)` specialized to `q = 1 / 2`. -/
theorem hasOrderSemismoothResidual_lqQuasiNormReg_half {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam (1 / 2)) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam (1 / 2)) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l) (hbdd : Bornology.IsBounded (Set.range x))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seqClusterSet x) :
    HasOrderSemismoothResidual O f (lqQuasiNormReg lam (1 / 2)) lTilde τ xStar :=
  hasOrderSemismoothResidual_lqQuasiNormReg hlam ⟨by norm_num, by norm_num⟩ hreg hrun hbdd hxStar

/-- Condition `(C3)` specialized to `q = 2 / 3`. -/
theorem hasOrderSemismoothResidual_lqQuasiNormReg_two_thirds {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : IsCompositeRegular O f (lqQuasiNormReg lam (2 / 3)) L L₂)
    (hrun : IsPGSSNRun O f (lqQuasiNormReg lam (2 / 3)) β α γBar L lTilde τ ϱ ςLow ςHigh
      σLow σHigh x y d γ γTilde σ ς H m l) (hbdd : Bornology.IsBounded (Set.range x))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seqClusterSet x) :
    HasOrderSemismoothResidual O f (lqQuasiNormReg lam (2 / 3)) lTilde τ xStar :=
  hasOrderSemismoothResidual_lqQuasiNormReg hlam ⟨by norm_num, by norm_num⟩ hreg hrun hbdd hxStar

end PropExamProxmap

end Papers.arxiv_2509_05765
