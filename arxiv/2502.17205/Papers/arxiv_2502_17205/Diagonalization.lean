module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.RiemannInvariants
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Riemann-Invariant Coordinate Inverse and Diagonalization (Lemma 4.1)

This module formalizes the second half of Section 4.1 (`eq: selectedinvariants`–`Rtransformed`,
Lemma 4.1) of Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer
thin film flow with a perfectly soluble anti-surfactant* (`arXiv:2502.17205`,
DOI `10.1137/25m1736992`).

## Main declarations

* `InRiemannSpace`, `solveV`, `invRiemannInvMap`: image coordinate domain
  $\mathcal{W} = \{(\xi, u, \tau, \eta)^\top : \xi, u, \tau > 0,\, \eta > 2 u^{3/4}\}$ and the
  explicit inverse map $\mathbf{U}(\mathbf{W})$.
* `riemannInvMap_mem_inRiemannSpace`, `invRiemannInvMap_mem_inStateSpace`,
  `invRiemannInvMap_riemannInvMap`, `riemannInvMap_invRiemannInvMap`: global bijection
  $\mathcal{U} \simeq \mathcal{W}$.
* `riemannInvJacobian`, `hasFDerivAt_riemannInvMap`, `riemannInvJacobian_det`: Fréchet
  derivative $\mathbf{DW}(\mathbf{U})$ and strictly positive Jacobian determinant on $\mathcal{U}$.
* `lemma_diagonal_form`, `diagonal_system_smooth`, `rtransformed_iff`: equivalence between
  $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ and the diagonal system
  $w_{k,t} + \lambda_k(\mathbf{U}(\mathbf{W})) w_{k,x} = 0$ (`diagonal_form`, `Rtransformed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

private lemma state_pos_data_diag {U : State} (hU : InStateSpace U) :
    0 < U 0 ∧ 0 < U 1 ∧ 0 < U 2 ∧ 0 < U 3 ∧ U 0 * U 1 < U 2 * U 3 ∧
      U 0 ≠ 0 ∧ U 1 ≠ 0 ∧ U 2 ≠ 0 ∧ U 3 ≠ 0 ∧ 0 < U 2 * U 3 ∧
      (U 2 * U 3) ^ (1 / 4 : ℝ) ≠ 0 := by
  rw [inStateSpace_iff] at hU
  rcases hU with ⟨hf, hb, hg, hq, hfg⟩
  have hv_pos : 0 < U 2 * U 3 := mul_pos hg hq
  exact ⟨hf, hb, hg, hq, hfg, hf.ne', hb.ne', hg.ne', hq.ne', hv_pos,
    (Real.rpow_pos_of_pos hv_pos _).ne'⟩

private lemma rpow_five_four_eq_diag {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 4 : ℝ) = x * x ^ (1 / 4 : ℝ) := by
  have h : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
  rw [h, Real.rpow_add hx, Real.rpow_one]

/-- Image domain $\mathcal{W} = \{(\xi, u, \tau, \eta)^\top \in \mathbb{R}^4 :
\xi > 0,\; u > 0,\; \tau > 0,\; \eta > 2 u^{3/4}\}$ of the Riemann invariant map
$\mathbf{W}(\mathcal{U})$. -/
def InRiemannSpace (W : State) : Prop :=
  0 < W 0 ∧ 0 < W 1 ∧ 0 < W 2 ∧ 2 * (W 1) ^ (3 / 4 : ℝ) < W 3

lemma inRiemannSpace_iff (W : State) :
    InRiemannSpace W ↔ 0 < W 0 ∧ 0 < W 1 ∧ 0 < W 2 ∧ 2 * (W 1) ^ (3 / 4 : ℝ) < W 3 := by
  unfold InRiemannSpace
  rfl

private lemma fourth_pow_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_three_quarter_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 4 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma phi_strict_ineq {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    2 * u ^ (3 / 4 : ℝ) < (u + v) / v ^ (1 / 4 : ℝ) := by
  have hv : 0 < v := lt_trans hu huv
  set a := u ^ (1 / 4 : ℝ)
  set c := v ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hc : 0 < c := Real.rpow_pos_of_pos hv _
  have hac : a < c := Real.rpow_lt_rpow hu.le huv (by norm_num)
  rw [lt_div_iff₀ hc, rpow_three_quarter_eq hu.le]
  change 2 * a ^ 3 * c < u + v
  have hu_eq : u = a ^ 4 := (fourth_pow_rpow_quarter hu.le).symm
  have hv_eq : v = c ^ 4 := (fourth_pow_rpow_quarter hv.le).symm
  rw [hu_eq, hv_eq]
  have hdiff : a ^ 4 + c ^ 4 - 2 * a ^ 3 * c =
      (c - a) * ((c ^ 3 - a ^ 3) + a * c ^ 2 + a ^ 2 * c) := by ring
  have hc3 : a ^ 3 < c ^ 3 := by gcongr
  have hpos : 0 < (c - a) * ((c ^ 3 - a ^ 3) + a * c ^ 2 + a ^ 2 * c) := by
    have h1 : 0 < c - a := sub_pos.mpr hac
    have h2 : 0 < (c ^ 3 - a ^ 3) + a * c ^ 2 + a ^ 2 * c := by
      have : 0 < c ^ 3 - a ^ 3 := sub_pos.mpr hc3
      positivity
    exact mul_pos h1 h2
  linarith

private lemma phi_strictMonoOn {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun v : ℝ ↦ (u + v) / v ^ (1 / 4 : ℝ)) (Set.Ici u) := by
  intro v1 hv1 v2 hv2 hlt
  have hv1_pos : 0 < v1 := lt_of_lt_of_le hu hv1
  have hv2_pos : 0 < v2 := lt_trans hv1_pos hlt
  set a := u ^ (1 / 4 : ℝ)
  set c1 := v1 ^ (1 / 4 : ℝ)
  set c2 := v2 ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos hv1_pos _
  have hc2 : 0 < c2 := Real.rpow_pos_of_pos hv2_pos _
  have hac1 : a ≤ c1 := Real.rpow_le_rpow hu.le hv1 (by norm_num)
  have hc12 : c1 < c2 := Real.rpow_lt_rpow hv1_pos.le hlt (by norm_num)
  rw [div_lt_div_iff₀ hc1 hc2]
  rw [← fourth_pow_rpow_quarter hu.le, ← fourth_pow_rpow_quarter hv1_pos.le,
    ← fourth_pow_rpow_quarter hv2_pos.le]
  change (a ^ 4 + c1 ^ 4) * c2 < (a ^ 4 + c2 ^ 4) * c1
  have hfac : (a ^ 4 + c2 ^ 4) * c1 - (a ^ 4 + c1 ^ 4) * c2 =
      (c2 - c1) * (c1 * c2 * (c1 ^ 2 + c1 * c2 + c2 ^ 2) - a ^ 4) := by ring
  have h1 : 0 < c2 - c1 := sub_pos.mpr hc12
  have h2 : a ^ 2 ≤ c1 * c2 := by nlinarith
  have h3 : 3 * a ^ 2 < c1 ^ 2 + c1 * c2 + c2 ^ 2 := by nlinarith
  have h4 : a ^ 4 < c1 * c2 * (c1 ^ 2 + c1 * c2 + c2 ^ 2) := by
    calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ (c1 * c2) * a ^ 2 := by gcongr
      _ < (c1 * c2) * (c1 ^ 2 + c1 * c2 + c2 ^ 2) := by
        apply mul_lt_mul_of_pos_left _ (mul_pos hc1 hc2)
        linarith [sq_nonneg a]
  linarith [mul_pos h1 (sub_pos.mpr h4)]

private lemma exists_unique_solveV {u eta : ℝ} (hu : 0 < u)
    (heta : 2 * u ^ (3 / 4 : ℝ) < eta) :
    ∃! v : ℝ, u < v ∧ (u + v) / v ^ (1 / 4 : ℝ) = eta := by
  let f : ℝ → ℝ := fun v ↦ (u + v) / v ^ (1 / 4 : ℝ)
  let vR : ℝ := max (u + 1) (eta ^ (4 / 3 : ℝ) + 1)
  have huR : u ≤ vR := le_trans (by linarith) (le_max_left _ _)
  have hcont : ContinuousOn f (Set.Icc u vR) := by
    refine (continuousOn_const.add continuousOn_id).div ?_ ?_
    · exact continuousOn_id.rpow_const fun x _ ↦ Or.inr (by norm_num)
    · intro x hx
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hu hx.1) _).ne'
  have hfu_eq : f u = 2 * u ^ (3 / 4 : ℝ) := by
    simp only [f]
    have h1 : u = u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hu]
      norm_num
    have hne : u ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    calc (u + u) / u ^ (1 / 4 : ℝ) = (2 * u) / u ^ (1 / 4 : ℝ) := by ring
      _ = (2 * (u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ))) / u ^ (1 / 4 : ℝ) := by
          nth_rw 1 [h1]
      _ = 2 * u ^ (3 / 4 : ℝ) := by field_simp
  have hfu : f u ≤ eta := by
    rw [hfu_eq]
    exact heta.le
  have heta_pos : 0 < eta := lt_trans (by positivity) heta
  have hvR_pos : 0 < vR := lt_of_lt_of_le hu huR
  have hvR_gt : eta ^ (4 / 3 : ℝ) < vR :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hfR : eta ≤ f vR := by
    have hr_pos : 0 < vR ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hvR_pos _
    have hpow : eta < vR ^ (3 / 4 : ℝ) := by
      have h1 : (eta ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = eta := by
        rw [← Real.rpow_mul heta_pos.le]
        norm_num
      rw [← h1]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg heta_pos.le _) hvR_gt (by norm_num)
    have hdecomp : f vR = u / vR ^ (1 / 4 : ℝ) + vR ^ (3 / 4 : ℝ) := by
      simp only [f, add_div]
      congr 1
      have h1 : vR = vR ^ (3 / 4 : ℝ) * vR ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hvR_pos]
        norm_num
      have hne : vR ^ (1 / 4 : ℝ) ≠ 0 := hr_pos.ne'
      nth_rw 1 [h1]
      field_simp
    have hpos1 : 0 < u / vR ^ (1 / 4 : ℝ) := div_pos hu hr_pos
    linarith
  obtain ⟨v, hvIcc, hfv⟩ := intermediate_value_Icc huR hcont ⟨hfu, hfR⟩
  have hne_u : v ≠ u := by
    intro heq
    rw [heq, hfu_eq] at hfv
    linarith
  have huv : u < v := lt_of_le_of_ne hvIcc.1 (Ne.symm hne_u)
  refine ⟨v, ⟨huv, hfv⟩, ?_⟩
  intro v' ⟨huv', hfv'⟩
  exact (phi_strictMonoOn hu).injOn (le_of_lt huv') (le_of_lt huv) (hfv'.trans hfv.symm)

/-- Unique upper-layer product $v = g q > u$ solving $(u + v) v^{-1/4} = \eta$ for
$u > 0$ and $\eta > 2 u^{3/4}$. -/
def solveV (u eta : ℝ) : ℝ :=
  Classical.epsilon (fun v : ℝ ↦ u < v ∧ (u + v) / v ^ (1 / 4 : ℝ) = eta)

lemma solveV_spec {u eta : ℝ} (hu : 0 < u) (heta : 2 * u ^ (3 / 4 : ℝ) < eta) :
    u < solveV u eta ∧ (u + solveV u eta) / (solveV u eta) ^ (1 / 4 : ℝ) = eta := by
  obtain ⟨v, hv, _⟩ := exists_unique_solveV hu heta
  exact Classical.epsilon_spec (p := fun v : ℝ ↦ u < v ∧ (u + v) / v ^ (1 / 4 : ℝ) = eta) ⟨v, hv⟩

lemma solveV_unique {u eta v : ℝ} (hu : 0 < u) (heta : 2 * u ^ (3 / 4 : ℝ) < eta)
    (huv : u < v) (heq : (u + v) / v ^ (1 / 4 : ℝ) = eta) :
    solveV u eta = v := by
  obtain ⟨_, _, huniq⟩ := exists_unique_solveV hu heta
  have hs := solveV_spec hu heta
  exact (huniq (solveV u eta) hs).trans (huniq v ⟨huv, heq⟩).symm

/-- Explicit inverse coordinate transformation $\mathbf{U}(\mathbf{W}) =
(\sqrt{u/\xi}, \sqrt{u\xi}, \sqrt{v/\tau}, \sqrt{v\tau})^\top$ where
$v = \mathrm{solveV}(u, \eta)$. -/
def invRiemannInvMap (W : State) : State :=
  let v := solveV (W 1) (W 3)
  mkState
    (Real.sqrt (W 1 / W 0))
    (Real.sqrt (W 1 * W 0))
    (Real.sqrt (v / W 2))
    (Real.sqrt (v * W 2))

@[simp] lemma invRiemannInvMap_zero (W : State) :
    invRiemannInvMap W 0 = Real.sqrt (W 1 / W 0) := by
  simp [invRiemannInvMap]
@[simp] lemma invRiemannInvMap_one (W : State) :
    invRiemannInvMap W 1 = Real.sqrt (W 1 * W 0) := by
  simp [invRiemannInvMap]
@[simp] lemma invRiemannInvMap_two (W : State) :
    invRiemannInvMap W 2 = Real.sqrt (solveV (W 1) (W 3) / W 2) := by
  simp [invRiemannInvMap]
@[simp] lemma invRiemannInvMap_three (W : State) :
    invRiemannInvMap W 3 = Real.sqrt (solveV (W 1) (W 3) * W 2) := by
  simp [invRiemannInvMap]

/-- The Riemann invariant map $\mathbf{W}$ maps $\mathcal{U}$ into $\mathcal{W}$. -/
theorem riemannInvMap_mem_inRiemannSpace {U : State} (hU : InStateSpace U) :
    InRiemannSpace (riemannInvMap U) := by
  rw [inStateSpace_iff] at hU
  rcases hU with ⟨hf, hb, hg, hq, hfg⟩
  rw [inRiemannSpace_iff]
  simp only [riemannInvMap_zero, riemannInvMap_one, riemannInvMap_two, riemannInvMap_three,
    riemannInv1_apply, riemannInv2_apply, riemannInv3_apply, riemannInv4_apply]
  exact ⟨div_pos hb hf, mul_pos hf hb, div_pos hq hg, phi_strict_ineq (mul_pos hf hb) hfg⟩

/-- The inverse coordinate map $\mathbf{U}(\mathbf{W})$ maps $\mathcal{W}$ into
$\mathcal{U}$. -/
theorem invRiemannInvMap_mem_inStateSpace {W : State} (hW : InRiemannSpace W) :
    InStateSpace (invRiemannInvMap W) := by
  rcases hW with ⟨hxi, hu, htau, heta⟩
  obtain ⟨huv, _⟩ := solveV_spec hu heta
  have hv : 0 < solveV (W 1) (W 3) := lt_trans hu huv
  rw [inStateSpace_iff]
  simp only [invRiemannInvMap_zero, invRiemannInvMap_one, invRiemannInvMap_two,
    invRiemannInvMap_three]
  refine ⟨Real.sqrt_pos.mpr (div_pos hu hxi), Real.sqrt_pos.mpr (mul_pos hu hxi),
    Real.sqrt_pos.mpr (div_pos hv htau), Real.sqrt_pos.mpr (mul_pos hv htau), ?_⟩
  have hfb : Real.sqrt (W 1 / W 0) * Real.sqrt (W 1 * W 0) = W 1 := by
    rw [← Real.sqrt_mul (div_pos hu hxi).le]
    have hxi0 : W 0 ≠ 0 := hxi.ne'
    have heq : W 1 / W 0 * (W 1 * W 0) = W 1 ^ 2 := by field_simp
    rw [heq, Real.sqrt_sq hu.le]
  have hgq : Real.sqrt (solveV (W 1) (W 3) / W 2) *
      Real.sqrt (solveV (W 1) (W 3) * W 2) = solveV (W 1) (W 3) := by
    rw [← Real.sqrt_mul (div_pos hv htau).le]
    have htau0 : W 2 ≠ 0 := htau.ne'
    have heq : solveV (W 1) (W 3) / W 2 * (solveV (W 1) (W 3) * W 2) =
        solveV (W 1) (W 3) ^ 2 := by field_simp
    rw [heq, Real.sqrt_sq hv.le]
  rw [hfb, hgq]
  exact huv

/-- Left inverse property $\mathbf{U}(\mathbf{W}(\mathbf{U})) = \mathbf{U}$ for
$\mathbf{U} \in \mathcal{U}$. -/
theorem invRiemannInvMap_riemannInvMap {U : State} (hU : InStateSpace U) :
    invRiemannInvMap (riemannInvMap U) = U := by
  have hW := riemannInvMap_mem_inRiemannSpace hU
  obtain ⟨hf, hb, hg, hq, hfg, hf0, hb0, hg0, hq0, _, _⟩ := state_pos_data_diag hU
  have hv_eq : solveV (riemannInvMap U 1) (riemannInvMap U 3) = U 2 * U 3 := by
    apply solveV_unique hW.2.1 hW.2.2.2
    · simpa only [riemannInvMap_one, riemannInv2_apply] using hfg
    · simp only [riemannInvMap_one, riemannInvMap_three, riemannInv2_apply, riemannInv4_apply]
  ext i
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, invRiemannInvMap_zero, riemannInvMap_zero,
      riemannInvMap_one, riemannInv1_apply, riemannInv2_apply]
    have h1 : U 0 * U 1 / (U 1 / U 0) = U 0 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hf.le]
  · simp only [Fin.isValue, Fin.mk_one, invRiemannInvMap_one, riemannInvMap_zero,
      riemannInvMap_one, riemannInv1_apply, riemannInv2_apply]
    have h1 : U 0 * U 1 * (U 1 / U 0) = U 1 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hb.le]
  · simp only [Fin.reduceFinMk, invRiemannInvMap_two, hv_eq, riemannInvMap_two,
      riemannInv3_apply]
    have h1 : U 2 * U 3 / (U 3 / U 2) = U 2 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hg.le]
  · simp only [Fin.reduceFinMk, invRiemannInvMap_three, hv_eq, riemannInvMap_two,
      riemannInv3_apply]
    have h1 : U 2 * U 3 * (U 3 / U 2) = U 3 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hq.le]

/-- Right inverse property $\mathbf{W}(\mathbf{U}(\mathbf{W})) = \mathbf{W}$ for
$\mathbf{W} \in \mathcal{W}$. -/
theorem riemannInvMap_invRiemannInvMap {W : State} (hW : InRiemannSpace W) :
    riemannInvMap (invRiemannInvMap W) = W := by
  rcases hW with ⟨hxi, hu, htau, heta⟩
  obtain ⟨huv, heq_eta⟩ := solveV_spec hu heta
  have hv : 0 < solveV (W 1) (W 3) := lt_trans hu huv
  have hxi0 : W 0 ≠ 0 := hxi.ne'
  have hu0 : W 1 ≠ 0 := hu.ne'
  have htau0 : W 2 ≠ 0 := htau.ne'
  have hv0 : solveV (W 1) (W 3) ≠ 0 := hv.ne'
  have hfb : Real.sqrt (W 1 / W 0) * Real.sqrt (W 1 * W 0) = W 1 := by
    rw [← Real.sqrt_mul (div_pos hu hxi).le]
    have h1 : W 1 / W 0 * (W 1 * W 0) = W 1 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hu.le]
  have hgq : Real.sqrt (solveV (W 1) (W 3) / W 2) *
      Real.sqrt (solveV (W 1) (W 3) * W 2) = solveV (W 1) (W 3) := by
    rw [← Real.sqrt_mul (div_pos hv htau).le]
    have h1 : solveV (W 1) (W 3) / W 2 * (solveV (W 1) (W 3) * W 2) =
        solveV (W 1) (W 3) ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hv.le]
  ext i
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, riemannInvMap_zero, riemannInv1_apply,
      invRiemannInvMap_zero, invRiemannInvMap_one]
    rw [← Real.sqrt_div (mul_pos hu hxi).le]
    have h1 : W 1 * W 0 / (W 1 / W 0) = W 0 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hxi.le]
  · simp only [Fin.isValue, Fin.mk_one, riemannInvMap_one, riemannInv2_apply,
      invRiemannInvMap_zero, invRiemannInvMap_one]
    exact hfb
  · simp only [Fin.reduceFinMk, riemannInvMap_two, riemannInv3_apply, invRiemannInvMap_two,
      invRiemannInvMap_three]
    rw [← Real.sqrt_div (mul_pos hv htau).le]
    have h1 : solveV (W 1) (W 3) * W 2 / (solveV (W 1) (W 3) / W 2) = W 2 ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq htau.le]
  · simp only [Fin.reduceFinMk, riemannInvMap_three, riemannInv4_apply, invRiemannInvMap_zero,
      invRiemannInvMap_one, invRiemannInvMap_two, invRiemannInvMap_three]
    rw [hfb, hgq]
    exact heq_eta

/-- Jacobian matrix $\mathbf{DW}(\mathbf{U}) \in \mathbb{R}^{4 \times 4}$ of the Riemann
invariant map $\mathbf{W}$. -/
def riemannInvJacobian (U : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => gradRiemannInv1 U j
    | 1 => gradRiemannInv2 U j
    | 2 => gradRiemannInv3 U j
    | 3 => gradRiemannInv4 U j

/-- Exact Fréchet derivative of $\mathbf{W}$ on $\mathcal{U}$. -/
theorem hasFDerivAt_riemannInvMap {U : State} (hU : InStateSpace U) :
    HasFDerivAt riemannInvMap
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (riemannInvJacobian U))) U := by
  have hpi : HasFDerivAt (fun V : State ↦ fun i : Fin 4 ↦ riemannInvMap V i)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        dotCLM (fun j : Fin 4 ↦ riemannInvJacobian U i j)) U := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.isValue]
    · have hfn : (fun V : State ↦ riemannInvMap V 0) = riemannInv1 := by
        funext V; exact riemannInvMap_zero V
      change HasFDerivAt (fun V : State ↦ riemannInvMap V 0)
        (dotCLM fun j : Fin 4 ↦ riemannInvJacobian U 0 j) U
      rw [hfn]
      refine (hasFDerivAt_riemannInv1 hU).congr_fderiv ?_
      ext v
      simp only [riemannInvJacobian, Matrix.of_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four]
    · have hfn : (fun V : State ↦ riemannInvMap V 1) = riemannInv2 := by
        funext V; exact riemannInvMap_one V
      change HasFDerivAt (fun V : State ↦ riemannInvMap V 1)
        (dotCLM fun j : Fin 4 ↦ riemannInvJacobian U 1 j) U
      rw [hfn]
      refine (hasFDerivAt_riemannInv2 U).congr_fderiv ?_
      ext v
      simp only [riemannInvJacobian, Matrix.of_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four]
    · have hfn : (fun V : State ↦ riemannInvMap V 2) = riemannInv3 := by
        funext V; exact riemannInvMap_two V
      change HasFDerivAt (fun V : State ↦ riemannInvMap V 2)
        (dotCLM fun j : Fin 4 ↦ riemannInvJacobian U 2 j) U
      rw [hfn]
      refine (hasFDerivAt_riemannInv3 hU).congr_fderiv ?_
      ext v
      simp only [riemannInvJacobian, Matrix.of_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four]
    · have hfn : (fun V : State ↦ riemannInvMap V 3) = riemannInv4 := by
        funext V; exact riemannInvMap_three V
      change HasFDerivAt (fun V : State ↦ riemannInvMap V 3)
        (dotCLM fun j : Fin 4 ↦ riemannInvJacobian U 3 j) U
      rw [hfn]
      refine (hasFDerivAt_riemannInv4 hU).congr_fderiv ?_
      ext v
      simp only [riemannInvJacobian, Matrix.of_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four]
  refine hpi.congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec, dotProduct]

private lemma det_block_lower_4 (a b c d x0 x1 e f g h : ℝ) :
    (Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => a | 0, 1 => b
      | 1, 0 => c | 1, 1 => d
      | 2, 2 => e | 2, 3 => f
      | 3, 0 => x0 | 3, 1 => x1 | 3, 2 => g | 3, 3 => h
      | _, _ => 0).det = (a * d - b * c) * (e * h - f * g) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.det_unique, Fin.default_eq_zero, pow_zero, pow_one,
    Fin.reduceSucc, Fin.reduceCastSucc, Fin.reduceLT]
  norm_num [Fin.ext_iff]
  ring

/-- Exact Jacobian determinant $\det(\mathbf{DW}(\mathbf{U})) =
-\frac{b q (f b - 3 g q)}{f g (g q)^{5/4}} > 0$ on $\mathcal{U}$. -/
theorem riemannInvJacobian_det {U : State} (hU : InStateSpace U) :
    (riemannInvJacobian U).det =
      -(U 1 * U 3 * (U 0 * U 1 - 3 * U 2 * U 3)) /
        (U 0 * U 2 * (U 2 * U 3) ^ (5 / 4 : ℝ)) ∧
    0 < (riemannInvJacobian U).det := by
  obtain ⟨hf, hb, hg, hq, hfg, hf0, hb0, hg0, hq0, hv_pos, hr_ne⟩ := state_pos_data_diag hU
  have hdet : (riemannInvJacobian U).det =
      -(U 1 * U 3 * (U 0 * U 1 - 3 * U 2 * U 3)) /
        (U 0 * U 2 * (U 2 * U 3) ^ (5 / 4 : ℝ)) := by
    have hmat : riemannInvJacobian U = Matrix.of (fun i j : Fin 4 ↦
        match i, j with
        | 0, 0 => -(U 1 / U 0 ^ 2) | 0, 1 => 1 / U 0
        | 1, 0 => U 1 | 1, 1 => U 0
        | 2, 2 => -(U 3 / U 2 ^ 2) | 2, 3 => 1 / U 2
        | 3, 0 => U 1 / (U 2 * U 3) ^ (1 / 4 : ℝ)
        | 3, 1 => U 0 / (U 2 * U 3) ^ (1 / 4 : ℝ)
        | 3, 2 => -U 3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * (U 2 * U 3) ^ (5 / 4 : ℝ))
        | 3, 3 => -U 2 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * (U 2 * U 3) ^ (5 / 4 : ℝ))
        | _, _ => 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [riemannInvJacobian, gradRiemannInv1_apply, gradRiemannInv2_apply,
          gradRiemannInv3_apply, gradRiemannInv4_apply, mkState_zero, mkState_one,
          mkState_two, mkState_three]
    rw [hmat, det_block_lower_4, rpow_five_four_eq_diag hv_pos]
    field_simp
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hr5_pos : 0 < (U 2 * U 3) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hv_pos _
  have hfb : 0 < U 0 * U 1 := mul_pos hf hb
  have hnum : 0 < -(U 1 * U 3 * (U 0 * U 1 - 3 * U 2 * U 3)) := by
    have : U 0 * U 1 - 3 * U 2 * U 3 < 0 := by linarith
    have : U 1 * U 3 * (U 0 * U 1 - 3 * U 2 * U 3) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hb hq) this
    linarith
  exact div_pos hnum (by positivity)

/-- **Lemma 4.1 (`lemma`, algebraic diagonal equivalence)**: On $\mathcal{U}$, a quasilinear
residual $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ is equivalent to the diagonal
Riemann-invariant system $w_{k,t} + \lambda_k(\mathbf{U}(\mathbf{W})) w_{k,x} = 0$
($k = 1, \dots, 4$), where $w_{k,t} = \nabla_{\mathbf{U}} w_k(\mathbf{U}) \cdot \mathbf{U}_t$
and $w_{k,x} = \nabla_{\mathbf{U}} w_k(\mathbf{U}) \cdot \mathbf{U}_x$. -/
theorem lemma_diagonal_form {U Ut Ux : State} (hU : InStateSpace U) :
    Ut + fluxJacobian U *ᵥ Ux = 0 ↔
      let W := riemannInvMap U
      let UW := invRiemannInvMap W
      dotProduct (gradRiemannInv1 U) Ut +
          eigenval1 UW * dotProduct (gradRiemannInv1 U) Ux = 0 ∧
        dotProduct (gradRiemannInv2 U) Ut +
          eigenval2 UW * dotProduct (gradRiemannInv2 U) Ux = 0 ∧
        dotProduct (gradRiemannInv3 U) Ut +
          eigenval3 UW * dotProduct (gradRiemannInv3 U) Ux = 0 ∧
        dotProduct (gradRiemannInv4 U) Ut +
          eigenval4 UW * dotProduct (gradRiemannInv4 U) Ux = 0 := by
  dsimp only
  rw [invRiemannInvMap_riemannInvMap hU]
  obtain ⟨hl1, hl2, hl3, hl4⟩ := gradRiemannInv_vecMul_fluxJacobian hU
  have hrow : ∀ (g : State) (lam : ℝ),
      Matrix.vecMul g (fluxJacobian U) = lam • g →
      dotProduct g (Ut + fluxJacobian U *ᵥ Ux) = dotProduct g Ut + lam * dotProduct g Ux := by
    intro g lam hgl
    rw [dotProduct_add, Matrix.dotProduct_mulVec, hgl, smul_dotProduct, smul_eq_mul]
  constructor
  · intro hres
    exact ⟨by rw [← hrow _ _ hl1, hres, dotProduct_zero],
      by rw [← hrow _ _ hl2, hres, dotProduct_zero],
      by rw [← hrow _ _ hl3, hres, dotProduct_zero],
      by rw [← hrow _ _ hl4, hres, dotProduct_zero]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hmul : riemannInvJacobian U *ᵥ (Ut + fluxJacobian U *ᵥ Ux) = 0 := by
      ext i
      fin_cases i <;>
        simp only [Matrix.mulVec, riemannInvJacobian, Matrix.of_apply, Pi.zero_apply]
      · rw [hrow _ _ hl1]; exact h1
      · rw [hrow _ _ hl2]; exact h2
      · rw [hrow _ _ hl3]; exact h3
      · rw [hrow _ _ hl4]; exact h4
    have hdet : (riemannInvJacobian U).det ≠ 0 := (riemannInvJacobian_det hU).2.ne'
    have hunit : IsUnit (riemannInvJacobian U) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    rcases hunit with ⟨uJ, huJ⟩
    have hinv := congrArg (fun v : State ↦ (↑uJ⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v) hmul
    simp only [Matrix.mulVec_mulVec, ← huJ, Units.inv_mul, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hinv

/-- **Lemma 4.1 (`lemma`, smooth profile version)**: If $\mathbf{U}(x, t) \in \mathcal{U}$ has
partial derivatives $\mathbf{U}_t, \mathbf{U}_x$ at $(x, t)$, then
$\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ holds if and only if the composed
Riemann invariants $w_k(x, t) = w_k(\mathbf{U}(x, t))$ satisfy the diagonal transport equations
$w_{k,t} + \lambda_k(\mathbf{U}(\mathbf{W})) w_{k,x} = 0$ (`diagonal_form`). -/
theorem diagonal_system_smooth {U : ℝ → ℝ → State} {x t : ℝ} {Ut Ux : State}
    (hU : InStateSpace (U x t))
    (hUt : HasDerivAt (fun s ↦ U x s) Ut t)
    (hUx : HasDerivAt (fun y ↦ U y t) Ux x) :
    Ut + fluxJacobian (U x t) *ᵥ Ux = 0 ↔
      let W := riemannInvMap (U x t)
      let UW := invRiemannInvMap W
      deriv (fun s ↦ riemannInv1 (U x s)) t +
          eigenval1 UW * deriv (fun y ↦ riemannInv1 (U y t)) x = 0 ∧
        deriv (fun s ↦ riemannInv2 (U x s)) t +
          eigenval2 UW * deriv (fun y ↦ riemannInv2 (U y t)) x = 0 ∧
        deriv (fun s ↦ riemannInv3 (U x s)) t +
          eigenval3 UW * deriv (fun y ↦ riemannInv3 (U y t)) x = 0 ∧
        deriv (fun s ↦ riemannInv4 (U x s)) t +
          eigenval4 UW * deriv (fun y ↦ riemannInv4 (U y t)) x = 0 := by
  have hchain : ∀ (g : State → ℝ) (dg : State), HasFDerivAt g (dotCLM dg) (U x t) →
      deriv (fun s ↦ g (U x s)) t = dotProduct dg Ut ∧
        deriv (fun y ↦ g (U y t)) x = dotProduct dg Ux := by
    intro g dg hg
    exact ⟨by simpa only [Function.comp_def, dotCLM_apply] using (hg.comp_hasDerivAt t hUt).deriv,
      by simpa only [Function.comp_def, dotCLM_apply] using (hg.comp_hasDerivAt x hUx).deriv⟩
  obtain ⟨hd1t, hd1x⟩ := hchain riemannInv1 _ (hasFDerivAt_riemannInv1 hU)
  obtain ⟨hd2t, hd2x⟩ := hchain riemannInv2 _ (hasFDerivAt_riemannInv2 (U x t))
  obtain ⟨hd3t, hd3x⟩ := hchain riemannInv3 _ (hasFDerivAt_riemannInv3 hU)
  obtain ⟨hd4t, hd4x⟩ := hchain riemannInv4 _ (hasFDerivAt_riemannInv4 hU)
  rw [lemma_diagonal_form hU]
  dsimp only
  rw [hd1t, hd1x, hd2t, hd2x, hd3t, hd3x, hd4t, hd4x]

/-- Explicit coordinate transport equations (`Rtransformed`) in $(\xi, u, \tau, \eta)$ with
$v = \mathrm{solveV}(u, \eta) = g q$:
$\xi_t + \frac{u}{2}\xi_x = 0$, $u_t + \frac{3u}{2}u_x = 0$,
$\tau_t + \left(u + \frac{v}{2}\right)\tau_x = 0$,
$\eta_t + \left(u + \frac{3v}{2}\right)\eta_x = 0$. -/
theorem rtransformed_iff {W : State} (hW : InRiemannSpace W)
    (xit xix ut ux taut taux etat etax : ℝ) :
    let UW := invRiemannInvMap W
    let v := solveV (W 1) (W 3)
    (xit + eigenval1 UW * xix = 0 ∧
      ut + eigenval2 UW * ux = 0 ∧
      taut + eigenval3 UW * taux = 0 ∧
      etat + eigenval4 UW * etax = 0) ↔
    (xit + (W 1 / 2) * xix = 0 ∧
      ut + (3 * W 1 / 2) * ux = 0 ∧
      taut + (W 1 + v / 2) * taux = 0 ∧
      etat + (W 1 + 3 * v / 2) * etax = 0) := by
  dsimp only
  have hWW := riemannInvMap_invRiemannInvMap hW
  have hu_eq : invRiemannInvMap W 0 * invRiemannInvMap W 1 = W 1 := by
    have h := congrFun hWW 1
    simpa [riemannInvMap_one, riemannInv2_apply] using h
  have hv_eq : invRiemannInvMap W 2 * invRiemannInvMap W 3 = solveV (W 1) (W 3) := by
    rcases hW with ⟨_, hu, htau, heta⟩
    have hv : 0 < solveV (W 1) (W 3) := lt_trans hu (solveV_spec hu heta).1
    have htau0 : W 2 ≠ 0 := htau.ne'
    simp only [invRiemannInvMap, mkState_two, mkState_three]
    rw [← Real.sqrt_mul (div_pos hv htau).le]
    have h1 : solveV (W 1) (W 3) / W 2 * (solveV (W 1) (W 3) * W 2) =
        solveV (W 1) (W 3) ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hv.le]
  simp only [eigenval1_apply, eigenval2_apply, eigenval3_apply, eigenval4_apply,
    mul_assoc, hu_eq, hv_eq]
  ring_nf

end Papers.arxiv_2502_17205
