module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.SingleOperatorScaling

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Single-Operator Reversed Scaling & Parameter-Budget Laws (Remarks 3.13–3.15)

Formalizes `Remark 3.13` / `Table 2` (`exists_single_operator_scaling_approx_reversed`),
`Remark 3.14` (`exists_single_operator_param_budget_rate`), and `Remark 3.15`
(`exists_single_operator_reversed_param_budget_rate`) from Weihs, Sun, Zhang, and Schaeffer,
*"A Deep Learning Framework for Multi-Operator Learning: Architectures and Approximation Theory"*
(`arXiv:2510.25379v1`), under standard Lean axioms.

## Source correspondence (`arXiv:2510.25379v1`)
- Remark 3.13 `\label{rem:balancingComplexity}` (L991–1055) & Table 2
  `\label{tab:balancingComplexity}` (L1151–1229): `exists_single_operator_scaling_approx_reversed`.
- Remark 3.14 `\label{rem:totalParametersOperatorLearning}` (L1058–1097):
  `exists_single_operator_param_budget_rate`.
- Remark 3.15 `\label{rem:complexityOrder}` (L1100–1143):
  `exists_single_operator_reversed_param_budget_rate`.

## Formalization notes
1. Remark 3.13 (L1030): paper writes `1 ≤ k ≤ N^{d_V}` as a typo for `1 ≤ k ≤ H^{n_{c_U}}`.
2. Remark 3.13 (L1050) & Table 2 (L1191): `[2^{n_{c_U}+1}(C'\sqrt{n_{c_U}})^{n_{c_U}}]` in `κ_1`
   has exponent `+(d_V + 1)` rather than `-1`. We prove the corrected exponent `+(d_V + 1)`.
3. Table 2 (L1217): `κ_2` retains `2^{n_c + 1}` from `ε_0 = ε / 2`.
-/

public section

namespace Papers.arxiv_2510_25379

open Asymptotics Filter NeuralNetwork Set
open scoped Asymptotics Topology

/-! ### Private Scaling Helpers -/

private lemma rpow_neg_add_one {ε : ℝ} (hε : 0 < ε) (a : ℝ) : ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma rpow_neg_add_one_exp {ε a : ℝ} (hε : 0 < ε) :
    ε ^ (-a - 1) = Real.exp ((a + 1) * Real.log (ε⁻¹)) := by
  rw [rpow_neg_add_one hε, Real.rpow_def_of_pos (inv_pos.mpr hε), mul_comm]

private lemma inv_eps_pow_le_const_mul {M ε : ℝ} (hε : 0 < ε) {d N : ℕ}
    (hN : (N : ℝ) ≤ M * ε⁻¹) : 2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * M ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by
  calc 2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * (M * ε⁻¹) ^ d * ε⁻¹ := by gcongr
    _ = 2 * M ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by rw [mul_pow, ← Real.rpow_natCast (ε⁻¹) d,
        Real.rpow_add (inv_pos.mpr hε), Real.rpow_one]; ring

private lemma compose_grid_mul_le {d n_c N : ℕ} (hn_c : 1 ≤ n_c) {C' M_N ε : ℝ} (hC' : 0 ≤ C')
    (hMN : 0 ≤ M_N) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    ((max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℕ) : ℝ) ≤
      (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hpow : (2 : ℝ) ≤ Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
    rw [rpow_neg_add_one hε d]
    have h2 : (2 : ℝ) ≤ (ε⁻¹) ^ ((d : ℝ) + 1) := (Real.rpow_one 2).symm.le.trans
      ((Real.rpow_le_rpow (by norm_num) hinv2 zero_le_one).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hinv2]) (by linarith)))
    nlinarith only [Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn_c)), h2]
  have hceil := (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε)).le
  have hnum : 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε ≤
      2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by
    rw [div_eq_mul_inv, show 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ =
      C' * Real.sqrt n_c * (2 * (N : ℝ) ^ d * ε⁻¹) by ring]
    exact (mul_le_mul_of_nonneg_left (inv_eps_pow_le_const_mul hε (d := d) hN)
      (by positivity : 0 ≤ C' * Real.sqrt n_c)).trans_eq (by rw [← rpow_neg_add_one hε d]; ring)
  have hsp : (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) = 2 * C' * M_N ^ d *
      (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) + Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by ring
  push_cast; exact max_le (by nlinarith only [hpow, (by positivity : 0 ≤ 2 * C' * M_N ^ d), hsp])
    (by linarith only [hceil, hnum, hpow, hsp])

private lemma compose_eps_div_bounds (m d : ℕ) {N : ℕ} {M_N ε : ℝ} (hMN : 1 ≤ M_N) (hN1 : 1 ≤ N)
    (hε : 0 < ε) (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    let ε₀ := ε / (2 * (N : ℝ) ^ d)
    Real.log (ε₀⁻¹) ≤ ((d : ℝ) + 1) * Real.log (ε⁻¹) + Real.log (2 * M_N ^ d) ∧
    ε₀ ^ (-(m : ℝ) - 1) ≤ (2 * M_N ^ d) ^ ((m : ℝ) + 1) * ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
  intro ε₀; have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀_inv_le : ε₀⁻¹ ≤ 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) :=
    (show ε₀⁻¹ = 2 * (N : ℝ) ^ d * ε⁻¹ by dsimp [ε₀]; field_simp [hε.ne']).trans_le
      (inv_eps_pow_le_const_mul hε hN)
  refine ⟨?_, ?_⟩
  · have hle := Real.log_le_log (inv_pos.mpr hε₀_pos) hε₀_inv_le
    rw [Real.log_mul (by linarith [one_le_pow₀ (n := d) hMN]) (Real.rpow_pos_of_pos
      (inv_pos.mpr hε) _).ne', Real.log_rpow (inv_pos.mpr hε)] at hle; linarith only [hle]
  · rw [rpow_neg_add_one hε₀_pos]; have h1 := Real.rpow_le_rpow (inv_pos.mpr hε₀_pos).le
      hε₀_inv_le (add_nonneg m.cast_nonneg zero_le_one)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _), ← Real.rpow_mul
      (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at h1
    exact h1.trans_eq (by congr 2; ring)

/-! ### Section 1: Reversed-Order Single-Operator Scaling (Remark 3.13 & Table 2) -/

/-- Quantitative single-operator ReLU scaling law in the reversed approximation order
(functionals first, functions second; `Remark 3.13` and `Table 2`) for `0 < ε ≤ 1 / 2`. -/
theorem exists_single_operator_scaling_approx_reversed {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V L_G r : ℝ} (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_U : 0 < β_U) (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hL_G : 0 < L_G)
    (hr : 1 ≤ r) {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U) {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : ℝ, 0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_L1 ∧
      0 < C_K1 ∧ 0 < C_κ1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let δ := C_δ * ε
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c / ε⌉₊
          let N := max 2 ⌈2 * C_V * Real.sqrt d_V * (H : ℝ) ^ n_c / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (H : ℝ) ≤ (2 * C' * Real.sqrt n_c + 1) * ε⁻¹ ∧
            (L_2 : ℝ) ≤ C_L2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) *
              ε ^ (-(n_c : ℝ) - 1) ∧ InReluClass (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧
            (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
            (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧
            (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
            (N : ℝ) ≤ (2 * C_V * (2 * C' * Real.sqrt n_c + 1) ^ n_c + 1) * Real.sqrt d_V *
              ε ^ (-(n_c : ℝ) - 1) ∧
            (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_c : ℝ) + 1) *
              Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * (2 * C' * Real.sqrt n_c + 1) ^ n_c)) ∧
            (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_c : ℝ) + 1) *
              Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * (2 * C' * Real.sqrt n_c + 1) ^ n_c)) ∧
            κ_1 ≤ C_κ1 * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * (2 * (2 * C' * Real.sqrt n_c + 1) ^ n_c)
              ^ ((d_V : ℝ) + 1) * ε ^ (-((n_c : ℝ) + 1) * ((d_V : ℝ) + 1)) ∧
            InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
            (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧
            (∀ x ∈ hypercube d_V γ_V, (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧
            (∀ u ∈ U, supCubeDist d_V γ_V (G u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                G (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
              ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                G (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x| ≤
                ε) ∧
            sSup (Set.range fun p : U × hypercube d_V γ_V ↦ |G p.1.1 p.2.1 - ∑ ℓ : Fin (N ^ d_V),
              ∑ k : Fin (H ^ n_c), G (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                b k (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ≤ ε := by
  obtain ⟨C_V, C_L1_0, C_K1_0, C_κ1_0, hCV, hCL1, hCK1, hCκ1, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  set L_f : ℝ := L_G * ((2 * γ_U) ^ d_U) ^ (1 / r); have hLf : 0 < L_f := by positivity
  obtain ⟨C'_2, C_L2_0, C_K2_0, C_κ2_0, hC'2, hCL2, hCK2, hCκ2, hfunc_approx⟩ :=
    exists_functional_scaling_approx hβ_U (mul_pos two_pos hLf)
  set C' : ℝ := C'_2 / 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C_V, 1 / (4 * L_f * L_U), C', C_L1_0, C_K1_0, C_κ1_0, C_L2_0, C_K2_0, C_κ2_0,
    hCV, by positivity, hC', hCL1, hCK1, hCκ1, hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half δ n_c c hc_mem hc_cov H N
  let H' := max 2 ⌈C'_2 * Real.sqrt n_c / ε⌉₊
  have hHH' : H = H' := by
    dsimp only [H, H', C']; rw [show 2 * (C'_2 / 2) * Real.sqrt n_c / ε =
      C'_2 * Real.sqrt n_c / ε by ring]
  obtain ⟨L_2, K_2, κ_2, b', u_k', hL2, hK2, hκ2, hb_class', hb_bdd', hb_sum', huk', hf_appr'⟩ :=
    hfunc_approx hγ_U hL_U hε hε_half c hc_mem fun x hx ↦
      let ⟨m, hm⟩ := hc_cov x hx; ⟨m, by convert hm using 2; dsimp [δ]; ring⟩
  set M_H : ℝ := 2 * C' * Real.sqrt n_c + 1
  have hMH1 : 1 ≤ M_H := by dsimp [M_H]; linarith [mul_nonneg hC'.le (Real.sqrt_nonneg n_c)]
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  have hH_le : (H : ℝ) ≤ M_H * ε⁻¹ := by
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * C' * Real.sqrt n_c / ε)).le
    have hsp : M_H * ε⁻¹ = 2 * C' * Real.sqrt n_c / ε + ε⁻¹ := by dsimp [M_H]; ring
    dsimp only [H]; push_cast; exact max_le (hinv2.trans (le_mul_of_one_le_left
      (inv_nonneg.mpr hε.le) hMH1)) (by linarith only [hceil, hinv2, hsp])
  have hH1 : 1 ≤ H := le_trans (by decide) (le_max_left 2 _); set ε₁ : ℝ := ε / (2 * (H : ℝ) ^ n_c)
  have hε₁_le : ε₁ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [hε_half, one_le_pow₀ (n := n_c) (by exact_mod_cast hH1 : (1 : ℝ) ≤ H)])
  let N' := max 2 ⌈C_V * Real.sqrt d_V / ε₁⌉₊
  have hNN' : N = N' := by dsimp only [N, N', ε₁]; congr 2; field_simp
  obtain ⟨L_1, K_1, κ_1, τ', hL1, hK1, hκ1, hτ_class', hτ_bdd', hτ_sum', hτ_appr'⟩ :=
    hV_approx hd_V (by dsimp [ε₁]; positivity : 0 < ε₁) hε₁_le
  have hN_le : (N : ℝ) ≤ (2 * C_V * M_H ^ n_c + 1) * Real.sqrt d_V * ε ^ (-(n_c : ℝ) - 1) :=
    compose_grid_mul_le (d := n_c) hd_V hCV.le (by positivity) hε hε_half hH_le
  obtain ⟨hlog_ε₁, hpow_ε₁⟩ := compose_eps_div_bounds d_V n_c hMH1 hH1 hε hH_le
  have hlogB1 : ∀ {X : ℕ} {C : ℝ}, 0 ≤ C →
      (X : ℝ) ≤ C * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹)) →
      (X : ℝ) ≤ C * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_c : ℝ) + 1) *
        Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * M_H ^ n_c)) := fun hC hX ↦ (hX.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_ε₁
      (sq_nonneg _))) hC)).trans_eq (by ring)
  let eH : Fin (H ^ n_c) ≃ Fin (H' ^ n_c) := Fin.castOrderIso (congrArg (· ^ n_c) hHH')
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  let uk := fun k ↦ u_k' (eH k); let b := fun k z ↦ b' (eH k) z; let τ := fun ℓ x ↦ τ' (eN ℓ) x
  have hG_err : ∀ u ∈ U, ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin (N ^ d_V),
      ∑ k : Fin (H ^ n_c), G (uk k) (uniformGridPoint d_V γ_V N ℓ) *
        b k (sampleAtCenters c u) * τ ℓ x| ≤ ε := by
    intro u hu x hx; let z := sampleAtCenters c u
    let g := fun (k : Fin (H ^ n_c)) (ℓ : Fin (N ^ d_V)) ↦ G (uk k) (uniformGridPoint d_V γ_V N ℓ)
    have h1 : |G u x - ∑ k : Fin (H ^ n_c), G (uk k) x * b k z| ≤ ε / 2 := by
      dsimp only [uk, b, z]; rw [Equiv.sum_comp eH fun k' ↦ G (u_k' k') x * b' k' z]
      have h2 := hf_appr' hU (fun w ↦ 2 * G w x) (fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos two_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        calc |G u₁ x - G u₂ x| ≤ supCubeDist d_V γ_V (G u₁) (G u₂) := le_supCubeDist (B := 2 * β_V)
              (fun y hy ↦ by linarith only [abs_sub (G u₁ y) (G u₂ y),
                (isLipschitzBoundedSet_iff.mp hV).2 (G u₁) (hGV u₁ hu₁) y hy,
                (isLipschitzBoundedSet_iff.mp hV).2 (G u₂) (hGV u₂ hu₂) y hy]) hx
          _ ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂ := hG_lip u₁ hu₁ u₂ hu₂
          _ ≤ L_f * supCubeDist d_U γ_U u₁ u₂ := by
              dsimp [L_f]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (lpCubeDist_le_meas_mul_supCubeDist hγ_U.le hr hu₁ hu₂) hL_G.le) u hu
      have hpull : 2 * G u x - ∑ k', 2 * G (u_k' k') x * b' k' z =
          2 * (G u x - ∑ k', G (u_k' k') x * b' k' z) := by
        rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, abs_mul, abs_of_pos two_pos] at h2; linarith
    have hsumN : ∀ {M}, N' = M → ∀ (e : Fin (M ^ d_V) ≃ Fin (N' ^ d_V)),
        (∀ ℓ, (e ℓ : ℕ) = ℓ) → ∀ k,
        (∑ ℓ : Fin (M ^ d_V), G (uk k) (uniformGridPoint d_V γ_V M ℓ) * τ' (e ℓ) x) =
        ∑ ℓ : Fin (N' ^ d_V), G (uk k) (uniformGridPoint d_V γ_V N' ℓ) * τ' ℓ x := by
      rintro M rfl e he k; rw [show e = Equiv.refl _ from Equiv.ext fun j ↦ Fin.ext (he j)]; rfl
    have h2 : ∀ k : Fin (H ^ n_c), |G (uk k) x - ∑ ℓ : Fin (N ^ d_V), g k ℓ * τ ℓ x| ≤
        ε / (2 * ((H ^ n_c : ℕ) : ℝ)) := fun k ↦ by
      dsimp only [g, τ]; rw [hsumN hNN'.symm eN (fun _ ↦ rfl) k, Nat.cast_pow]
      exact (hτ_appr' hV (G (uk k)) (hGV _ (huk' (eH k)))).2 x hx
    have hsplit : G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c), g k ℓ * b k z * τ ℓ x =
        (G u x - ∑ k : Fin (H ^ n_c), G (uk k) x * b k z) +
        ∑ k : Fin (H ^ n_c), (G (uk k) x - ∑ ℓ : Fin (N ^ d_V), g k ℓ * τ ℓ x) * b k z := by
      rw [Finset.sum_comm]; simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib,
        mul_right_comm _ (b _ z) (τ _ x)]; ring
    have h2sum : |∑ k : Fin (H ^ n_c),
        (G (uk k) x - ∑ ℓ : Fin (N ^ d_V), g k ℓ * τ ℓ x) * b k z| ≤ ε / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
        ε / (2 * ((H ^ n_c : ℕ) : ℝ))) fun k _ ↦ (abs_mul _ _).trans_le ((mul_le_of_le_one_right
        (abs_nonneg _) (abs_le.mpr ⟨by linarith [(hb_bdd' (eH k) z).1],
        (hb_bdd' (eH k) z).2⟩)).trans (h2 k))).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [show ((H ^ n_c : ℕ) : ℝ) ≠ 0 by positivity]
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith only [h1, h2sum])
  refine ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, uk, hH_le, hL2, hK2, hκ2,
    inReluClass_iff.mpr fun k ↦ inReluClass_iff.mp hb_class'
    (eH k), fun k z ↦ hb_bdd' (eH k) z, fun z hz ↦ (Equiv.sum_comp eH fun k' ↦ b' k' z).trans
    (hb_sum' z hz), fun k ↦ huk' (eH k), hN_le, hlogB1 hCL1.le hL1, hlogB1 hCK1.le hK1,
    (hκ1.trans (mul_le_mul_of_nonneg_left hpow_ε₁ (by positivity))).trans_eq (by ring),
    inReluClass_iff.mpr fun ℓ ↦ inReluClass_iff.mp hτ_class' (eN ℓ), fun ℓ x ↦ hτ_bdd' (eN ℓ) x,
    fun x hx ↦ (Equiv.sum_comp eN fun ℓ' ↦ τ' ℓ' x).trans (hτ_sum' x hx), fun u hu ↦
    ⟨supCubeDist_le hγ_V.le (hG_err u hu), hG_err u hu⟩,
    Real.sSup_le (Set.forall_mem_range.mpr fun ⟨u, x⟩ ↦ hG_err u.1 u.2 x.1 x.2) hε.le⟩

/-! ### Private Lambert-W & Exponential Budget Helpers -/

private lemma tendsto_lambertW_budget_eps {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop ∧
      (εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / γ)) := by
  intro εFn; have hc : 0 < θ / γ := div_pos hθ hγ
  let g : ℝ → ℝ := fun B ↦ Real.log B / Real.lambertW (Real.log B / (θ / γ))
  have hpow_div : Tendsto (fun B ↦
      g B ^ (-1 / γ) / (Real.log B / Real.log (Real.log B)) ^ (-1 / γ)) atTop (𝓝 1) := by
    refine ((by simpa [Real.one_rpow] using (Real.continuousAt_rpow_const _ _ (Or.inl
      one_ne_zero)).tendsto.comp (Real.tendsto_log_div_lambertW_div_log_div_log_log hc) :
      Tendsto ((fun y : ℝ ↦ y ^ (-1 / γ)) ∘ fun B ↦
        g B / (Real.log B / Real.log (Real.log B))) atTop (𝓝 1))).congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with B hB
    have hlogB : 1 < Real.log B := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hB
    exact Real.div_rpow (div_nonneg (zero_le_one.trans hlogB.le) (Real.lambertW_pos (div_pos
      (zero_lt_one.trans hlogB) hc)).le) (div_nonneg (zero_le_one.trans hlogB.le)
      (Real.log_pos hlogB).le) (-1 / γ)
  have heq_eps : εFn =ᶠ[atTop] (fun B ↦ ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hx : 0 < Real.log B / (θ / γ) := div_pos (Real.log_pos hB) hc
    rw [show εFn B = (Real.exp (Real.lambertW (Real.log B / (θ / γ)))) ^ (-1 / γ) by
      dsimp only [εFn]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1
      field_simp, ← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply, show Real.log B /
        (θ / γ) / Real.lambertW (Real.log B / (θ / γ)) = (θ / γ)⁻¹ * g B by dsimp [g]; ring]
    exact Real.mul_rpow (inv_pos.mpr hc).le
      (div_nonneg (Real.log_pos hB).le (Real.lambertW_pos hx).le)
  have hmul := (Asymptotics.isEquivalent_of_tendsto_one hpow_div).isTheta.const_mul_left
    (Real.rpow_pos_of_pos (inv_pos.mpr hc) (-1 / γ)).ne'
  refine ⟨((Real.tendsto_lambertW_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop (div_pos hγ
    hθ))).const_mul_atTop (one_div_pos.mpr hγ)).congr' (Eventually.of_forall fun B ↦ by
    dsimp only [εFn, Function.comp_def]; rw [← Real.exp_neg, Real.log_exp]; ring),
    hmul.1.congr' heq_eps.symm .rfl, hmul.2.congr' .rfl heq_eps.symm⟩

private lemma eventually_lambertW_budget_threshold {γ θ₁ : ℝ} (hγ : 0 < γ) (hθ₁ : 0 < θ₁) :
    let θ := θ₁ + 1
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∀ {B : ℝ}, B₀ ≤ B →
      0 < εFn B ∧ εFn B ≤ 1 / 2 ∧ 1 ≤ Real.log ((εFn B)⁻¹) ∧
      Real.exp (θ₁ * Real.log ((εFn B)⁻¹) * Real.exp (γ * Real.log ((εFn B)⁻¹)) + 1) ≤ B := by
  intro θ εFn; have hθ : 0 < θ := by dsimp [θ]; linarith
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_lambertW_budget_eps hγ hθ).1.eventually_ge_atTop (max 1 (Real.log 2))))
  refine ⟨max (Real.exp 2) B₁, lt_of_lt_of_le (Real.exp_lt_exp.mpr one_lt_two) (le_max_left _ _),
    fun {B} hB ↦ ?_⟩
  obtain ⟨hB_gt1, ht_ge⟩ := hB₁ B (le_trans (le_max_right _ B₁) hB)
  set t : ℝ := Real.log ((εFn B)⁻¹)
  have hx : 0 < (γ / θ) * Real.log B := mul_pos (div_pos hγ hθ) (Real.log_pos hB_gt1)
  have ht_eq : t = (1 / γ) * Real.lambertW ((γ / θ) * Real.log B) := by
    dsimp only [t, εFn]; rw [← Real.exp_neg, Real.log_exp]; ring
  have hw : Real.lambertW ((γ / θ) * Real.log B) * Real.exp (γ * t) = (γ / θ) * Real.log B := by
    rw [show γ * t = Real.lambertW ((γ / θ) * Real.log B) by rw [ht_eq]; field_simp [hγ.ne'],
      ← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]
    exact mul_div_cancel₀ _ (Real.lambertW_pos hx).ne'
  have hlogB : Real.log B = θ * t * Real.exp (γ * t) := by
    calc Real.log B = (θ / γ) * ((γ / θ) * Real.log B) := by field_simp [hγ.ne', hθ.ne']
      _ = θ * t * Real.exp (γ * t) := by rw [← hw, ht_eq]; ring
  have h1_le_t : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have hε_pos : 0 < εFn B := Real.exp_pos _
  refine ⟨hε_pos, (inv_inv _).symm.trans_le ((inv_anti₀ (by norm_num) ((Real.log_le_log_iff
    (by norm_num) (inv_pos.mpr hε_pos)).mp (le_trans (le_max_right _ _) ht_ge))).trans_eq
    (by norm_num)), h1_le_t, (Real.exp_le_exp.mpr ?_).trans_eq
    (Real.exp_log (lt_trans zero_lt_one hB_gt1))⟩
  have h1_le_tE := one_le_mul_of_one_le_of_one_le h1_le_t
    (Real.one_le_exp (mul_nonneg hγ.le (zero_le_one.trans h1_le_t)))
  rw [hlogB]; linarith only [h1_le_tE, (show θ₁ * t * Real.exp (γ * t) + t * Real.exp (γ * t) =
    θ * t * Real.exp (γ * t) by dsimp [θ]; ring)]

private lemma sqrt_nat_le_self {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, le_self_pow₀ (Nat.one_le_cast.mpr hn) (by norm_num)⟩

private lemma mul_exp_le_exp' {A Y : ℝ} : A * Real.exp Y ≤ Real.exp (Y + A) := by
  rw [add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A]) (Real.exp_pos Y).le

private lemma exp_pow_E_le' {x c E : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x ≤ Real.exp (c * E)) :
    x ^ n ≤ Real.exp ((n : ℝ) * c * E) :=
  (pow_le_pow_left₀ hx h n).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)

private lemma nc_cover_rpow_le {d_U p n_c : ℕ} {γ_U C_δ δ ε : ℝ} (hγ_U : 0 < γ_U)
    (hCδ : 0 < C_δ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδ : δ = C_δ * ε ^ p)
    (hnc_cov : (n_c : ℝ) ≤ (2 * γ_U * Real.sqrt d_U / δ + 1) ^ d_U) :
    (n_c : ℝ) ≤ (2 * γ_U * Real.sqrt d_U / C_δ + 1) ^ d_U *
      Real.exp (((p * d_U : ℕ) : ℝ) * Real.log (ε⁻¹)) := by
  have hpow1 : 1 ≤ (ε⁻¹) ^ p := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans
    ((le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])))
  have hbase : 2 * γ_U * Real.sqrt d_U / δ + 1 ≤
      (2 * γ_U * Real.sqrt d_U / C_δ + 1) * (ε⁻¹) ^ p := by
    rw [hδ, div_eq_mul_inv, mul_inv, ← inv_pow, div_eq_mul_inv]
    nlinarith only [hpow1, (show 0 ≤ 2 * γ_U * Real.sqrt d_U * C_δ⁻¹ by positivity)]
  refine (hnc_cov.trans (pow_le_pow_left₀ (by rw [hδ]; positivity) hbase _)).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (ε⁻¹) (p * d_U),
    Real.rpow_def_of_pos (inv_pos.mpr hε), mul_comm (Real.log (ε⁻¹)), mul_comm]

private lemma budget_sum_exp_bound {d_V n_c N H K_1 K_2 : ℕ}
    {γ C_U0 C_K1 C_K2 c_N c_H A_1 A_2 X_1 X_2 ε : ℝ} (hdV : 1 ≤ d_V) (hnc1 : 1 ≤ n_c)
    (hγ : 1 ≤ γ) (hCU0 : 0 ≤ C_U0) (hCK1 : 0 ≤ C_K1) (hCK2 : 0 ≤ C_K2) (hcH : 0 ≤ c_H)
    (hA1 : 0 ≤ A_1) (hA2 : 0 ≤ A_2) (hX20 : 0 ≤ X_2) (ht1 : 1 ≤ Real.log (ε⁻¹))
    (hnc_le : (n_c : ℝ) ≤ C_U0 * Real.exp (γ * Real.log (ε⁻¹)))
    (hN_exp : (N : ℝ) ≤ Real.exp (c_N * (Real.log (ε⁻¹) * Real.exp (γ * Real.log (ε⁻¹)))))
    (hH_exp : (H : ℝ) ≤ Real.exp (c_H * Real.log (ε⁻¹)))
    (hK1 : (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * X_1))
    (hX1 : X_1 ≤ A_1 * (Real.log (ε⁻¹) * Real.exp (γ * Real.log (ε⁻¹))))
    (hK2 : (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * X_2))
    (hX2 : X_2 ≤ A_2 * Real.exp (γ * Real.log (ε⁻¹))) :
    let t := Real.log (ε⁻¹)
    let c_NK1 := (d_V : ℝ) * c_N + C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) + 1
    let c_HK2 := C_U0 * c_H + 3 * γ + C_K2 * C_U0 ^ 2 * (C_U0 + A_2)
    (N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_c * (K_2 : ℝ) ≤
      Real.exp (max 1 (max c_NK1 c_HK2) * t * Real.exp (γ * t) + 1) := by
  set t := Real.log (ε⁻¹); set E := t * Real.exp (γ * t)
  have ht_le_E : t ≤ E := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have h1_E : 1 ≤ E := le_trans ht1 ht_le_E
  have hK1_le : (K_1 : ℝ) ≤ Real.exp ((C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) + 1) * E) := by
    have h1 : (d_V : ℝ) ^ 2 * Real.log d_V ≤ (d_V : ℝ) ^ 3 * E :=
      (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity :
        (0 : ℝ) < d_V)).trans (sub_le_self _ zero_le_one)) (sq_nonneg _)).trans
        ((le_mul_of_one_le_right (by positivity) h1_E).trans_eq (by ring))
    have hK1_nn : 0 ≤ C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) := by positivity
    have hpoly : (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) * E := (hK1.trans
      (mul_le_mul_of_nonneg_left (add_le_add h1 ((mul_le_mul_of_nonneg_left hX1
        (sq_nonneg (d_V : ℝ))).trans_eq (mul_assoc _ _ _).symm)) hCK1)).trans_eq (by ring)
    exact ((hpoly.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp E] :
      E ≤ Real.exp E) hK1_nn)).trans mul_exp_le_exp').trans
      (Real.exp_le_exp.mpr (by nlinarith only [h1_E, hK1_nn]))
  have hNK1 : (N : ℝ) ^ d_V * (K_1 : ℝ) ≤
      Real.exp (((d_V : ℝ) * c_N + C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) + 1) * E) :=
    (mul_le_mul (exp_pow_E_le' (n := d_V) (Nat.cast_nonneg N) hN_exp) hK1_le (Nat.cast_nonneg _)
      (by positivity)).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have hH_pow : (H : ℝ) ^ n_c ≤ Real.exp (C_U0 * c_H * E) :=
    (exp_pow_E_le' (n := n_c) (Nat.cast_nonneg H) hH_exp).trans (Real.exp_le_exp.mpr (by
      nlinarith only [(mul_le_mul_of_nonneg_right hnc_le (by positivity : 0 ≤ t)).trans_eq
        (by dsimp [E]; ring : C_U0 * Real.exp (γ * t) * t = C_U0 * E), hcH]))
  have hK2_le : (K_2 : ℝ) ≤ Real.exp ((3 * γ + C_K2 * C_U0 ^ 2 * (C_U0 + A_2)) * E) := by
    have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n_c)
    have hsum : Real.log n_c + X_2 ≤ (C_U0 + A_2) * Real.exp (γ * t) :=
      (add_le_add ((by linarith [hl] : Real.log n_c ≤ n_c).trans hnc_le) hX2).trans_eq (by ring)
    have hnc2 : (n_c : ℝ) ^ 2 ≤ C_U0 ^ 2 * Real.exp (2 * γ * t) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnc_le 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf)
    have hK2' : (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * (Real.log n_c + X_2)) := hK2.trans_eq (by ring)
    have hprod : (K_2 : ℝ) ≤ C_K2 * C_U0 ^ 2 * (C_U0 + A_2) * Real.exp (3 * γ * t) :=
      (hK2'.trans (mul_le_mul_of_nonneg_left (mul_le_mul hnc2 hsum (add_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr hnc1)) hX20) (by positivity)) hCK2)).trans_eq
        (by rw [show 3 * γ * t = 2 * γ * t + γ * t by ring, Real.exp_add]; ring)
    refine (hprod.trans mul_exp_le_exp').trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left ht_le_E (by positivity : 0 ≤ 3 * γ),
      le_mul_of_one_le_right (by positivity : 0 ≤ C_K2 * C_U0 ^ 2 * (C_U0 + A_2)) h1_E]
  have hHK2 : (H : ℝ) ^ n_c * (K_2 : ℝ) ≤
      Real.exp ((C_U0 * c_H + 3 * γ + C_K2 * C_U0 ^ 2 * (C_U0 + A_2)) * E) :=
    (mul_le_mul hH_pow hK2_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  set c₁ := (d_V : ℝ) * c_N + C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) + 1
  set c₂ := C_U0 * c_H + 3 * γ + C_K2 * C_U0 ^ 2 * (C_U0 + A_2)
  have hm := add_le_add (hNK1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left c₁ c₂) (by positivity)))) (hHK2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (by positivity))))
  have h2e : (2 : ℝ) * Real.exp (max c₁ c₂ * E) ≤ Real.exp (1 + max c₁ c₂ * E) :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      (Real.exp_pos _).le).trans_eq (by rw [Real.exp_add])
  have hle := mul_le_mul_of_nonneg_right (le_max_right 1 (max c₁ c₂)) (by positivity : 0 ≤ E)
  exact ((by linarith only [hm] : _ ≤ 2 * Real.exp (max c₁ c₂ * E)).trans h2e).trans
    (Real.exp_le_exp.mpr (by linarith only [hle]))

/-! ### Section 2: Total Parameter Budget Scaling Laws (Remarks 3.14 & 3.15) -/

/-- Total parameter-budget scaling law for standard-order single-operator approximation
(`Remark 3.14`, `\label{rem:totalParametersOperatorLearning}`):
`εFn B =Θ[atTop] (log B / log (log B)) ^ (-1 / ((1 + d_V) * d_U))` with parameter budget
`N^{d_V} * K_1 + H^{n_c} * K_2 ≤ B`. -/
theorem exists_single_operator_param_budget_rate {d_U d_V : ℕ} (hd_U : 1 ≤ d_U) (hd_V : 1 ≤ d_V)
    {γ_U γ_V β_U β_V L_U L_V L_G r : ℝ} (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hL_G : 0 < L_G) (hr : 1 ≤ r)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂) :
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ, (εFn =Θ[atTop] fun B ↦
        (Real.log B / Real.log (Real.log B)) ^ (-1 / (((1 : ℝ) + d_V) * d_U))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → ∃ (ε : ℝ) (n_c N H L_1 K_1 L_2 K_2 : ℕ) (κ_1 κ_2 : ℝ)
        (c : Fin n_c → EuclideanSpace ℝ (Fin d_U))
        (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
        (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
        (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
        ε = εFn B ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
        InReluClass (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧
        (∀ m, c m ∈ hypercube d_U γ_U) ∧ (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
        ((N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_c * (K_2 : ℝ) ≤ B) ∧
        (∀ u ∈ U, supCubeDist d_V γ_V (G u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
            G (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
          ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
            G (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
        sSup (Set.range fun p : U × hypercube d_V γ_V ↦ |G p.1.1 p.2.1 - ∑ ℓ : Fin (N ^ d_V),
          ∑ k : Fin (H ^ n_c), G (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
            b k (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ≤ ε := by
  obtain ⟨C_V, C_δ, C', _, C_K1, _, _, C_K2, _, hCV, hCδ, hC', _, hCK1, _, _, hCK2, _, hSOS⟩ :=
    exists_single_operator_scaling_approx hd_V hγ_U hγ_V hβ_U
      hL_U hL_V hL_G hr hU hV hGV hG_lip
  let γ : ℝ := ((1 : ℝ) + d_V) * d_U
  have hγ1 : 1 ≤ γ := by dsimp [γ]; nlinarith only
    [(by exact_mod_cast hd_U : (1 : ℝ) ≤ d_U), (by exact_mod_cast hd_V : (1 : ℝ) ≤ d_V)]
  have hγ : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  let M_N := 2 * C_V * Real.sqrt d_V + 1; let C_U0 := (2 * γ_U * Real.sqrt d_U / C_δ + 1) ^ d_U
  let c_H := γ + (2 * C' * M_N ^ d_V + 1) * C_U0 + d_V + 1; let c_N := M_N + 1
  let A_2 := ((d_V : ℝ) + 1) + 2 * M_N ^ d_V
  let θ₁ := max 1 (max ((d_V : ℝ) * c_N + C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * 1) + 1)
    (C_U0 * c_H + 3 * γ + C_K2 * C_U0 ^ 2 * (C_U0 + A_2)))
  let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / (θ₁ + 1)) * Real.log B))
  obtain ⟨B₀, hB₀, hthresh_all⟩ := eventually_lambertW_budget_threshold hγ (by positivity : 0 < θ₁)
  refine ⟨B₀, hB₀, εFn, (tendsto_lambertW_budget_eps hγ (by positivity : 0 < θ₁ + 1)).2,
    fun {B} hB ↦ ?_⟩
  obtain ⟨hε_pos, hε_half, ht1, hB_exp⟩ := hthresh_all hB
  set ε := εFn B; set δ := C_δ * ε ^ (d_V + 1); set t := Real.log (ε⁻¹)
  set E := t * Real.exp (γ * t)
  have hcovU := exists_ball_cover_hypercube hd_U hγ_U (by positivity : 0 < δ)
  let M_U := Nat.floor (2 * γ_U * Real.sqrt d_U / δ) + 1; let n_c := M_U ^ d_U
  let c : Fin n_c → EuclideanSpace ℝ (Fin d_U) := fun m ↦ uniformGridPoint d_U γ_U M_U m
  let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊
  let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, _, hK1, _, hτ_class, _, _,
    hH, _, hK2, _, hb_class, _, _, huk, happr, hsup⟩ := hSOS hε_pos hε_half c hcovU.1 hcovU.2.1
  have hnc1 : 1 ≤ n_c := Nat.one_le_pow d_U M_U (Nat.le_add_left 1 _)
  have hexp_γt : 1 ≤ Real.exp (γ * t) := Real.one_le_exp (by positivity)
  have ht_le_E : t ≤ E := le_mul_of_one_le_right (by positivity) hexp_γt
  have h1_E : 1 ≤ E := le_trans ht1 ht_le_E
  have hMN1 : 1 ≤ M_N := by dsimp [M_N]; linarith [show 0 ≤ 2 * C_V * Real.sqrt d_V by positivity]
  have hnc_le : (n_c : ℝ) ≤ C_U0 * Real.exp (γ * t) := (nc_cover_rpow_le hγ_U hCδ hε_pos hε_half
    rfl hcovU.2.2).trans_eq (by congr 2; dsimp [γ, t]; push_cast; ring)
  have hN_exp : (N : ℝ) ≤ Real.exp (c_N * E) :=
    ((hN.trans_eq (by rw [← Real.exp_log (inv_pos.mpr hε_pos)])).trans (mul_le_mul
      ((by linarith [Real.add_one_le_exp M_N] : M_N ≤ Real.exp M_N).trans (Real.exp_le_exp.mpr
        (le_mul_of_one_le_right (by positivity) h1_E))) (Real.exp_le_exp.mpr ht_le_E)
      (by positivity) (by positivity))).trans_eq (by rw [← Real.exp_add]; dsimp [c_N]; ring_nf)
  have hH_exp : (H : ℝ) ≤ Real.exp (c_H * t) := by
    rw [rpow_neg_add_one_exp hε_pos] at hH
    have h1 : (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_c ≤ Real.exp (γ * t +
        (2 * C' * M_N ^ d_V + 1) * C_U0) := ((mul_le_mul_of_nonneg_left
      ((sqrt_nat_le_self hnc1).trans hnc_le) (by positivity :
        0 ≤ 2 * C' * M_N ^ d_V + 1)).trans_eq (mul_assoc _ _ _).symm).trans mul_exp_le_exp'
    refine ((hH.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)).trans_eq
      (by rw [← Real.exp_add])).trans (Real.exp_le_exp.mpr ?_)
    dsimp [c_H]; nlinarith only [ht1, (by positivity : 0 ≤ (2 * C' * M_N ^ d_V + 1) * C_U0)]
  have hX2 : ((d_V : ℝ) + 1) * t + Real.log (2 * M_N ^ d_V) ≤ A_2 * Real.exp (γ * t) := by
    have htE : t ≤ Real.exp (γ * t) := (by linarith [Real.add_one_le_exp t] :
      t ≤ Real.exp t).trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) hγ1))
    have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * M_N ^ d_V)
    dsimp [A_2]; nlinarith only [htE, hl, hexp_γt,
      (by positivity : 0 ≤ (d_V : ℝ) + 1), (by positivity : 0 ≤ 2 * M_N ^ d_V)]
  have hB_le := budget_sum_exp_bound (c_N := c_N) (c_H := c_H) (A_1 := 1) (A_2 := A_2)
    (X_1 := t) (X_2 := ((d_V : ℝ) + 1) * t + Real.log (2 * M_N ^ d_V)) hd_V hnc1 hγ1
    (by positivity) hCK1.le hCK2.le (by positivity) zero_le_one (by positivity) (add_nonneg
      (by positivity) (Real.log_nonneg (by linarith [one_le_pow₀ (n := d_V) hMN1]))) ht1 hnc_le
    hN_exp hH_exp hK1 (by rw [one_mul]; exact ht_le_E)
    (hK2.trans_eq (by congr 1; dsimp [M_N]; ring)) hX2
  exact ⟨ε, n_c, N, H, L_1, K_1, L_2, K_2, κ_1, κ_2, c, τ, b, u_k, rfl, hε_pos, hε_half,
    hτ_class, hb_class, hcovU.1, huk, hB_le.trans hB_exp, happr, hsup⟩

/-- Reversed-order single-operator parameter-budget scaling law (`Remark 3.15`,
`\label{rem:complexityOrder}`): `εFn B =Θ[atTop] (log B / log (log B)) ^ (-1 / d_U)` with
`N^{d_V} * K_1 + H^{n_c} * K_2 ≤ B`, improving `1 / ((1 + d_V) * d_U) < 1 / d_U`. -/
theorem exists_single_operator_reversed_param_budget_rate {d_U d_V : ℕ} (hd_U : 1 ≤ d_U)
    (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V L_G r : ℝ} (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_U : 0 < β_U) (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hL_G : 0 < L_G)
    (hr : 1 ≤ r) {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U) {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂) :
    (1 / (((1 : ℝ) + d_V) * d_U) < 1 / (d_U : ℝ)) ∧
    ((fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / (d_U : ℝ))) =o[atTop]
      fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / (((1 : ℝ) + d_V) * d_U))) ∧
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / (d_U : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → ∃ (ε : ℝ) (n_c N H L_1 K_1 L_2 K_2 : ℕ) (κ_1 κ_2 : ℝ)
        (c : Fin n_c → EuclideanSpace ℝ (Fin d_U))
        (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
        (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
        (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
        ε = εFn B ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
        InReluClass (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧
        (∀ m, c m ∈ hypercube d_U γ_U) ∧ (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
        ((N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_c * (K_2 : ℝ) ≤ B) ∧
        (∀ u ∈ U, supCubeDist d_V γ_V (G u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
            G (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
          ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
            G (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
        sSup (Set.range fun p : U × hypercube d_V γ_V ↦ |G p.1.1 p.2.1 - ∑ ℓ : Fin (N ^ d_V),
          ∑ k : Fin (H ^ n_c), G (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
            b k (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ≤ ε := by
  have hdU_pos : (0 : ℝ) < (d_U : ℝ) := by exact_mod_cast hd_U
  have hdU1 : (1 : ℝ) ≤ (d_U : ℝ) := by exact_mod_cast hd_U
  have hlt_exp : 1 / (((1 : ℝ) + d_V) * d_U) < 1 / (d_U : ℝ) := by
    rw [one_div_lt_one_div (by positivity) hdU_pos]
    nlinarith only [hdU_pos, (by exact_mod_cast hd_V : (1 : ℝ) ≤ d_V)]
  have hlog_div : Tendsto (fun B ↦ Real.log B / Real.log (Real.log B)) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero
      ?_)).congr' (by filter_upwards with B; simp [inv_div])
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with B hB
    have h1 : Real.exp 1 < Real.log B := Real.log_exp (Real.exp 1) ▸ Real.log_lt_log
      (Real.exp_pos _) hB
    exact div_pos (zero_lt_one.trans (Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) h1))
      (lt_trans (Real.exp_pos 1) h1)
  have hlittleO : (fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / (d_U : ℝ))) =o[atTop]
      fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / (((1 : ℝ) + d_V) * d_U)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt_exp)).comp hlog_div).congr' ?_
      filter_upwards [hlog_div.eventually_gt_atTop 0] with B hB
      dsimp only [Function.comp_def]; rw [← Real.rpow_sub hB]; congr 1; ring
    · filter_upwards [hlog_div.eventually_gt_atTop 0] with B hB h0
      exact absurd h0 (Real.rpow_pos_of_pos hB _).ne'
  obtain ⟨C_V, C_δ, C', _, C_K1, _, _, C_K2, _, hCV, hCδ, hC', _, hCK1, _, _, hCK2, _, hSOS⟩ :=
    exists_single_operator_scaling_approx_reversed hd_V hγ_U hγ_V hβ_U
      hL_U hL_V hL_G hr hU hV hGV hG_lip
  let C_U0 := (2 * γ_U * Real.sqrt d_U / C_δ + 1) ^ d_U
  let c_MH := (d_U : ℝ) + 2 * C' * C_U0 + 1; let c_2MH := C_U0 * c_MH + 1
  let c_N := (2 * C_V + 1) * d_V + C_U0 * c_MH + C_U0 + 1; let A_1 := C_U0 + 1 + c_2MH
  let θ₁ := max 1 (max ((d_V : ℝ) * c_N + C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * A_1) + 1)
    (C_U0 * (c_MH + 1) + 3 * (d_U : ℝ) + C_K2 * C_U0 ^ 2 * (C_U0 + 1)))
  let εFn : ℝ → ℝ :=
    fun B ↦ Real.exp (-(1 / (d_U : ℝ)) * Real.lambertW (((d_U : ℝ) / (θ₁ + 1)) * Real.log B))
  obtain ⟨B₀, hB₀, hthresh_all⟩ :=
    eventually_lambertW_budget_threshold hdU_pos (by positivity : 0 < θ₁)
  refine ⟨hlt_exp, hlittleO, B₀, hB₀, εFn, (tendsto_lambertW_budget_eps hdU_pos
    (by positivity : 0 < θ₁ + 1)).2, fun {B} hB ↦ ?_⟩
  obtain ⟨hε_pos, hε_half, ht1, hB_exp⟩ := hthresh_all hB
  set ε := εFn B; set δ := C_δ * ε; set t := Real.log (ε⁻¹); set E := t * Real.exp ((d_U : ℝ) * t)
  have hcovU := exists_ball_cover_hypercube hd_U hγ_U (by positivity : 0 < δ)
  let M_U := Nat.floor (2 * γ_U * Real.sqrt d_U / δ) + 1; let n_c := M_U ^ d_U
  let c : Fin n_c → EuclideanSpace ℝ (Fin d_U) := fun m ↦ uniformGridPoint d_U γ_U M_U m
  let H := max 2 ⌈2 * C' * Real.sqrt n_c / ε⌉₊
  let N := max 2 ⌈2 * C_V * Real.sqrt d_V * (H : ℝ) ^ n_c / ε⌉₊
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hH, _, hK2, _, hb_class, _, _, huk,
    hN, _, hK1, _, hτ_class, _, _, happr, hsup⟩ := hSOS hε_pos hε_half c hcovU.1 hcovU.2.1
  have hnc1 : 1 ≤ n_c := Nat.one_le_pow d_U M_U (Nat.le_add_left 1 _)
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hexp_dUt : 1 ≤ Real.exp ((d_U : ℝ) * t) := Real.one_le_exp (mul_nonneg hdU_pos.le ht0)
  have h1_E : 1 ≤ E := le_trans ht1 (le_mul_of_one_le_right ht0 hexp_dUt)
  let M_H := 2 * C' * Real.sqrt n_c + 1
  have hMH1 : 1 ≤ M_H := by dsimp [M_H]; linarith [show 0 ≤ 2 * C' * Real.sqrt n_c by positivity]
  have hnc_le : (n_c : ℝ) ≤ C_U0 * Real.exp ((d_U : ℝ) * t) := (nc_cover_rpow_le (p := 1) hγ_U
    hCδ hε_pos hε_half (by dsimp [δ]; rw [pow_one]) hcovU.2.2).trans_eq
    (by dsimp [C_U0, t, ε]; simp only [one_mul]; rfl)
  have hnc_t_E : (n_c : ℝ) * t ≤ C_U0 * E :=
    (mul_le_mul_of_nonneg_right hnc_le ht0).trans_eq (by dsimp [E]; ring)
  have hnc1_t_E : ((n_c : ℝ) + 1) * t ≤ (C_U0 + 1) * E := (mul_le_mul_of_nonneg_right
    (add_le_add hnc_le hexp_dUt) ht0).trans_eq (by dsimp [E]; ring)
  have hMH_le : M_H ≤ Real.exp (c_MH * t) := by
    have h1 : M_H ≤ (2 * C' * C_U0 + 1) * Real.exp ((d_U : ℝ) * t) := by
      dsimp [M_H]; nlinarith only [(sqrt_nat_le_self hnc1).trans hnc_le, hexp_dUt, hC']
    refine (h1.trans mul_exp_le_exp').trans (Real.exp_le_exp.mpr ?_)
    dsimp [c_MH]; nlinarith only [ht1, (by positivity : 0 ≤ 2 * C' * C_U0 + 1)]
  have hMH_pow : M_H ^ n_c ≤ Real.exp (C_U0 * c_MH * E) :=
    (exp_pow_E_le' (by positivity) hMH_le).trans (Real.exp_le_exp.mpr
      (by nlinarith only [hnc_t_E, (show 0 ≤ c_MH by dsimp [c_MH]; positivity)]))
  have hlog_2MH : Real.log (2 * M_H ^ n_c) ≤ c_2MH * E := (Real.log_le_log (by positivity)
    ((mul_le_mul ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr h1_E)) hMH_pow (by positivity) (by positivity)).trans_eq
      (Real.exp_add _ _).symm)).trans_eq (by rw [Real.log_exp]; dsimp [c_2MH]; ring)
  have hH_exp : (H : ℝ) ≤ Real.exp ((c_MH + 1) * t) :=
    ((hH.trans_eq (by rw [← Real.exp_log (inv_pos.mpr hε_pos)])).trans (mul_le_mul_of_nonneg_right
      hMH_le (Real.exp_pos t).le)).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have hN_exp : (N : ℝ) ≤ Real.exp (c_N * E) := by
    have hf1 : (2 * C_V * M_H ^ n_c + 1) * Real.sqrt d_V ≤ (2 * C_V + 1) * d_V * M_H ^ n_c :=
      (mul_le_mul (by nlinarith only [one_le_pow₀ (n := n_c) hMH1, hCV] :
        2 * C_V * M_H ^ n_c + 1 ≤ (2 * C_V + 1) * M_H ^ n_c) (sqrt_nat_le_self hd_V)
        (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    refine (hN.trans (mul_le_mul (hf1.trans (mul_le_mul (((lt_add_one ((2 * C_V + 1) *
      (d_V : ℝ))).le.trans (Real.add_one_le_exp _)).trans (Real.exp_le_exp.mpr
        (le_mul_of_one_le_right (by positivity) h1_E))) hMH_pow (by positivity) (by positivity)))
      ((rpow_neg_add_one_exp hε_pos).trans_le (Real.exp_le_exp.mpr hnc1_t_E)) (by positivity)
      (by positivity))).trans_eq (by simp only [← Real.exp_add]; dsimp [c_N]; ring_nf)
  have hX2 : t ≤ 1 * Real.exp ((d_U : ℝ) * t) := by
    simpa using (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t).trans
      (Real.exp_le_exp.mpr (le_mul_of_one_le_left ht0 hdU1))
  have hB_le := budget_sum_exp_bound (c_N := c_N) (c_H := c_MH + 1) (A_1 := A_1) (A_2 := 1)
    (X_1 := ((n_c : ℝ) + 1) * t + Real.log (2 * M_H ^ n_c)) (X_2 := t) hd_V hnc1 hdU1
    (by positivity) hCK1.le hCK2.le (by positivity) (by positivity) zero_le_one (by positivity)
    ht1 hnc_le hN_exp hH_exp (hK1.trans_eq (by dsimp only [M_H, t, ε]; congr 1; ring))
    (by dsimp [A_1, E]; linarith only [hnc1_t_E, hlog_2MH]) hK2 hX2
  exact ⟨ε, n_c, N, H, L_1, K_1, L_2, K_2, κ_1, κ_2, c, τ, b, u_k, rfl, hε_pos, hε_half,
    hτ_class, hb_class, hcovU.1, huk, hB_le.trans hB_exp, happr, hsup⟩

/-! ### Section 3: Disproof of the Negative Exponent in Remark 3.13 / Table 2 `κ_1` -/

private lemma affineLayer_eval_sub_le {m n : ℕ} (L : AffineLayer m n) {κ δ : ℝ}
    (hκ : L.maxAbsEntry ≤ κ) {x y : Fin m → ℝ} (hxy : ∀ j, |x j - y j| ≤ δ)
    (i : Fin n) : |L.eval x i - L.eval y i| ≤ (m : ℝ) * κ * δ := by
  have hw := ((L.maxAbsEntry_le_iff κ).mp hκ).2.1
  have h0 : 0 ≤ κ := ((L.maxAbsEntry_le_iff κ).mp hκ).1
  have heq : L.eval x i - L.eval y i = ∑ j : Fin m, L.weight i j * (x j - y j) := by
    rw [AffineLayer.eval_def, AffineLayer.eval_def]
    simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
  rw [heq]
  calc |∑ j : Fin m, L.weight i j * (x j - y j)|
      ≤ ∑ j : Fin m, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, κ * δ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hw i j) (hxy j) (abs_nonneg _) h0
    _ = (m : ℝ) * κ * δ := by simp [mul_assoc]

private lemma abs_relu_sub_relu_le (a b : ℝ) : |relu a - relu b| ≤ |a - b| := by
  rw [relu_def, relu_def]
  simp only [max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma annChain_length_pos {m n : ℕ} (c : ANNChain m n) : 0 < c.length := by
  cases c <;> simp [ANNChain.length_single, ANNChain.length_cons]

private lemma annChain_realize_lip {m n p : ℕ} (c : ANNChain m n) {κ : ℝ}
    (hmax : c.maxAbsParam ≤ κ) (hw : (ANN.mk m n c).maxHiddenWidth ≤ p) (hpκ : (p : ℝ) * κ ≤ 1) :
    ∀ {δ : ℝ}, 0 ≤ δ → ∀ {x y : Fin m → ℝ}, (∀ j, |x j - y j| ≤ δ) →
      ∀ i, |c.realize relu x i - c.realize relu y i| ≤ (m : ℝ) * κ * δ := by
  induction c with
  | single L =>
    intro δ _ x y hxy i
    rw [ANNChain.realize_single, ANNChain.realize_single]
    exact affineLayer_eval_sub_le L
      (by simpa [ANNChain.maxAbsParam_single] using hmax) hxy i
  | @cons m k n head tail ih =>
    intro δ hδ x y hxy i
    have hmax' : head.maxAbsEntry ≤ κ ∧ tail.maxAbsParam ≤ κ := by
      simpa [ANNChain.maxAbsParam_cons, max_le_iff] using hmax
    have hκ0 : 0 ≤ κ := head.zero_le_maxAbsEntry.trans hmax'.1
    have htl_pos : 0 < tail.length := annChain_length_pos tail
    have hk_le : k ≤ p := by
      have h1 := (ANN.maxHiddenWidth_le_iff (ANN.mk m n (.cons head tail))).mp hw 1 le_rfl
        (by change 1 < tail.length + 1; omega)
      have hd1 : (ANN.mk m n (.cons head tail)).dimAt 1 = k := by
        cases tail <;> rfl
      rwa [hd1] at h1
    have htw : (ANN.mk k n tail).maxHiddenWidth ≤ p := by
      rw [ANN.maxHiddenWidth_le_iff]
      intro r hr₁ hr₂
      have h1 := (ANN.maxHiddenWidth_le_iff (ANN.mk m n (.cons head tail))).mp hw (r + 1)
        (by omega) (by change r + 1 < tail.length + 1; change r < tail.length at hr₂; omega)
      have hdr : (ANN.mk m n (.cons head tail)).dimAt (r + 1) = (ANN.mk k n tail).dimAt r := rfl
      rwa [hdr] at h1
    have hstep : ∀ j : Fin k, |relu (head.eval x j) - relu (head.eval y j)| ≤ (m : ℝ) * κ * δ :=
      fun j ↦ (abs_relu_sub_relu_le _ _).trans (affineLayer_eval_sub_le head hmax'.1 hxy j)
    have htail := ih hmax'.2 htw (by positivity) hstep i
    have hkκ : (k : ℝ) * κ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hκ0).trans hpκ
    rw [ANNChain.realize_cons, ANNChain.realize_cons]
    calc |tail.realize relu (multidimAct relu (head.eval x)) i -
            tail.realize relu (multidimAct relu (head.eval y)) i|
        ≤ (k : ℝ) * κ * ((m : ℝ) * κ * δ) := htail
      _ ≤ 1 * ((m : ℝ) * κ * δ) := mul_le_mul_of_nonneg_right hkκ (by positivity)
      _ = (m : ℝ) * κ * δ := one_mul _

private lemma inScalarReluClass_second_diff_le {L p K : ℕ} {κ R : ℝ}
    {q : EuclideanSpace ℝ (Fin 1) → ℝ} (hq : InScalarReluClass (hypercube 1 1) L p K κ R q)
    (hpκ : (p : ℝ) * κ ≤ 1) :
    |q (WithLp.toLp 2 ![1]) - 2 * q 0 + q (WithLp.toLp 2 ![-1])| ≤ 2 * (p : ℝ) * κ ^ 2 := by
  obtain ⟨⟨m, n, c⟩, hin, hout, hreal, _, hw, _, hmax, _⟩ := (inScalarReluClass_def ..).mp hq
  dsimp only at hin hout hw hmax
  subst hin; subst hout
  have hmax_c : c.maxAbsParam ≤ κ := by simpa [ANN.maxAbsParam_mk] using hmax
  have hκ0 : 0 ≤ κ := c.zero_le_maxAbsParam.trans hmax_c
  have hev : ∀ z : EuclideanSpace ℝ (Fin 1), q z = c.realize relu (fun i ↦ z i) 0 := fun z ↦ by
    have hz := hreal z
    rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl] at hz
    exact hz
  rw [hev, hev, hev]
  cases c with
  | single L =>
    have h0 : L.eval (fun i : Fin 1 ↦ (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) i) 0 -
        2 * L.eval (fun i : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)) i) 0 +
        L.eval (fun i : Fin 1 ↦ (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) i) 0 = 0 := by
      rw [AffineLayer.eval_def, AffineLayer.eval_def, AffineLayer.eval_def]
      simp [Matrix.mulVec, dotProduct]; ring
    rw [ANNChain.realize_single, ANNChain.realize_single, ANNChain.realize_single, h0, abs_zero]
    positivity
  | @cons _ k _ head tail =>
    have hmax' : head.maxAbsEntry ≤ κ ∧ tail.maxAbsParam ≤ κ := by
      simpa [ANNChain.maxAbsParam_cons, max_le_iff] using hmax_c
    have htl_pos : 0 < tail.length := annChain_length_pos tail
    have hk_le : k ≤ p := by
      have h1 := (ANN.maxHiddenWidth_le_iff (ANN.mk 1 1 (.cons head tail))).mp hw 1 le_rfl
        (by change 1 < tail.length + 1; omega)
      have hd1 : (ANN.mk 1 1 (.cons head tail)).dimAt 1 = k := by cases tail <;> rfl
      rwa [hd1] at h1
    have htw : (ANN.mk k 1 tail).maxHiddenWidth ≤ p := by
      rw [ANN.maxHiddenWidth_le_iff]
      intro r hr₁ hr₂
      have h1 := (ANN.maxHiddenWidth_le_iff (ANN.mk 1 1 (.cons head tail))).mp hw (r + 1)
        (by omega) (by change r + 1 < tail.length + 1; change r < tail.length at hr₂; omega)
      have hdr : (ANN.mk 1 1 (.cons head tail)).dimAt (r + 1) = (ANN.mk k 1 tail).dimAt r := rfl
      rwa [hdr] at h1
    have hstep : ∀ s : ℝ, |s| ≤ 1 →
        |tail.realize relu (multidimAct relu (head.eval fun i ↦ ![s] i)) 0 -
          tail.realize relu (multidimAct relu (head.eval fun i ↦ (0 : EuclideanSpace ℝ (Fin 1)) i))
            0| ≤ (p : ℝ) * κ ^ 2 := fun s hs ↦ by
      have h1 : ∀ j : Fin k,
          |multidimAct relu (head.eval fun i ↦ ![s] i) j -
            multidimAct relu (head.eval fun i ↦ (0 : EuclideanSpace ℝ (Fin 1)) i) j| ≤ κ :=
        fun j ↦ by
          have hlip := affineLayer_eval_sub_le head hmax'.1 (x := fun i ↦ ![s] i)
            (y := fun i ↦ (0 : EuclideanSpace ℝ (Fin 1)) i) (δ := 1)
            (fun i ↦ by fin_cases i; simpa using hs) j
          rw [multidimAct_apply, multidimAct_apply]
          exact (abs_relu_sub_relu_le _ _).trans (by simpa using hlip)
      calc _ ≤ (k : ℝ) * κ * κ := annChain_realize_lip tail hmax'.2 htw hpκ hκ0 h1 0
        _ ≤ (p : ℝ) * κ ^ 2 := by
            rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr hk_le) hκ0) hκ0
    have hpos := hstep 1 (by norm_num)
    have hneg := hstep (-1) (by norm_num)
    rw [ANNChain.realize_cons, ANNChain.realize_cons, ANNChain.realize_cons]
    set a := tail.realize relu (multidimAct relu (head.eval fun i ↦ ![1] i)) 0
    set b := tail.realize relu (multidimAct relu (head.eval fun i ↦
      (0 : EuclideanSpace ℝ (Fin 1)) i)) 0
    set c' := tail.realize relu (multidimAct relu (head.eval fun i ↦ ![-1] i)) 0
    have hsplit : a - 2 * b + c' = (a - b) + (c' - b) := by ring
    change |a - 2 * b + c'| ≤ 2 * (p : ℝ) * κ ^ 2
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [hpos, hneg])

/-- Formal disproof of the negative `-1` exponent on `[2^{n_{c_U}+1} (C' √n_{c_U})^{n_{c_U}}]^{-1}`
in Remark 3.13 (`L1050`) and Table 2 (`L1191`) of `arXiv:2510.25379v1`.
On the canonical nonempty `S.4` classes `U = V = U(1, 1, 1, 1)` and constant `1`-Lipschitz
operator `G[u](x) = x₀² / 2`, the printed negative exponent forces `N · p₁ · κ₁² → 0` as the
covering size `n_c → ∞` at fixed `ε = 1/8` (for any constant width bound `p₁ ≤ C_p`), making it
impossible for `∑ ℓ, G[u₀](v_ℓ) τ_ℓ(x)` to approximate `G[u₀](x)` within `ε` on `[-1, 1]`. -/
theorem rem_balancingComplexity_kappa1_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {u | (∀ x ∈ hypercube 1 1, ∀ y ∈ hypercube 1 1, |u x - u y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 1 1, |u x| ≤ 1}
    let V : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := U
    let G : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    IsLipschitzBoundedSet 1 1 1 1 U ∧ IsLipschitzBoundedSet 1 1 1 1 V ∧
    (∀ u ∈ BoundedCubeBall 1 1 1, G u ∈ V) ∧
    (∀ u₁ ∈ BoundedCubeBall 1 1 1, ∀ u₂ ∈ BoundedCubeBall 1 1 1,
      supCubeDist 1 1 (G u₁) (G u₂) ≤ 1 * lpCubeDist 1 1 1 u₁ u₂) ∧
    ¬ ∃ (C_V C_δ C' C_κ1 C_p : ℝ),
        0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_κ1 ∧ 0 < C_p ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin 1)),
            (∀ m, c m ∈ hypercube 1 1) →
            (∀ u_x ∈ hypercube 1 1, ∃ m : Fin n_c, u_x ∈ Metric.ball (c m) (C_δ * ε)) →
            let H := max 2 ⌈2 * C' * Real.sqrt n_c / ε⌉₊
            let N := max 2 ⌈2 * C_V * Real.sqrt 1 * (H : ℝ) ^ n_c / ε⌉₊
            ∃ (L_1 p_1 K_1 : ℕ) (κ_1 : ℝ)
              (τ : Fin (N ^ 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
              (u_0 : EuclideanSpace ℝ (Fin 1) → ℝ),
              u_0 ∈ BoundedCubeBall 1 1 1 ∧
              (p_1 : ℝ) ≤ C_p ∧
              κ_1 ≤ C_κ1 * (1 : ℝ) ^ ((1 : ℝ) / 2 + 1) *
                ε ^ (-((1 : ℝ) + 1) * ((n_c : ℝ) + 1)) *
                ((2 : ℝ) ^ (n_c + 1) * (C' * Real.sqrt n_c) ^ n_c)⁻¹ ∧
              InReluClass (hypercube 1 1) L_1 p_1 K_1 κ_1 1 τ ∧
              ∀ x ∈ hypercube 1 1,
                |G u_0 x - ∑ ℓ : Fin (N ^ 1),
                  G u_0 (uniformGridPoint 1 1 N ℓ) * τ ℓ x| ≤ ε := by
  intro U V G
  have hG_mem : ∀ u, G u ∈ V := fun u ↦ ⟨fun x hx y hy ↦ by
    have hx1 : |x 0| ≤ 1 := abs_le.mpr ((mem_hypercube_iff.mp hx) 0)
    have hy1 : |y 0| ≤ 1 := abs_le.mpr ((mem_hypercube_iff.mp hy) 0)
    have hdiff : |G u x - G u y| = (1 / 2 : ℝ) * |x 0 + y 0| * |x 0 - y 0| := by
      dsimp only [G]
      rw [show (1 / 2 : ℝ) * x 0 ^ 2 - 1 / 2 * y 0 ^ 2 = (1 / 2 : ℝ) * (x 0 + y 0) * (x 0 - y 0)
        by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |x 0 + y 0| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hx1, hy1])
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
    rw [hdiff, one_mul]
    nlinarith only [hsum, hcoord, abs_nonneg (x 0 - y 0)],
    fun x hx ↦ by
      have hx1 : |x 0| ≤ 1 := abs_le.mpr ((mem_hypercube_iff.mp hx) 0)
      dsimp only [G]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
      nlinarith only [hx1, abs_nonneg (x 0)]⟩
  have hU_set : IsLipschitzBoundedSet 1 1 1 1 U :=
    isLipschitzBoundedSet_iff.mpr ⟨fun _ h ↦ h.1, fun _ h ↦ h.2⟩
  refine ⟨hU_set, hU_set, fun u _ ↦ hG_mem u, fun u₁ _ u₂ _ ↦ ?_, ?_⟩
  · have h0 : supCubeDist 1 1 (G u₁) (G u₂) = 0 := by
      refine le_antisymm (supCubeDist_le zero_le_one fun x _ ↦ by simp [G])
        (supCubeDist_nonneg _ _)
    rw [h0, one_mul, lpCubeDist_def]; exact ENNReal.toReal_nonneg
  rintro ⟨C_V, C_δ, C', C_κ1, C_p, hCV, hCδ, hC', hCκ1, hCp, hclaim⟩
  set ε : ℝ := 1 / 8
  have hε : 0 < ε := by norm_num
  have hε_half : ε ≤ 1 / 2 := by norm_num
  set A₁ : ℝ := C_p * (32 * C_κ1)
  set A₂ : ℝ := C_p * (16 * C_V + 2) * (32 * C_κ1) ^ 2
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hlim.eventually (gt_mem_nhds (inv_pos.mpr hA₁))).and
      (hlim.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hA₂))))
  let M_cov : ℕ := ⌈8 / C_δ⌉₊ + 1
  let M_base : ℕ := ⌈((2 * 17 * 1024 + 2) / C') ^ 2⌉₊ + 1
  let n_c : ℕ := max (max N₁ M_cov) (max M_base 1)
  have hnc_N1 : N₁ ≤ n_c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnc_cov : M_cov ≤ n_c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnc_base : M_base ≤ n_c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnc_pos : 1 ≤ n_c := le_trans (le_max_right _ _) (le_max_right _ _)
  have hnc_gt0 : (0 : ℝ) < n_c := by exact_mod_cast hnc_pos
  have hcov_rad : (1 : ℝ) / n_c < C_δ * ε := by
    have h1 : 8 / C_δ < (n_c : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by
      exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) hnc_cov))
    rw [div_lt_iff₀ hnc_gt0, show C_δ * ε * (n_c : ℝ) = C_δ * (n_c : ℝ) / 8 by dsimp [ε]; ring]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hCδ).mp h1)
  have hC'sqrt : 2 * 17 * 1024 + 2 ≤ C' * Real.sqrt n_c := by
    have h1 : ((2 * 17 * 1024 + 2) / C') ^ 2 ≤ (n_c : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (Nat.le_succ _) hnc_base)
    have h2 : (2 * 17 * 1024 + 2) / C' ≤ Real.sqrt n_c :=
      (Real.le_sqrt (by positivity) hnc_gt0.le).mpr h1
    simpa [mul_comm] using (div_le_iff₀ hC').mp h2
  let c : Fin n_c → EuclideanSpace ℝ (Fin 1) := fun m ↦
    WithLp.toLp 2 ![-1 + ((m : ℝ) + 1 / 2) * (2 / (n_c : ℝ))]
  have hc_mem : ∀ m, c m ∈ hypercube 1 1 := fun m ↦ mem_hypercube_iff.mpr fun i ↦ by
    fin_cases i
    change -1 ≤ -1 + ((m : ℝ) + 1 / 2) * (2 / (n_c : ℝ)) ∧
      -1 + ((m : ℝ) + 1 / 2) * (2 / (n_c : ℝ)) ≤ 1
    have hm1 : (m : ℝ) + 1 ≤ n_c := by exact_mod_cast m.isLt
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    constructor
    · linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1 / 2) * (2 / (n_c : ℝ)) by positivity]
    · have hle : ((m : ℝ) + 1 / 2) * (2 / (n_c : ℝ)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hnc_gt0]; linarith
      linarith
  have hc_cov : ∀ u_x ∈ hypercube 1 1, ∃ m : Fin n_c, u_x ∈ Metric.ball (c m) (C_δ * ε) := by
    intro u_x hux
    have hxIcc : u_x 0 ∈ Set.Icc (-1 : ℝ) 1 := (mem_hypercube_iff.mp hux) 0
    let idx : ℕ := min (n_c - 1) ⌊(u_x 0 + 1) / 2 * (n_c : ℝ)⌋₊
    have hidx_lt : idx < n_c := lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one]
    have hdiff : |u_x 0 - c ⟨idx, hidx_lt⟩ 0| ≤ 1 / (n_c : ℝ) := by
      simp only [c, Matrix.cons_val_zero]
      have ht0 : 0 ≤ (u_x 0 + 1) / 2 * (n_c : ℝ) :=
        mul_nonneg (by linarith [hxIcc.1]) hnc_gt0.le
      have ht_le : (u_x 0 + 1) / 2 * (n_c : ℝ) ≤ n_c := by
        have := hxIcc.2; nlinarith only [this, hnc_gt0]
      have hidx_lo : (idx : ℝ) ≤ (u_x 0 + 1) / 2 * (n_c : ℝ) := by
        calc (idx : ℝ) ≤ (⌊(u_x 0 + 1) / 2 * (n_c : ℝ)⌋₊ : ℝ) :=
              Nat.cast_le.mpr (Nat.min_le_right _ _)
          _ ≤ (u_x 0 + 1) / 2 * (n_c : ℝ) := Nat.floor_le ht0
      have hidx_hi : (u_x 0 + 1) / 2 * (n_c : ℝ) ≤ (idx : ℝ) + 1 := by
        by_cases hlt : ⌊(u_x 0 + 1) / 2 * (n_c : ℝ)⌋₊ ≤ n_c - 1
        · have : idx = ⌊(u_x 0 + 1) / 2 * (n_c : ℝ)⌋₊ := min_eq_right hlt
          rw [this]; exact (Nat.lt_floor_add_one _).le
        · have : idx = n_c - 1 := min_eq_left (by omega)
          rw [this, Nat.cast_sub hnc_pos, Nat.cast_one]; linarith
      have hscaled : |(u_x 0 + 1) / 2 * (n_c : ℝ) - ((idx : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : u_x 0 - (-1 + ((idx : ℝ) + 1 / 2) * (2 / (n_c : ℝ))) =
          (2 / (n_c : ℝ)) * ((u_x 0 + 1) / 2 * (n_c : ℝ) - ((idx : ℝ) + 1 / 2)) := by
        field_simp [hnc_gt0.ne']; ring
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / n_c)]
      calc (2 / (n_c : ℝ)) * |(u_x 0 + 1) / 2 * (n_c : ℝ) - ((idx : ℝ) + 1 / 2)|
          ≤ (2 / (n_c : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hscaled (by positivity)
        _ = 1 / (n_c : ℝ) := by ring
    calc √(dist (u_x 0) (c ⟨idx, hidx_lt⟩ 0) ^ 2)
        = |u_x 0 - c ⟨idx, hidx_lt⟩ 0| := by rw [Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
      _ ≤ 1 / (n_c : ℝ) := hdiff
      _ < C_δ * ε := hcov_rad
  set H : ℕ := max 2 ⌈2 * C' * Real.sqrt n_c / ε⌉₊
  set N : ℕ := max 2 ⌈2 * C_V * Real.sqrt 1 * (H : ℝ) ^ n_c / ε⌉₊
  obtain ⟨L_1, p_1, K_1, κ_1, τ, u_0, _, hp_le, hκ_le, hτ_class, happrox⟩ :=
    hclaim hε hε_half c hc_mem hc_cov
  have hN_pos : 0 < N := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hκ_nn : 0 ≤ κ_1 := by
    have h0 : Fin (N ^ 1) := ⟨0, by rw [pow_one]; exact hN_pos⟩
    obtain ⟨Φ, _, _, _, _, _, _, hmax, _⟩ :=
      (inScalarReluClass_def ..).mp ((inReluClass_iff.mp hτ_class) h0)
    exact Φ.zero_le_maxAbsParam.trans hmax
  have hκ_simp : κ_1 ≤ 32 * C_κ1 * (32 / (C' * Real.sqrt n_c)) ^ n_c := by
    have hpow : ε ^ (-((1 : ℝ) + 1) * ((n_c : ℝ) + 1)) = 64 * (64 : ℝ) ^ n_c := by
      have hneg : -((1 : ℝ) + 1) * ((n_c : ℝ) + 1) = -((2 * (n_c + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hneg, Real.rpow_neg hε.le, Real.rpow_natCast, show ε = (8 : ℝ)⁻¹ by norm_num,
        inv_pow, inv_inv, pow_mul]
      norm_num [pow_succ]; ring
    have h1rpow : (1 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 1 := Real.one_rpow _
    have hden : ((2 : ℝ) ^ (n_c + 1) * (C' * Real.sqrt n_c) ^ n_c)⁻¹ =
        (2 : ℝ)⁻¹ * (2 * (C' * Real.sqrt n_c))⁻¹ ^ n_c := by
      rw [pow_succ, mul_inv, mul_inv, mul_inv, ← inv_pow, ← inv_pow, mul_pow]
      ring
    have hcombine : (64 : ℝ) ^ n_c * (2 * (C' * Real.sqrt n_c))⁻¹ ^ n_c =
        (32 * (C' * Real.sqrt n_c)⁻¹) ^ n_c := by
      rw [← mul_pow]; congr 1; rw [mul_inv]; ring
    refine hκ_le.trans_eq ?_
    rw [h1rpow, mul_one, hpow, hden, div_eq_mul_inv]
    calc C_κ1 * (64 * (64 : ℝ) ^ n_c) * ((2 : ℝ)⁻¹ * (2 * (C' * Real.sqrt n_c))⁻¹ ^ n_c)
        = (32 * C_κ1) * ((64 : ℝ) ^ n_c * (2 * (C' * Real.sqrt n_c))⁻¹ ^ n_c) := by ring
      _ = 32 * C_κ1 * (32 * (C' * Real.sqrt n_c)⁻¹) ^ n_c := by rw [hcombine]
  have h32_half : 32 / (C' * Real.sqrt n_c) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hC'sqrt])
  have h17_half : 17 * 1024 / (C' * Real.sqrt n_c) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hC'sqrt])
  have hκ_half : κ_1 ≤ 32 * C_κ1 * (1 / 2 : ℝ) ^ n_c := hκ_simp.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h32_half n_c) (by positivity))
  have hpκ_le : (p_1 : ℝ) * κ_1 ≤ 1 := by
    have hpow_lt := (hN₁ n_c hnc_N1).1
    have h1 : A₁ * (1 / 2 : ℝ) ^ n_c < 1 := by
      have := mul_lt_mul_of_pos_left hpow_lt hA₁
      simpa [mul_inv_cancel₀ hA₁.ne'] using this
    exact ((mul_le_mul hp_le hκ_half hκ_nn hCp.le).trans_eq (by dsimp [A₁]; ring)).trans h1.le
  have hH_le : (H : ℝ) ≤ 17 * (C' * Real.sqrt n_c) := by
    have hceil : (⌈2 * C' * Real.sqrt n_c / ε⌉₊ : ℝ) ≤ 16 * (C' * Real.sqrt n_c) + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * C' * Real.sqrt n_c / ε)).le.trans_eq
        (by dsimp [ε]; ring)
    dsimp only [H]; push_cast
    exact max_le (by linarith only [hC'sqrt]) (by linarith only [hceil, hC'sqrt])
  have hN_le : (N : ℝ) ≤ (16 * C_V + 2) * (17 * (C' * Real.sqrt n_c)) ^ n_c := by
    have hHpow : (H : ℝ) ^ n_c ≤ (17 * (C' * Real.sqrt n_c)) ^ n_c :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le n_c
    have h1_le_pow : (1 : ℝ) ≤ (17 * (C' * Real.sqrt n_c)) ^ n_c :=
      one_le_pow₀ (by linarith only [hC'sqrt])
    have hceil : (⌈2 * C_V * Real.sqrt 1 * (H : ℝ) ^ n_c / ε⌉₊ : ℝ) ≤
        16 * C_V * (H : ℝ) ^ n_c + 1 :=
      (Nat.ceil_lt_add_one (by positivity :
        0 ≤ 2 * C_V * Real.sqrt 1 * (H : ℝ) ^ n_c / ε)).le.trans_eq
        (by dsimp [ε]; rw [Real.sqrt_one]; ring)
    dsimp only [N]; push_cast
    exact max_le (by nlinarith only [hCV, h1_le_pow])
      (by nlinarith only [hceil, hHpow, hCV, h1_le_pow])
  have hNpκ_lt : (N : ℝ) * (p_1 : ℝ) * κ_1 ^ 2 < 1 / 2 := by
    have hκ2 : κ_1 ^ 2 ≤ (32 * C_κ1) ^ 2 * ((1024 / (C' * Real.sqrt n_c) ^ 2) ^ n_c) := by
      have hsq := pow_le_pow_left₀ hκ_nn hκ_simp 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm n_c 2, pow_mul, div_pow]; norm_num
    have hcomb : (17 * (C' * Real.sqrt n_c)) ^ n_c * (1024 / (C' * Real.sqrt n_c) ^ 2) ^ n_c =
        (17 * 1024 / (C' * Real.sqrt n_c)) ^ n_c := by
      rw [← mul_pow]; congr 1; field_simp [show C' * Real.sqrt n_c ≠ 0 by positivity]
    have hbound : (N : ℝ) * (p_1 : ℝ) * κ_1 ^ 2 ≤ A₂ * (1 / 2 : ℝ) ^ n_c := by
      calc (N : ℝ) * (p_1 : ℝ) * κ_1 ^ 2
          ≤ ((16 * C_V + 2) * (17 * (C' * Real.sqrt n_c)) ^ n_c) * C_p *
              ((32 * C_κ1) ^ 2 * (1024 / (C' * Real.sqrt n_c) ^ 2) ^ n_c) :=
            mul_le_mul (mul_le_mul hN_le hp_le (Nat.cast_nonneg _) (by positivity)) hκ2
              (sq_nonneg _) (by positivity)
        _ = A₂ * ((17 * (C' * Real.sqrt n_c)) ^ n_c *
              (1024 / (C' * Real.sqrt n_c) ^ 2) ^ n_c) := by dsimp [A₂]; ring
        _ = A₂ * (17 * 1024 / (C' * Real.sqrt n_c)) ^ n_c := by rw [hcomb]
        _ ≤ A₂ * (1 / 2 : ℝ) ^ n_c := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h17_half n_c) hA₂.le
    have hpow_lt := (hN₁ n_c hnc_N1).2
    have h2 : A₂ * (1 / 2 : ℝ) ^ n_c < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hpow_lt hA₂
      simpa [mul_div_cancel₀ _ hA₂.ne'] using this
    exact hbound.trans_lt h2
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let xm₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hx₁ : x₁ ∈ hypercube 1 1 := mem_hypercube_iff.mpr fun i ↦ by fin_cases i; simp [x₁]
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ hypercube 1 1 :=
    mem_hypercube_iff.mpr fun i ↦ by simp
  have hxm₁ : xm₁ ∈ hypercube 1 1 := mem_hypercube_iff.mpr fun i ↦ by fin_cases i; simp [xm₁]
  let S : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    ∑ ℓ : Fin (N ^ 1), G u_0 (uniformGridPoint 1 1 N ℓ) * τ ℓ x
  have hS_sd : |S x₁ - 2 * S 0 + S xm₁| ≤ (N : ℝ) * (p_1 : ℝ) * κ_1 ^ 2 := by
    have heq : S x₁ - 2 * S 0 + S xm₁ =
        ∑ ℓ : Fin (N ^ 1), G u_0 (uniformGridPoint 1 1 N ℓ) *
          (τ ℓ x₁ - 2 * τ ℓ 0 + τ ℓ xm₁) := by
      simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [heq]
    calc |∑ ℓ : Fin (N ^ 1), G u_0 (uniformGridPoint 1 1 N ℓ) *
            (τ ℓ x₁ - 2 * τ ℓ 0 + τ ℓ xm₁)|
        ≤ ∑ ℓ : Fin (N ^ 1), |G u_0 (uniformGridPoint 1 1 N ℓ) *
            (τ ℓ x₁ - 2 * τ ℓ 0 + τ ℓ xm₁)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ : Fin (N ^ 1), (1 / 2 : ℝ) * (2 * (p_1 : ℝ) * κ_1 ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ by
            rw [abs_mul]
            have hG_le : |G u_0 (uniformGridPoint 1 1 N ℓ)| ≤ 1 / 2 := by
              have hmem : uniformGridPoint 1 1 N ℓ ∈ hypercube 1 1 :=
                uniformGridPoint_mem_hypercube zero_le_one ℓ
              have hc1 : |(uniformGridPoint 1 1 N ℓ) 0| ≤ 1 :=
                abs_le.mpr ((mem_hypercube_iff.mp hmem) 0)
              dsimp only [G]
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
              nlinarith only [hc1, abs_nonneg ((uniformGridPoint 1 1 N ℓ) 0)]
            exact mul_le_mul hG_le (inScalarReluClass_second_diff_le
              (inReluClass_iff.mp hτ_class ℓ) hpκ_le) (abs_nonneg _) (by norm_num)
      _ = (N : ℝ) * (p_1 : ℝ) * κ_1 ^ 2 := by simp [pow_one]; ring
  have hG_sd : G u_0 x₁ - 2 * G u_0 0 + G u_0 xm₁ = 1 := by
    simp [G, x₁, xm₁]; norm_num
  have h1 : |G u_0 x₁ - S x₁| ≤ ε := happrox x₁ hx₁
  have h0 : |G u_0 0 - S 0| ≤ ε := happrox 0 hx₀
  have hm1 : |G u_0 xm₁ - S xm₁| ≤ ε := happrox xm₁ hxm₁
  have htri : |(G u_0 x₁ - 2 * G u_0 0 + G u_0 xm₁) - (S x₁ - 2 * S 0 + S xm₁)| ≤ 4 * ε := by
    rw [show (G u_0 x₁ - 2 * G u_0 0 + G u_0 xm₁) - (S x₁ - 2 * S 0 + S xm₁) =
        (G u_0 x₁ - S x₁) + (-2 * (G u_0 0 - S 0)) + (G u_0 xm₁ - S xm₁) by ring]
    calc _ ≤ |(G u_0 x₁ - S x₁) + (-2 * (G u_0 0 - S 0))| + |G u_0 xm₁ - S xm₁| := abs_add_le _ _
      _ ≤ |G u_0 x₁ - S x₁| + |-2 * (G u_0 0 - S 0)| + |G u_0 xm₁ - S xm₁| := by
          gcongr; exact abs_add_le _ _
      _ = |G u_0 x₁ - S x₁| + 2 * |G u_0 0 - S 0| + |G u_0 xm₁ - S xm₁| := by
          rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      _ ≤ 4 * ε := by linarith only [h1, h0, hm1]
  have hlow : 1 / 2 ≤ |S x₁ - 2 * S 0 + S xm₁| := by
    rw [hG_sd] at htri
    have := (abs_sub_abs_le_abs_sub (1 : ℝ) (S x₁ - 2 * S 0 + S xm₁)).trans htri
    rw [abs_one] at this; dsimp [ε] at this; linarith only [this]
  linarith only [hlow, hS_sd, hNpκ_lt]

end Papers.arxiv_2510_25379
