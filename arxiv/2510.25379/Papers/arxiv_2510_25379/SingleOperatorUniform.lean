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
# Uniform and Alternative Single-Operator Scaling Laws

Formalizes uniform-family single-operator extensions (`Remarks 3.9–3.10`) and alternative
single-sum architecture realizations (`Remark 3.11`) from Adrien Weihs, Jingmin Sun, Zecheng Zhang,
and Hayden Schaeffer, *"A Deep Learning Framework for Multi-Operator Learning: Architectures and
Approximation Theory"* (`arXiv:2510.25379v1`), under standard Lean axioms. For the reversed-order
scaling law (`Remark 3.13`, Table 2) and total parameter-budget rates (`Remarks 3.14–3.15`), see
`Papers.«arxiv-2510.25379».SingleOperatorBudget`.

## Source correspondence

From `A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex`
(`arXiv:2510.25379v1`):
- Remarks 3.9–3.10 `\label{rem:uniformOperatorApproximation}` (L839–916):
  `exists_uniform_operator_approx_{distinct,same_domain,same_range,same_domain_same_range,finite}`.
- Remark 3.11 `\label{rem:alternative}` (L919–944): `altTrunk`, `altBranch`,
  `sum_mul_altTrunk_eq`, `sum_altBranch_mul_eq`, `altTrunk_mem_inLinearCombReluClass`,
  `altBranch_mem_inLinearCombReluClass`, `exists_single_operator_alt_approx`,
  `exists_uniform_operator_alt_approx_{distinct,same_domain,same_range,same_domain_same_range}`.
-/

public section

namespace Papers.arxiv_2510_25379

open Asymptotics Filter NeuralNetwork Set
open scoped Asymptotics Topology

/-! ### Private Scaling, Composition, and Error-Combination Helpers -/

private lemma scaled_log_sum_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹) ≤
      2 * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) ^ 2 * Real.log d := mul_nonneg (sq_nonneg _) (Real.log_nonneg hd1)
  have hlog2 : Real.log 2 ≤ Real.log (ε⁻¹) :=
    Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hε).mpr (by linarith))
  have hhalf : Real.log ((ε / 2)⁻¹) ≤ 2 * Real.log (ε⁻¹) := by
    rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]; linarith
  nlinarith [sq_nonneg (d : ℝ)]

private lemma ceil_max_le {k : ℕ} (hk2 : k ≤ 2) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) : ((max k ⌈A / ε⌉₊ : ℕ) : ℝ) ≤ (A + 1) * ε⁻¹ := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  have hceil : (⌈A / ε⌉₊ : ℝ) ≤ A * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / ε)).le
  push_cast; exact max_le (le_trans (Nat.cast_le.mpr hk2) (by nlinarith)) (by linarith)

private lemma rpow_neg_add_one {ε : ℝ} (hε : 0 < ε) (a : ℝ) : ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma eps_div_two_pow_pos {ε : ℝ} (hε : 0 < ε) {M k : ℕ} (hM : 1 ≤ M) :
    0 < ε / (2 * (M : ℝ) ^ k) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

private lemma eps_div_two_pow_le_half {ε : ℝ} (hε_half : ε ≤ 1 / 2) {M k : ℕ} (hM : 1 ≤ M) :
    ε / (2 * (M : ℝ) ^ k) ≤ 1 / 2 := by
  have : (1 : ℝ) ≤ (M : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hM)
  rw [div_le_iff₀ (by positivity)]; linarith

private lemma inv_eps_pow_le_const_mul {M ε : ℝ} (hε : 0 < ε) {d N : ℕ} (hN : (N : ℝ) ≤ M * ε⁻¹) :
    2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * M ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by
  have heps : (ε⁻¹) ^ d * ε⁻¹ = (ε⁻¹) ^ ((d : ℝ) + 1) := by
    rw [← Real.rpow_natCast (ε⁻¹) d, Real.rpow_add (inv_pos.mpr hε) (d : ℝ) 1, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg _) hN d) zero_le_two) (inv_nonneg.mpr hε.le)).trans_eq
    (by rw [mul_pow, ← heps]; ring)

private lemma nonempty_cover_pos {d n_c : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ)
    {c : Fin n_c → EuclideanSpace ℝ (Fin d)}
    (hcov : ∀ x ∈ hypercube d γ, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) : 1 ≤ n_c :=
  let ⟨_, hx₀⟩ := nonempty_hypercube d hγ; let ⟨m₀, _⟩ := hcov _ hx₀; Fin.pos m₀

private lemma eval_lip_on_ball {d_U d_V : ℕ} {γ_U γ_V β_U β_V L_V L_G r : ℝ} (hγ_U : 0 < γ_U)
    (hL_G : 0 < L_G) (hr : 1 ≤ r) {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂)
    {x : EuclideanSpace ℝ (Fin d_V)} (hx : x ∈ hypercube d_V γ_V) :
    ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      |G u₁ x - G u₂ x| ≤ (L_G * ((2 * γ_U) ^ d_U) ^ (1 / r)) * supCubeDist d_U γ_U u₁ u₂ :=
  fun u₁ hu₁ u₂ hu₂ ↦ (le_supCubeDist (B := 2 * β_V) (fun y hy ↦ by
    have h1 := (isLipschitzBoundedSet_iff.mp hV).2 (G u₁) (hGV u₁ hu₁) y hy
    have h2 := (isLipschitzBoundedSet_iff.mp hV).2 (G u₂) (hGV u₂ hu₂) y hy
    exact (abs_sub (G u₁ y) (G u₂ y)).trans (by linarith)) hx).trans <|
    (hG_lip u₁ hu₁ u₂ hu₂).trans <| (mul_le_mul_of_nonneg_left
      (lpCubeDist_le_meas_mul_supCubeDist hγ_U.le hr hu₁ hu₂) hL_G.le).trans_eq (by ring)

private lemma abs_sum_mul_le_half {P : ℕ} (hP : 1 ≤ P) {ε : ℝ} (a w : Fin P → ℝ)
    (ha : ∀ i, |a i| ≤ ε / (2 * (P : ℝ))) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i : Fin P, a i * w i| ≤ ε / 2 := by
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_mul (ha i) (hw i) (abs_nonneg _)
      (le_trans (abs_nonneg _) (ha i)) : _ ≤ ∑ _ : Fin P, ε / (2 * (P : ℝ)) * 1).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; field_simp [hP0]

private lemma double_sum_op_error_first_func {d_U d_V n_c M P : ℕ} {γ_V ε : ℝ} (hM : 1 ≤ M)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {v : Fin M → EuclideanSpace ℝ (Fin d_V)} {τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ}
    {b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ} {u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ}
    {z : EuclideanSpace ℝ (Fin n_c)} {u : EuclideanSpace ℝ (Fin d_U) → ℝ}
    (h1 : ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x| ≤ ε / 2)
    (hτ : ∀ ℓ, ∀ x ∈ hypercube d_V γ_V, |τ ℓ x| ≤ 1)
    (h2 : ∀ ℓ : Fin M, |G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z| ≤ ε / (2 * (M : ℝ))) :
    ∀ x ∈ hypercube d_V γ_V,
      |G u x - ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x| ≤ ε := fun x hx ↦ by
  have hsum := abs_sum_mul_le_half hM (fun ℓ ↦ G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z)
    (fun ℓ ↦ τ ℓ x) h2 (fun ℓ ↦ hτ ℓ x hx)
  rw [show (∑ ℓ : Fin M, (G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z) * τ ℓ x) =
      ∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x - ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x
    by simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]] at hsum
  linarith [h1 x hx, abs_sub_le (G u x) (∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x)
    (∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x)]

private lemma double_sum_op_error_first_functional {d_U d_V n_c M P : ℕ} {γ_V ε : ℝ} (hP : 1 ≤ P)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {v : Fin M → EuclideanSpace ℝ (Fin d_V)} {τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ}
    {b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ} {u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ}
    {z : EuclideanSpace ℝ (Fin n_c)} {u : EuclideanSpace ℝ (Fin d_U) → ℝ}
    (h1 : ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ k : Fin P, G (u_k k) x * b k z| ≤ ε / 2)
    (hb : ∀ k, |b k z| ≤ 1) (h2 : ∀ k : Fin P, ∀ x ∈ hypercube d_V γ_V,
      |G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x| ≤ ε / (2 * (P : ℝ))) :
    ∀ x ∈ hypercube d_V γ_V,
      |G u x - ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x| ≤ ε := fun x hx ↦ by
  have hsum := abs_sum_mul_le_half hP (fun k ↦ G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x)
    (fun k ↦ b k z) (fun k ↦ h2 k x hx) hb
  have hrew : (∑ k : Fin P, (G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x) * b k z) =
      ∑ k : Fin P, G (u_k k) x * b k z -
        ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hrew] at hsum
  linarith [h1 x hx, abs_sub_le (G u x) (∑ k : Fin P, G (u_k k) x * b k z)
    (∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x)]

private lemma half_eps_func_bounds {d : ℕ} (hd : 1 ≤ d) {C_L C_K C_κ : ℝ} (hCL : 0 ≤ C_L)
    (hCK : 0 ≤ C_K) {L K : ℕ} {κ ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hL : (L : ℝ) ≤ C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)))
    (hK : (K : ℝ) ≤ C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)))
    (hκ : κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * (ε / 2) ^ (-(d : ℝ) - 1)) :
    (L : ℝ) ≤ 2 * C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
    (K : ℝ) ≤ 2 * C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
    κ ≤ 2 ^ ((d : ℝ) + 1) * C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) := by
  have hlogS := scaled_log_sum_le hd hε hε_half
  have hpow : (ε / 2) ^ (-(d : ℝ) - 1) = 2 ^ ((d : ℝ) + 1) * ε ^ (-(d : ℝ) - 1) := by
    rw [rpow_neg_add_one (half_pos hε), rpow_neg_add_one hε,
      show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le)]
  exact ⟨hL.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogS hCL]),
    hK.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogS hCK]), hκ.trans_eq (by rw [hpow]; ring)⟩

private lemma compose_grid_mul_le (k d : ℕ) {n_c N : ℕ} (hk2 : k ≤ 2) (hn_c : 1 ≤ n_c)
    {C' M_N ε : ℝ} (hC' : 0 ≤ C') (hMN : 0 ≤ M_N) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    ((max k ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℕ) : ℝ) ≤
      (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
  have hsqrt1 : 1 ≤ Real.sqrt n_c := Real.one_le_sqrt.mpr (by exact_mod_cast hn_c)
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  have hε_inv_pow : (ε⁻¹) ^ ((d : ℝ) + 1) = ε ^ (-(d : ℝ) - 1) := (rpow_neg_add_one hε d).symm
  have hprod_ge2 : 2 ≤ Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
    simpa using mul_le_mul hsqrt1 (hinv2.trans <| hε_inv_pow ▸ (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))) (by norm_num)
      (Real.sqrt_nonneg _)
  have hceil : (⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℝ) ≤
      2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε)).le
  have hnum : 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ ≤
      2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) :=
    (mul_le_mul_of_nonneg_left (inv_eps_pow_le_const_mul hε (d := d) hN)
      (by positivity : 0 ≤ C' * Real.sqrt n_c)).trans_eq' (by ring) |>.trans_eq
        (by rw [hε_inv_pow]; ring)
  have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hfac : (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) =
      2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) +
        Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by ring
  have hnn : 0 ≤ 2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by positivity
  push_cast; exact max_le (by linarith) (by linarith)

private lemma delta_compose_le (d : ℕ) {N : ℕ} {L_f L_U M_N ε : ℝ} (hLf : 0 < L_f) (hLU : 0 < L_U)
    (hMN : 0 < M_N) (hε : 0 < ε) (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    (1 / (4 * L_f * L_U * M_N ^ d)) * ε ^ (d + 1) ≤
      (1 / (2 * L_f * L_U)) * (ε / (2 * (N : ℝ) ^ d)) := by
  have hpowN : (N : ℝ) ^ d ≤ M_N ^ d * (ε⁻¹) ^ d := by
    simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hN d
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have heps0_ge : ε ^ (d + 1) / (2 * M_N ^ d) ≤ ε / (2 * (N : ℝ) ^ d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ε ^ (d + 1) * (2 * (N : ℝ) ^ d) ≤ ε ^ (d + 1) * (2 * M_N ^ d * (ε⁻¹) ^ d) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hε.le _)
      _ = ε * (ε * ε⁻¹) ^ d * (2 * M_N ^ d) := by rw [pow_succ', mul_pow]; ring
      _ = ε * (2 * M_N ^ d) := by rw [mul_inv_cancel₀ hε.ne', one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_left heps0_ge (by positivity)).trans_eq' (by ring)

private lemma compose_eps_div_kappa_mul {m d N : ℕ} {c_fac C_κ M_N κ_2 ε : ℝ} (hc_pos : 0 < c_fac)
    (hCκ : 0 ≤ C_κ) (hMN : 0 ≤ M_N) (hN1 : 1 ≤ N) (hε : 0 < ε) (hN : (N : ℝ) ≤ M_N * ε⁻¹)
    (hκ : κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) *
      (ε / (c_fac * (N : ℝ) ^ d)) ^ (-(m : ℝ) - 1)) :
    κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (c_fac * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε₀_pos : 0 < ε / (c_fac * (N : ℝ) ^ d) := by positivity
  have hinv_le : (ε / (c_fac * (N : ℝ) ^ d))⁻¹ ≤ c_fac * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left (inv_eps_pow_le_const_mul hε (d := d) hN)
      (by positivity : 0 ≤ c_fac / 2)).trans_eq' (by field_simp [hε.ne', hc_pos.ne']) |>.trans_eq
        (by ring)
  have hpow_le : (ε / (c_fac * (N : ℝ) ^ d)) ^ (-(m : ℝ) - 1) ≤
      (c_fac * M_N ^ d) ^ ((m : ℝ) + 1) * ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
    rw [rpow_neg_add_one hε₀_pos]
    have h1 := Real.rpow_le_rpow (inv_pos.mpr hε₀_pos).le hinv_le (by positivity : 0 ≤ (m : ℝ) + 1)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _),
      ← Real.rpow_mul (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at h1
    exact h1.trans_eq (by congr 2; ring)
  exact (hκ.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))).trans_eq (by ring)

private lemma compose_eps_div_bounds {m d N L_2 K_2 : ℕ} {C_L C_K C_κ M_N κ_2 ε : ℝ}
    (hCL : 0 ≤ C_L) (hCK : 0 ≤ C_K) (hCκ : 0 ≤ C_κ) (hMN : 1 ≤ M_N) (hN1 : 1 ≤ N) (hε : 0 < ε)
    (hN : (N : ℝ) ≤ M_N * ε⁻¹) (hL : (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * Real.log ((ε / (2 * (N : ℝ) ^ d))⁻¹))) (hK : (K_2 : ℝ) ≤ C_K *
      ((m : ℝ) ^ 2 * Real.log m + (m : ℝ) ^ 2 * Real.log ((ε / (2 * (N : ℝ) ^ d))⁻¹)))
    (hκ : κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (ε / (2 * (N : ℝ) ^ d)) ^ (-(m : ℝ) - 1)) :
    (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m + (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) +
      (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) ∧ (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) ∧
    κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (2 * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
  set ε₀ := ε / (2 * (N : ℝ) ^ d); have hε₀_pos : 0 < ε₀ := eps_div_two_pow_pos hε hN1
  have hε₀_inv_le : ε₀⁻¹ ≤ 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) :=
    (inv_eps_pow_le_const_mul hε (d := d) hN).trans_eq' (by dsimp [ε₀]; field_simp [hε.ne'])
  have h1pow : (1 : ℝ) ≤ M_N ^ d := one_le_pow₀ hMN
  have hlog_ε₀ := Real.log_le_log (inv_pos.mpr hε₀_pos) hε₀_inv_le
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (inv_pos.mpr hε) _).ne',
    Real.log_rpow (inv_pos.mpr hε)] at hlog_ε₀
  have hsum_le : (m : ℝ) ^ 2 * Real.log m + (m : ℝ) ^ 2 * Real.log (ε₀⁻¹) ≤ (m : ℝ) ^ 2 *
      Real.log m + (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) +
      (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_ε₀ (sq_nonneg (m : ℝ))]
  exact ⟨hL.trans (mul_le_mul_of_nonneg_left hsum_le hCL),
    hK.trans (mul_le_mul_of_nonneg_left hsum_le hCK),
    compose_eps_div_kappa_mul (by norm_num) hCκ (by linarith) hN1 hε hN hκ⟩

private lemma combine_first_func_op {d_U d_V n_c N N' H H' : ℕ}
    {γ_U γ_V β_U β_V L_U L_V L_G r ε : ℝ} (hγ_U : 0 < γ_U) (hγ_V : 0 ≤ γ_V) (hL_U : 0 ≤ L_U)
    (hL_G : 0 < L_G) (hr : 1 ≤ r) (hN1 : 1 ≤ N) (hNN' : N = N') (hHH' : H = H')
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂)
    (c : Fin n_c → EuclideanSpace ℝ (Fin d_U))
    (τ' : Fin (N' ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
    (b' : Fin (H' ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ)
    (u_k' : Fin (H' ^ n_c) → EuclideanSpace ℝ (Fin d_U) → ℝ)
    (hτ_abs' : ∀ ℓ', ∀ x ∈ hypercube d_V γ_V, |τ' ℓ' x| ≤ 1)
    (hτ_appr' : ∀ v ∈ V, ∀ x ∈ hypercube d_V γ_V,
      |v x - ∑ ℓ' : Fin (N' ^ d_V), v (uniformGridPoint d_V γ_V N' ℓ') * τ' ℓ' x| ≤ ε / 2)
    (hf_appr' : ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ,
      (∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        |f u₁ - f u₂| ≤ (L_G * ((2 * γ_U) ^ d_U) ^ (1 / r)) * supCubeDist d_U γ_U u₁ u₂) →
      ∀ u ∈ U, |f u - ∑ k' : Fin (H' ^ n_c), f (u_k' k') * b' k' (sampleAtCenters c u)| ≤
        ε / (2 * (N : ℝ) ^ d_V)) :
    let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
    let eH : Fin (H ^ n_c) ≃ Fin (H' ^ n_c) := Fin.castOrderIso (congrArg (· ^ n_c) hHH')
    ∀ u ∈ U, ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
      G (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) * b' (eH k) (sampleAtCenters c u) *
        τ' (eN ℓ) x| ≤ ε := fun u hu x hx ↦ by
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  let eH : Fin (H ^ n_c) ≃ Fin (H' ^ n_c) := Fin.castOrderIso (congrArg (· ^ n_c) hHH')
  refine double_sum_op_error_first_func (Nat.one_le_pow d_V N hN1) (fun y hy ↦ ?_)
    (fun ℓ y hy ↦ hτ_abs' (eN ℓ) y hy) (fun ℓ ↦ ?_) x hx
  · subst hNN'; simpa [eN, Fin.castOrderIso] using
      hτ_appr' (G u) (hGV u (subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U hU hu)) y hy
  · rw [Equiv.sum_comp eH fun k' ↦ G (u_k' k') (uniformGridPoint d_V γ_V N ℓ) *
      b' k' (sampleAtCenters c u), Nat.cast_pow]
    exact hf_appr' (fun w ↦ G w (uniformGridPoint d_V γ_V N ℓ))
      (eval_lip_on_ball hγ_U hL_G hr hV hGV hG_lip (uniformGridPoint_mem_hypercube hγ_V ℓ)) u hu

private lemma explicit_function_scaling_approx {d_V : ℕ} (hd_V : 1 ≤ d_V) {γ_V β_V L_V : ℝ}
    (hγ_V : 0 < γ_V) (hL_V : 0 < L_V) {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let N := max 2 ⌈2 * (3 * γ_V * L_V) * Real.sqrt d_V / ε⌉₊
    ∃ (L K : ℕ) (κ : ℝ) (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ)),
      (L : ℝ) ≤ (12 / Real.log 2) * ((d_V : ℝ) ^ 2 * Real.log d_V +
        (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K : ℝ) ≤ (44 / Real.log 2) *
        ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
      κ ≤ (6 * γ_V * L_V + 1) * max 1 (1 / (2 * γ_V)) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
        ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass (hypercube d_V γ_V) L (2 * d_V) K κ 1 τ ∧
      (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧ (∀ x ∈ hypercube d_V γ_V, (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧
      ∀ v ∈ V, ∀ x ∈ hypercube d_V γ_V,
        |v x - ∑ ℓ : Fin (N ^ d_V), v (uniformGridPoint d_V γ_V N ℓ) * τ ℓ x| ≤ ε / 2 := by
  intro N; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ε' := ε / 2; have hε' : 0 < ε' := half_pos hε
  set S' := (d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε'⁻¹)
  have hd1 : (1 : ℝ) ≤ d_V := by exact_mod_cast hd_V
  have hinv2' : (2 : ℝ) ≤ ε'⁻¹ := (le_inv_comm₀ (by norm_num) hε').mpr (by dsimp [ε']; linarith)
  have hd2_log2 : (d_V : ℝ) ^ 2 * Real.log 2 ≤ S' := by
    have := mul_nonneg (sq_nonneg (d_V : ℝ)) (Real.log_nonneg hd1)
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hinv2') (sq_nonneg (d_V : ℝ))
    dsimp only [S']; linarith
  have h1_le_S : 1 ≤ S' / Real.log 2 := (le_div_iff₀ hlog2).mpr <|
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hlog2.le) hd2_log2
  let L := ⌈(5 / Real.log 2) * S'⌉₊
  have hL_ge : 2 * d_V + 3 ≤ L := by
    exact_mod_cast (show (2 * (d_V : ℝ) + 3 : ℝ) ≤ L from
      (show (2 * (d_V : ℝ) + 3 : ℝ) ≤ (5 / Real.log 2) * ((d_V : ℝ) ^ 2 * Real.log 2) by
        rw [show (5 / Real.log 2) * ((d_V : ℝ) ^ 2 * Real.log 2) = 5 * (d_V : ℝ) ^ 2 by
          field_simp [hlog2.ne']]; nlinarith).trans <|
        (mul_le_mul_of_nonneg_left hd2_log2 (by positivity)).trans (Nat.le_ceil _))
  have hS0 : 0 ≤ S' := le_trans (mul_nonneg (sq_nonneg _) hlog2.le) hd2_log2
  have hL_le' : (L : ℝ) ≤ (6 / Real.log 2) * S' := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (5 / Real.log 2) * S')).le
    dsimp only [L]; linarith [h1_le_S, show (5 / Real.log 2) * S' + S' / Real.log 2 =
      (6 / Real.log 2) * S' by ring]
  have hK_le' : ((16 * d_V ^ 2 + L : ℕ) : ℝ) ≤ (22 / Real.log 2) * S' := by
    have hd2_le : 16 * (d_V : ℝ) ^ 2 ≤ (16 / Real.log 2) * S' :=
      (show 16 * (d_V : ℝ) ^ 2 = (16 / Real.log 2) * ((d_V : ℝ) ^ 2 * Real.log 2) by
        field_simp [hlog2.ne']).trans_le (mul_le_mul_of_nonneg_left hd2_log2 (by positivity))
    push_cast; exact (add_le_add hd2_le hL_le').trans_eq (by ring)
  have hS_le := scaled_log_sum_le hd_V hε hε_half
  obtain ⟨τ, hclass, hτbdd, hτsum, happr⟩ :=
    exists_relu_lipschitz_grid_approx hd_V hγ_V hL_V hε' L hL_ge
  let N' := max 2 ⌈3 * γ_V * L_V * Real.sqrt d_V / ε'⌉₊
  have hN_def : N = N' := by dsimp only [N, N', ε']; ring_nf
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  have hsqrt1 : 1 ≤ Real.sqrt d_V := Real.one_le_sqrt.mpr hd1
  have h1 : (N : ℝ) ≤ (2 * (3 * γ_V * L_V) * Real.sqrt d_V + 1) * ε⁻¹ := by
    simpa [N] using ceil_max_le (k := 2) le_rfl
      (by positivity : 0 ≤ 2 * (3 * γ_V * L_V) * Real.sqrt d_V) hε hε_half
  have h3 : Real.sqrt d_V ≤ (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) :=
    (Real.sqrt_eq_rpow d_V).symm ▸ Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have h4 : ε⁻¹ ≤ ε ^ (-(d_V : ℝ) - 1) := (rpow_neg_add_one hε d_V).symm ▸
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hN_le : (N : ℝ) ≤ (6 * γ_V * L_V + 1) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
      ε ^ (-(d_V : ℝ) - 1) := calc
    (N : ℝ) ≤ (2 * (3 * γ_V * L_V) * Real.sqrt d_V + 1) * ε⁻¹ := h1
    _ ≤ ((6 * γ_V * L_V + 1) * Real.sqrt d_V) * ε⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith [hsqrt1]) (inv_nonneg.mpr hε.le)
    _ = (6 * γ_V * L_V + 1) * (Real.sqrt d_V * ε⁻¹) := mul_assoc _ _ _
    _ ≤ (6 * γ_V * L_V + 1) * ((d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (inv_nonneg.mpr hε.le) (by positivity))
        (by positivity)
    _ = (6 * γ_V * L_V + 1) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) :=
      (mul_assoc _ _ _).symm
  let κ := max (1 : ℝ) (max ((N : ℝ) - 1) ((N : ℝ) / (2 * γ_V)))
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by decide) (le_max_left 2 _)
  have hκN : κ ≤ (N : ℝ) * max 1 (1 / (2 * γ_V)) := max_le
    ((mul_le_mul hN_ge1 (le_max_left _ _) zero_le_one (by linarith)).trans' (by norm_num))
    (max_le ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans' (by linarith))
      (by simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1 / (2 * γ_V))) (by linarith)))
  have hκ_le : κ ≤ (6 * γ_V * L_V + 1) * max 1 (1 / (2 * γ_V)) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
      ε ^ (-(d_V : ℝ) - 1) := (hκN.trans (mul_le_mul_of_nonneg_right hN_le
    (le_trans zero_le_one (le_max_left _ _)))).trans_eq (by ring)
  let eFin : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hN_def)
  refine ⟨L, 16 * d_V ^ 2 + L, κ, fun ℓ ↦ τ (eFin ℓ),
    hL_le'.trans ((mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (by ring)),
    hK_le'.trans ((mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (by ring)), hκ_le, ?_,
    fun ℓ x ↦ hτbdd (eFin ℓ) x, fun x hx ↦ (Equiv.sum_comp eFin fun ℓ' ↦ τ ℓ' x).trans (hτsum x hx),
    fun v hv x hx ↦ ?_⟩
  · rw [inReluClass_iff] at hclass ⊢; exact fun ℓ ↦ inScalarReluClass_mono (Set.Subset.refl _)
      le_rfl le_rfl (by dsimp only [κ]; rw [hN_def]) le_rfl (hclass (eFin ℓ))
  · have haux : ∀ (M : ℕ) (hM : N' = M) (e : Fin (M ^ d_V) ≃ Fin (N' ^ d_V)),
        (∀ k, (e k : ℕ) = (k : ℕ)) → (∑ ℓ : Fin (M ^ d_V),
          v (uniformGridPoint d_V γ_V M ℓ) * τ (e ℓ) x) =
        ∑ ℓ, v (uniformGridPoint d_V γ_V N' ℓ) * τ ℓ x := by
      intro M hM e he; subst hM; simp [show e = Equiv.refl _ from Equiv.ext fun k ↦ Fin.ext (he k)]
    rw [haux N hN_def.symm eFin fun _ ↦ rfl]
    exact happr v ((isLipschitzBoundedSet_iff.mp hV).1 v hv) x hx

private lemma exists_functional_eps_div_step {d_U d_V : ℕ} {γ_U β_U L_U L_f : ℝ}
    (hγ_U : 0 < γ_U) (hβ_U : 0 < β_U) (hL_U : 0 < L_U) (hLf : 0 < L_f) :
    ∃ C' C_L2 C_K2 C_κ2 : ℝ, 0 < C' ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {N : ℕ} {M_N ε : ℝ}, 1 ≤ M_N → 1 ≤ N → 0 < ε → ε ≤ 1 / 2 → (N : ℝ) ≤ M_N * ε⁻¹ →
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c,
            x ∈ Metric.ball (c m) ((1 / (4 * L_f * L_U * M_N ^ d_V)) * ε ^ (d_V + 1))) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (H : ℝ) ≤ (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧
            (L_2 : ℝ) ≤ C_L2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
              Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) ∧ (K_2 : ℝ) ≤ C_K2 *
              ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) ∧ κ_2 ≤ C_κ2 *
              (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * M_N ^ d_V) ^ ((n_c : ℝ) + 1) *
              ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧ InReluClass (hypercube n_c β_U) L_2
              (2 * n_c) K_2 κ_2 1 b ∧ (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧ (∀ z ∈ hypercube n_c β_U,
              (∑ k : Fin (H ^ n_c), b k z) = 1) ∧ (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
            ∀ {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}, IsLipschitzBoundedSet d_U γ_U L_U β_U U →
              ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ, (∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U,
                ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
                  |f u₁ - f u₂| ≤ L_f * supCubeDist d_U γ_U u₁ u₂) → ∀ u ∈ U,
                |f u - ∑ k : Fin (H ^ n_c), f (u_k k) * b k (sampleAtCenters c u)| ≤
                  ε / (2 * (N : ℝ) ^ d_V) := by
  obtain ⟨C', C_L2, C_K2, C_κ2, hC', hCL2, hCK2, hCκ2, hfunc⟩ :=
    exists_functional_scaling_approx hβ_U hLf
  refine ⟨C', C_L2, C_K2, C_κ2, hC', hCL2, hCK2, hCκ2, ?_⟩
  intro N M_N ε hMN hN1 hε hε_half hN_le n_c c hc_mem hc_cov H
  set ε₀ : ℝ := ε / (2 * (N : ℝ) ^ d_V)
  have hδ_le := delta_compose_le d_V hLf hL_U (by positivity) hε hN1 hN_le
  let H' := max 2 ⌈C' * Real.sqrt n_c / ε₀⌉₊
  have hHH' : H = H' := by dsimp only [H, H', ε₀]; rw [show C' * Real.sqrt n_c /
    (ε / (2 * (N : ℝ) ^ d_V)) = 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε by field_simp [hε.ne']]
  obtain ⟨L_2, K_2, κ_2, b', u_k', hL2, hK2, hκ2, hb_class', hb_bdd', hb_sum', huk', hf_appr'⟩ :=
    hfunc hγ_U hL_U (eps_div_two_pow_pos hε hN1) (eps_div_two_pow_le_half hε_half hN1) c hc_mem
      (fun x hx ↦ let ⟨m, hm⟩ := hc_cov x hx; ⟨m, Metric.ball_subset_ball hδ_le hm⟩)
  obtain ⟨hL2', hK2', hκ2'⟩ :=
    compose_eps_div_bounds hCL2.le hCK2.le hCκ2.le hMN hN1 hε hN_le hL2 hK2 hκ2
  let eH : Fin (H ^ n_c) ≃ Fin (H' ^ n_c) := Fin.castOrderIso (congrArg (· ^ n_c) hHH')
  refine ⟨L_2, K_2, κ_2, fun k ↦ b' (eH k), fun k ↦ u_k' (eH k), compose_grid_mul_le 2 d_V le_rfl
    (nonempty_cover_pos hγ_U.le hc_cov) hC'.le (by positivity) hε hε_half hN_le, hL2', hK2', hκ2',
    ?_, fun k z ↦ hb_bdd' (eH k) z, fun z hz ↦ (Equiv.sum_comp eH fun k' ↦ b' k' z).trans
      (hb_sum' z hz), fun k ↦ huk' (eH k), fun hU f hf u hu ↦ ?_⟩
  · rw [inReluClass_iff] at hb_class' ⊢; exact fun k ↦ hb_class' (eH k)
  · rw [Equiv.sum_comp eH fun k' ↦ f (u_k' k') * b' k' (sampleAtCenters c u)]
    exact hf_appr' hU f hf u hu

/-! ### Section 1: Uniform Indexed Operator Families (Remarks 3.9–3.10) -/

/-- Uniform single-operator approximation across an arbitrary (possibly uncountable) indexed family
`{G^{(j)}}_{j ∈ J}` with distinct domains `U^{(j)}` and ranges `V^{(j)}` (`Remark 3.9`, Case I). -/
theorem exists_uniform_operator_approx_distinct {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V L_G r : J → ℝ}
    (hγ_U : ∀ j, 0 < γ_U j) (hγ_V : ∀ j, 0 < γ_V j) (hβ_U : ∀ j, 0 < β_U j)
    (hL_U : ∀ j, 0 < L_U j) (hL_V : ∀ j, 0 < L_V j)
    (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    {U : J → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ j, IsLipschitzBoundedSet d_U (γ_U j) (L_U j) (β_U j) (U j))
    {V : J → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : ∀ j, IsLipschitzBoundedSet d_V (γ_V j) (L_V j) (β_V j) (V j))
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U (γ_U j) (β_U j), G j u ∈ V j)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U (γ_U j) (β_U j), ∀ u₂ ∈ BoundedCubeBall d_U (γ_U j)
      (β_U j), supCubeDist d_V (γ_V j) (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U (γ_U j) (r j)
      u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : J → ℝ, (∀ j, 0 < C_V j ∧ 0 < C_δ j ∧ 0 < C' j ∧
        0 < C_L1 j ∧ 0 < C_K1 j ∧ 0 < C_κ1 j ∧ 0 < C_L2 j ∧ 0 < C_K2 j ∧ 0 < C_κ2 j) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let N : J → ℕ := fun j ↦ max 2 ⌈2 * C_V j * Real.sqrt d_V / ε⌉₊
        let δ : J → ℝ := fun j ↦ C_δ j * ε ^ (d_V + 1)
        ∀ {n_c : J → ℕ} (c : ∀ j, Fin (n_c j) → EuclideanSpace ℝ (Fin d_U)),
          (∀ j m, c j m ∈ hypercube d_U (γ_U j)) →
          (∀ j, ∀ x ∈ hypercube d_U (γ_U j), ∃ m : Fin (n_c j), x ∈ Metric.ball (c j m) (δ j)) →
          let H : J → ℕ := fun j ↦ max 2 ⌈2 * C' j * Real.sqrt (n_c j) * (N j : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : J → ℕ) (κ_1 : J → ℝ)
            (τ : ∀ j, Fin (N j ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : J → ℕ) (κ_2 : J → ℝ)
            (b : ∀ j, Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin (n_c j)) → ℝ))
            (u_k : ∀ j, Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (∀ j, (N j : ℝ) ≤ (2 * C_V j * Real.sqrt d_V + 1) * ε⁻¹) ∧ (∀ j, (L_1 j : ℝ) ≤
              C_L1 j * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧
            (∀ j, (K_1 j : ℝ) ≤ C_K1 j * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 *
              Real.log (ε⁻¹))) ∧ (∀ j, κ_1 j ≤ C_κ1 j * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
              ε ^ (-(d_V : ℝ) - 1)) ∧ (∀ j, InReluClass (hypercube d_V (γ_V j)) (L_1 j) (2 * d_V)
              (K_1 j) (κ_1 j) 1 (τ j)) ∧ (∀ j ℓ x, 0 ≤ τ j ℓ x ∧ τ j ℓ x ≤ 1) ∧ (∀ j, ∀ x ∈
              hypercube d_V (γ_V j), (∑ ℓ : Fin (N j ^ d_V), τ j ℓ x) = 1) ∧ (∀ j, (H j : ℝ) ≤
              (2 * C' j * (2 * C_V j * Real.sqrt d_V + 1) ^ d_V + 1) * Real.sqrt (n_c j) *
                ε ^ (-(d_V : ℝ) - 1)) ∧ (∀ j, (L_2 j : ℝ) ≤ C_L2 j * ((n_c j : ℝ) ^ 2 *
              Real.log (n_c j) + (n_c j : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) + (n_c j : ℝ) ^
                2 * Real.log (2 * (2 * C_V j * Real.sqrt d_V + 1) ^ d_V))) ∧ (∀ j, (K_2 j : ℝ) ≤
              C_K2 j * ((n_c j : ℝ) ^ 2 * Real.log (n_c j) + (n_c j : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
                Real.log (ε⁻¹) + (n_c j : ℝ) ^ 2 * Real.log (2 * (2 * C_V j * Real.sqrt d_V + 1) ^
                  d_V))) ∧ (∀ j, κ_2 j ≤ C_κ2 j * (n_c j : ℝ) ^ ((n_c j : ℝ) / 2 + 1) * (2 *
              (2 * C_V j * Real.sqrt d_V + 1) ^ d_V) ^ ((n_c j : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) *
                ((n_c j : ℝ) + 1))) ∧ (∀ j, InReluClass (hypercube (n_c j) (β_U j)) (L_2 j)
              (2 * n_c j) (K_2 j) (κ_2 j) 1 (b j)) ∧ (∀ j k z, 0 ≤ b j k z ∧ b j k z ≤ 1) ∧
            (∀ j, ∀ z ∈ hypercube (n_c j) (β_U j), (∑ k : Fin (H j ^ n_c j), b j k z) = 1) ∧
            (∀ j k, u_k j k ∈ BoundedCubeBall d_U (γ_U j) (β_U j)) ∧ (∀ j, ∀ u ∈ U j, supCubeDist
              d_V (γ_V j) (G j u) (fun x ↦ ∑ ℓ : Fin (N j ^ d_V), ∑ k : Fin (H j ^ n_c j), G j
                (u_k j k) (uniformGridPoint d_V (γ_V j) (N j) ℓ) * b j k (sampleAtCenters (c j) u) *
                  τ j ℓ x) ≤ ε ∧ ∀ x ∈ hypercube d_V (γ_V j), |G j u x - ∑ ℓ : Fin (N j ^ d_V),
                ∑ k : Fin (H j ^ n_c j), G j (u_k j k) (uniformGridPoint d_V (γ_V j) (N j) ℓ) *
                  b j k (sampleAtCenters (c j) u) * τ j ℓ x| ≤ ε) ∧
            sSup (Set.range fun p : (j : J) × U j × hypercube d_V (γ_V j) ↦ |G p.1 p.2.1.1 p.2.2.1 -
              ∑ ℓ : Fin (N p.1 ^ d_V), ∑ k : Fin (H p.1 ^ n_c p.1), G p.1 (u_k p.1 k)
                (uniformGridPoint d_V (γ_V p.1) (N p.1) ℓ) * b p.1 k (sampleAtCenters (c p.1)
                  p.2.1.1) * τ p.1 ℓ p.2.2.1|) ≤ ε := by
  classical
  choose C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 hCV hCδ hC' hCL1 hCK1 hCκ1 hCL2 hCK2 hCκ2
    hmain using fun j : J ↦ exists_single_operator_scaling_approx hd_V (hγ_U j) (hγ_V j)
      (hβ_U j) (hL_U j) (hL_V j) (hL_G j) (hr j) (hU j) (hV j) (hGV j) (hG_lip j)
  refine ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2,
    fun j ↦ ⟨hCV j, hCδ j, hC' j, hCL1 j, hCK1 j, hCκ1 j, hCL2 j, hCK2 j, hCκ2 j⟩, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  choose L_1 K_1 κ_1 τ L_2 K_2 κ_2 b u_k hN hL1 hK1 hκ1 hτc hτb hτs hH hL2 hK2 hκ2 hbc hbb hbs
    huk happr _ using fun j : J ↦ hmain j hε hε_half (c j) (hc_mem j) (hc_cov j)
  refine ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, hL1, hK1, hκ1, hτc, hτb, hτs, hH, hL2, hK2,
    hκ2, hbc, hbb, hbs, huk, happr, Real.sSup_le ?_ hε.le⟩
  rintro _ ⟨⟨j, u, x⟩, rfl⟩; exact (happr j u.1 u.2).2 x.1 x.2

/-- Uniform single-operator approximation across an arbitrary (possibly uncountable) indexed family
`{G^{(j)}}_{j ∈ J}` sharing a common input domain `U` with distinct output ranges `V^{(j)}`
(`Remark 3.9`, Case II), yielding `j`-independent sensor centers `c`, branch networks `b_k`, and
witness functions `u_k`. -/
theorem exists_uniform_operator_approx_same_domain {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U β_U L_U γ_V_sup L_V_sup L_f_sup : ℝ}
    (hγ_U : 0 < γ_U) (hβ_U : 0 < β_U) (hL_U : 0 < L_U) (hγ_V_sup : 0 < γ_V_sup)
    (hL_V_sup : 0 < L_V_sup) (hLf_sup : 0 < L_f_sup) {γ_V β_V L_V L_G r : J → ℝ}
    (hγ_V : ∀ j, 0 < γ_V j) (hL_V : ∀ j, 0 < L_V j)
    (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j) (hγ_V_bdd : ∀ j, γ_V j ≤ γ_V_sup)
    (hL_V_bdd : ∀ j, L_V j ≤ L_V_sup)
    (hLf_bdd : ∀ j, L_G j * ((2 * γ_U) ^ d_U) ^ (1 / r j) ≤ L_f_sup)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : J → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : ∀ j, IsLipschitzBoundedSet d_V (γ_V j) (L_V j) (β_V j) (V j))
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G j u ∈ V j)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V (γ_V j) (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U γ_U (r j) u₁ u₂) :
    ∃ (C_V : J → ℝ) (C_V_sup C_δ C' C_L1 C_K1 : ℝ) (C_κ1 : J → ℝ) (C_L2 C_K2 C_κ2 : ℝ),
      (∀ j, 0 < C_V j ∧ C_V j ≤ C_V_sup ∧ 0 < C_κ1 j) ∧
      0 < C_V_sup ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let N : J → ℕ := fun j ↦ max 2 ⌈2 * C_V j * Real.sqrt d_V / ε⌉₊
        let N_sup := max 2 ⌈2 * C_V_sup * Real.sqrt d_V / ε⌉₊; let δ := C_δ * ε ^ (d_V + 1)
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N_sup : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : J → ℕ) (κ_1 : J → ℝ)
            (τ : ∀ j, Fin (N j ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (∀ j, N j ≤ N_sup) ∧ (N_sup : ℝ) ≤ (2 * C_V_sup * Real.sqrt d_V + 1) * ε⁻¹ ∧
            (∀ j, (L_1 j : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 *
              Real.log (ε⁻¹))) ∧ (∀ j, (K_1 j : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
              (d_V : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧ (∀ j, κ_1 j ≤ C_κ1 j * (d_V : ℝ) ^
              ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1)) ∧ (∀ j, InReluClass (hypercube d_V
              (γ_V j)) (L_1 j) (2 * d_V) (K_1 j) (κ_1 j) 1 (τ j)) ∧ (∀ j ℓ x, 0 ≤ τ j ℓ x ∧
              τ j ℓ x ≤ 1) ∧ (∀ j, ∀ x ∈ hypercube d_V (γ_V j), (∑ ℓ : Fin (N j ^ d_V),
              τ j ℓ x) = 1) ∧ (H : ℝ) ≤ (2 * C' * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V + 1) *
              Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧ (L_2 : ℝ) ≤ C_L2 * ((n_c : ℝ) ^ 2 *
              Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 *
              Real.log (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V)) ∧ (K_2 : ℝ) ≤ C_K2 *
              ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V)) ∧ κ_2 ≤
              C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^
                d_V) ^ ((n_c : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧ InReluClass
              (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧ (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
            (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧ (∀ k, u_k k ∈
              BoundedCubeBall d_U γ_U β_U) ∧ (∀ j, ∀ u ∈ U, supCubeDist d_V (γ_V j) (G j u)
              (fun x ↦ ∑ ℓ : Fin (N j ^ d_V), ∑ k : Fin (H ^ n_c), G j (u_k k)
                (uniformGridPoint d_V (γ_V j) (N j) ℓ) * b k (sampleAtCenters c u) * τ j ℓ x) ≤
                ε ∧ ∀ x ∈ hypercube d_V (γ_V j), |G j u x - ∑ ℓ : Fin (N j ^ d_V),
                ∑ k : Fin (H ^ n_c), G j (u_k k) (uniformGridPoint d_V (γ_V j) (N j) ℓ) *
                  b k (sampleAtCenters c u) * τ j ℓ x| ≤ ε) ∧ sSup (Set.range fun p : (j : J) ×
              U × hypercube d_V (γ_V j) ↦ |G p.1 p.2.1.1 p.2.2.1 - ∑ ℓ : Fin (N p.1 ^ d_V),
                ∑ k : Fin (H ^ n_c), G p.1 (u_k k) (uniformGridPoint d_V (γ_V p.1) (N p.1) ℓ) *
                  b k (sampleAtCenters c p.2.1.1) * τ p.1 ℓ p.2.2.1|) ≤ ε := by
  classical
  obtain ⟨C', C_L2_0, C_K2_0, C_κ2_0, hC', hCL2, hCK2, hCκ2, hstep⟩ :=
    exists_functional_eps_div_step hγ_U hβ_U hL_U hLf_sup
  let C_V : J → ℝ := fun j ↦ 3 * γ_V j * L_V j; let C_V_sup : ℝ := 3 * γ_V_sup * L_V_sup
  let C_κ1 : J → ℝ := fun j ↦ (6 * γ_V j * L_V j + 1) * max 1 (1 / (2 * γ_V j))
  set M_N : ℝ := 2 * C_V_sup * Real.sqrt d_V + 1
  have hCV_sup : 0 < C_V_sup := by dsimp [C_V_sup]; positivity
  have hMN1 : 1 ≤ M_N := by dsimp [M_N]; linarith [mul_nonneg hCV_sup.le (Real.sqrt_nonneg d_V)]
  have hCV_bdd : ∀ j, 0 < C_V j ∧ C_V j ≤ C_V_sup ∧ 0 < C_κ1 j := fun j ↦ by
    have := hγ_V j; have := hL_V j
    exact ⟨by dsimp [C_V]; positivity, mul_le_mul (mul_le_mul_of_nonneg_left (hγ_V_bdd j)
      (by norm_num)) (hL_V_bdd j) (by positivity) (by positivity),
      mul_pos (by positivity) (lt_max_of_lt_left one_pos)⟩
  refine ⟨C_V, C_V_sup, 1 / (4 * L_f_sup * L_U * M_N ^ d_V), C', 12 / Real.log 2, 44 / Real.log 2,
    C_κ1, C_L2_0, C_K2_0, C_κ2_0, hCV_bdd, hCV_sup, by positivity, hC', by positivity,
    by positivity, hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half N N_sup δ n_c c hc_mem hc_cov H
  have hN_bdd : ∀ j, N j ≤ N_sup := fun j ↦ max_le (le_max_left _ _)
    (le_trans (Nat.ceil_mono (by have := (hCV_bdd j).2.1; gcongr)) (le_max_right _ _))
  have hN_sup_le : (N_sup : ℝ) ≤ M_N * ε⁻¹ := by
    simpa [N_sup, M_N] using ceil_max_le (k := 2) le_rfl
      (by positivity : 0 ≤ 2 * C_V_sup * Real.sqrt d_V) hε hε_half
  have hN_sup1 : 1 ≤ N_sup := le_trans (by decide) (le_max_left 2 _)
  obtain ⟨L_2, K_2, κ_2, b, u_k, hH_le, hL2', hK2', hκ2', hb_class, hb_bdd, hb_sum, huk,
    hf_appr⟩ := hstep hMN1 hN_sup1 hε hε_half hN_sup_le c hc_mem hc_cov
  choose L_1 K_1 κ_1 τ hL1 hK1 hκ1 hτc hτb hτs hτa using
    fun j : J ↦ explicit_function_scaling_approx hd_V (hγ_V j) (hL_V j) (hV j) hε hε_half
  have hG_err : ∀ j, ∀ u ∈ U, ∀ x ∈ hypercube d_V (γ_V j),
      |G j u x - ∑ ℓ : Fin (N j ^ d_V), ∑ k : Fin (H ^ n_c), G j (u_k k)
        (uniformGridPoint d_V (γ_V j) (N j) ℓ) * b k (sampleAtCenters c u) * τ j ℓ x| ≤ ε :=
    fun j u hu x hx ↦ by
    refine double_sum_op_error_first_func (Nat.one_le_pow d_V (N j) (le_trans (by decide)
      (le_max_left 2 _))) (fun y hy ↦ hτa j (G j u) (hGV j u
        (subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U.le hU hu)) y hy)
      (fun ℓ y _ ↦ abs_le.mpr ⟨by linarith [(hτb j ℓ y).1], (hτb j ℓ y).2⟩) (fun ℓ ↦ ?_) x hx
    have h1 := hf_appr hU (fun w ↦ G j w (uniformGridPoint d_V (γ_V j) (N j) ℓ))
      (fun u₁ hu₁ u₂ hu₂ ↦ (eval_lip_on_ball hγ_U (hL_G j) (hr j) (hV j) (hGV j) (hG_lip j)
        (uniformGridPoint_mem_hypercube (hγ_V j).le ℓ) u₁ hu₁ u₂ hu₂).trans
        (mul_le_mul_of_nonneg_right (hLf_bdd j) (supCubeDist_nonneg u₁ u₂))) u hu
    have hNj1 : 1 ≤ N j := le_trans (by decide) (le_max_left 2 _)
    have : (0 : ℝ) < N j := by positivity
    exact h1.trans (by rw [Nat.cast_pow]; gcongr; exact_mod_cast hN_bdd j)
  refine ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN_bdd, hN_sup_le, hL1, hK1, hκ1, hτc, hτb,
    hτs, hH_le, hL2', hK2', hκ2', hb_class, hb_bdd, hb_sum, huk,
    fun j u hu ↦ ⟨supCubeDist_le (hγ_V j).le (hG_err j u hu), hG_err j u hu⟩, Real.sSup_le ?_ hε.le⟩
  rintro _ ⟨⟨j, u, x⟩, rfl⟩; exact hG_err j u.1 u.2 x.1 x.2

/-- Uniform single-operator approximation across an arbitrary (possibly uncountable) indexed family
`{G^{(j)}}_{j ∈ J}` with distinct input domains `U^{(j)}` sharing a common output range `V`
(`Remark 3.9`, Case III), yielding `j`-independent grid centers `v_ℓ` and trunk networks `τ_ℓ`. -/
theorem exists_uniform_operator_approx_same_range {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_V β_V L_V : ℝ}
    (hγ_V : 0 < γ_V) (hL_V : 0 < L_V)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {γ_U β_U L_U L_G r : J → ℝ} (hγ_U : ∀ j, 0 < γ_U j) (hβ_U : ∀ j, 0 < β_U j)
    (hL_U : ∀ j, 0 < L_U j) (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    {U : J → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ j, IsLipschitzBoundedSet d_U (γ_U j) (L_U j) (β_U j) (U j))
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U (γ_U j) (β_U j), G j u ∈ V)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U (γ_U j) (β_U j), ∀ u₂ ∈ BoundedCubeBall d_U (γ_U j)
      (β_U j), supCubeDist d_V γ_V (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U (γ_U j) (r j)
      u₁ u₂) :
    ∃ (C_V : ℝ) (C_δ C' : J → ℝ) (C_L1 C_K1 C_κ1 : ℝ) (C_L2 C_K2 C_κ2 : J → ℝ),
      0 < C_V ∧ 0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧ (∀ j, 0 < C_δ j ∧ 0 < C' j ∧ 0 < C_L2 j ∧
        0 < C_K2 j ∧ 0 < C_κ2 j) ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊
        let δ : J → ℝ := fun j ↦ C_δ j * ε ^ (d_V + 1)
        ∀ {n_c : J → ℕ} (c : ∀ j, Fin (n_c j) → EuclideanSpace ℝ (Fin d_U)),
          (∀ j m, c j m ∈ hypercube d_U (γ_U j)) →
          (∀ j, ∀ x ∈ hypercube d_U (γ_U j), ∃ m : Fin (n_c j), x ∈ Metric.ball (c j m) (δ j)) →
          let H : J → ℕ := fun j ↦ max 2 ⌈2 * C' j * Real.sqrt (n_c j) * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : J → ℕ) (κ_2 : J → ℝ)
            (b : ∀ j, Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin (n_c j)) → ℝ))
            (u_k : ∀ j, Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧ (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 *
              Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 *
              Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ κ_1 ≤ C_κ1 * (d_V : ℝ) ^
              ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass (hypercube d_V γ_V) L_1
              (2 * d_V) K_1 κ_1 1 τ ∧ (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧ (∀ x ∈ hypercube d_V γ_V,
              (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧ (∀ j, (H j : ℝ) ≤ (2 * C' j * (2 * C_V *
              Real.sqrt d_V + 1) ^ d_V + 1) * Real.sqrt (n_c j) * ε ^ (-(d_V : ℝ) - 1)) ∧
            (∀ j, (L_2 j : ℝ) ≤ C_L2 j * ((n_c j : ℝ) ^ 2 * Real.log (n_c j) + (n_c j : ℝ) ^ 2 *
              ((d_V : ℝ) + 1) * Real.log (ε⁻¹) + (n_c j : ℝ) ^ 2 * Real.log (2 * (2 * C_V *
                Real.sqrt d_V + 1) ^ d_V))) ∧ (∀ j, (K_2 j : ℝ) ≤ C_K2 j * ((n_c j : ℝ) ^ 2 *
              Real.log (n_c j) + (n_c j : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c j : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V))) ∧
            (∀ j, κ_2 j ≤ C_κ2 j * (n_c j : ℝ) ^ ((n_c j : ℝ) / 2 + 1) * (2 * (2 * C_V *
              Real.sqrt d_V + 1) ^ d_V) ^ ((n_c j : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) *
                ((n_c j : ℝ) + 1))) ∧ (∀ j, InReluClass (hypercube (n_c j) (β_U j)) (L_2 j)
              (2 * n_c j) (K_2 j) (κ_2 j) 1 (b j)) ∧ (∀ j k z, 0 ≤ b j k z ∧ b j k z ≤ 1) ∧
            (∀ j, ∀ z ∈ hypercube (n_c j) (β_U j), (∑ k : Fin (H j ^ n_c j), b j k z) = 1) ∧
            (∀ j k, u_k j k ∈ BoundedCubeBall d_U (γ_U j) (β_U j)) ∧ (∀ j, ∀ u ∈ U j, supCubeDist
              d_V γ_V (G j u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H j ^ n_c j), G j (u_k j k)
                (uniformGridPoint d_V γ_V N ℓ) * b j k (sampleAtCenters (c j) u) * τ ℓ x) ≤ ε ∧
              ∀ x ∈ hypercube d_V γ_V, |G j u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H j ^ n_c j),
                G j (u_k j k) (uniformGridPoint d_V γ_V N ℓ) * b j k (sampleAtCenters (c j) u) *
                  τ ℓ x| ≤ ε) ∧ sSup (Set.range fun p : (j : J) × U j × hypercube d_V γ_V ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H p.1 ^ n_c p.1),
                G p.1 (u_k p.1 k) (uniformGridPoint d_V γ_V N ℓ) *
                  b p.1 k (sampleAtCenters (c p.1) p.2.1.1) * τ ℓ p.2.2.1|) ≤ ε := by
  classical
  obtain ⟨C_V, C_L1_0, C_K1_0, C_κ1_0, hCV, hCL1, hCK1, hCκ1, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  let L_f : J → ℝ := fun j ↦ L_G j * ((2 * γ_U j) ^ d_U) ^ (1 / r j)
  have hLf : ∀ j, 0 < L_f j := fun j ↦ by dsimp [L_f]; have := hL_G j; have := hγ_U j; positivity
  choose C' C_L2_0 C_K2_0 C_κ2_0 hC' hCL2 hCK2 hCκ2 hstep using
    fun j : J ↦ exists_functional_eps_div_step (hγ_U j) (hβ_U j) (hL_U j) (hLf j)
  set M_N : ℝ := 2 * C_V * Real.sqrt d_V + 1
  have hMN1 : 1 ≤ M_N := by dsimp [M_N]; linarith [mul_nonneg hCV.le (Real.sqrt_nonneg d_V)]
  let C_δ : J → ℝ := fun j ↦ 1 / (4 * L_f j * L_U j * M_N ^ d_V)
  have hCδ : ∀ j, 0 < C_δ j := fun j ↦ by dsimp [C_δ]; have := hLf j; have := hL_U j; positivity
  refine ⟨C_V, C_δ, C', 2 * C_L1_0, 2 * C_K1_0, 2 ^ ((d_V : ℝ) + 1) * C_κ1_0, C_L2_0, C_K2_0,
    C_κ2_0, hCV, by positivity, by positivity, by positivity,
    fun j ↦ ⟨hCδ j, hC' j, hCL2 j, hCK2 j, hCκ2 j⟩, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  let N' := max 2 ⌈C_V * Real.sqrt d_V / (ε / 2)⌉₊
  have hNN' : N = N' := by dsimp only [N, N']; ring_nf
  obtain ⟨L_1, K_1, κ_1, τ', hL1, hK1, hκ1, hτ_class', hτ_bdd', hτ_sum', hτ_appr'⟩ :=
    hV_approx hd_V (half_pos hε) (by linarith)
  have hN_le : (N : ℝ) ≤ M_N * ε⁻¹ := by
    simpa [N, M_N] using
      ceil_max_le (k := 2) le_rfl (by positivity : 0 ≤ 2 * C_V * Real.sqrt d_V) hε hε_half
  obtain ⟨hL1', hK1', hκ1'⟩ := half_eps_func_bounds hd_V hCL1.le hCK1.le hε hε_half hL1 hK1 hκ1
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  choose L_2 K_2 κ_2 b u_k hH hL2 hK2 hκ2 hb_class hb_bdd hb_sum huk hf_appr using
    fun j : J ↦ show ∃ (L_2j K_2j : ℕ) (κ_2j : ℝ)
      (bj : Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin (n_c j)) → ℝ))
      (u_kj : Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin d_U) → ℝ)), _ from
      hstep j hMN1 hN1 hε hε_half hN_le (c j) (hc_mem j) (hc_cov j)
  have hG_err : ∀ j, ∀ u ∈ U j, ∀ x ∈ hypercube d_V γ_V, |G j u x - ∑ ℓ : Fin (N ^ d_V),
      ∑ k : Fin (H j ^ n_c j), G j (u_k j k) (uniformGridPoint d_V γ_V N ℓ) *
        b j k (sampleAtCenters (c j) u) * τ' (eN ℓ) x| ≤ ε := fun j ↦
    combine_first_func_op (hγ_U j) hγ_V.le (hL_U j).le (hL_G j) (hr j) hN1 hNN' rfl (hU j) hV
      (hGV j) (hG_lip j) (c j) τ' (b j) (u_k j)
      (fun ℓ' x _ ↦ abs_le.mpr ⟨by linarith [(hτ_bdd' ℓ' x).1], (hτ_bdd' ℓ' x).2⟩)
      (fun v hv x hx ↦ (hτ_appr' hV v hv).2 x hx) (fun f hf ↦ hf_appr j (hU j) f hf)
  refine ⟨L_1, K_1, κ_1, fun ℓ ↦ τ' (eN ℓ), L_2, K_2, κ_2, b, u_k, hN_le, hL1', hK1', hκ1', ?_,
    fun ℓ x ↦ hτ_bdd' (eN ℓ) x, fun x hx ↦ (Equiv.sum_comp eN fun ℓ' ↦ τ' ℓ' x).trans
    (hτ_sum' x hx), hH, hL2, hK2, hκ2, hb_class, hb_bdd, hb_sum, huk,
    fun j u hu ↦ ⟨supCubeDist_le hγ_V.le (hG_err j u hu), hG_err j u hu⟩, Real.sSup_le ?_ hε.le⟩
  · rw [inReluClass_iff] at hτ_class' ⊢; exact fun ℓ ↦ hτ_class' (eN ℓ)
  · rintro _ ⟨⟨j, u, x⟩, rfl⟩; exact hG_err j u.1 u.2 x.1 x.2

/-- Uniform single-operator approximation across an arbitrary (possibly uncountable) indexed family
`{G^{(j)}}_{j ∈ J}` sharing a common domain `U` and a common range `V` with uniform Lipschitz
bound `L_f_sup` (`Remark 3.9`, Case IV), yielding completely `j`-independent grid centers `v_ℓ`,
trunk networks `τ_ℓ`, sensor centers `c`, branch networks `b_k`, and witness functions `u_k`. -/
theorem exists_uniform_operator_approx_same_domain_same_range {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V L_f_sup : ℝ}
    (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hLf_sup : 0 < L_f_sup) {L_G r : J → ℝ}
    (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    (hLf_bdd : ∀ j, L_G j * ((2 * γ_U) ^ d_U) ^ (1 / r j) ≤ L_f_sup)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G j u ∈ V)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U γ_U (r j) u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : ℝ, 0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧
      0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊; let δ := C_δ * ε ^ (d_V + 1)
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧ (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 *
              Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 *
              Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ κ_1 ≤ C_κ1 * (d_V : ℝ) ^
              ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass (hypercube d_V γ_V) L_1
              (2 * d_V) K_1 κ_1 1 τ ∧ (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧ (∀ x ∈ hypercube d_V γ_V,
              (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧ (H : ℝ) ≤ (2 * C' * (2 * C_V * Real.sqrt d_V +
              1) ^ d_V + 1) * Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧ (L_2 : ℝ) ≤ C_L2 *
              ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
              Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * (2 * C_V * Real.sqrt d_V + 1) ^
              d_V) ^ ((n_c : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧ InReluClass
              (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧ (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
            (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧ (∀ k, u_k k ∈
              BoundedCubeBall d_U γ_U β_U) ∧ (∀ j : J, ∀ u ∈ U, supCubeDist d_V γ_V (G j u)
              (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c), G j (u_k k)
                (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
              ∀ x ∈ hypercube d_V γ_V, |G j u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                G j (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x| ≤
                ε) ∧ sSup (Set.range fun p : J × U × hypercube d_V γ_V ↦ |G p.1 p.2.1.1 p.2.2.1 -
              ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c), G p.1 (u_k k)
                (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c p.2.1.1) *
                  τ ℓ p.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_L1_0, C_K1_0, C_κ1_0, hCV, hCL1, hCK1, hCκ1, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  obtain ⟨C', C_L2_0, C_K2_0, C_κ2_0, hC', hCL2, hCK2, hCκ2, hstep⟩ :=
    exists_functional_eps_div_step hγ_U hβ_U hL_U hLf_sup
  set M_N : ℝ := 2 * C_V * Real.sqrt d_V + 1
  have hMN1 : 1 ≤ M_N := by dsimp [M_N]; linarith [mul_nonneg hCV.le (Real.sqrt_nonneg d_V)]
  refine ⟨C_V, 1 / (4 * L_f_sup * L_U * M_N ^ d_V), C', 2 * C_L1_0, 2 * C_K1_0,
    2 ^ ((d_V : ℝ) + 1) * C_κ1_0, C_L2_0, C_K2_0, C_κ2_0,
    hCV, by positivity, hC', by positivity, by positivity, by positivity, hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  let N' := max 2 ⌈C_V * Real.sqrt d_V / (ε / 2)⌉₊
  have hNN' : N = N' := by dsimp only [N, N']; ring_nf
  obtain ⟨L_1, K_1, κ_1, τ', hL1, hK1, hκ1, hτ_class', hτ_bdd', hτ_sum', hτ_appr'⟩ :=
    hV_approx hd_V (half_pos hε) (by linarith)
  have hN_le : (N : ℝ) ≤ M_N * ε⁻¹ := by
    simpa [N, M_N] using
      ceil_max_le (k := 2) le_rfl (by positivity : 0 ≤ 2 * C_V * Real.sqrt d_V) hε hε_half
  obtain ⟨hL1', hK1', hκ1'⟩ := half_eps_func_bounds hd_V hCL1.le hCK1.le hε hε_half hL1 hK1 hκ1
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  obtain ⟨L_2, K_2, κ_2, b, u_k, hH_le, hL2', hK2', hκ2', hb_class, hb_bdd, hb_sum, huk,
    hf_appr⟩ := hstep hMN1 hN1 hε hε_half hN_le c hc_mem hc_cov
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  have hG_err : ∀ j : J, ∀ u ∈ U, ∀ x ∈ hypercube d_V γ_V, |G j u x - ∑ ℓ : Fin (N ^ d_V),
      ∑ k : Fin (H ^ n_c), G j (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
        b k (sampleAtCenters c u) * τ' (eN ℓ) x| ≤ ε := fun j ↦
    combine_first_func_op hγ_U hγ_V.le hL_U.le (hL_G j) (hr j) hN1 hNN' rfl hU hV
      (hGV j) (hG_lip j) c τ' b u_k
      (fun ℓ' x _ ↦ abs_le.mpr ⟨by linarith [(hτ_bdd' ℓ' x).1], (hτ_bdd' ℓ' x).2⟩)
      (fun v hv x hx ↦ (hτ_appr' hV v hv).2 x hx) (fun f hf ↦ hf_appr hU f fun u₁ hu₁ u₂ hu₂ ↦
        (hf u₁ hu₁ u₂ hu₂).trans
          (mul_le_mul_of_nonneg_right (hLf_bdd j) (supCubeDist_nonneg u₁ u₂)))
  refine ⟨L_1, K_1, κ_1, fun ℓ ↦ τ' (eN ℓ), L_2, K_2, κ_2, b, u_k, hN_le, hL1', hK1', hκ1', ?_,
    fun ℓ x ↦ hτ_bdd' (eN ℓ) x, fun x hx ↦ (Equiv.sum_comp eN fun ℓ' ↦ τ' ℓ' x).trans
    (hτ_sum' x hx), hH_le, hL2', hK2', hκ2', hb_class, hb_bdd, hb_sum, huk,
    fun j u hu ↦ ⟨supCubeDist_le hγ_V.le (hG_err j u hu), hG_err j u hu⟩, Real.sSup_le ?_ hε.le⟩
  · rw [inReluClass_iff] at hτ_class' ⊢; exact fun ℓ ↦ hτ_class' (eN ℓ)
  · rintro _ ⟨⟨j, u, x⟩, rfl⟩; exact hG_err j u.1 u.2 x.1 x.2

/-- Finite-family specialization of uniform single-operator approximation (`Remark 3.10`): when
`J` is finite and nonempty, the uniform Lipschitz bound `L_f_sup` holds automatically by taking
the maximum over `J`. -/
theorem exists_uniform_operator_approx_finite {J : Type*} [Finite J] [Nonempty J]
    {d_U d_V : ℕ} (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V : ℝ}
    (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) {L_G r : J → ℝ} (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G j u ∈ V)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U γ_U (r j) u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : ℝ, 0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧
      0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊
        let δ := C_δ * ε ^ (d_V + 1); ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)),
          (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧ (L_1 : ℝ) ≤ C_L1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K_1 : ℝ) ≤ C_K1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ κ_1 ≤ C_κ1 *
              (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass
              (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧ (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧
            (∀ x ∈ hypercube d_V γ_V, (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧ (H : ℝ) ≤ (2 * C' *
              (2 * C_V * Real.sqrt d_V + 1) ^ d_V + 1) * Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧
            (L_2 : ℝ) ≤ C_L2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
              Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
              Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * (2 * C_V * Real.sqrt d_V + 1) ^
              d_V) ^ ((n_c : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧ InReluClass
              (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧ (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
            (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧ (∀ k, u_k k ∈
              BoundedCubeBall d_U γ_U β_U) ∧ (∀ j : J, ∀ u ∈ U, supCubeDist d_V γ_V (G j u)
              (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c), G j (u_k k)
                (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
              ∀ x ∈ hypercube d_V γ_V, |G j u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                G j (u_k k) (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c u) * τ ℓ x| ≤
                ε) ∧ sSup (Set.range fun p : J × U × hypercube d_V γ_V ↦ |G p.1 p.2.1.1 p.2.2.1 -
              ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c), G p.1 (u_k k)
                (uniformGridPoint d_V γ_V N ℓ) * b k (sampleAtCenters c p.2.1.1) *
                  τ ℓ p.2.2.1|) ≤ ε := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let L_f : J → ℝ := fun j ↦ L_G j * ((2 * γ_U) ^ d_U) ^ (1 / r j)
  let L_f_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty L_f
  have hLf_pos : 0 < L_f_sup := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact lt_of_lt_of_le (by dsimp [L_f]; have := hL_G j₀; positivity)
      (Finset.le_sup' L_f (Finset.mem_univ j₀))
  exact exists_uniform_operator_approx_same_domain_same_range hd_V hγ_U hγ_V hβ_U
    hL_U hL_V hLf_pos hL_G hr (fun j ↦ Finset.le_sup' L_f (Finset.mem_univ j)) hU hV hGV hG_lip

/-! ### Section 3: Alternative Single-Sum Operator Representations (Remark 3.11) -/

/-- Absorbed single-sum trunk basis `\hat{τ}_k(x) = ∑_ℓ G[u_k](v_ℓ) τ_ℓ(x)` (`Remark 3.11`). -/
@[expose] noncomputable def altTrunk {d_U d_V M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ) (k : Fin P)
    (x : EuclideanSpace ℝ (Fin d_V)) : ℝ := ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x

lemma altTrunk_def {d_U d_V M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ) :
    altTrunk G u_k v τ = fun k x ↦ ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x := rfl

@[simp, grind =] lemma altTrunk_apply {d_U d_V M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ) (k : Fin P)
    (x : EuclideanSpace ℝ (Fin d_V)) :
    altTrunk G u_k v τ k x = ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x := rfl

/-- Absorbed single-sum branch basis `\hat{b}_ℓ(z) = ∑_k G[u_k](v_ℓ) b_k(z)` (`Remark 3.11`). -/
@[expose] noncomputable def altBranch {d_U d_V n_c M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ) (ℓ : Fin M)
    (z : EuclideanSpace ℝ (Fin n_c)) : ℝ := ∑ k : Fin P, G (u_k k) (v ℓ) * b k z

lemma altBranch_def {d_U d_V n_c M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ) :
    altBranch G u_k v b = fun ℓ z ↦ ∑ k : Fin P, G (u_k k) (v ℓ) * b k z := rfl

@[simp, grind =] lemma altBranch_apply {d_U d_V n_c M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ) (ℓ : Fin M)
    (z : EuclideanSpace ℝ (Fin n_c)) :
    altBranch G u_k v b ℓ z = ∑ k : Fin P, G (u_k k) (v ℓ) * b k z := rfl

/-- Exact algebraic equivalence between the double-sum operator representation and the
trunk-absorbed single sum `∑ k, b k z * altTrunk G u_k v τ k x` (`Remark 3.11`). -/
theorem sum_mul_altTrunk_eq {d_U d_V n_c M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ) (b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ)
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d_V)) :
    (∑ k : Fin P, b k z * altTrunk G u_k v τ k x) =
      ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x := by
  simp_rw [altTrunk_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact algebraic equivalence between the double-sum operator representation and the
branch-absorbed single sum `∑ ℓ, altBranch G u_k v b ℓ z * τ ℓ x` (`Remark 3.11`). -/
theorem sum_altBranch_mul_eq {d_U d_V n_c M P : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ) (b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ)
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d_V)) :
    (∑ ℓ : Fin M, altBranch G u_k v b ℓ z * τ ℓ x) =
      ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x := by
  simp_rw [altBranch_apply, Finset.sum_mul]

/-- Each trunk-absorbed function `altTrunk G u_k v τ k` belongs to the `M`-term linear combination
class `InLinearCombReluClass M Ω_V L p K κ R` whenever `τ ∈ InReluClass Ω_V L p K κ R`. -/
theorem altTrunk_mem_inLinearCombReluClass {d_U d_V M P : ℕ}
    {Ω_V : Set (EuclideanSpace ℝ (Fin d_V))} {L p K : ℕ} {κ R : ℝ}
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ} {v : Fin M → EuclideanSpace ℝ (Fin d_V)}
    {τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ} (hτ : InReluClass Ω_V L p K κ R τ) (k : Fin P) :
    InLinearCombReluClass M Ω_V L p K κ R (altTrunk G u_k v τ k) :=
  inLinearCombReluClass_iff.mpr
    ⟨fun ℓ ↦ G (u_k k) (v ℓ), τ, inReluClass_iff.mp hτ, fun x ↦ altTrunk_apply G u_k v τ k x⟩

/-- Each branch-absorbed function `altBranch G u_k v b ℓ` belongs to the `P`-term linear
combination class `InLinearCombReluClass P Ω_c L p K κ R`
whenever `b ∈ InReluClass Ω_c L p K κ R`. -/
theorem altBranch_mem_inLinearCombReluClass {d_U d_V n_c M P : ℕ}
    {Ω_c : Set (EuclideanSpace ℝ (Fin n_c))} {L p K : ℕ} {κ R : ℝ}
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {u_k : Fin P → EuclideanSpace ℝ (Fin d_U) → ℝ} {v : Fin M → EuclideanSpace ℝ (Fin d_V)}
    {b : Fin P → EuclideanSpace ℝ (Fin n_c) → ℝ} (hb : InReluClass Ω_c L p K κ R b) (ℓ : Fin M) :
    InLinearCombReluClass P Ω_c L p K κ R (altBranch G u_k v b ℓ) :=
  inLinearCombReluClass_iff.mpr
    ⟨fun k ↦ G (u_k k) (v ℓ), b, inReluClass_iff.mp hb, fun z ↦ altBranch_apply G u_k v b ℓ z⟩

/-- Single-operator alternative single-sum scaling laws (`Remark 3.11`, Eq. `(16)`), yielding both
`∑ k, b k (P(u)) * \hat{τ}_k(x)` and `∑ ℓ, \hat{b}_ℓ(P(u)) * τ_ℓ(x)` with
`\mathcal{S}_j \mathcal{F}` membership. -/
theorem exists_single_operator_alt_approx {d_U d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_U γ_V β_U β_V L_U L_V L_G r : ℝ} (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hL_G : 0 < L_G) (hr : 1 ≤ r)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : ℝ, 0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_L1 ∧
      0 < C_K1 ∧ 0 < C_κ1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊; let δ := C_δ * ε ^ (d_V + 1)
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (τHat : Fin (H ^ n_c) → EuclideanSpace ℝ (Fin d_V) → ℝ) (L_2 K_2 : ℕ) (κ_2 : ℝ)
            (b : Fin (H ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ)
            (bHat : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin n_c) → ℝ),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧ (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 *
              Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 *
              Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ κ_1 ≤ C_κ1 * (d_V : ℝ) ^
              ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass (hypercube d_V γ_V) L_1
              (2 * d_V) K_1 κ_1 1 τ ∧ (∀ k, InLinearCombReluClass (N ^ d_V) (hypercube d_V γ_V)
              L_1 (2 * d_V) K_1 κ_1 1 (τHat k)) ∧ (H : ℝ) ≤ (2 * C' * (2 * C_V * Real.sqrt d_V +
              1) ^ d_V + 1) * Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧ (L_2 : ℝ) ≤ C_L2 *
              ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
              Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * (2 * C_V * Real.sqrt d_V + 1) ^
              d_V) ^ ((n_c : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧ InReluClass
              (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧ (∀ ℓ, InLinearCombReluClass (H ^ n_c)
              (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 (bHat ℓ)) ∧
            (∀ u ∈ U, supCubeDist d_V γ_V (G u) (fun x ↦ ∑ k : Fin (H ^ n_c),
              b k (sampleAtCenters c u) * τHat k x) ≤ ε ∧ ∀ x ∈ hypercube d_V γ_V, |G u x -
                ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c u) * τHat k x| ≤ ε) ∧
            sSup (Set.range fun p : U × hypercube d_V γ_V ↦ |G p.1.1 p.2.1 - ∑ k : Fin (H ^ n_c),
              b k (sampleAtCenters c p.1.1) * τHat k p.2.1|) ≤ ε ∧
            (∀ u ∈ U, supCubeDist d_V γ_V (G u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V),
              bHat ℓ (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧ ∀ x ∈ hypercube d_V γ_V, |G u x -
                ∑ ℓ : Fin (N ^ d_V), bHat ℓ (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
            sSup (Set.range fun p : U × hypercube d_V γ_V ↦ |G p.1.1 p.2.1 - ∑ ℓ : Fin (N ^ d_V),
              bHat ℓ (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ≤ ε := by
  obtain ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCδ, hC', hCL1, hCK1, hCκ1,
    hCL2, hCK2, hCκ2, hmain⟩ := exists_single_operator_scaling_approx hd_V hγ_U hγ_V hβ_U
    hL_U hL_V hL_G hr hU hV hGV hG_lip
  refine ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCδ, hC', hCL1, hCK1, hCκ1,
    hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, hL1, hK1, hκ1, hτc, _, _, hH, hL2, hK2,
    hκ2, hbc, _, _, _, happr, hsup⟩ := hmain hε hε_half c hc_mem hc_cov
  exact ⟨L_1, K_1, κ_1, τ, altTrunk G u_k (uniformGridPoint d_V γ_V _) τ, L_2, K_2, κ_2, b,
    altBranch G u_k (uniformGridPoint d_V γ_V _) b, hN, hL1, hK1, hκ1, hτc,
    fun k ↦ altTrunk_mem_inLinearCombReluClass hτc k, hH, hL2, hK2, hκ2, hbc,
    fun ℓ ↦ altBranch_mem_inLinearCombReluClass hbc ℓ, by simpa only [sum_mul_altTrunk_eq] using
      happr, by simpa only [sum_mul_altTrunk_eq] using hsup,
    by simpa only [sum_altBranch_mul_eq] using happr,
    by simpa only [sum_altBranch_mul_eq] using hsup⟩

/-- Uniform alternative single-sum approximation across an indexed operator family with distinct
domains `U^{(j)}` and distinct ranges `V^{(j)}` (`Remark 3.11`, Case I). -/
theorem exists_uniform_operator_alt_approx_distinct {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V L_G r : J → ℝ}
    (hγ_U : ∀ j, 0 < γ_U j) (hγ_V : ∀ j, 0 < γ_V j) (hβ_U : ∀ j, 0 < β_U j)
    (hL_U : ∀ j, 0 < L_U j) (hL_V : ∀ j, 0 < L_V j)
    (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    {U : J → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ j, IsLipschitzBoundedSet d_U (γ_U j) (L_U j) (β_U j) (U j))
    {V : J → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : ∀ j, IsLipschitzBoundedSet d_V (γ_V j) (L_V j) (β_V j) (V j))
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U (γ_U j) (β_U j), G j u ∈ V j)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U (γ_U j) (β_U j),
      ∀ u₂ ∈ BoundedCubeBall d_U (γ_U j) (β_U j),
        supCubeDist d_V (γ_V j) (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U (γ_U j) (r j) u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : J → ℝ,
      (∀ j, 0 < C_V j ∧ 0 < C_δ j ∧ 0 < C' j ∧ 0 < C_L1 j ∧ 0 < C_K1 j ∧ 0 < C_κ1 j ∧
        0 < C_L2 j ∧ 0 < C_K2 j ∧ 0 < C_κ2 j) ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N : J → ℕ := fun j ↦ max 2 ⌈2 * C_V j * Real.sqrt d_V / ε⌉₊
        let δ : J → ℝ := fun j ↦ C_δ j * ε ^ (d_V + 1)
        ∀ {n_c : J → ℕ} (c : ∀ j, Fin (n_c j) → EuclideanSpace ℝ (Fin d_U)),
          (∀ j m, c j m ∈ hypercube d_U (γ_U j)) →
          (∀ j, ∀ x ∈ hypercube d_U (γ_U j), ∃ m : Fin (n_c j), x ∈ Metric.ball (c j m) (δ j)) →
          let H : J → ℕ := fun j ↦ max 2 ⌈2 * C' j * Real.sqrt (n_c j) * (N j : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : J → ℕ) (κ_1 : J → ℝ)
            (τ : ∀ j, Fin (N j ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (τHat : ∀ j, Fin (H j ^ n_c j) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (L_2 K_2 : J → ℕ) (κ_2 : J → ℝ)
            (b : ∀ j, Fin (H j ^ n_c j) → EuclideanSpace ℝ (Fin (n_c j)) → ℝ)
            (bHat : ∀ j, Fin (N j ^ d_V) → EuclideanSpace ℝ (Fin (n_c j)) → ℝ),
            (∀ j, (N j : ℝ) ≤ (2 * C_V j * Real.sqrt d_V + 1) * ε⁻¹) ∧ (∀ j, (L_1 j : ℝ) ≤
              C_L1 j * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧
            (∀ j, (K_1 j : ℝ) ≤ C_K1 j * ((d_V : ℝ) ^ 2 * Real.log d_V +
              (d_V : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧ (∀ j, κ_1 j ≤ C_κ1 j * (d_V : ℝ) ^
              ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1)) ∧ (∀ j, InReluClass (hypercube d_V
              (γ_V j)) (L_1 j) (2 * d_V) (K_1 j) (κ_1 j) 1 (τ j)) ∧ (∀ j k, InLinearCombReluClass
              (N j ^ d_V) (hypercube d_V (γ_V j)) (L_1 j) (2 * d_V) (K_1 j) (κ_1 j) 1 (τHat j k)) ∧
            (∀ j, (H j : ℝ) ≤ (2 * C' j * (2 * C_V j * Real.sqrt d_V + 1) ^ d_V + 1) *
              Real.sqrt (n_c j) * ε ^ (-(d_V : ℝ) - 1)) ∧ (∀ j, (L_2 j : ℝ) ≤ C_L2 j *
              ((n_c j : ℝ) ^ 2 * Real.log (n_c j) + (n_c j : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
                Real.log (ε⁻¹) + (n_c j : ℝ) ^ 2 * Real.log (2 * (2 * C_V j * Real.sqrt d_V +
                  1) ^ d_V))) ∧ (∀ j, (K_2 j : ℝ) ≤ C_K2 j * ((n_c j : ℝ) ^ 2 * Real.log (n_c j) +
              (n_c j : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) + (n_c j : ℝ) ^ 2 *
                Real.log (2 * (2 * C_V j * Real.sqrt d_V + 1) ^ d_V))) ∧ (∀ j, κ_2 j ≤ C_κ2 j *
              (n_c j : ℝ) ^ ((n_c j : ℝ) / 2 + 1) * (2 * (2 * C_V j * Real.sqrt d_V + 1) ^ d_V) ^
                ((n_c j : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c j : ℝ) + 1))) ∧ (∀ j, InReluClass
              (hypercube (n_c j) (β_U j)) (L_2 j) (2 * n_c j) (K_2 j) (κ_2 j) 1 (b j)) ∧
            (∀ j ℓ, InLinearCombReluClass (H j ^ n_c j) (hypercube (n_c j) (β_U j)) (L_2 j)
              (2 * n_c j) (K_2 j) (κ_2 j) 1 (bHat j ℓ)) ∧
            (∀ j, ∀ u ∈ U j, supCubeDist d_V (γ_V j) (G j u) (fun x ↦ ∑ k : Fin (H j ^ n_c j),
              b j k (sampleAtCenters (c j) u) * τHat j k x) ≤ ε ∧ ∀ x ∈ hypercube d_V (γ_V j),
              |G j u x - ∑ k : Fin (H j ^ n_c j), b j k (sampleAtCenters (c j) u) * τHat j k x| ≤
                ε) ∧ sSup (Set.range fun p : (j : J) × U j × hypercube d_V (γ_V j) ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ k : Fin (H p.1 ^ n_c p.1),
                b p.1 k (sampleAtCenters (c p.1) p.2.1.1) * τHat p.1 k p.2.2.1|) ≤ ε ∧
            (∀ j, ∀ u ∈ U j, supCubeDist d_V (γ_V j) (G j u) (fun x ↦ ∑ ℓ : Fin (N j ^ d_V),
              bHat j ℓ (sampleAtCenters (c j) u) * τ j ℓ x) ≤ ε ∧ ∀ x ∈ hypercube d_V (γ_V j),
              |G j u x - ∑ ℓ : Fin (N j ^ d_V), bHat j ℓ (sampleAtCenters (c j) u) * τ j ℓ x| ≤
                ε) ∧ sSup (Set.range fun p : (j : J) × U j × hypercube d_V (γ_V j) ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ ℓ : Fin (N p.1 ^ d_V),
                bHat p.1 ℓ (sampleAtCenters (c p.1) p.2.1.1) * τ p.1 ℓ p.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hpos, hmain⟩ :=
    exists_uniform_operator_approx_distinct hd_V hγ_U hγ_V hβ_U hL_U hL_V hL_G hr
      hU hV hGV hG_lip
  refine ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hpos, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, hL1, hK1, hκ1, hτc, _, _, hH, hL2, hK2,
    hκ2, hbc, _, _, _, happr, hsup⟩ := hmain hε hε_half c hc_mem hc_cov
  refine ⟨L_1, K_1, κ_1, τ, fun j ↦ altTrunk (G j) (u_k j) (uniformGridPoint d_V (γ_V j) _) (τ j),
    L_2, K_2, κ_2, b, fun j ↦ altBranch (G j) (u_k j) (uniformGridPoint d_V (γ_V j) _) (b j),
    hN, hL1, hK1, hκ1, hτc, fun j k ↦ altTrunk_mem_inLinearCombReluClass (hτc j) k, hH, hL2, hK2,
    hκ2, hbc, fun j ℓ ↦ altBranch_mem_inLinearCombReluClass (hbc j) ℓ, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_mul_altTrunk_eq] using happr
  · simpa only [sum_mul_altTrunk_eq] using hsup
  · simpa only [sum_altBranch_mul_eq] using happr
  · simpa only [sum_altBranch_mul_eq] using hsup

/-- Uniform alternative single-sum approximation across an indexed operator family sharing a common
input domain `U` with distinct output ranges `V^{(j)}` (`Remark 3.11`, Case II), preserving
`j`-independence of `c`, `H`, and `b_k` in the trunk-absorbed representation. -/
theorem exists_uniform_operator_alt_approx_same_domain {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U β_U L_U γ_V_sup L_V_sup L_f_sup : ℝ}
    (hγ_U : 0 < γ_U) (hβ_U : 0 < β_U) (hL_U : 0 < L_U) (hγ_V_sup : 0 < γ_V_sup)
    (hL_V_sup : 0 < L_V_sup) (hLf_sup : 0 < L_f_sup) {γ_V β_V L_V L_G r : J → ℝ}
    (hγ_V : ∀ j, 0 < γ_V j) (hL_V : ∀ j, 0 < L_V j)
    (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j) (hγ_V_bdd : ∀ j, γ_V j ≤ γ_V_sup)
    (hL_V_bdd : ∀ j, L_V j ≤ L_V_sup)
    (hLf_bdd : ∀ j, L_G j * ((2 * γ_U) ^ d_U) ^ (1 / r j) ≤ L_f_sup)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : J → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : ∀ j, IsLipschitzBoundedSet d_V (γ_V j) (L_V j) (β_V j) (V j))
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G j u ∈ V j)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V (γ_V j) (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U γ_U (r j) u₁ u₂) :
    ∃ (C_V : J → ℝ) (C_V_sup C_δ C' C_L1 C_K1 : ℝ) (C_κ1 : J → ℝ) (C_L2 C_K2 C_κ2 : ℝ),
      (∀ j, 0 < C_V j ∧ C_V j ≤ C_V_sup ∧ 0 < C_κ1 j) ∧
      0 < C_V_sup ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let N : J → ℕ := fun j ↦ max 2 ⌈2 * C_V j * Real.sqrt d_V / ε⌉₊
        let N_sup := max 2 ⌈2 * C_V_sup * Real.sqrt d_V / ε⌉₊; let δ := C_δ * ε ^ (d_V + 1)
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N_sup : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : J → ℕ) (κ_1 : J → ℝ)
            (τ : ∀ j, Fin (N j ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (τHat : J → Fin (H ^ n_c) → EuclideanSpace ℝ (Fin d_V) → ℝ) (L_2 K_2 : ℕ) (κ_2 : ℝ)
            (b : Fin (H ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ)
            (bHat : ∀ j, Fin (N j ^ d_V) → EuclideanSpace ℝ (Fin n_c) → ℝ),
            (∀ j, N j ≤ N_sup) ∧ (N_sup : ℝ) ≤ (2 * C_V_sup * Real.sqrt d_V + 1) * ε⁻¹ ∧
            (∀ j, (L_1 j : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
              (d_V : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧ (∀ j, (K_1 j : ℝ) ≤ C_K1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧
            (∀ j, κ_1 j ≤ C_κ1 j * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1)) ∧
            (∀ j, InReluClass (hypercube d_V (γ_V j)) (L_1 j) (2 * d_V) (K_1 j) (κ_1 j) 1 (τ j)) ∧
            (∀ j k, InLinearCombReluClass (N j ^ d_V) (hypercube d_V (γ_V j)) (L_1 j) (2 * d_V)
              (K_1 j) (κ_1 j) 1 (τHat j k)) ∧ (H : ℝ) ≤ (2 * C' * (2 * C_V_sup * Real.sqrt d_V +
              1) ^ d_V + 1) * Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧ (L_2 : ℝ) ≤ C_L2 *
              ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
              Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^
                d_V)) ∧ κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * (2 * C_V_sup *
              Real.sqrt d_V + 1) ^ d_V) ^ ((n_c : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) *
                ((n_c : ℝ) + 1)) ∧ InReluClass (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧
            (∀ j ℓ, InLinearCombReluClass (H ^ n_c) (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1
              (bHat j ℓ)) ∧
            (∀ j, ∀ u ∈ U, supCubeDist d_V (γ_V j) (G j u) (fun x ↦ ∑ k : Fin (H ^ n_c),
              b k (sampleAtCenters c u) * τHat j k x) ≤ ε ∧ ∀ x ∈ hypercube d_V (γ_V j),
              |G j u x - ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c u) * τHat j k x| ≤ ε) ∧
            sSup (Set.range fun p : (j : J) × U × hypercube d_V (γ_V j) ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ k : Fin (H ^ n_c),
                b k (sampleAtCenters c p.2.1.1) * τHat p.1 k p.2.2.1|) ≤ ε ∧
            (∀ j, ∀ u ∈ U, supCubeDist d_V (γ_V j) (G j u) (fun x ↦ ∑ ℓ : Fin (N j ^ d_V),
              bHat j ℓ (sampleAtCenters c u) * τ j ℓ x) ≤ ε ∧ ∀ x ∈ hypercube d_V (γ_V j),
              |G j u x - ∑ ℓ : Fin (N j ^ d_V), bHat j ℓ (sampleAtCenters c u) * τ j ℓ x| ≤ ε) ∧
            sSup (Set.range fun p : (j : J) × U × hypercube d_V (γ_V j) ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ ℓ : Fin (N p.1 ^ d_V),
                bHat p.1 ℓ (sampleAtCenters c p.2.1.1) * τ p.1 ℓ p.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_V_sup, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCVs, hCδ, hC', hCL1,
    hCK1, hCL2, hCK2, hCκ2, hmain⟩ := exists_uniform_operator_approx_same_domain hd_V hγ_U
    hβ_U hL_U hγ_V_sup hL_V_sup hLf_sup hγ_V hL_V hL_G hr hγ_V_bdd hL_V_bdd hLf_bdd hU hV hGV
    hG_lip
  refine ⟨C_V, C_V_sup, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCVs, hCδ, hC', hCL1,
    hCK1, hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half N N_sup δ n_c c hc_mem hc_cov H
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, hNs, hL1, hK1, hκ1, hτc, _, _, hH, hL2,
    hK2, hκ2, hbc, _, _, _, happr, hsup⟩ := hmain hε hε_half c hc_mem hc_cov
  refine ⟨L_1, K_1, κ_1, τ, fun j ↦ altTrunk (G j) u_k (uniformGridPoint d_V (γ_V j) _) (τ j),
    L_2, K_2, κ_2, b, fun j ↦ altBranch (G j) u_k (uniformGridPoint d_V (γ_V j) _) b,
    hN, hNs, hL1, hK1, hκ1, hτc, fun j k ↦ altTrunk_mem_inLinearCombReluClass (hτc j) k,
    hH, hL2, hK2, hκ2, hbc, fun j ℓ ↦ altBranch_mem_inLinearCombReluClass hbc ℓ, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_mul_altTrunk_eq] using happr
  · simpa only [sum_mul_altTrunk_eq] using hsup
  · simpa only [sum_altBranch_mul_eq] using happr
  · simpa only [sum_altBranch_mul_eq] using hsup

/-- Uniform alternative single-sum approximation across an indexed operator family with distinct
input domains `U^{(j)}` sharing a common output range `V` (`Remark 3.11`, Case III), preserving
`j`-independence of `N` and `τ_ℓ` in the branch-absorbed representation. -/
theorem exists_uniform_operator_alt_approx_same_range {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_V β_V L_V : ℝ}
    (hγ_V : 0 < γ_V) (hL_V : 0 < L_V)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {γ_U β_U L_U L_G r : J → ℝ} (hγ_U : ∀ j, 0 < γ_U j) (hβ_U : ∀ j, 0 < β_U j)
    (hL_U : ∀ j, 0 < L_U j) (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    {U : J → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ j, IsLipschitzBoundedSet d_U (γ_U j) (L_U j) (β_U j) (U j))
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U (γ_U j) (β_U j), G j u ∈ V)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U (γ_U j) (β_U j),
      ∀ u₂ ∈ BoundedCubeBall d_U (γ_U j) (β_U j),
        supCubeDist d_V γ_V (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U (γ_U j) (r j) u₁ u₂) :
    ∃ (C_V : ℝ) (C_δ C' : J → ℝ) (C_L1 C_K1 C_κ1 : ℝ) (C_L2 C_K2 C_κ2 : J → ℝ),
      0 < C_V ∧ 0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧
      (∀ j, 0 < C_δ j ∧ 0 < C' j ∧ 0 < C_L2 j ∧ 0 < C_K2 j ∧ 0 < C_κ2 j) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊
        let δ : J → ℝ := fun j ↦ C_δ j * ε ^ (d_V + 1)
        ∀ {n_c : J → ℕ} (c : ∀ j, Fin (n_c j) → EuclideanSpace ℝ (Fin d_U)),
          (∀ j m, c j m ∈ hypercube d_U (γ_U j)) →
          (∀ j, ∀ x ∈ hypercube d_U (γ_U j), ∃ m : Fin (n_c j), x ∈ Metric.ball (c j m) (δ j)) →
          let H : J → ℕ := fun j ↦ max 2 ⌈2 * C' j * Real.sqrt (n_c j) * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (τHat : ∀ j, Fin (H j ^ n_c j) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (L_2 K_2 : J → ℕ) (κ_2 : J → ℝ)
            (b : ∀ j, Fin (H j ^ n_c j) → EuclideanSpace ℝ (Fin (n_c j)) → ℝ)
            (bHat : ∀ j, Fin (N ^ d_V) → EuclideanSpace ℝ (Fin (n_c j)) → ℝ),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧ (L_1 : ℝ) ≤ C_L1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K_1 : ℝ) ≤ C_K1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ κ_1 ≤ C_κ1 *
              (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass
              (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧ (∀ j k, InLinearCombReluClass
              (N ^ d_V) (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 (τHat j k)) ∧ (∀ j, (H j : ℝ) ≤
              (2 * C' j * (2 * C_V * Real.sqrt d_V + 1) ^ d_V + 1) * Real.sqrt (n_c j) *
                ε ^ (-(d_V : ℝ) - 1)) ∧ (∀ j, (L_2 j : ℝ) ≤ C_L2 j * ((n_c j : ℝ) ^ 2 *
              Real.log (n_c j) + (n_c j : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c j : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V))) ∧
            (∀ j, (K_2 j : ℝ) ≤ C_K2 j * ((n_c j : ℝ) ^ 2 * Real.log (n_c j) + (n_c j : ℝ) ^ 2 *
              ((d_V : ℝ) + 1) * Real.log (ε⁻¹) + (n_c j : ℝ) ^ 2 * Real.log (2 * (2 * C_V *
                Real.sqrt d_V + 1) ^ d_V))) ∧ (∀ j, κ_2 j ≤ C_κ2 j * (n_c j : ℝ) ^
              ((n_c j : ℝ) / 2 + 1) * (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V) ^
                ((n_c j : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c j : ℝ) + 1))) ∧ (∀ j, InReluClass
              (hypercube (n_c j) (β_U j)) (L_2 j) (2 * n_c j) (K_2 j) (κ_2 j) 1 (b j)) ∧
            (∀ j ℓ, InLinearCombReluClass (H j ^ n_c j) (hypercube (n_c j) (β_U j)) (L_2 j)
              (2 * n_c j) (K_2 j) (κ_2 j) 1 (bHat j ℓ)) ∧
            (∀ j, ∀ u ∈ U j, supCubeDist d_V γ_V (G j u) (fun x ↦ ∑ k : Fin (H j ^ n_c j),
              b j k (sampleAtCenters (c j) u) * τHat j k x) ≤ ε ∧ ∀ x ∈ hypercube d_V γ_V,
              |G j u x - ∑ k : Fin (H j ^ n_c j), b j k (sampleAtCenters (c j) u) * τHat j k x| ≤
                ε) ∧ sSup (Set.range fun p : (j : J) × U j × hypercube d_V γ_V ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ k : Fin (H p.1 ^ n_c p.1),
                b p.1 k (sampleAtCenters (c p.1) p.2.1.1) * τHat p.1 k p.2.2.1|) ≤ ε ∧
            (∀ j, ∀ u ∈ U j, supCubeDist d_V γ_V (G j u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V),
              bHat j ℓ (sampleAtCenters (c j) u) * τ ℓ x) ≤ ε ∧ ∀ x ∈ hypercube d_V γ_V,
              |G j u x - ∑ ℓ : Fin (N ^ d_V), bHat j ℓ (sampleAtCenters (c j) u) * τ ℓ x| ≤ ε) ∧
            sSup (Set.range fun p : (j : J) × U j × hypercube d_V γ_V ↦
              |G p.1 p.2.1.1 p.2.2.1 - ∑ ℓ : Fin (N ^ d_V),
                bHat p.1 ℓ (sampleAtCenters (c p.1) p.2.1.1) * τ ℓ p.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCL1, hCK1, hCκ1, hpos, hmain⟩ :=
    exists_uniform_operator_approx_same_range hd_V hγ_V hL_V hV hγ_U hβ_U hL_U hL_G hr
      hU hGV hG_lip
  refine ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCL1, hCK1, hCκ1, hpos, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, hL1, hK1, hκ1, hτc, _, _, hH, hL2, hK2,
    hκ2, hbc, _, _, _, happr, hsup⟩ := hmain hε hε_half c hc_mem hc_cov
  refine ⟨L_1, K_1, κ_1, τ, fun j ↦ altTrunk (G j) (u_k j) (uniformGridPoint d_V γ_V _) τ,
    L_2, K_2, κ_2, b, fun j ↦ altBranch (G j) (u_k j) (uniformGridPoint d_V γ_V _) (b j),
    hN, hL1, hK1, hκ1, hτc, fun j k ↦ altTrunk_mem_inLinearCombReluClass hτc k, hH, hL2, hK2,
    hκ2, hbc, fun j ℓ ↦ altBranch_mem_inLinearCombReluClass (hbc j) ℓ, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_mul_altTrunk_eq] using happr
  · simpa only [sum_mul_altTrunk_eq] using hsup
  · simpa only [sum_altBranch_mul_eq] using happr
  · simpa only [sum_altBranch_mul_eq] using hsup

/-- Uniform alternative single-sum approximation across an indexed operator family sharing a common
domain `U` and a common range `V` (`Remark 3.11`, Case IV), preserving `j`-independence of `c`, `N`,
`H`, `τ_ℓ`, and `b_k`. -/
theorem exists_uniform_operator_alt_approx_same_domain_same_range {J : Type*} {d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V) {γ_U γ_V β_U β_V L_U L_V L_f_sup : ℝ}
    (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hLf_sup : 0 < L_f_sup) {L_G r : J → ℝ}
    (hL_G : ∀ j, 0 < L_G j) (hr : ∀ j, 1 ≤ r j)
    (hLf_bdd : ∀ j, L_G j * ((2 * γ_U) ^ d_U) ^ (1 / r j) ≤ L_f_sup)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ j, ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G j u ∈ V)
    (hG_lip : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G j u₁) (G j u₂) ≤ L_G j * lpCubeDist d_U γ_U (r j) u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : ℝ, 0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧
      0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧ 0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊; let δ := C_δ * ε ^ (d_V + 1)
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (τHat : J → Fin (H ^ n_c) → EuclideanSpace ℝ (Fin d_V) → ℝ) (L_2 K_2 : ℕ) (κ_2 : ℝ)
            (b : Fin (H ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ)
            (bHat : J → Fin (N ^ d_V) → EuclideanSpace ℝ (Fin n_c) → ℝ),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧ (L_1 : ℝ) ≤ C_L1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ (K_1 : ℝ) ≤ C_K1 *
              ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧ κ_1 ≤ C_κ1 *
              (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧ InReluClass
              (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧ (∀ j k, InLinearCombReluClass
              (N ^ d_V) (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 (τHat j k)) ∧ (H : ℝ) ≤
              (2 * C' * (2 * C_V * Real.sqrt d_V + 1) ^ d_V + 1) * Real.sqrt n_c *
                ε ^ (-(d_V : ℝ) - 1) ∧ (L_2 : ℝ) ≤ C_L2 * ((n_c : ℝ) ^ 2 * Real.log n_c +
              (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) + (n_c : ℝ) ^ 2 *
                Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧ (K_2 : ℝ) ≤ C_K2 *
              ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * (2 * (2 * C_V * Real.sqrt d_V + 1) ^
              d_V) ^ ((n_c : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧ InReluClass
              (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧ (∀ j ℓ, InLinearCombReluClass
              (H ^ n_c) (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 (bHat j ℓ)) ∧
            (∀ j : J, ∀ u ∈ U, supCubeDist d_V γ_V (G j u) (fun x ↦ ∑ k : Fin (H ^ n_c),
              b k (sampleAtCenters c u) * τHat j k x) ≤ ε ∧ ∀ x ∈ hypercube d_V γ_V,
              |G j u x - ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c u) * τHat j k x| ≤ ε) ∧
            sSup (Set.range fun p : (J × U × hypercube d_V γ_V) ↦ |G p.1 p.2.1.1 p.2.2.1 -
              ∑ k : Fin (H ^ n_c), b k (sampleAtCenters c p.2.1.1) * τHat p.1 k p.2.2.1|) ≤ ε ∧
            (∀ j : J, ∀ u ∈ U, supCubeDist d_V γ_V (G j u) (fun x ↦ ∑ ℓ : Fin (N ^ d_V),
              bHat j ℓ (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧ ∀ x ∈ hypercube d_V γ_V,
              |G j u x - ∑ ℓ : Fin (N ^ d_V), bHat j ℓ (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
            sSup (Set.range fun p : J × U × hypercube d_V γ_V ↦ |G p.1 p.2.1.1 p.2.2.1 -
              ∑ ℓ : Fin (N ^ d_V), bHat p.1 ℓ (sampleAtCenters c p.2.1.1) * τ ℓ p.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCδ, hC', hCL1, hCK1, hCκ1,
    hCL2, hCK2, hCκ2, hmain⟩ := exists_uniform_operator_approx_same_domain_same_range hd_V
    hγ_U hγ_V hβ_U hL_U hL_V hLf_sup hL_G hr hLf_bdd hU hV hGV hG_lip
  refine ⟨C_V, C_δ, C', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, hCV, hCδ, hC', hCL1, hCK1, hCκ1,
    hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, hN, hL1, hK1, hκ1, hτc, _, _, hH, hL2, hK2,
    hκ2, hbc, _, _, _, happr, hsup⟩ := hmain hε hε_half c hc_mem hc_cov
  refine ⟨L_1, K_1, κ_1, τ, fun j ↦ altTrunk (G j) u_k (uniformGridPoint d_V γ_V _) τ,
    L_2, K_2, κ_2, b, fun j ↦ altBranch (G j) u_k (uniformGridPoint d_V γ_V _) b,
    hN, hL1, hK1, hκ1, hτc, fun j k ↦ altTrunk_mem_inLinearCombReluClass hτc k, hH, hL2, hK2,
    hκ2, hbc, fun j ℓ ↦ altBranch_mem_inLinearCombReluClass hbc ℓ, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_mul_altTrunk_eq] using happr
  · simpa only [sum_mul_altTrunk_eq] using hsup
  · simpa only [sum_altBranch_mul_eq] using happr
  · simpa only [sum_altBranch_mul_eq] using hsup

end Papers.arxiv_2510_25379
