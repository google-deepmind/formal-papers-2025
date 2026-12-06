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

public import Papers.arxiv_2510_25379.FunctionalScaling
public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Single-Operator Scaling Laws (Theorem 3.8)

Formalizes `Theorem 3.8` (`exists_single_operator_scaling_approx`) along with the shared
Lambert-$W$ and composition-scaling helpers used across single-operator and multi-operator scaling
analyses, from Adrien Weihs, Jingmin Sun, Zecheng Zhang, and Hayden Schaeffer, *"A Deep Learning
Framework for Multi-Operator Learning: Architectures and Approximation Theory"*
(`arXiv:2510.25379v1`), under standard Lean axioms. See `SingleOperatorUniform.lean` for
`Remarks 3.9–3.11` and `SingleOperatorBudget.lean` for `Remarks 3.13–3.15`.

## Source correspondence (`arXiv:2510.25379v1`)

From `A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex`:
- Theorem 3.8 `\label{thm:back:operatorApproximation}` (L803–837):
  `exists_single_operator_scaling_approx`.
-/

public section

namespace Papers.arxiv_2510_25379

open Asymptotics Filter NeuralNetwork Set
open scoped Asymptotics Topology

/-! ### Private Scaling, Error-Combination, and Lambert-W Helpers -/

private lemma log_half_inv_le {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    Real.log ((ε / 2)⁻¹) ≤ 2 * Real.log (ε⁻¹) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (ε⁻¹) := Real.log_le_log (by norm_num) hinv2
  rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
  linarith

private lemma scaled_log_sum_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    (d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹) ≤
      2 * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) ^ 2 * Real.log d := mul_nonneg (sq_nonneg _) (Real.log_nonneg hd1)
  have h2 := mul_le_mul_of_nonneg_left (log_half_inv_le hε hε_half) (sq_nonneg (d : ℝ))
  linarith

private lemma ceil_max_le {k : ℕ} (hk2 : k ≤ 2) {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((max k ⌈A / ε⌉₊ : ℕ) : ℝ) ≤ (A + 1) * ε⁻¹ := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hceil : (⌈A / ε⌉₊ : ℝ) ≤ A * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / ε)).le
  push_cast
  refine max_le (le_trans hk_le2 (by nlinarith only [hA, hinv2])) ?_
  linarith only [hceil, hinv2]

private lemma rpow_neg_add_one {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma eps_div_two_pow_pos {ε : ℝ} (hε : 0 < ε) {M k : ℕ} (hM : 1 ≤ M) :
    0 < ε / (2 * (M : ℝ) ^ k) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  positivity

private lemma eps_div_two_pow_le_half {ε : ℝ} (hε_half : ε ≤ 1 / 2) {M k : ℕ} (hM : 1 ≤ M) :
    ε / (2 * (M : ℝ) ^ k) ≤ 1 / 2 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ k := one_le_pow₀ hM1
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma log_mul_rpow_inv_le {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (a : ℝ) :
    Real.log (C * (ε⁻¹) ^ a) ≤ Real.log C + a * Real.log (ε⁻¹) := by
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (inv_pos.mpr hε) a).ne',
    Real.log_rpow (inv_pos.mpr hε)]

private lemma inv_eps_pow_le_const_mul {M ε : ℝ} (hε : 0 < ε) {d N : ℕ}
    (hN : (N : ℝ) ≤ M * ε⁻¹) :
    2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * M ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by
  have hpow : (N : ℝ) ^ d ≤ (M * ε⁻¹) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hN d
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  have heps_eq : (ε⁻¹) ^ d * ε⁻¹ = (ε⁻¹) ^ ((d : ℝ) + 1) := by
    rw [← Real.rpow_natCast (ε⁻¹) d, Real.rpow_add hinv_pos (d : ℝ) 1, Real.rpow_one]
  calc 2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * (M * ε⁻¹) ^ d * ε⁻¹ := by gcongr
    _ = 2 * M ^ d * ((ε⁻¹) ^ d * ε⁻¹) := by rw [mul_pow]; ring
    _ = 2 * M ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by rw [heps_eq]

private lemma nonempty_cover_pos {d n_c : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ)
    {c : Fin n_c → EuclideanSpace ℝ (Fin d)}
    (hcov : ∀ x ∈ hypercube d γ, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) : 1 ≤ n_c := by
  obtain ⟨x₀, hx₀⟩ := nonempty_hypercube d hγ
  obtain ⟨m₀, _⟩ := hcov x₀ hx₀
  exact Fin.pos m₀

private lemma eval_lip_on_ball {d_U d_V : ℕ} {γ_U γ_V β_U β_V L_V L_G r : ℝ}
    (hγ_U : 0 < γ_U) (hL_G : 0 < L_G) (hr : 1 ≤ r)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂)
    {x : EuclideanSpace ℝ (Fin d_V)} (hx : x ∈ hypercube d_V γ_V) :
    ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      |G u₁ x - G u₂ x| ≤ (L_G * ((2 * γ_U) ^ d_U) ^ (1 / r)) * supCubeDist d_U γ_U u₁ u₂ := by
  intro u₁ hu₁ u₂ hu₂
  have hbdd : ∀ y ∈ hypercube d_V γ_V, |G u₁ y - G u₂ y| ≤ 2 * β_V := fun y hy ↦ by
    linarith [abs_sub (G u₁ y) (G u₂ y),
      (isLipschitzBoundedSet_iff.mp hV).2 (G u₁) (hGV u₁ hu₁) y hy,
      (isLipschitzBoundedSet_iff.mp hV).2 (G u₂) (hGV u₂ hu₂) y hy]
  calc |G u₁ x - G u₂ x| ≤ supCubeDist d_V γ_V (G u₁) (G u₂) := le_supCubeDist hbdd hx
    _ ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂ := hG_lip u₁ hu₁ u₂ hu₂
    _ ≤ L_G * (((2 * γ_U) ^ d_U) ^ (1 / r) * supCubeDist d_U γ_U u₁ u₂) :=
        mul_le_mul_of_nonneg_left (lpCubeDist_le_meas_mul_supCubeDist hγ_U.le hr hu₁ hu₂) hL_G.le
    _ = _ := by ring

private lemma double_sum_op_error_first_func {d_U d_V n_c M P : ℕ} {γ_V ε : ℝ}
    (hM : 1 ≤ M)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {v : Fin M → EuclideanSpace ℝ (Fin d_V)}
    {τ : Fin M → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {b : Fin P → (EuclideanSpace ℝ (Fin n_c) → ℝ)}
    {u_k : Fin P → (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    {z : EuclideanSpace ℝ (Fin n_c)} {u : EuclideanSpace ℝ (Fin d_U) → ℝ}
    (h1 : ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x| ≤ ε / 2)
    (hτ : ∀ ℓ, ∀ x ∈ hypercube d_V γ_V, |τ ℓ x| ≤ 1)
    (h2 : ∀ ℓ : Fin M, |G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z| ≤ ε / (2 * (M : ℝ))) :
    ∀ x ∈ hypercube d_V γ_V,
      |G u x - ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x| ≤ ε := by
  intro x hx
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsplit : ∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x -
      ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x =
      ∑ ℓ : Fin M, (G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z) * τ ℓ x := by
    simp_rw [← Finset.sum_mul, ← Finset.sum_sub_distrib, sub_mul]
  have hsum_le : |∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x -
      ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x| ≤ ε / 2 := by
    rw [hsplit]
    calc |∑ ℓ : Fin M, (G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z) * τ ℓ x|
        ≤ ∑ ℓ : Fin M, |(G u (v ℓ) - ∑ k : Fin P, G (u_k k) (v ℓ) * b k z) * τ ℓ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, (ε / (2 * (M : ℝ))) * 1 := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h2 ℓ) (hτ ℓ x hx) (abs_nonneg _) (le_trans (abs_nonneg _) (h2 ℓ))
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; field_simp [hM0]
  linarith [h1 x hx, abs_sub_le (G u x) (∑ ℓ : Fin M, G u (v ℓ) * τ ℓ x)
    (∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x)]

private lemma double_sum_op_error_first_functional {d_U d_V n_c M P : ℕ} {γ_V ε : ℝ}
    (hP : 1 ≤ P)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {v : Fin M → EuclideanSpace ℝ (Fin d_V)}
    {τ : Fin M → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {b : Fin P → (EuclideanSpace ℝ (Fin n_c) → ℝ)}
    {u_k : Fin P → (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    {z : EuclideanSpace ℝ (Fin n_c)} {u : EuclideanSpace ℝ (Fin d_U) → ℝ}
    (h1 : ∀ x ∈ hypercube d_V γ_V, |G u x - ∑ k : Fin P, G (u_k k) x * b k z| ≤ ε / 2)
    (hb : ∀ k, |b k z| ≤ 1)
    (h2 : ∀ k : Fin P, ∀ x ∈ hypercube d_V γ_V,
      |G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x| ≤ ε / (2 * (P : ℝ))) :
    ∀ x ∈ hypercube d_V γ_V,
      |G u x - ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x| ≤ ε := by
  intro x hx
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  have hsplit : ∑ k : Fin P, G (u_k k) x * b k z -
      ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x =
      ∑ k : Fin P, (G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x) * b k z := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hsum_le : |∑ k : Fin P, G (u_k k) x * b k z -
      ∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x| ≤ ε / 2 := by
    rw [hsplit]
    calc |∑ k : Fin P, (G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x) * b k z|
        ≤ ∑ k : Fin P, |(G (u_k k) x - ∑ ℓ : Fin M, G (u_k k) (v ℓ) * τ ℓ x) * b k z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin P, (ε / (2 * (P : ℝ))) * 1 := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h2 k x hx) (hb k) (abs_nonneg _) (le_trans (abs_nonneg _) (h2 k x hx))
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; field_simp [hP0]
  linarith [h1 x hx, abs_sub_le (G u x) (∑ k : Fin P, G (u_k k) x * b k z)
    (∑ ℓ : Fin M, ∑ k : Fin P, G (u_k k) (v ℓ) * b k z * τ ℓ x)]

private lemma small_eps_depth_params (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    ∃ L K : ℕ, 2 * d + 3 ≤ L ∧ K = 16 * d ^ 2 + L ∧
      (L : ℝ) ≤ (6 / Real.log 2) *
        ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
      (K : ℝ) ≤ (22 / Real.log 2) *
        ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set S := (d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hd2_log2 : (d : ℝ) ^ 2 * Real.log 2 ≤ S := by
    have h1 : 0 ≤ (d : ℝ) ^ 2 * Real.log d := mul_nonneg (sq_nonneg _) (Real.log_nonneg hd1)
    have h2 : (d : ℝ) ^ 2 * Real.log 2 ≤ (d : ℝ) ^ 2 * Real.log (ε⁻¹) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hinv2) (sq_nonneg _)
    dsimp only [S]; linarith only [h1, h2]
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (sq_nonneg _) hlog2.le) hd2_log2
  have h1_le_S : 1 ≤ S / Real.log 2 := (le_div_iff₀ hlog2).mpr <|
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith only [hd1]) hlog2.le) hd2_log2
  let L := ⌈(5 / Real.log 2) * S⌉₊
  have hL_ge : 2 * d + 3 ≤ L := by
    exact_mod_cast calc ((2 * d + 3 : ℕ) : ℝ) = 2 * (d : ℝ) + 3 := by push_cast; ring
      _ ≤ 5 * (d : ℝ) ^ 2 := by nlinarith only [hd1]
      _ = (5 / Real.log 2) * ((d : ℝ) ^ 2 * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (5 / Real.log 2) * S :=
        mul_le_mul_of_nonneg_left hd2_log2 (div_nonneg (by norm_num) hlog2.le)
      _ ≤ (L : ℝ) := Nat.le_ceil _
  have hL_le : (L : ℝ) ≤ (6 / Real.log 2) * S := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (5 / Real.log 2) * S)).le
    have heq : (5 / Real.log 2) * S + S / Real.log 2 = (6 / Real.log 2) * S := by ring
    linarith only [hlt, h1_le_S, heq]
  have hd2_le : 16 * (d : ℝ) ^ 2 ≤ (16 / Real.log 2) * S := by
    calc 16 * (d : ℝ) ^ 2 = (16 / Real.log 2) * ((d : ℝ) ^ 2 * Real.log 2) := by
          field_simp [hlog2.ne']
      _ ≤ (16 / Real.log 2) * S :=
        mul_le_mul_of_nonneg_left hd2_log2 (div_nonneg (by norm_num) hlog2.le)
  refine ⟨L, 16 * d ^ 2 + L, hL_ge, rfl, hL_le, ?_⟩
  calc ((16 * d ^ 2 + L : ℕ) : ℝ) = 16 * (d : ℝ) ^ 2 + (L : ℝ) := by push_cast; ring
    _ ≤ (16 / Real.log 2) * S + (6 / Real.log 2) * S := add_le_add hd2_le hL_le
    _ = (22 / Real.log 2) * S := by ring

private lemma explicit_function_scaling_approx {d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_V β_V L_V : ℝ} (hγ_V : 0 < γ_V) (hL_V : 0 < L_V)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let N := max 2 ⌈6 * γ_V * L_V * Real.sqrt d_V / ε⌉₊
    ∃ (L K : ℕ) (κ : ℝ) (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ)),
      (L : ℝ) ≤ (12 / Real.log 2) *
        ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
      (K : ℝ) ≤ (44 / Real.log 2) *
        ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
      κ ≤ (6 * γ_V * L_V + 1) * max 1 (1 / (2 * γ_V)) *
        (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧
      InReluClass (hypercube d_V γ_V) L (2 * d_V) K κ 1 τ ∧
      (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧
      (∀ x ∈ hypercube d_V γ_V, (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧
      ∀ v ∈ V, ∀ x ∈ hypercube d_V γ_V,
        |v x - ∑ ℓ : Fin (N ^ d_V), v (uniformGridPoint d_V γ_V N ℓ) * τ ℓ x| ≤ ε / 2 := by
  intro N
  set ε' := ε / 2
  have hε' : 0 < ε' := half_pos hε
  obtain ⟨L, K, hL_ge, hK_eq, hL_le', hK_le'⟩ :=
    small_eps_depth_params d_V hd_V hε' (by dsimp [ε']; linarith)
  have hS_le := scaled_log_sum_le hd_V hε hε_half
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_le : (L : ℝ) ≤ (12 / Real.log 2) *
      ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) :=
    calc (L : ℝ) ≤ (6 / Real.log 2) * _ := hL_le'
      _ ≤ (6 / Real.log 2) * (2 * _) := by gcongr
      _ = _ := by ring
  have hK_le : (K : ℝ) ≤ (44 / Real.log 2) *
      ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) :=
    calc (K : ℝ) ≤ (22 / Real.log 2) * _ := hK_le'
      _ ≤ (22 / Real.log 2) * (2 * _) := by gcongr
      _ = _ := by ring
  obtain ⟨τ, hclass, hτbdd, hτsum, happr⟩ :=
    exists_relu_lipschitz_grid_approx hd_V hγ_V hL_V hε' L hL_ge
  let N' := max 2 ⌈3 * γ_V * L_V * Real.sqrt d_V / ε'⌉₊
  have hN_def : N = N' := by
    dsimp only [N, N', ε']; rw [show 3 * γ_V * L_V * Real.sqrt d_V / (ε / 2) =
      6 * γ_V * L_V * Real.sqrt d_V / ε by ring]
  have hd1 : (1 : ℝ) ≤ (d_V : ℝ) := by exact_mod_cast hd_V
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hsqrt1 : 1 ≤ Real.sqrt d_V := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
  have hN_le : (N : ℝ) ≤ (6 * γ_V * L_V + 1) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
      ε ^ (-(d_V : ℝ) - 1) := by
    have h1 := ceil_max_le (k := 2) le_rfl (by positivity : 0 ≤ 6 * γ_V * L_V * Real.sqrt d_V)
      hε hε_half
    have h2 : 6 * γ_V * L_V * Real.sqrt d_V + 1 ≤ (6 * γ_V * L_V + 1) * Real.sqrt d_V := by
      nlinarith only [hsqrt1]
    have h3 : Real.sqrt d_V ≤ (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have h4 : ε⁻¹ ≤ ε ^ (-(d_V : ℝ) - 1) := by
      rw [rpow_neg_add_one hε]
      conv_lhs => rw [← Real.rpow_one (ε⁻¹)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hinv2]) (by linarith)
    calc (N : ℝ) ≤ (6 * γ_V * L_V * Real.sqrt d_V + 1) * ε⁻¹ := by simpa [N] using h1
      _ ≤ (6 * γ_V * L_V + 1) * (Real.sqrt d_V * ε⁻¹) := by
          rw [← mul_assoc]; gcongr
      _ ≤ (6 * γ_V * L_V + 1) * ((d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1)) := by
          gcongr
      _ = _ := by ring
  let κ := max (1 : ℝ) (max ((N : ℝ) - 1) ((N : ℝ) / (2 * γ_V)))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by decide) (le_max_left 2 _)
  have hκ_le : κ ≤ (6 * γ_V * L_V + 1) * max 1 (1 / (2 * γ_V)) *
      (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) := by
    have hκN : κ ≤ (N : ℝ) * max 1 (1 / (2 * γ_V)) := by
      dsimp only [κ]; rw [max_le_iff, max_le_iff]
      refine ⟨mul_le_mul hN_ge1 (le_max_left _ _) zero_le_one (by linarith) |>.trans'
        (by norm_num), mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith) |>.trans'
        (by linarith), ?_⟩
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1 / (2 * γ_V)))
        (by linarith only [hN_ge1])
    calc κ ≤ (N : ℝ) * max 1 (1 / (2 * γ_V)) := hκN
      _ ≤ ((6 * γ_V * L_V + 1) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1)) *
            max 1 (1 / (2 * γ_V)) := by gcongr
      _ = _ := by ring
  let eFin : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hN_def)
  refine ⟨L, K, κ, fun ℓ ↦ τ (eFin ℓ), hL_le, hK_le, hκ_le, ?_,
    fun ℓ x ↦ hτbdd (eFin ℓ) x, fun x hx ↦ (Equiv.sum_comp eFin fun ℓ' ↦ τ ℓ' x).trans (hτsum x hx),
    fun v hv x hx ↦ ?_⟩
  · rw [inReluClass_iff] at hclass ⊢
    intro ℓ; have h := hclass (eFin ℓ); rw [← hK_eq] at h
    exact inScalarReluClass_mono (Set.Subset.refl _) le_rfl le_rfl
      (by dsimp only [κ]; rw [hN_def]) le_rfl h
  · have haux : ∀ (M : ℕ) (hM : N' = M) (e : Fin (M ^ d_V) ≃ Fin (N' ^ d_V)),
        (∀ k, (e k : ℕ) = (k : ℕ)) →
        (∑ ℓ : Fin (M ^ d_V), v (uniformGridPoint d_V γ_V M ℓ) * τ (e ℓ) x) =
        (∑ ℓ, v (uniformGridPoint d_V γ_V N' ℓ) * τ ℓ x) := by
      intro M hM e he; subst hM
      simp [show e = Equiv.refl _ from Equiv.ext fun k ↦ Fin.ext (he k)]
    rw [haux N hN_def.symm eFin fun _ ↦ rfl]
    exact happr v ((isLipschitzBoundedSet_iff.mp hV).1 v hv) x hx

private lemma exp_lambertW_budget_eq {γ θ B : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hB : 1 < B) :
    let ε := Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    let t := Real.log (ε⁻¹)
    0 < ε ∧ 0 < t ∧ Real.exp (θ * t * Real.exp (γ * t)) = B := by
  intro ε t
  have hx : 0 < (γ / θ) * Real.log B := mul_pos (div_pos hγ hθ) (Real.log_pos hB)
  have hW : 0 < Real.lambertW ((γ / θ) * Real.log B) := Real.lambertW_pos hx
  have ht : t = (1 / γ) * Real.lambertW ((γ / θ) * Real.log B) := by
    dsimp only [t, ε]; rw [← Real.exp_neg, Real.log_exp]; ring
  refine ⟨Real.exp_pos _, by rw [ht]; positivity, ?_⟩
  have hgt : γ * t = Real.lambertW ((γ / θ) * Real.log B) := by
    rw [ht]; field_simp [hγ.ne']
  have hexp_gt : Real.exp (γ * t) = ((γ / θ) * Real.log B) /
      Real.lambertW ((γ / θ) * Real.log B) := by
    rw [hgt, ← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]
  have hprod : θ * t * Real.exp (γ * t) = Real.log B := by
    calc θ * t * Real.exp (γ * t)
        = θ * ((1 / γ) * Real.lambertW ((γ / θ) * Real.log B)) *
            (((γ / θ) * Real.log B) / Real.lambertW ((γ / θ) * Real.log B)) := by
          rw [hexp_gt, ht]
      _ = (θ * (1 / γ) * (γ / θ)) * Real.log B *
            (Real.lambertW ((γ / θ) * Real.log B) / Real.lambertW ((γ / θ) * Real.log B)) := by
          ring
      _ = Real.log B := by
          rw [div_self hW.ne', mul_one, show θ * (1 / γ) * (γ / θ) = 1 by
            field_simp [hγ.ne', hθ.ne'], one_mul]
  rw [hprod, Real.exp_log (zero_lt_one.trans hB)]

private lemma tendsto_lambertW_budget_eps {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop ∧
      (εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / γ)) ∧
      (εFn =O[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / γ)) := by
  intro εFn
  have hc : 0 < θ / γ := div_pos hθ hγ
  have hlog_top : Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop := by
    have h1 : Tendsto (fun B : ℝ ↦ (γ / θ) * Real.log B) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (div_pos hγ hθ)
    have h2 : Tendsto (fun B : ℝ ↦ (1 / γ) * Real.lambertW ((γ / θ) * Real.log B)) atTop atTop :=
      (Real.tendsto_lambertW_atTop.comp h1).const_mul_atTop (one_div_pos.mpr hγ)
    refine h2.congr' ?_
    filter_upwards with B
    dsimp only [εFn]; rw [← Real.exp_neg, Real.log_exp]; ring_nf
  have htheta : εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / γ) := by
    let g : ℝ → ℝ := fun B ↦ Real.log B / Real.lambertW (Real.log B / (θ / γ))
    let h : ℝ → ℝ := fun B ↦ Real.log B / Real.log (Real.log B)
    have hratio : Tendsto (fun B ↦ g B / h B) atTop (𝓝 1) :=
      Real.tendsto_log_div_lambertW_div_log_div_log_log hc
    have hcont : ContinuousAt (fun y : ℝ ↦ y ^ (-1 / γ)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have hpow_lim : Tendsto (fun B ↦ (g B / h B) ^ (-1 / γ)) atTop (𝓝 1) := by
      have hcomp : Tendsto (fun B ↦ (g B / h B) ^ (-1 / γ)) atTop (𝓝 ((1 : ℝ) ^ (-1 / γ))) :=
        hcont.tendsto.comp hratio
      simpa [Real.one_rpow] using hcomp
    have hpow_div : Tendsto (fun B ↦ g B ^ (-1 / γ) / h B ^ (-1 / γ)) atTop (𝓝 1) := by
      refine hpow_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with B hB
      have hlogB : 1 < Real.log B := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hB
      have hg0 : 0 ≤ g B := div_nonneg (zero_le_one.trans hlogB.le)
        (Real.lambertW_pos (div_pos (zero_lt_one.trans hlogB) hc)).le
      have hh0 : 0 ≤ h B := div_nonneg (zero_le_one.trans hlogB.le) (Real.log_pos hlogB).le
      exact Real.div_rpow hg0 hh0 (-1 / γ)
    have heq_g : (fun B ↦ g B ^ (-1 / γ)) =Θ[atTop] (fun B ↦ h B ^ (-1 / γ)) :=
      (Asymptotics.isEquivalent_of_tendsto_one hpow_div).isTheta
    have heq_eps : εFn =ᶠ[atTop] (fun B ↦ ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
      have hlogB : 0 < Real.log B := Real.log_pos hB
      have hx : 0 < Real.log B / (θ / γ) := div_pos hlogB hc
      have hdiv_eq : (γ / θ) * Real.log B = Real.log B / (θ / γ) := by
        field_simp [hγ.ne', hθ.ne']
      have hexp_eq : Real.exp (Real.lambertW (Real.log B / (θ / γ))) = (θ / γ)⁻¹ * g B := by
        rw [← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]
        dsimp only [g]; ring
      calc εFn B = Real.exp (Real.lambertW (Real.log B / (θ / γ)) * (-1 / γ)) := by
            dsimp only [εFn]; rw [hdiv_eq]; congr 1; ring
        _ = (Real.exp (Real.lambertW (Real.log B / (θ / γ)))) ^ (-1 / γ) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        _ = ((θ / γ)⁻¹ * g B) ^ (-1 / γ) := by rw [hexp_eq]
        _ = ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ) := by
            have hg0 : 0 ≤ g B := div_nonneg hlogB.le (Real.lambertW_pos hx).le
            exact Real.mul_rpow (inv_pos.mpr hc).le hg0
    have hconst_ne : ((θ / γ)⁻¹) ^ (-1 / γ) ≠ 0 :=
      (Real.rpow_pos_of_pos (inv_pos.mpr hc) _).ne'
    have hmul := heq_g.const_mul_left hconst_ne
    exact ⟨hmul.1.congr' heq_eps.symm EventuallyEq.rfl,
      hmul.2.congr' EventuallyEq.rfl heq_eps.symm⟩
  exact ⟨hlog_top, htheta, htheta.isBigO⟩

private lemma eventually_lambertW_budget_threshold {γ θ₁ : ℝ} (hγ : 0 < γ) (hθ₁ : 0 < θ₁)
    (C_const C_lin : ℝ) :
    let θ := θ₁ + 1
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ {B : ℝ}, B₀ ≤ B →
      0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
      θ₁ * Real.log ((εFn B)⁻¹) * Real.exp (γ * Real.log ((εFn B)⁻¹)) +
        C_const + C_lin * Real.log ((εFn B)⁻¹) + Real.log (Real.log ((εFn B)⁻¹)) ≤
        Real.log B := by
  intro θ εFn
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have htop := (tendsto_lambertW_budget_eps hγ hθ).1
  set K_lin : ℝ := |C_const| + max C_lin 0 + 1
  have hK_lin : 0 < K_lin := by dsimp only [K_lin]; positivity
  set t₀ : ℝ := max 1 (max (Real.log 2) (Real.log K_lin / γ))
  have hev : ∀ᶠ B in atTop, 1 < B ∧ t₀ ≤ Real.log ((εFn B)⁻¹) :=
    (eventually_gt_atTop (1 : ℝ)).and (htop.eventually_ge_atTop t₀)
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 2 B₁, by linarith [le_max_left 2 B₁], fun {B} hB ↦ ?_⟩
  obtain ⟨hB_gt1, ht_ge⟩ := hB₁ B (le_trans (le_max_right 2 B₁) hB)
  obtain ⟨hε_pos, ht_pos, hexp_eq⟩ := exp_lambertW_budget_eq hγ hθ hB_gt1
  set t : ℝ := Real.log ((εFn B)⁻¹)
  have h1_le_t : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have hlog2_le_t : Real.log 2 ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge
  have hK_le_t : Real.log K_lin / γ ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_ge
  have hε_half : εFn B ≤ 1 / 2 := by
    have hinv2 : (2 : ℝ) ≤ (εFn B)⁻¹ := by
      have hlog_le : Real.log 2 ≤ Real.log ((εFn B)⁻¹) := hlog2_le_t
      exact (Real.log_le_log_iff (by norm_num) (inv_pos.mpr hε_pos)).mp hlog_le
    calc εFn B = ((εFn B)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hinv2
      _ = 1 / 2 := by norm_num
  have hlog_t : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hC_const : C_const ≤ |C_const| * t := by
    calc C_const ≤ |C_const| := le_abs_self _
      _ = |C_const| * 1 := (mul_one _).symm
      _ ≤ |C_const| * t := mul_le_mul_of_nonneg_left h1_le_t (abs_nonneg _)
  have hC_lin : C_lin * t ≤ max C_lin 0 * t :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le
  have hK_exp : K_lin ≤ Real.exp (γ * t) := by
    have h1 : Real.log K_lin ≤ γ * t := by linarith only [(div_le_iff₀ hγ).mp hK_le_t]
    calc K_lin = Real.exp (Real.log K_lin) := (Real.exp_log hK_lin).symm
      _ ≤ Real.exp (γ * t) := Real.exp_le_exp.mpr h1
  have hlin_le : C_const + C_lin * t + Real.log t ≤ t * Real.exp (γ * t) := by
    calc C_const + C_lin * t + Real.log t
        ≤ |C_const| * t + max C_lin 0 * t + t := add_le_add (add_le_add hC_const hC_lin) hlog_t
      _ = K_lin * t := by dsimp only [K_lin]; ring
      _ ≤ Real.exp (γ * t) * t := mul_le_mul_of_nonneg_right hK_exp ht_pos.le
      _ = t * Real.exp (γ * t) := mul_comm _ _
  have hlogB : Real.log B = θ * t * Real.exp (γ * t) := by
    rw [← hexp_eq, Real.log_exp]
  refine ⟨hε_pos, hε_half, ?_⟩
  rw [hlogB]
  calc θ₁ * t * Real.exp (γ * t) + C_const + C_lin * t + Real.log t
      ≤ θ₁ * t * Real.exp (γ * t) + t * Real.exp (γ * t) := by linarith [hlin_le]
    _ = θ * t * Real.exp (γ * t) := by dsimp [θ]; ring

/-! ### Private Composition Scaling Helpers -/

private lemma half_eps_func_bounds {d : ℕ} (hd : 1 ≤ d) {C_L C_K C_κ : ℝ}
    (hCL : 0 ≤ C_L) (hCK : 0 ≤ C_K) {L K : ℕ} {κ ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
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
  refine ⟨hL.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogS hCL]),
    hK.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogS hCK]), ?_⟩
  calc κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * (ε / 2) ^ (-(d : ℝ) - 1) := hκ
    _ = 2 ^ ((d : ℝ) + 1) * C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) := by
        rw [hpow]; ring

private lemma compose_grid_mul_le {k d n_c N : ℕ} (hk2 : k ≤ 2) (hn_c : 1 ≤ n_c)
    {C' M_N ε : ℝ} (hC' : 0 ≤ C') (hMN : 0 ≤ M_N) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    ((max k ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℕ) : ℝ) ≤
      (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ (n_c : ℝ) := by exact_mod_cast hn_c
  have hsqrt1 : 1 ≤ Real.sqrt n_c := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hε_inv_pow : (ε⁻¹) ^ ((d : ℝ) + 1) = ε ^ (-(d : ℝ) - 1) := (rpow_neg_add_one hε d).symm
  have hε_pow_ge2 : (2 : ℝ) ≤ ε ^ (-(d : ℝ) - 1) := by
    rw [← hε_inv_pow]
    calc (2 : ℝ) ≤ ε⁻¹ := hinv2
      _ = (ε⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (ε⁻¹) ^ ((d : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hinv2]) (by linarith)
  have hprod_ge2 : 2 ≤ Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
    calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
      _ ≤ Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) :=
          mul_le_mul hsqrt1 hε_pow_ge2 (by norm_num) (Real.sqrt_nonneg _)
  have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hceil : (⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℝ) ≤
      2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε)).le
  have hnum : 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ ≤
      2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by
    have h1 := inv_eps_pow_le_const_mul hε (d := d) hN
    calc 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹
        = C' * Real.sqrt n_c * (2 * (N : ℝ) ^ d * ε⁻¹) := by ring
      _ ≤ C' * Real.sqrt n_c * (2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by rw [hε_inv_pow]; ring
  have hcoeff_nn : 0 ≤ 2 * C' * M_N ^ d := by positivity
  have hbranch1 : (k : ℝ) ≤
      (2 * C' * M_N ^ d + 1) * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by
    calc (k : ℝ) ≤ 2 := hk_le2
      _ ≤ Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := hprod_ge2
      _ = 1 * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := (one_mul _).symm
      _ ≤ (2 * C' * M_N ^ d + 1) * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hcoeff_nn]) (by positivity)
  push_cast
  refine max_le (by simpa [mul_assoc] using hbranch1) ?_
  calc (⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℝ)
      ≤ 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ + 1 := hceil
    _ ≤ 2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) +
          1 * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by linarith only [hnum, hprod_ge2]
    _ = (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by ring

private lemma delta_compose_le {d N : ℕ} {L_f L_U M_N ε : ℝ}
    (hLf : 0 < L_f) (hLU : 0 < L_U) (hMN : 0 < M_N) (hε : 0 < ε) (hN1 : 1 ≤ N)
    (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    (1 / (4 * L_f * L_U * M_N ^ d)) * ε ^ (d + 1) ≤
      (1 / (2 * L_f * L_U)) * (ε / (2 * (N : ℝ) ^ d)) := by
  have hpowN : (N : ℝ) ^ d ≤ M_N ^ d * (ε⁻¹) ^ d := by
    simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hN d
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have heps0_ge : ε ^ (d + 1) / (2 * M_N ^ d) ≤ ε / (2 * (N : ℝ) ^ d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ε ^ (d + 1) * (2 * (N : ℝ) ^ d)
        ≤ ε ^ (d + 1) * (2 * M_N ^ d * (ε⁻¹) ^ d) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hε.le _)
      _ = ε * (2 * M_N ^ d) * (ε * ε⁻¹) ^ d := by rw [mul_pow]; ring
      _ = ε * (2 * M_N ^ d) := by rw [mul_inv_cancel₀ hε.ne', one_pow, mul_one]
  calc (1 / (4 * L_f * L_U * M_N ^ d)) * ε ^ (d + 1)
      = (1 / (2 * L_f * L_U)) * (ε ^ (d + 1) / (2 * M_N ^ d)) := by ring
    _ ≤ (1 / (2 * L_f * L_U)) * (ε / (2 * (N : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left heps0_ge (by positivity)

private lemma compose_eps_div_bounds {m d N L_2 K_2 : ℕ} {C_L C_K C_κ M_N κ_2 ε : ℝ}
    (hCL : 0 ≤ C_L) (hCK : 0 ≤ C_K) (hCκ : 0 ≤ C_κ) (hMN : 1 ≤ M_N) (hN1 : 1 ≤ N)
    (hε : 0 < ε) (hN : (N : ℝ) ≤ M_N * ε⁻¹)
    (hL : (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * Real.log ((ε / (2 * (N : ℝ) ^ d))⁻¹)))
    (hK : (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * Real.log ((ε / (2 * (N : ℝ) ^ d))⁻¹)))
    (hκ : κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) *
      (ε / (2 * (N : ℝ) ^ d)) ^ (-(m : ℝ) - 1)) :
    (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) ∧
    (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) ∧
    κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (2 * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
  set ε₀ := ε / (2 * (N : ℝ) ^ d)
  have hε₀_pos : 0 < ε₀ := eps_div_two_pow_pos hε hN1
  have hε₀_inv_le : ε₀⁻¹ ≤ 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by
    have h1 : ε₀⁻¹ = 2 * (N : ℝ) ^ d * ε⁻¹ := by dsimp [ε₀]; field_simp [hε.ne']
    rw [h1]; exact inv_eps_pow_le_const_mul hε hN
  have hlog_ε₀ : Real.log (ε₀⁻¹) ≤
      ((d : ℝ) + 1) * Real.log (ε⁻¹) + Real.log (2 * M_N ^ d) := by
    have hle := Real.log_le_log (inv_pos.mpr hε₀_pos) hε₀_inv_le
    have h1pow : (1 : ℝ) ≤ M_N ^ d := one_le_pow₀ hMN
    have hmul := log_mul_rpow_inv_le (C := 2 * M_N ^ d) (by linarith only [h1pow]) hε ((d : ℝ) + 1)
    linarith only [hle, hmul]
  have hL' : (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) := by
    calc (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m + (m : ℝ) ^ 2 * Real.log (ε₀⁻¹)) := hL
      _ ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
            (m : ℝ) ^ 2 * (((d : ℝ) + 1) * Real.log (ε⁻¹) + Real.log (2 * M_N ^ d))) := by gcongr
      _ = _ := by ring
  have hK' : (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) := by
    calc (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m + (m : ℝ) ^ 2 * Real.log (ε₀⁻¹)) := hK
      _ ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
            (m : ℝ) ^ 2 * (((d : ℝ) + 1) * Real.log (ε⁻¹) + Real.log (2 * M_N ^ d))) := by gcongr
      _ = _ := by ring
  have hpow_le : ε₀ ^ (-(m : ℝ) - 1) ≤ (2 * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
    rw [rpow_neg_add_one hε₀_pos]
    have h1 : (ε₀⁻¹) ^ ((m : ℝ) + 1) ≤
        (2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1)) ^ ((m : ℝ) + 1) :=
      Real.rpow_le_rpow (inv_pos.mpr hε₀_pos).le hε₀_inv_le (by positivity)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _),
      ← Real.rpow_mul (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at h1
    refine h1.trans_eq ?_
    congr 2; ring
  have hκ' : κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (2 * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
    calc κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * ε₀ ^ (-(m : ℝ) - 1) := hκ
      _ ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * ((2 * M_N ^ d) ^ ((m : ℝ) + 1) *
            ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1))) := by gcongr
      _ = _ := by ring
  exact ⟨hL', hK', hκ'⟩

private lemma combine_first_func_op {d_U d_V n_c N N' H H' : ℕ}
    {γ_U γ_V β_U β_V L_U L_V L_G r ε : ℝ}
    (hγ_U : 0 < γ_U) (hγ_V : 0 ≤ γ_V) (hL_U : 0 ≤ L_U) (hL_G : 0 < L_G) (hr : 1 ≤ r)
    (hN1 : 1 ≤ N) (hNN' : N = N') (hHH' : H = H')
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U,
      ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂)
    (c : Fin n_c → EuclideanSpace ℝ (Fin d_U))
    (τ' : Fin (N' ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (b' : Fin (H' ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
    (u_k' : Fin (H' ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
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
    ∀ u ∈ U, ∀ x ∈ hypercube d_V γ_V,
      |G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
        G (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
          b' (eH k) (sampleAtCenters c u) * τ' (eN ℓ) x| ≤ ε := by
  intro eN eH u hu x hx
  have hV_step : ∀ y ∈ hypercube d_V γ_V,
      |G u y - ∑ ℓ : Fin (N ^ d_V), G u (uniformGridPoint d_V γ_V N ℓ) * τ' (eN ℓ) y| ≤
      ε / 2 := by
    intro y hy
    have hGu_V : G u ∈ V := hGV u (subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U hU hu)
    have hsumN : ∀ (M : ℕ) (hM : N' = M) (e : Fin (M ^ d_V) ≃ Fin (N' ^ d_V)),
        (∀ ℓ, (e ℓ : ℕ) = (ℓ : ℕ)) →
        (∑ ℓ : Fin (M ^ d_V), G u (uniformGridPoint d_V γ_V M ℓ) * τ' (e ℓ) y) =
        (∑ ℓ : Fin (N' ^ d_V), G u (uniformGridPoint d_V γ_V N' ℓ) * τ' ℓ y) := by
      intro M hM e he; subst hM
      simp [show e = Equiv.refl _ from Equiv.ext fun k ↦ Fin.ext (he k)]
    rw [hsumN N hNN'.symm eN fun _ ↦ rfl]
    exact hτ_appr' (G u) hGu_V y hy
  have hfunc_step : ∀ ℓ : Fin (N ^ d_V),
      |G u (uniformGridPoint d_V γ_V N ℓ) -
        ∑ k : Fin (H ^ n_c), G (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
          b' (eH k) (sampleAtCenters c u)| ≤ ε / (2 * ((N ^ d_V : ℕ) : ℝ)) := by
    intro ℓ
    have hvl_mem := uniformGridPoint_mem_hypercube hγ_V ℓ
    rw [Equiv.sum_comp eH fun k' ↦ G (u_k' k') (uniformGridPoint d_V γ_V N ℓ) *
      b' k' (sampleAtCenters c u), Nat.cast_pow]
    exact hf_appr' (fun w ↦ G w (uniformGridPoint d_V γ_V N ℓ))
      (eval_lip_on_ball hγ_U hL_G hr hV hGV hG_lip hvl_mem) u hu
  exact double_sum_op_error_first_func (Nat.one_le_pow d_V N hN1)
    hV_step (fun ℓ y hy ↦ hτ_abs' (eN ℓ) y hy) hfunc_step x hx

/-! ### Section 1: Single-Operator Scaling Laws (Theorem 3.8) -/

/-- Quantitative single-operator ReLU scaling law (`Theorem 3.8`, unconditional linear widths
`2 * d_V` and `2 * n_c`, under standard Lean axioms) for `0 < ε ≤ 1 / 2`. -/
theorem exists_single_operator_scaling_approx {d_U d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_U γ_V β_U β_V L_U L_V L_G r : ℝ}
    (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hL_G : 0 < L_G) (hr : 1 ≤ r)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U,
      ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂) :
    ∃ C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : ℝ,
      0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧
      0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧
      0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε⌉₊
        let δ := C_δ * ε ^ (d_V + 1)
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)),
          (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ)
            (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
            (L_2 K_2 : ℕ) (κ_2 : ℝ)
            (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε⁻¹ ∧
            (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
              (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
              (d_V : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            κ_1 ≤ C_κ1 * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε ^ (-(d_V : ℝ) - 1) ∧
            InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
            (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧
            (∀ x ∈ hypercube d_V γ_V, (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧
            (H : ℝ) ≤ (2 * C' * (2 * C_V * Real.sqrt d_V + 1) ^ d_V + 1) *
              Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) ∧
            (L_2 : ℝ) ≤ C_L2 * ((n_c : ℝ) ^ 2 * Real.log n_c +
              (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
              (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_c : ℝ) ^ 2 * Real.log n_c +
              (n_c : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε⁻¹) +
              (n_c : ℝ) ^ 2 * Real.log (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V)) ∧
            κ_2 ≤ C_κ2 * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) *
              (2 * (2 * C_V * Real.sqrt d_V + 1) ^ d_V) ^ ((n_c : ℝ) + 1) *
              ε ^ (-((d_V : ℝ) + 1) * ((n_c : ℝ) + 1)) ∧
            InReluClass (hypercube n_c β_U) L_2 (2 * n_c) K_2 κ_2 1 b ∧
            (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
            (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧
            (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
            (∀ u ∈ U,
              supCubeDist d_V γ_V (G u)
                (fun x ↦ ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                  G (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                    b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
              ∀ x ∈ hypercube d_V γ_V,
                |G u x - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                  G (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                    b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
            sSup (Set.range fun p : U × hypercube d_V γ_V ↦
              |G p.1.1 p.2.1 - ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H ^ n_c),
                G (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  b k (sampleAtCenters c p.1.1) * τ ℓ p.2.1|) ≤ ε := by
  obtain ⟨C_V, C_L1_0, C_K1_0, C_κ1_0, hCV, hCL1, hCK1, hCκ1, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  set L_f : ℝ := L_G * ((2 * γ_U) ^ d_U) ^ (1 / r)
  have hLf : 0 < L_f := by positivity
  obtain ⟨C', C_L2_0, C_K2_0, C_κ2_0, hC', hCL2, hCK2, hCκ2, hfunc_approx⟩ :=
    exists_functional_scaling_approx hβ_U hLf
  set M_N : ℝ := 2 * C_V * Real.sqrt d_V + 1
  have hMN1 : 1 ≤ M_N := by dsimp [M_N]; linarith [mul_nonneg hCV.le (Real.sqrt_nonneg d_V)]
  refine ⟨C_V, 1 / (4 * L_f * L_U * M_N ^ d_V), C', 2 * C_L1_0, 2 * C_K1_0,
    2 ^ ((d_V : ℝ) + 1) * C_κ1_0, C_L2_0, C_K2_0, C_κ2_0,
    hCV, by positivity, hC', by positivity, by positivity, by positivity, hCL2, hCK2, hCκ2, ?_⟩
  intro ε hε hε_half N δ n_c c hc_mem hc_cov H
  let N' := max 2 ⌈C_V * Real.sqrt d_V / (ε / 2)⌉₊
  have hNN' : N = N' := by
    dsimp only [N, N']
    rw [show C_V * Real.sqrt d_V / (ε / 2) = 2 * C_V * Real.sqrt d_V / ε by ring]
  obtain ⟨L_1, K_1, κ_1, τ', hL1, hK1, hκ1, hτ_class', hτ_bdd', hτ_sum', hτ_appr'⟩ :=
    hV_approx hd_V (half_pos hε) (by linarith)
  have hN_le : (N : ℝ) ≤ M_N * ε⁻¹ := by
    have h := ceil_max_le (k := 2) le_rfl (by positivity : 0 ≤ 2 * C_V * Real.sqrt d_V) hε hε_half
    simpa [N, M_N] using h
  obtain ⟨hL1', hK1', hκ1'⟩ :=
    half_eps_func_bounds hd_V hCL1.le hCK1.le hε hε_half hL1 hK1 hκ1
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  set ε₀ : ℝ := ε / (2 * (N : ℝ) ^ d_V)
  have hδ_le : δ ≤ (1 / (2 * L_f * L_U)) * ε₀ :=
    delta_compose_le hLf hL_U (by positivity) hε hN1 hN_le
  have hc_cov' : ∀ x ∈ hypercube d_U γ_U,
      ∃ m : Fin n_c, x ∈ Metric.ball (c m) ((1 / (2 * L_f * L_U)) * ε₀) := fun x hx ↦
    let ⟨m, hm⟩ := hc_cov x hx; ⟨m, Metric.ball_subset_ball hδ_le hm⟩
  let H' := max 2 ⌈C' * Real.sqrt n_c / ε₀⌉₊
  have hHH' : H = H' := by
    dsimp only [H, H', ε₀]
    rw [show C' * Real.sqrt n_c / (ε / (2 * (N : ℝ) ^ d_V)) =
      2 * C' * Real.sqrt n_c * (N : ℝ) ^ d_V / ε by field_simp [hε.ne']]
  obtain ⟨L_2, K_2, κ_2, b', u_k', hL2, hK2, hκ2, hb_class', hb_bdd', hb_sum', huk', hf_appr'⟩ :=
    hfunc_approx hγ_U hL_U (eps_div_two_pow_pos hε hN1) (eps_div_two_pow_le_half hε_half hN1)
      c hc_mem hc_cov'
  have hH_le : (H : ℝ) ≤ (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_c * ε ^ (-(d_V : ℝ) - 1) :=
    compose_grid_mul_le (by decide) (nonempty_cover_pos hγ_U.le hc_cov)
      hC'.le (by positivity) hε hε_half hN_le
  obtain ⟨hL2', hK2', hκ2'⟩ := compose_eps_div_bounds hCL2.le hCK2.le hCκ2.le hMN1 hN1 hε hN_le
    hL2 hK2 hκ2
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  let eH : Fin (H ^ n_c) ≃ Fin (H' ^ n_c) := Fin.castOrderIso (congrArg (· ^ n_c) hHH')
  have hG_err := combine_first_func_op hγ_U hγ_V.le hL_U.le hL_G hr hN1 hNN' hHH' hU hV hGV hG_lip
    c τ' b' u_k' (fun ℓ' x _ ↦ abs_le.mpr ⟨by linarith [(hτ_bdd' ℓ' x).1], (hτ_bdd' ℓ' x).2⟩)
    (fun v hv x hx ↦ (hτ_appr' hV v hv).2 x hx) (fun f hf ↦ hf_appr' hU f hf)
  refine ⟨L_1, K_1, κ_1, fun ℓ ↦ τ' (eN ℓ), L_2, K_2, κ_2, fun k ↦ b' (eH k),
    fun k ↦ u_k' (eH k), hN_le, hL1', hK1', hκ1', ?_, fun ℓ x ↦ hτ_bdd' (eN ℓ) x,
    fun x hx ↦ (Equiv.sum_comp eN fun ℓ' ↦ τ' ℓ' x).trans (hτ_sum' x hx),
    hH_le, hL2', hK2', hκ2', ?_, fun k z ↦ hb_bdd' (eH k) z,
    fun z hz ↦ (Equiv.sum_comp eH fun k' ↦ b' k' z).trans (hb_sum' z hz),
    fun k ↦ huk' (eH k), fun u hu ↦ ⟨supCubeDist_le hγ_V.le (hG_err u hu), hG_err u hu⟩,
    Real.sSup_le ?_ hε.le⟩
  · rw [inReluClass_iff] at hτ_class' ⊢; exact fun ℓ ↦ hτ_class' (eN ℓ)
  · rw [inReluClass_iff] at hb_class' ⊢; exact fun k ↦ hb_class' (eH k)
  · rintro _ ⟨⟨u, x⟩, rfl⟩; exact hG_err u.1 u.2 x.1 x.2

end Papers.arxiv_2510_25379
