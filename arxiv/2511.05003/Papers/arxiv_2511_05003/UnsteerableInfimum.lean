module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifen Ma, Yanjing Sun, Xiaofei Qi,
   "Several kinds of Gaussian quantum channels related to Einstein-Podolsky-Rosen steering",
   arXiv:2511.05003 (v2), https://arxiv.org/abs/2511.05003. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.SymplecticInfimum
public import Papers.arxiv_2511_05003.SteeringDefs

/-!
# Quadratic-Form Infima over Gaussian EPR-Unsteerable States

Variational quadratic-form infima over the sets of $A \to B$ and $B \to A$ Gaussian unsteerable
states from Ruifen Ma, Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum channels
related to Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2` (*Phys. Rev. A* 113, 042422
(2026)):

$$\inf_{\rho \in \mathcal{GS}^{(\mu,\nu)}_{\mathcal{US}(A \to B)}}
\mathrm{Re}(\mathbf{w}^{\dagger} \Gamma_\rho \mathbf{w}) =
\max\bigl(\|\mathbf{w}^{\dagger} (\Omega_\mu \oplus \Omega_\nu) \mathbf{w}\|,\,
\|\mathbf{w}^{\dagger} (0_{2|\mu|} \oplus \Omega_\nu) \mathbf{w}\|\bigr),$$

together with the symmetric $B \to A$ identity via subsystem swap. These extend the single-system
symplectic infimum `QuantumInformation.GaussianState.sInf_quadForm` and underpin the sharp
characterizations of $A \to B$ maximal Gaussian unsteerable channels in Section IV (Theorem 8).
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

private lemma four_by_four_real_psd_aux
    {a0 b0 s0 u : ℝ} (ha0 : 1 < a0) (hu : u ^ 2 ≤ 1)
    (hb : |1 - u * s0 ^ 2 / (a0 ^ 2 - u ^ 2)| ≤ b0 - a0 * s0 ^ 2 / (a0 ^ 2 - u ^ 2))
    (p1 q2 r1 t2 : ℝ) :
    0 ≤ a0 * (p1 ^ 2 + q2 ^ 2) + b0 * (r1 ^ 2 + t2 ^ 2) +
      2 * s0 * (p1 * r1 - q2 * t2) - 2 * u * p1 * q2 - 2 * r1 * t2 := by
  set Δ : ℝ := a0 ^ 2 - u ^ 2
  have hΔ_pos : 0 < Δ := by nlinarith
  have ha0_pos : 0 < a0 := by linarith
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  set m : ℝ := b0 - a0 * s0 ^ 2 / Δ
  set k : ℝ := 1 - u * s0 ^ 2 / Δ
  have hm_abs : |k| ≤ m := hb
  have hrem : 0 ≤ m * (r1 ^ 2 + t2 ^ 2) - 2 * k * r1 * t2 := by
    have h1 : 2 * |k * r1 * t2| ≤ m * (r1 ^ 2 + t2 ^ 2) := by
      have h2 : 2 * |r1 * t2| ≤ r1 ^ 2 + t2 ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|r1| - |t2|), sq_abs r1, sq_abs t2]
      calc 2 * |k * r1 * t2|
          = |k| * (2 * |r1 * t2|) := by rw [mul_assoc, abs_mul, mul_comm |k|]; ring
        _ ≤ m * (r1 ^ 2 + t2 ^ 2) := by
            gcongr
            exact le_trans (abs_nonneg k) hm_abs
    linarith [le_abs_self (k * r1 * t2)]
  have hid : a0 * Δ * (a0 * (p1 ^ 2 + q2 ^ 2) + b0 * (r1 ^ 2 + t2 ^ 2) +
      2 * s0 * (p1 * r1 - q2 * t2) - 2 * u * p1 * q2 - 2 * r1 * t2) =
      Δ * (a0 * p1 - u * q2 + s0 * r1) ^ 2 +
      (Δ * q2 + s0 * (u * r1 - a0 * t2)) ^ 2 +
      a0 * Δ * (m * (r1 ^ 2 + t2 ^ 2) - 2 * k * r1 * t2) := by
    dsimp [m, k]
    field_simp
    dsimp [Δ]
    ring
  have hsq1 : 0 ≤ Δ * (a0 * p1 - u * q2 + s0 * r1) ^ 2 := by positivity
  have hsq2 : 0 ≤ (Δ * q2 + s0 * (u * r1 - a0 * t2)) ^ 2 := by positivity
  have hsq3 : 0 ≤ a0 * Δ * (m * (r1 ^ 2 + t2 ^ 2) - 2 * k * r1 * t2) := by positivity
  have haΔ_pos : 0 < a0 * Δ := by positivity
  nlinarith

private lemma four_by_four_herm_psd
    {a0 b0 s0 u : ℝ} (ha0 : 1 < a0) (hu : u ^ 2 ≤ 1)
    (hb : |1 - u * s0 ^ 2 / (a0 ^ 2 - u ^ 2)| ≤ b0 - a0 * s0 ^ 2 / (a0 ^ 2 - u ^ 2))
    (z1 z2 w1 w2 : ℂ) :
    0 ≤ a0 * (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) +
      b0 * (w1.re ^ 2 + w1.im ^ 2 + w2.re ^ 2 + w2.im ^ 2) +
      2 * s0 * (z1.re * w1.re + z1.im * w1.im - (z2.re * w2.re + z2.im * w2.im)) -
      2 * u * (z1.re * z2.im - z2.re * z1.im) -
      2 * (w1.re * w2.im - w2.re * w1.im) := by
  have h1 := four_by_four_real_psd_aux ha0 hu hb z1.re z2.im w1.re w2.im
  have h2 := four_by_four_real_psd_aux ha0 hu hb z1.im (-z2.re) w1.im (-w2.re)
  linarith

private lemma dotProduct_mulVec_comm_real {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (x y : ι → ℝ) : x ⬝ᵥ B *ᵥ y = y ⬝ᵥ Bᵀ *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sympForm_sum_split {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (u v : (μ ⊕ ν) × Fin 2 → ℝ) :
    u ⬝ᵥ sympForm (μ ⊕ ν) *ᵥ v =
      (fun p ↦ u (Sum.inl p.1, p.2)) ⬝ᵥ sympForm μ *ᵥ (fun p ↦ v (Sum.inl p.1, p.2)) +
      (fun q ↦ u (Sum.inr q.1, q.2)) ⬝ᵥ sympForm ν *ᵥ (fun q ↦ v (Sum.inr q.1, q.2)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    sympForm_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]

private lemma partSympAB_sum_split {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    (u v : (μ ⊕ ν) × Fin 2 → ℝ) :
    u ⬝ᵥ partSympAB μ ν *ᵥ v =
      (fun q ↦ u (Sum.inr q.1, q.2)) ⬝ᵥ sympForm ν *ᵥ (fun q ↦ v (Sum.inr q.1, q.2)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    partSympAB_apply, sympForm_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]

private lemma norm_sympForm_quad_eq {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : μ × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖ =
      2 * |(fun i ↦ (w i).re) ⬝ᵥ sympForm μ *ᵥ (fun i ↦ (w i).im)| := by
  rw [dotProduct_mulVec_skew_complex (sympForm_transpose μ), norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma norm_partSympAB_quad_eq {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ =
      2 * |(fun q ↦ (w (Sum.inr q.1, q.2)).re) ⬝ᵥ
        sympForm ν *ᵥ (fun q ↦ (w (Sum.inr q.1, q.2)).im)| := by
  rw [dotProduct_mulVec_skew_complex (partSympAB_transpose μ ν), partSympAB_sum_split, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma sum_rank2_cross {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (u₁ v₁ r₁ : α → ℝ) (u₂ v₂ s₂ : β → ℝ) :
    (∑ i : α, r₁ i * ∑ j : β, (c * (u₁ i * u₂ j + v₁ i * v₂ j)) * s₂ j) =
      c * ((u₁ ⬝ᵥ r₁) * (u₂ ⬝ᵥ s₂) + (v₁ ⬝ᵥ r₁) * (v₂ ⬝ᵥ s₂)) := by
  have h1 : (∑ i : α, r₁ i * ∑ j : β, (c * (u₁ i * u₂ j + v₁ i * v₂ j)) * s₂ j) =
      ∑ i : α, ∑ j : β,
        (c * ((u₁ i * r₁ i) * (u₂ j * s₂ j)) + c * ((v₁ i * r₁ i) * (v₂ j * s₂ j))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h1
  rw [h1]
  simp only [dotProduct]
  ring

private lemma skew_quad_dot_props {μ : Type*} [Fintype μ] [DecidableEq μ] (x y : μ × Fin 2 → ℝ) :
    (sympForm μ *ᵥ x) ⬝ᵥ x = 0 ∧ (sympForm μ *ᵥ y) ⬝ᵥ y = 0 ∧
    (sympForm μ *ᵥ y) ⬝ᵥ x = x ⬝ᵥ sympForm μ *ᵥ y ∧
    (sympForm μ *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ sympForm μ *ᵥ y) := by
  refine ⟨?_, ?_, dotProduct_comm _ x, ?_⟩
  · rw [dotProduct_comm]; exact dotProduct_mulVec_skew_self (sympForm_transpose μ) x
  · rw [dotProduct_comm]; exact dotProduct_mulVec_skew_self (sympForm_transpose μ) y
  · rw [dotProduct_comm, dotProduct_mulVec_comm_real, sympForm_transpose μ,
      Matrix.neg_mulVec, dotProduct_neg]

private lemma unsteerable_approx_bound {a b ε sA : ℝ}
    (ha_pos : 0 < |a|) (hb_pos : 0 < |b|) (hε : 0 < ε)
    (hsA_abs : sA * a = |a|) (hsB_abs : (-sA) * b = |b|) (hsA_abs1 : |-sA| = 1) :
    let R := 1 + 8 * |a| / ε
    let ratio := |a| / |b|
    2 * |a| * R / (R ^ 2 - 1) + 2 * max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1 * |b| <
      max (2 * |a + b|) (2 * |b|) + ε := by
  intro R ratio
  have hR_gt : 1 < R := lt_add_of_pos_right 1 (by positivity)
  have hR_sub_pos : 0 < R - 1 := by linarith
  have hR2_pos : 0 < R ^ 2 - 1 := by nlinarith
  have hR2_ne : R ^ 2 - 1 ≠ 0 := ne_of_gt hR2_pos
  have hratio_pos : 0 < ratio := by positivity
  have habs1 : |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| ≤ |1 - ratio| + ratio / (R ^ 2 - 1) := by
    have hid1 : 1 - ratio * (R ^ 2 / (R ^ 2 - 1)) = (1 - ratio) - ratio / (R ^ 2 - 1) := by
      field_simp; ring
    rw [hid1, sub_eq_add_neg]
    calc |(1 - ratio) + -(ratio / (R ^ 2 - 1))|
        ≤ |1 - ratio| + |-(ratio / (R ^ 2 - 1))| := abs_add_le _ _
      _ = |1 - ratio| + ratio / (R ^ 2 - 1) := by
          rw [abs_neg, abs_of_pos (div_pos hratio_pos hR2_pos)]
  have h1mb : 2 * |1 - ratio| * |b| = 2 * |a + b| := by
    have h1 : |1 - ratio| * |b| = |(|b| - |a|)| := by
      simp only [ratio]; rw [← abs_of_pos hb_pos, ← abs_mul, abs_of_pos hb_pos]; congr 1; field_simp
    have h2 : |(|b| - |a|)| = |a + b| := by
      rw [← hsA_abs, ← hsB_abs]
      rw [show (-sA) * b - sA * a = (-sA) * (a + b) by ring, abs_mul, hsA_abs1, one_mul]
    rw [mul_assoc, h1, h2]
  have hrb : 2 * (ratio / (R ^ 2 - 1)) * |b| = 2 * |a| / (R ^ 2 - 1) := by
    simp only [ratio]; field_simp
  have htri_max : 2 * max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1 * |b| ≤
      max (2 * |a + b|) (2 * |b|) + 2 * |a| / (R ^ 2 - 1) := by
    rcases le_total |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1 with hle | hle
    · rw [max_eq_right hle]
      have : 0 ≤ 2 * |a| / (R ^ 2 - 1) := div_nonneg (by positivity) (le_of_lt hR2_pos)
      linarith [le_max_right (2 * |a + b|) (2 * |b|)]
    · rw [max_eq_left hle]
      calc 2 * |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| * |b|
          ≤ 2 * (|1 - ratio| + ratio / (R ^ 2 - 1)) * |b| := by gcongr
        _ = 2 * |a + b| + 2 * |a| / (R ^ 2 - 1) := by rw [← h1mb, ← hrb]; ring
        _ ≤ max (2 * |a + b|) (2 * |b|) + 2 * |a| / (R ^ 2 - 1) := by
            gcongr; exact le_max_left _ _
  have herr : 2 * |a| * R / (R ^ 2 - 1) + 2 * |a| / (R ^ 2 - 1) < ε := by
    have hR1 : R - 1 = 8 * |a| / ε := by simp [R]
    have hRp_ne : R + 1 ≠ 0 := by linarith
    have hid_err : 2 * |a| * R / (R ^ 2 - 1) + 2 * |a| / (R ^ 2 - 1) =
        2 * |a| / (R - 1) := by
      rw [show R ^ 2 - 1 = (R - 1) * (R + 1) by ring]
      field_simp
    rw [hid_err, hR1, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_pos ha_pos hε]
  linarith

/-- Lower bound for every $A \to B$ Gaussian unsteerable state `ρ`:
$\max(\|\mathbf{w}^{\dagger}(\Omega_\mu \oplus \Omega_\nu)\mathbf{w}\|,
\|\mathbf{w}^{\dagger}(0_{2|\mu|} \oplus \Omega_\nu)\mathbf{w}\|) \le
\mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w})$. -/
theorem le_max_quadForm_of_unsteerableAB {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {ρ : GaussianState (μ ⊕ ν)} (hρ : IsUnsteerableAB ρ) (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    max ‖star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖
        ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
      (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re :=
  max_le (ρ.le_quadForm w) ((isUnsteerableAB_iff_quadForm ρ).mp hρ w)

/-- For every bipartite vector `w` and `ε > 0`, there exists an $A \to B$ Gaussian unsteerable
state `ρ` whose covariance quadratic form comes within `ε` of
$\max(\|\mathbf{w}^{\dagger}(\Omega_\mu \oplus \Omega_\nu)\mathbf{w}\|,
\|\mathbf{w}^{\dagger}(0_{2|\mu|} \oplus \Omega_\nu)\mathbf{w}\|)$. -/
theorem exists_quadForm_lt_add_of_unsteerableAB (μ ν : Type*)
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB ρ ∧
      (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re <
        max ‖star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖
            ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ + ε := by
  classical
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  let wB : ν × Fin 2 → ℂ := fun p ↦ w (Sum.inr p.1, p.2)
  set xA : μ × Fin 2 → ℝ := fun i ↦ (wA i).re
  set yA : μ × Fin 2 → ℝ := fun i ↦ (wA i).im
  set xB : ν × Fin 2 → ℝ := fun i ↦ (wB i).re
  set yB : ν × Fin 2 → ℝ := fun i ↦ (wB i).im
  set Jm := sympForm μ
  set Jn := sympForm ν
  set a : ℝ := xA ⬝ᵥ Jm *ᵥ yA
  set b : ℝ := xB ⬝ᵥ Jn *ᵥ yB
  have hnorm_AB : ‖star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖ =
      2 * |a + b| := by
    rw [norm_sympForm_quad_eq w, sympForm_sum_split]
  have hnorm_B : ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ = 2 * |b| :=
    norm_partSympAB_quad_eq w
  rw [hnorm_AB, hnorm_B]
  rcases lt_or_ge (a * b) 0 with hab_neg | hab_nn
  · have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0, zero_mul] at hab_neg; exact lt_irrefl 0 hab_neg
    have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, mul_zero] at hab_neg; exact lt_irrefl 0 hab_neg
    have ha_pos : 0 < |a| := abs_pos.mpr ha_ne
    have hb_pos : 0 < |b| := abs_pos.mpr hb_ne
    set sA : ℝ := if 0 < a then 1 else -1
    have hsA_sq : sA ^ 2 = 1 := by by_cases h : 0 < a <;> simp [sA, h]
    have hsA_abs : sA * a = |a| := by
      by_cases h : 0 < a
      · simp [sA, h, abs_of_pos h]
      · simp [sA, h, abs_of_neg (lt_of_le_of_ne (le_of_not_gt h) ha_ne)]
    have hsB_abs : (-sA) * b = |b| := by
      by_cases h : 0 < a
      · simp [sA, h, abs_of_neg (by nlinarith : b < 0)]
      · have ha_neg : a < 0 := lt_of_le_of_ne (le_of_not_gt h) ha_ne
        simp [sA, h, abs_of_pos (by nlinarith : 0 < b)]
    set R : ℝ := 1 + 8 * |a| / ε
    have hR_gt : 1 < R := lt_add_of_pos_right 1 (by positivity)
    have hR_sub_pos : 0 < R - 1 := by linarith
    have hR2_sub_pos : 0 < R ^ 2 - 1 := by nlinarith
    set ratio : ℝ := |a| / |b|
    have hratio_pos : 0 < ratio := by positivity
    set a0 : ℝ := R
    set s0 : ℝ := R * Real.sqrt ratio
    set b0 : ℝ := ratio * (R ^ 3 / (R ^ 2 - 1)) + max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1
    have hs0_sq : s0 ^ 2 = ratio * R ^ 2 := by
      simp only [s0, mul_pow, Real.sq_sqrt (le_of_lt hratio_pos)]
      ring
    have hb_cond1 : |1 - 1 * s0 ^ 2 / (a0 ^ 2 - 1 ^ 2)| ≤
        b0 - a0 * s0 ^ 2 / (a0 ^ 2 - 1 ^ 2) := by
      simp only [a0, b0, one_mul, one_pow]
      rw [hs0_sq]
      have h1 : ratio * R ^ 2 / (R ^ 2 - 1) = ratio * (R ^ 2 / (R ^ 2 - 1)) := by ring
      have h2 : R * (ratio * R ^ 2) / (R ^ 2 - 1) = ratio * (R ^ 3 / (R ^ 2 - 1)) := by ring
      rw [h1, h2]
      linarith [le_max_left |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1]
    have hb_cond2 : |1 - 0 * s0 ^ 2 / (a0 ^ 2 - 0 ^ 2)| ≤
        b0 - a0 * s0 ^ 2 / (a0 ^ 2 - 0 ^ 2) := by
      simp only [a0, b0, zero_mul, zero_div, sub_zero, abs_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      have hR_ne : R ≠ 0 := by linarith
      have hR2_ne : R ^ 2 - 1 ≠ 0 := ne_of_gt hR2_sub_pos
      have hid : ratio * (R ^ 3 / (R ^ 2 - 1)) - R * s0 ^ 2 / R ^ 2 =
          ratio * R / (R ^ 2 - 1) := by
        rw [hs0_sq]; field_simp; ring
      have hpos_rem : 0 ≤ ratio * R / (R ^ 2 - 1) := by positivity
      have hmax1 : 1 ≤ max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1 := le_max_right _ 1
      linarith
    obtain ⟨hQxA, hQyA, _, _, hpJsA⟩ :=
      sympComplementProj_props (show xA ⬝ᵥ Jm *ᵥ yA ≠ 0 from ha_ne)
    obtain ⟨hQxB, hQyB, _, _, hpJsB⟩ :=
      sympComplementProj_props (show xB ⬝ᵥ Jn *ᵥ yB ≠ 0 from hb_ne)
    set uA := Jm *ᵥ xA
    set vA := Jm *ᵥ yA
    set QA := sympComplementProj xA yA
    set uB := Jn *ᵥ xB
    set vB := Jn *ᵥ yB
    set QB := sympComplementProj xB yB
    let ΓA := sympSplitMatrix xA yA (a0 / |a|) (a0 / |a|) 1
    let ΓB := sympSplitMatrix xB yB (b0 / |b|) (b0 / |b|) 1
    set c12 : ℝ := s0 / Real.sqrt (|a| * |b|)
    let Γ : Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
      Matrix.of fun p q ↦ match p, q with
        | (Sum.inl i1, f1), (Sum.inl i2, f2) => ΓA (i1, f1) (i2, f2)
        | (Sum.inr j1, g1), (Sum.inr j2, g2) => ΓB (j1, g1) (j2, g2)
        | (Sum.inl i1, f1), (Sum.inr j2, g2) =>
            c12 * (vA (i1, f1) * vB (j2, g2) + uA (i1, f1) * uB (j2, g2))
        | (Sum.inr j1, g1), (Sum.inl i2, f2) =>
            c12 * (vA (i2, f2) * vB (j1, g1) + uA (i2, f2) * uB (j1, g1))
    have hΓ_symm : Γ.IsSymm := by
      ext ⟨i | i, f⟩ ⟨j | j, g⟩
      · simpa [Γ] using (sympSplitMatrix_isSymm xA yA (a0 / |a|) (a0 / |a|) 1).apply (i, f) (j, g)
      · simp [Γ]
      · simp [Γ]
      · simpa [Γ] using (sympSplitMatrix_isSymm xB yB (b0 / |b|) (b0 / |b|) 1).apply (i, f) (j, g)
    have hΓ_quad : ∀ r s : (μ ⊕ ν) × Fin 2 → ℝ,
        let rA : μ × Fin 2 → ℝ := fun p ↦ r (Sum.inl p.1, p.2)
        let sA' : μ × Fin 2 → ℝ := fun p ↦ s (Sum.inl p.1, p.2)
        let rB : ν × Fin 2 → ℝ := fun p ↦ r (Sum.inr p.1, p.2)
        let sB' : ν × Fin 2 → ℝ := fun p ↦ s (Sum.inr p.1, p.2)
        r ⬝ᵥ Γ *ᵥ s =
          a0 * ((vA ⬝ᵥ rA) * (vA ⬝ᵥ sA') + (uA ⬝ᵥ rA) * (uA ⬝ᵥ sA')) / |a| +
          b0 * ((vB ⬝ᵥ rB) * (vB ⬝ᵥ sB') + (uB ⬝ᵥ rB) * (uB ⬝ᵥ sB')) / |b| +
          c12 * ((vA ⬝ᵥ rA) * (vB ⬝ᵥ sB') + (vA ⬝ᵥ sA') * (vB ⬝ᵥ rB) +
            ((uA ⬝ᵥ rA) * (uB ⬝ᵥ sB') + (uA ⬝ᵥ sA') * (uB ⬝ᵥ rB))) +
          QA rA ⬝ᵥ QA sA' + QB rB ⬝ᵥ QB sB' := by
      intro r s rA sA' rB sB'
      conv_lhs =>
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
          mul_add, Finset.sum_add_distrib]
      have hAA : (∑ x_1 : μ, ∑ x_2 : Fin 2, r (Sum.inl x_1, x_2) *
          ∑ x_3 : μ, ∑ x_4 : Fin 2, Γ (Sum.inl x_1, x_2) (Sum.inl x_3, x_4) *
            s (Sum.inl x_3, x_4)) =
          a0 * ((vA ⬝ᵥ rA) * (vA ⬝ᵥ sA') + (uA ⬝ᵥ rA) * (uA ⬝ᵥ sA')) / |a| +
          QA rA ⬝ᵥ QA sA' := by
        have hq := sympSplitMatrix_quad xA yA (a0 / |a|) (a0 / |a|) 1 rA sA'
        have hl : rA ⬝ᵥ ΓA *ᵥ sA' = (∑ x_1 : μ, ∑ x_2 : Fin 2, r (Sum.inl x_1, x_2) *
            ∑ x_3 : μ, ∑ x_4 : Fin 2, Γ (Sum.inl x_1, x_2) (Sum.inl x_3, x_4) *
              s (Sum.inl x_3, x_4)) := by
          simp [Γ, rA, sA', dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
        rw [← hl, hq]; ring
      have hBB : (∑ x_1 : ν, ∑ x_2 : Fin 2, r (Sum.inr x_1, x_2) *
          ∑ x_3 : ν, ∑ x_4 : Fin 2, Γ (Sum.inr x_1, x_2) (Sum.inr x_3, x_4) *
            s (Sum.inr x_3, x_4)) =
          b0 * ((vB ⬝ᵥ rB) * (vB ⬝ᵥ sB') + (uB ⬝ᵥ rB) * (uB ⬝ᵥ sB')) / |b| +
          QB rB ⬝ᵥ QB sB' := by
        have hq := sympSplitMatrix_quad xB yB (b0 / |b|) (b0 / |b|) 1 rB sB'
        have hl : rB ⬝ᵥ ΓB *ᵥ sB' = (∑ x_1 : ν, ∑ x_2 : Fin 2, r (Sum.inr x_1, x_2) *
            ∑ x_3 : ν, ∑ x_4 : Fin 2, Γ (Sum.inr x_1, x_2) (Sum.inr x_3, x_4) *
              s (Sum.inr x_3, x_4)) := by
          simp [Γ, rB, sB', dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
        rw [← hl, hq]; ring
      have hAB : (∑ x_1 : μ, ∑ x_2 : Fin 2, r (Sum.inl x_1, x_2) *
          ∑ x_3 : ν, ∑ x_4 : Fin 2, Γ (Sum.inl x_1, x_2) (Sum.inr x_3, x_4) *
            s (Sum.inr x_3, x_4)) =
          c12 * ((vA ⬝ᵥ rA) * (vB ⬝ᵥ sB') + (uA ⬝ᵥ rA) * (uB ⬝ᵥ sB')) := by
        simpa [Γ, rA, sB', Fintype.sum_prod_type] using sum_rank2_cross c12 vA uA rA vB uB sB'
      have hBA : (∑ x_1 : ν, ∑ x_2 : Fin 2, r (Sum.inr x_1, x_2) *
          ∑ x_3 : μ, ∑ x_4 : Fin 2, Γ (Sum.inr x_1, x_2) (Sum.inl x_3, x_4) *
            s (Sum.inl x_3, x_4)) =
          c12 * ((vA ⬝ᵥ sA') * (vB ⬝ᵥ rB) + (uA ⬝ᵥ sA') * (uB ⬝ᵥ rB)) := by
        have h := sum_rank2_cross c12 vB uB rB vA uA sA'
        have h' : (∑ i : ν × Fin 2, rB i * ∑ j : μ × Fin 2,
            (c12 * (vA j * vB i + uA j * uB i)) * sA' j) =
            c12 * ((vA ⬝ᵥ sA') * (vB ⬝ᵥ rB) + (uA ⬝ᵥ sA') * (uB ⬝ᵥ rB)) := by
          calc (∑ i : ν × Fin 2, rB i * ∑ j : μ × Fin 2,
                (c12 * (vA j * vB i + uA j * uB i)) * sA' j)
              = ∑ i : ν × Fin 2, rB i * ∑ j : μ × Fin 2,
                  (c12 * (vB i * vA j + uB i * uA j)) * sA' j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
            _ = c12 * ((vB ⬝ᵥ rB) * (vA ⬝ᵥ sA') + (uB ⬝ᵥ rB) * (uA ⬝ᵥ sA')) := h
            _ = c12 * ((vA ⬝ᵥ sA') * (vB ⬝ᵥ rB) + (uA ⬝ᵥ sA') * (uB ⬝ᵥ rB)) := by ring
        simpa [Γ, sA', rB, Fintype.sum_prod_type] using h'
      rw [hAA, hAB, hBA, hBB]
      ring
    have hpsd_gen : ∀ u : ℝ, u = 0 ∨ u = 1 →
        ∀ z : (μ ⊕ ν) × Fin 2 → ℂ,
          let zA : μ × Fin 2 → ℂ := fun p ↦ z (Sum.inl p.1, p.2)
          let zB : ν × Fin 2 → ℂ := fun p ↦ z (Sum.inr p.1, p.2)
          2 * |u * ((fun i ↦ (zA i).re) ⬝ᵥ Jm *ᵥ (fun i ↦ (zA i).im)) +
            ((fun i ↦ (zB i).re) ⬝ᵥ Jn *ᵥ (fun i ↦ (zB i).im))| ≤
          (fun i ↦ (z i).re) ⬝ᵥ Γ *ᵥ (fun i ↦ (z i).re) +
          (fun i ↦ (z i).im) ⬝ᵥ Γ *ᵥ (fun i ↦ (z i).im) := by
      intro u hu z zA zB
      set pA : μ × Fin 2 → ℝ := fun i ↦ (zA i).re
      set sA' : μ × Fin 2 → ℝ := fun i ↦ (zA i).im
      set pB : ν × Fin 2 → ℝ := fun i ↦ (zB i).re
      set sB' : ν × Fin 2 → ℝ := fun i ↦ (zB i).im
      have hu2 : u ^ 2 ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
      have hb_cond : |1 - u * s0 ^ 2 / (a0 ^ 2 - u ^ 2)| ≤
          b0 - a0 * s0 ^ 2 / (a0 ^ 2 - u ^ 2) := by
        rcases hu with rfl | rfl
        · exact hb_cond2
        · exact hb_cond1
      let z1 : ℂ := ⟨(vA ⬝ᵥ pA) / Real.sqrt |a|, (vA ⬝ᵥ sA') / Real.sqrt |a|⟩
      let z2 : ℂ := ⟨(-sA * (uA ⬝ᵥ pA)) / Real.sqrt |a|, (-sA * (uA ⬝ᵥ sA')) / Real.sqrt |a|⟩
      let w1 : ℂ := ⟨(vB ⬝ᵥ pB) / Real.sqrt |b|, (vB ⬝ᵥ sB') / Real.sqrt |b|⟩
      let w2 : ℂ := ⟨(sA * (uB ⬝ᵥ pB)) / Real.sqrt |b|, (sA * (uB ⬝ᵥ sB')) / Real.sqrt |b|⟩
      have h4p := four_by_four_herm_psd hR_gt hu2 hb_cond z1 z2 w1 w2
      have h4n := four_by_four_herm_psd hR_gt hu2 hb_cond (star z1) (star z2) (star w1) (star w2)
      have hsqa : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt (le_of_lt ha_pos)
      have hsqb : Real.sqrt |b| ^ 2 = |b| := Real.sq_sqrt (le_of_lt hb_pos)
      have hsqab : Real.sqrt |a| * Real.sqrt |b| = Real.sqrt (|a| * |b|) :=
        (Real.sqrt_mul (le_of_lt ha_pos) |b|).symm
      have hne_a : Real.sqrt |a| ≠ 0 := Real.sqrt_ne_zero'.mpr ha_pos
      have hne_b : Real.sqrt |b| ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
      have hz_norm : a0 * (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) =
          a0 * ((vA ⬝ᵥ pA) ^ 2 + (uA ⬝ᵥ pA) ^ 2 + (vA ⬝ᵥ sA') ^ 2 + (uA ⬝ᵥ sA') ^ 2) / |a| := by
        simp only [z1, z2]; field_simp; rw [hsqa, hsA_sq]; ring
      have hw_norm : b0 * (w1.re ^ 2 + w1.im ^ 2 + w2.re ^ 2 + w2.im ^ 2) =
          b0 * ((vB ⬝ᵥ pB) ^ 2 + (uB ⬝ᵥ pB) ^ 2 + (vB ⬝ᵥ sB') ^ 2 + (uB ⬝ᵥ sB') ^ 2) / |b| := by
        simp only [w1, w2]; field_simp; rw [hsqb, hsA_sq]; ring
      have hzw_cross :
          2 * s0 * (z1.re * w1.re + z1.im * w1.im - (z2.re * w2.re + z2.im * w2.im)) =
          2 * c12 * ((vA ⬝ᵥ pA) * (vB ⬝ᵥ pB) + ((uA ⬝ᵥ pA) * (uB ⬝ᵥ pB))) +
          2 * c12 * ((vA ⬝ᵥ sA') * (vB ⬝ᵥ sB') + ((uA ⬝ᵥ sA') * (uB ⬝ᵥ sB'))) := by
        simp only [z1, z2, w1, w2, c12]; rw [← hsqab]; field_simp; rw [hsA_sq]; ring
      have hz_symp : z1.re * z2.im - z2.re * z1.im =
          (1 / a) * ((uA ⬝ᵥ pA) * (vA ⬝ᵥ sA') - (vA ⬝ᵥ pA) * (uA ⬝ᵥ sA')) := by
        simp only [z1, z2]
        have ha_eq : |a| = sA * a := hsA_abs.symm
        field_simp; rw [hsqa, ha_eq]; ring
      have hw_symp : w1.re * w2.im - w2.re * w1.im =
          (1 / b) * ((uB ⬝ᵥ pB) * (vB ⬝ᵥ sB') - (vB ⬝ᵥ pB) * (uB ⬝ᵥ sB')) := by
        simp only [w1, w2]
        have hb_eq : |b| = (-sA) * b := hsB_abs.symm
        field_simp; rw [hsqb, hb_eq]; ring
      have hcsA : 2 * |QA pA ⬝ᵥ Jm *ᵥ QA sA'| ≤ QA pA ⬝ᵥ QA pA + QA sA' ⬝ᵥ QA sA' :=
        two_mul_abs_dotProduct_sympForm_le (QA pA) (QA sA')
      have hcsB : 2 * |QB pB ⬝ᵥ Jn *ᵥ QB sB'| ≤ QB pB ⬝ᵥ QB pB + QB sB' ⬝ᵥ QB sB' :=
        two_mul_abs_dotProduct_sympForm_le (QB pB) (QB sB')
      rw [hpJsA pA sA', hpJsB pB sB', ← hz_symp, ← hw_symp]
      rw [hΓ_quad (fun i ↦ (z i).re) (fun i ↦ (z i).re),
        hΓ_quad (fun i ↦ (z i).im) (fun i ↦ (z i).im)]
      have hpA_eq : (fun p : μ × Fin 2 ↦ (z (Sum.inl p.1, p.2)).re) = pA := rfl
      have hsA_eq : (fun p : μ × Fin 2 ↦ (z (Sum.inl p.1, p.2)).im) = sA' := rfl
      have hpB_eq : (fun p : ν × Fin 2 ↦ (z (Sum.inr p.1, p.2)).re) = pB := rfl
      have hsB_eq : (fun p : ν × Fin 2 ↦ (z (Sum.inr p.1, p.2)).im) = sB' := rfl
      rw [hpA_eq, hsA_eq, hpB_eq, hsB_eq]
      simp only [← sq]
      have hz_norm2 :
          a0 * ((vA ⬝ᵥ pA) ^ 2 + (uA ⬝ᵥ pA) ^ 2) / |a| +
          a0 * ((vA ⬝ᵥ sA') ^ 2 + (uA ⬝ᵥ sA') ^ 2) / |a| =
          a0 * (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) := by
        rw [hz_norm]; ring
      have hw_norm2 :
          b0 * ((vB ⬝ᵥ pB) ^ 2 + (uB ⬝ᵥ pB) ^ 2) / |b| +
          b0 * ((vB ⬝ᵥ sB') ^ 2 + (uB ⬝ᵥ sB') ^ 2) / |b| =
          b0 * (w1.re ^ 2 + w1.im ^ 2 + w2.re ^ 2 + w2.im ^ 2) := by
        rw [hw_norm]; ring
      have hzw_cross2 :
          c12 * (vA ⬝ᵥ pA * vB ⬝ᵥ pB + vA ⬝ᵥ pA * vB ⬝ᵥ pB +
            (uA ⬝ᵥ pA * uB ⬝ᵥ pB + uA ⬝ᵥ pA * uB ⬝ᵥ pB)) +
          c12 * (vA ⬝ᵥ sA' * vB ⬝ᵥ sB' + vA ⬝ᵥ sA' * vB ⬝ᵥ sB' +
            (uA ⬝ᵥ sA' * uB ⬝ᵥ sB' + uA ⬝ᵥ sA' * uB ⬝ᵥ sB')) =
          2 * s0 * (z1.re * w1.re + z1.im * w1.im - (z2.re * w2.re + z2.im * w2.im)) := by
        rw [hzw_cross]; ring
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h4n
      have habs_split : |u * ((z1.re * z2.im - z2.re * z1.im) + QA pA ⬝ᵥ Jm *ᵥ QA sA') +
          ((w1.re * w2.im - w2.re * w1.im) + QB pB ⬝ᵥ Jn *ᵥ QB sB')| ≤
          |u * (z1.re * z2.im - z2.re * z1.im) + (w1.re * w2.im - w2.re * w1.im)| +
          |u * (QA pA ⬝ᵥ Jm *ᵥ QA sA')| + |QB pB ⬝ᵥ Jn *ᵥ QB sB'| := by
        calc |u * ((z1.re * z2.im - z2.re * z1.im) + QA pA ⬝ᵥ Jm *ᵥ QA sA') +
              ((w1.re * w2.im - w2.re * w1.im) + QB pB ⬝ᵥ Jn *ᵥ QB sB')|
            = |(u * (z1.re * z2.im - z2.re * z1.im) + (w1.re * w2.im - w2.re * w1.im)) +
              (u * (QA pA ⬝ᵥ Jm *ᵥ QA sA') + QB pB ⬝ᵥ Jn *ᵥ QB sB')| := by ring_nf
          _ ≤ |u * (z1.re * z2.im - z2.re * z1.im) + (w1.re * w2.im - w2.re * w1.im)| +
              |u * (QA pA ⬝ᵥ Jm *ᵥ QA sA') + QB pB ⬝ᵥ Jn *ᵥ QB sB'| := abs_add_le _ _
          _ ≤ |u * (z1.re * z2.im - z2.re * z1.im) + (w1.re * w2.im - w2.re * w1.im)| +
              (|u * (QA pA ⬝ᵥ Jm *ᵥ QA sA')| + |QB pB ⬝ᵥ Jn *ᵥ QB sB'|) := by
              gcongr; exact abs_add_le _ _
          _ = _ := by ring
      have huQA : |u * (QA pA ⬝ᵥ Jm *ᵥ QA sA')| ≤ |QA pA ⬝ᵥ Jm *ᵥ QA sA'| := by
        rcases hu with rfl | rfl <;> simp
      have h4pm : 2 * |u * (z1.re * z2.im - z2.re * z1.im) + (w1.re * w2.im - w2.re * w1.im)| ≤
          a0 * (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) +
          b0 * (w1.re ^ 2 + w1.im ^ 2 + w2.re ^ 2 + w2.im ^ 2) +
          2 * s0 * (z1.re * w1.re + z1.im * w1.im - (z2.re * w2.re + z2.im * w2.im)) := by
        rcases abs_choice (u * (z1.re * z2.im - z2.re * z1.im) +
            (w1.re * w2.im - w2.re * w1.im)) with h | h <;> rw [h] <;> linarith
      linarith
    have hunc : (Γ.map Complex.ofReal + Complex.I •
        (sympForm (μ ⊕ ν)).map Complex.ofReal).PosSemidef := by
      rw [posSemidef_ofReal_add_I_smul_iff hΓ_symm (sympForm_transpose (μ ⊕ ν))]
      intro z
      rw [re_dotProduct_mulVec_ofReal Γ z, norm_sympForm_quad_eq z, sympForm_sum_split]
      have h1 := hpsd_gen 1 (Or.inr rfl) z
      simpa only [one_mul] using h1
    let ρ : GaussianState (μ ⊕ ν) := ⟨Γ, 0, hΓ_symm, hunc⟩
    have hUS : IsUnsteerableAB ρ := by
      rw [isUnsteerableAB_iff_quadForm]
      intro z
      rw [re_dotProduct_mulVec_ofReal Γ z, norm_partSympAB_quad_eq z]
      have h0 := hpsd_gen 0 (Or.inl rfl) z
      simpa only [zero_mul, zero_add] using h0
    refine ⟨ρ, hUS, ?_⟩
    rw [re_dotProduct_mulVec_ofReal Γ w,
      hΓ_quad (fun i ↦ (w i).re) (fun i ↦ (w i).re),
      hΓ_quad (fun i ↦ (w i).im) (fun i ↦ (w i).im)]
    have hxA_eq : (fun p : μ × Fin 2 ↦ (w (Sum.inl p.1, p.2)).re) = xA := rfl
    have hyA_eq : (fun p : μ × Fin 2 ↦ (w (Sum.inl p.1, p.2)).im) = yA := rfl
    have hxB_eq : (fun p : ν × Fin 2 ↦ (w (Sum.inr p.1, p.2)).re) = xB := rfl
    have hyB_eq : (fun p : ν × Fin 2 ↦ (w (Sum.inr p.1, p.2)).im) = yB := rfl
    obtain ⟨huxA, hvyA, hvxA, huyA⟩ := skew_quad_dot_props xA yA
    obtain ⟨huxB, hvyB, hvxB, huyB⟩ := skew_quad_dot_props xB yB
    change _ = _ at hvxA huyA hvxB huyB
    rw [hxA_eq, hyA_eq, hxB_eq, hyB_eq, hQxA, hQyA, hQxB, hQyB,
      dotProduct_zero, dotProduct_zero, huxA, hvyA, hvxA, huyA, huxB, hvyB, hvxB, huyB]
    have hsqab : Real.sqrt (|a| * |b|) = Real.sqrt |a| * Real.sqrt |b| :=
      Real.sqrt_mul (le_of_lt ha_pos) |b|
    have hne_a : Real.sqrt |a| ≠ 0 := Real.sqrt_ne_zero'.mpr ha_pos
    have hne_b : Real.sqrt |b| ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
    have ha_sq : a * a = |a| * |a| := (abs_mul_abs_self a).symm
    have hb_sq : b * b = |b| * |b| := (abs_mul_abs_self b).symm
    have hcross_val : c12 * (a * b + 0 + (0 + (-a) * (-b))) = -2 * R * |a| := by
      simp only [c12, s0, ratio]
      have hrt : Real.sqrt (|a| / |b|) = Real.sqrt |a| / Real.sqrt |b| :=
        Real.sqrt_div (le_of_lt ha_pos) |b|
      rw [hsqab, hrt]
      have h2 : a * b = -(|a| * |b|) := by
        have h3 : (sA * a) * ((-sA) * b) = |a| * |b| := by rw [hsA_abs, hsB_abs]
        rw [show (sA * a) * ((-sA) * b) = -(sA ^ 2 * (a * b)) by ring, hsA_sq, one_mul] at h3
        linarith
      rw [show a * b + 0 + (0 + (-a) * (-b)) = 2 * (a * b) by ring, h2]
      have hsq_b : Real.sqrt |b| ^ 2 = |b| := Real.sq_sqrt (le_of_lt hb_pos)
      field_simp; rw [hsq_b]
    have htermA : (a0 * (a * a + 0) / |a| + 0) + (a0 * (0 + (-a) * (-a)) / |a| + 0) =
        2 * R * |a| := by
      simp only [a0]; rw [ha_sq]; field_simp; rw [← sq_abs a]; ring
    have htermB : (b0 * (b * b + 0) / |b| + 0) + (b0 * (0 + (-b) * (-b)) / |b| + 0) =
        2 * b0 * |b| := by
      rw [hb_sq]; field_simp; rw [← sq_abs b]; ring
    have hrat : ratio * |b| = |a| := div_mul_cancel₀ _ (ne_of_gt hb_pos)
    have hsA_abs1 : |-sA| = 1 := by by_cases h : 0 < a <;> simp [sA, h]
    have hbound := unsteerable_approx_bound ha_pos hb_pos hε hsA_abs hsB_abs hsA_abs1
    calc (a0 * (a * a + 0 * 0) / |a| + b0 * (b * b + 0 * 0) / |b| +
            c12 * (a * b + a * b + (0 * 0 + 0 * 0)) + 0 + 0) +
          (a0 * (0 * 0 + -a * -a) / |a| + b0 * (0 * 0 + -b * -b) / |b| +
            c12 * (0 * 0 + 0 * 0 + (-a * -b + -a * -b)) + 0 + 0)
        = (a0 * (a * a + 0) / |a| + 0) + (a0 * (0 + (-a) * (-a)) / |a| + 0) +
            ((b0 * (b * b + 0) / |b| + 0) + (b0 * (0 + (-b) * (-b)) / |b| + 0)) +
            2 * (c12 * (a * b + 0 + (0 + (-a) * (-b)))) := by ring
      _ = 2 * R * |a| + 2 * b0 * |b| + 2 * (-2 * R * |a|) := by rw [htermA, htermB, hcross_val]
      _ = 2 * (ratio * (R ^ 3 / (R ^ 2 - 1)) +
            max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1) * |b| - 2 * R * |a| := by dsimp [b0]; ring
      _ = 2 * (ratio * |b| * (R ^ 3 / (R ^ 2 - 1)) - R * |a|) +
            2 * max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1 * |b| := by ring
      _ = 2 * |a| * R / (R ^ 2 - 1) + 2 * max |1 - ratio * (R ^ 2 / (R ^ 2 - 1))| 1 * |b| := by
            rw [hrat]; have hR2_ne : R ^ 2 - 1 ≠ 0 := ne_of_gt hR2_sub_pos; field_simp; ring
      _ < max (2 * |a + b|) (2 * |b|) + ε := hbound
  · have habs : |a + b| = |a| + |b| := by
      rcases lt_trichotomy a 0 with ha | ha0 | ha
      · have hb : b ≤ 0 := by nlinarith
        rw [abs_of_neg ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]
        ring
      · rw [ha0, zero_add, abs_zero, zero_add]
      · have hb : 0 ≤ b := by nlinarith
        rw [abs_of_pos ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
    have hmax : max (2 * |a + b|) (2 * |b|) = 2 * |a| + 2 * |b| := by
      rw [habs, mul_add]
      exact max_eq_left (by linarith [abs_nonneg a])
    rw [hmax]
    obtain ⟨ρA, hρA⟩ := GaussianState.exists_quadForm_lt_add μ wA (half_pos hε)
    obtain ⟨ρB, hρB⟩ := GaussianState.exists_quadForm_lt_add ν wB (half_pos hε)
    rw [norm_sympForm_quad_eq wA] at hρA
    rw [norm_sympForm_quad_eq wB] at hρB
    refine ⟨ρA.prod ρB, prod_isUnsteerableAB ρA ρB, ?_⟩
    have hre : (star w ⬝ᵥ (ρA.prod ρB).cov.map Complex.ofReal *ᵥ w).re =
        (star wA ⬝ᵥ ρA.cov.map Complex.ofReal *ᵥ wA).re +
        (star wB ⬝ᵥ ρB.cov.map Complex.ofReal *ᵥ wB).re := by
      rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
      have hreal : ∀ u : (μ ⊕ ν) × Fin 2 → ℝ,
          u ⬝ᵥ (ρA.prod ρB).cov *ᵥ u =
            (fun p ↦ u (Sum.inl p.1, p.2)) ⬝ᵥ ρA.cov *ᵥ (fun p ↦ u (Sum.inl p.1, p.2)) +
              (fun q ↦ u (Sum.inr q.1, q.2)) ⬝ᵥ ρB.cov *ᵥ (fun q ↦ u (Sum.inr q.1, q.2)) := by
        intro u
        simp only [GaussianState.prod_cov, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          Fintype.sum_sum_type, Matrix.submatrix_apply, bipartitePhaseEquiv_inl,
          bipartitePhaseEquiv_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add]
      rw [hreal (fun p ↦ (w p).re), hreal (fun p ↦ (w p).im)]
      simp only [wA, wB]
      ring
    rw [hre]
    linarith

/-- Exact quadratic-form infimum over $A \to B$ Gaussian unsteerable states:
$\inf_{\rho \in \mathcal{GS}^{(\mu,\nu)}_{\mathcal{US}(A \to B)}}
\mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w}) =
\max(\|\mathbf{w}^{\dagger}(\Omega_\mu \oplus \Omega_\nu)\mathbf{w}\|,
\|\mathbf{w}^{\dagger}(0_{2|\mu|} \oplus \Omega_\nu)\mathbf{w}\|)$. -/
theorem sInf_quadForm_unsteerableAB (μ ν : Type*)
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    sInf { r : ℝ | ∃ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB ρ ∧
      r = (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re } =
      max ‖star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖
          ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ := by
  refine IsGLB.csInf_eq ⟨?_, ?_⟩
    ⟨_, ⟨(GaussianState.vacuum μ).prod (GaussianState.vacuum ν),
      prod_isUnsteerableAB (GaussianState.vacuum μ) (GaussianState.vacuum ν), rfl⟩⟩
  · rintro r ⟨ρ, hUS, rfl⟩
    exact le_max_quadForm_of_unsteerableAB hUS w
  · intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨ρ, hUS, hρ⟩ := exists_quadForm_lt_add_of_unsteerableAB μ ν w (sub_pos.mpr hlt)
    have hmem : b ≤ (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re := hb ⟨ρ, hUS, rfl⟩
    linarith

/-- Exact quadratic-form infimum over $B \to A$ Gaussian unsteerable states:
$\inf_{\rho \in \mathcal{GS}^{(\mu,\nu)}_{\mathcal{US}(B \to A)}}
\mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w}) =
\max(\|\mathbf{w}^{\dagger}(\Omega_\mu \oplus \Omega_\nu)\mathbf{w}\|,
\|\mathbf{w}^{\dagger}(\Omega_\mu \oplus 0_{2|\nu|})\mathbf{w}\|)$. -/
theorem sInf_quadForm_unsteerableBA (μ ν : Type*)
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    sInf { r : ℝ | ∃ ρ : GaussianState (μ ⊕ ν), IsUnsteerableBA ρ ∧
      r = (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re } =
      max ‖star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖
          ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ := by
  let e : (ν ⊕ μ) × Fin 2 ≃ (μ ⊕ ν) × Fin 2 :=
    Equiv.prodCongr (Equiv.sumComm ν μ) (.refl _)
  have hsInf := sInf_quadForm_unsteerableAB ν μ (w ∘ e)
  have hset : { r : ℝ | ∃ ρ : GaussianState (ν ⊕ μ), IsUnsteerableAB ρ ∧
      r = (star (w ∘ e) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ (w ∘ e)).re } =
      { r : ℝ | ∃ ρ : GaussianState (μ ⊕ ν), IsUnsteerableBA ρ ∧
      r = (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re } := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨ρ, hUS, rfl⟩
      refine ⟨ρ.swap, (isUnsteerableBA_iff_swap ρ.swap).mpr ?_, ?_⟩
      · simpa only [GaussianState.swap_swap] using hUS
      · rw [GaussianState.swap_cov]
        have he_eq : Equiv.prodCongr (Equiv.sumComm μ ν) (.refl (Fin 2)) = e.symm := rfl
        rw [he_eq]
        exact (re_dotProduct_submatrix_equiv ρ.cov e.symm w).symm
    · rintro ⟨ρ, hUS, rfl⟩
      refine ⟨ρ.swap, (isUnsteerableBA_iff_swap ρ).mp hUS, ?_⟩
      have hsub := re_dotProduct_submatrix_equiv ρ.cov e (w ∘ e)
      have hcomp : (w ∘ e) ∘ e.symm = w := by ext x; simp
      rw [hcomp] at hsub
      rw [GaussianState.swap_cov]
      exact hsub.symm
  have hnorm1 : ‖star (w ∘ e) ⬝ᵥ (sympForm (ν ⊕ μ)).map Complex.ofReal *ᵥ (w ∘ e)‖ =
      ‖star w ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖ := by
    rw [norm_sympForm_quad_eq (w ∘ e), norm_sympForm_quad_eq w]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
      (Equiv.sum_comp e fun x ↦ (w x).re * ∑ y, sympForm (μ ⊕ ν) x y * (w y).im)
    congr 1
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
      (Equiv.sum_comp e fun y ↦ sympForm (μ ⊕ ν) (e x) y * (w y).im)
    congr 1
    rcases x with ⟨i | i, a⟩ <;> rcases y with ⟨j | j, b⟩ <;> simp [e]
  have hnorm2 : ‖star (w ∘ e) ⬝ᵥ (partSympAB ν μ).map Complex.ofReal *ᵥ (w ∘ e)‖ =
      ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ := by
    rw [dotProduct_mulVec_skew_complex (partSympAB_transpose ν μ),
      dotProduct_mulVec_skew_complex (partSympBA_transpose μ ν),
      norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_ofNat]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
      (Equiv.sum_comp e fun x ↦ (w x).re * ∑ y, partSympBA μ ν x y * (w y).im)
    congr 1
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
      (Equiv.sum_comp e fun y ↦ partSympBA μ ν (e x) y * (w y).im)
    congr 1
    rcases x with ⟨i | i, a⟩ <;> rcases y with ⟨j | j, b⟩ <;> simp [e]
  rw [hset, hnorm1, hnorm2] at hsInf
  exact hsInf

end

end Papers.arxiv_2511_05003
