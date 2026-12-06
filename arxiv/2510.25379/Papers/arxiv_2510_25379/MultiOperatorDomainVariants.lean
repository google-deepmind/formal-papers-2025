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

public import Papers.arxiv_2510_25379.MultiOperatorScaling
public import Papers.arxiv_2510_25379.SingleOperatorUniform

/-!
# Multi-Operator Scaling Variants with Distinct Input Domains (Remark 3.19, Cases III & I)

Formalizes the quantitative multi-operator scaling laws from `Remark 3.19` (`Tables 3–4`, Cases III
and I) of Weihs–Sun–Zhang–Schaeffer (`arXiv:2510.25379v1`), under standard Lean axioms:
- `exists_mno_scaling_approx_shared_range` (Case III: distinct `U^{(α)}`, shared `V`).
- `exists_mno_scaling_approx_distinct` (Case I: distinct `U^{(α)}` and distinct `V^{(α)}`).

For `DeepMNO` realizations with shared `U` (Cases IV & II) and the AC selection counterexample,
see `Papers.«arxiv-2510.25379».MultiOperatorVariants`.

## Main declarations

- `exists_mno_scaling_approx_shared_range`, `exists_mno_scaling_approx_distinct`.
-/

public section

namespace Papers.arxiv_2510_25379

open MeasureTheory NeuralNetwork Set

/-! ### Section 1: Private Scaling, Transport, and Error-Combination Helpers -/

private lemma rpow_neg_add_one''' {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma ceil_max_le''' {k : ℕ} (hk2 : k ≤ 2) {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((max k ⌈A / ε⌉₊ : ℕ) : ℝ) ≤ (A + 1) * ε⁻¹ := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hceil : (⌈A / ε⌉₊ : ℝ) ≤ A * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / ε)).le
  push_cast
  exact max_le (le_trans (Nat.cast_le.mpr hk2) (by nlinarith only [hA, hinv2])) (by linarith)

private lemma half_eps_bounds''' {d : ℕ} (hd : 1 ≤ d) {C_L C_K C_κ : ℝ} (hCL : 0 ≤ C_L)
    (hCK : 0 ≤ C_K) {L K : ℕ} {κ ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hL : (L : ℝ) ≤ C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)))
    (hK : (K : ℝ) ≤ C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)))
    (hκ : κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * (ε / 2) ^ (-(d : ℝ) - 1)) :
    (L : ℝ) ≤ 2 * C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
    (K : ℝ) ≤ 2 * C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
    κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * (2 : ℝ) ^ ((d : ℝ) + 1) * ε ^ (-(d : ℝ) - 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hlog_half : Real.log ((ε / 2)⁻¹) ≤ 2 * Real.log (ε⁻¹) := by
    rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
    linarith [Real.log_le_log (by norm_num) hinv2]
  have h1 : 0 ≤ (d : ℝ) ^ 2 * Real.log d := mul_nonneg (sq_nonneg _) (Real.log_nonneg hd1)
  have hlogS : (d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹) ≤
      2 * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) := by
    linarith [mul_le_mul_of_nonneg_left hlog_half (sq_nonneg (d : ℝ))]
  have hpow : (ε / 2) ^ (-(d : ℝ) - 1) = (2 : ℝ) ^ ((d : ℝ) + 1) * ε ^ (-(d : ℝ) - 1) := by
    rw [rpow_neg_add_one''' (half_pos hε), rpow_neg_add_one''' hε,
      show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le)]
  exact ⟨hL.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlogS hCL]),
    hK.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlogS hCK]),
    hκ.trans_eq (by rw [hpow]; ring)⟩

private lemma compose_grid_mul_le''' {d n_c N : ℕ} (hn_c : 1 ≤ n_c) {C' M_N ε : ℝ}
    (hC' : 0 ≤ C') (hMN : 0 ≤ M_N) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hN : (N : ℝ) ≤ M_N * ε⁻¹) :
    ((max 2 ⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℕ) : ℝ) ≤
      (2 * C' * M_N ^ d + 1) * Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) := by
  have hsqrt1 : 1 ≤ Real.sqrt n_c :=
    (Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt (by exact_mod_cast hn_c))
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hε_inv_pow : (ε⁻¹) ^ ((d : ℝ) + 1) = ε ^ (-(d : ℝ) - 1) := (rpow_neg_add_one''' hε d).symm
  have hε_pow : (2 : ℝ) ≤ ε ^ (-(d : ℝ) - 1) := by
    rw [← hε_inv_pow, ← Real.rpow_one (2 : ℝ)]
    exact (Real.rpow_le_rpow (by norm_num) hinv2 zero_le_one).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hinv2]) (by linarith))
  have hprod_ge2 : 2 ≤ Real.sqrt n_c * ε ^ (-(d : ℝ) - 1) :=
    (one_mul (2 : ℝ)).symm.le.trans (mul_le_mul hsqrt1 hε_pow (by norm_num) (by positivity))
  have hceil : (⌈2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε⌉₊ : ℝ) ≤
      2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d / ε)).le
  have hnum : 2 * C' * Real.sqrt n_c * (N : ℝ) ^ d * ε⁻¹ ≤
      2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hN d
    have heq : (ε⁻¹) ^ d * ε⁻¹ = (ε⁻¹) ^ ((d : ℝ) + 1) := by
      rw [← Real.rpow_natCast (ε⁻¹) d, Real.rpow_add (inv_pos.mpr hε), Real.rpow_one]
    have h1 : 2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by
      calc 2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * (M_N * ε⁻¹) ^ d * ε⁻¹ := by gcongr
        _ = 2 * M_N ^ d * ((ε⁻¹) ^ d * ε⁻¹) := by rw [mul_pow]; ring
        _ = 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by rw [heq]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C' * Real.sqrt n_c)).trans_eq'
      (by ring) |>.trans_eq (by rw [hε_inv_pow]; ring)
  push_cast; refine max_le ?_ ?_
  · rw [mul_assoc]; exact (by linarith only [hprod_ge2] : (2 : ℝ) ≤ 1 * _).trans
      (mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ 2 * C' * M_N ^ d by positivity])
        (by positivity))
  · linarith only [hceil, hnum, hprod_ge2, (show (2 * C' * M_N ^ d + 1) * Real.sqrt n_c *
      ε ^ (-(d : ℝ) - 1) = 2 * C' * M_N ^ d * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) +
      1 * (Real.sqrt n_c * ε ^ (-(d : ℝ) - 1)) by ring)]

private lemma compose_eps_div_bounds''' {m d N L_2 K_2 : ℕ} {C_L C_K C_κ M_N κ_2 ε : ℝ}
    (hCL : 0 ≤ C_L) (hCK : 0 ≤ C_K) (hCκ : 0 ≤ C_κ) (hMN : 1 ≤ M_N) (hN1 : 1 ≤ N)
    (hε : 0 < ε) (hN : (N : ℝ) ≤ M_N * ε⁻¹)
    (hL : (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * Real.log ((ε / (2 * (N : ℝ) ^ d))⁻¹)))
    (hK : (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * Real.log ((ε / (2 * (N : ℝ) ^ d))⁻¹)))
    (hκ : κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (ε / (2 * (N : ℝ) ^ d)) ^ (-(m : ℝ) - 1)) :
    (L_2 : ℝ) ≤ C_L * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) ∧
    (K_2 : ℝ) ≤ C_K * ((m : ℝ) ^ 2 * Real.log m +
      (m : ℝ) ^ 2 * ((d : ℝ) + 1) * Real.log (ε⁻¹) + (m : ℝ) ^ 2 * Real.log (2 * M_N ^ d)) ∧
    κ_2 ≤ C_κ * (m : ℝ) ^ ((m : ℝ) / 2 + 1) * (2 * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
  set ε₀ := ε / (2 * (N : ℝ) ^ d)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hN d
  have heq : (ε⁻¹) ^ d * ε⁻¹ = (ε⁻¹) ^ ((d : ℝ) + 1) := by
    rw [← Real.rpow_natCast (ε⁻¹) d, Real.rpow_add (inv_pos.mpr hε), Real.rpow_one]
  have hε₀_inv_le : ε₀⁻¹ ≤ 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by
    rw [show ε₀⁻¹ = 2 * (N : ℝ) ^ d * ε⁻¹ by dsimp [ε₀]; field_simp [hε.ne']]
    calc 2 * (N : ℝ) ^ d * ε⁻¹ ≤ 2 * (M_N * ε⁻¹) ^ d * ε⁻¹ := by gcongr
      _ = 2 * M_N ^ d * ((ε⁻¹) ^ d * ε⁻¹) := by rw [mul_pow]; ring
      _ = 2 * M_N ^ d * (ε⁻¹) ^ ((d : ℝ) + 1) := by rw [heq]
  have hlog_ε₀ : Real.log (ε₀⁻¹) ≤ ((d : ℝ) + 1) * Real.log (ε⁻¹) + Real.log (2 * M_N ^ d) := by
    have hle := Real.log_le_log (inv_pos.mpr hε₀_pos) hε₀_inv_le
    have h1pow : (1 : ℝ) ≤ M_N ^ d := one_le_pow₀ hMN
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (inv_pos.mpr hε) _).ne',
      Real.log_rpow (inv_pos.mpr hε)] at hle; linarith only [hle]
  have hpow_le : ε₀ ^ (-(m : ℝ) - 1) ≤ (2 * M_N ^ d) ^ ((m : ℝ) + 1) *
      ε ^ (-((d : ℝ) + 1) * ((m : ℝ) + 1)) := by
    rw [rpow_neg_add_one''' hε₀_pos]
    have h1 := Real.rpow_le_rpow (inv_pos.mpr hε₀_pos).le hε₀_inv_le
      (by positivity : 0 ≤ (m : ℝ) + 1)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _),
      ← Real.rpow_mul (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at h1
    exact h1.trans_eq (by congr 2; ring)
  refine ⟨hL.trans (by nlinarith only [hCL, mul_le_mul_of_nonneg_left hlog_ε₀ (sq_nonneg (m : ℝ))]),
    hK.trans (by nlinarith only [hCK, mul_le_mul_of_nonneg_left hlog_ε₀ (sq_nonneg (m : ℝ))]),
    (hκ.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))).trans_eq (by ring)⟩

private lemma weighted_sum_approx_err''' {M : ℕ} (hM : 1 ≤ M) {target err : ℝ}
    {f g w : Fin M → ℝ} (hw : ∀ i, |w i| ≤ 1) (h1 : |target - ∑ i, f i * w i| ≤ err / 2)
    (h2 : ∀ i, |f i - g i| ≤ err / (2 * (M : ℝ))) : |target - ∑ i, g i * w i| ≤ err := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsum : |∑ i, f i * w i - ∑ i, g i * w i| ≤ err / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (f i * w i - g i * w i)| ≤ ∑ i, |(f i - g i) * w i| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, (err / (2 * (M : ℝ))) * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (h2 i) (hw i) (abs_nonneg _)
            (le_trans (abs_nonneg _) (h2 i))
      _ = err / 2 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  linarith [h1, abs_sub_le target (∑ i, f i * w i) (∑ i, g i * w i)]

private lemma hypercube_mono'' {d : ℕ} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    hypercube d γ₁ ⊆ hypercube d γ₂ := fun _ hx ↦
  mem_hypercube_iff.mpr fun i ↦
    let ⟨a, b⟩ := (mem_hypercube_iff.mp hx) i; ⟨by linarith, by linarith⟩

private lemma sum_altTrunk_mul_l_eq' {d_U d_V n_cW n_cU M : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin n_cU → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ)
    (b : Fin n_cU → EuclideanSpace ℝ (Fin n_cW) → ℝ)
    (l_val : ℝ) (z : EuclideanSpace ℝ (Fin n_cW)) (x : EuclideanSpace ℝ (Fin d_V)) :
    (∑ k : Fin n_cU, l_val * b k z * altTrunk G u_k v τ k x) =
      ∑ ℓ : Fin M, ∑ k : Fin n_cU, G (u_k k) (v ℓ) * l_val * b k z * τ ℓ x := by
  calc (∑ k : Fin n_cU, l_val * b k z * altTrunk G u_k v τ k x)
      = l_val * ∑ k : Fin n_cU, b k z * altTrunk G u_k v τ k x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = l_val * ∑ ℓ : Fin M, ∑ k : Fin n_cU, G (u_k k) (v ℓ) * b k z * τ ℓ x := by
        rw [sum_mul_altTrunk_eq]
    _ = ∑ ℓ : Fin M, ∑ k : Fin n_cU, G (u_k k) (v ℓ) * l_val * b k z * τ ℓ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def wrapJ {α : Type*} (S : Set α) (f : S → ℝ) (x : α) : ℝ := by
  classical exact if h : x ∈ S then f ⟨x, h⟩ else 1

private lemma wrapJ_mem {α : Type*} {S : Set α} (f : S → ℝ) {x : α} (hx : x ∈ S) :
    wrapJ S f x = f ⟨x, hx⟩ := by classical dsimp only [wrapJ]; split_ifs; rfl
private lemma wrapJ_pos {α : Type*} {S : Set α} {f : S → ℝ} (hf : ∀ s, 0 < f s) (x : α) :
    0 < wrapJ S f x := by
  classical dsimp only [wrapJ]; split_ifs with h <;> [exact hf ⟨x, h⟩; exact one_pos]

private lemma transport_op_approx' {d_U d_V n_c N N' H H' : ℕ} {γ_V γ_V_eval : ℝ}
    (hN : N = N') (hH : H = H') (hγ : γ_V_eval ≤ γ_V)
    (eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V)) (eH : Fin (H ^ n_c) ≃ Fin (H' ^ n_c))
    (heN : ∀ ℓ, (eN ℓ : ℕ) = ℓ) (heH : ∀ k, (eH k : ℕ) = k)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → EuclideanSpace ℝ (Fin d_V) → ℝ}
    {u_k' : Fin (H' ^ n_c) → EuclideanSpace ℝ (Fin d_U) → ℝ}
    {b' : Fin (H' ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ}
    {τ' : Fin (N' ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ}
    {c : Fin n_c → EuclideanSpace ℝ (Fin d_U)} {u : EuclideanSpace ℝ (Fin d_U) → ℝ}
    {x : EuclideanSpace ℝ (Fin d_V)} {err : ℝ} (hx : x ∈ hypercube d_V γ_V_eval)
    (herr : ∀ y ∈ hypercube d_V γ_V, |G u y - ∑ ℓ : Fin (N' ^ d_V), ∑ k : Fin (H' ^ n_c),
      G (u_k' k) (uniformGridPoint d_V γ_V N' ℓ) * b' k (sampleAtCenters c u) * τ' ℓ y| ≤ err) :
    |G u x - ∑ k : Fin (H ^ n_c), b' (eH k) (sampleAtCenters c u) *
      altTrunk G (fun k ↦ u_k' (eH k)) (uniformGridPoint d_V γ_V N) (fun ℓ ↦ τ' (eN ℓ)) k x| ≤
      err := by
  subst hN; subst hH
  rw [(Equiv.ext fun ℓ ↦ Fin.ext (heN ℓ) : eN = Equiv.refl _),
    (Equiv.ext fun k ↦ Fin.ext (heH k) : eH = Equiv.refl _)]
  simp only [Equiv.refl_apply]; rw [sum_mul_altTrunk_eq]; exact herr x (hypercube_mono'' hγ hx)

private lemma mno_w_discretize_step' {d_W : ℕ} {γ_W β_W L_W L_fW : ℝ}
    (hγ_W : 0 < γ_W) (hβ_W : 0 < β_W) (hL_W : 0 < L_W) (hLfW : 0 < L_fW)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W) :
    ∃ C'' C_L3 C_K3 C_κ3 : ℝ, 0 < C'' ∧ 0 < C_L3 ∧ 0 < C_K3 ∧ 0 < C_κ3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)), (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W,
            ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ((1 / (4 * L_fW * L_W)) * ε)) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊; let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
          1 ≤ P ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧
            ∃ (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
              (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ),
              (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ ∧ (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 *
                (Real.log n_cW + Real.log (ε⁻¹))) ∧ (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 *
                (Real.log n_cW + Real.log (ε⁻¹))) ∧ κ_3 ≤ C_κ3 * (n_cW : ℝ) ^
                ((n_cW : ℝ) / 2 + 1) * ε ^ (-(n_cW : ℝ) - 1) ∧
              InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
              (∀ p z, 0 ≤ l p z ∧ l p z ≤ 1) ∧ (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧
              ∀ f : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ,
                (∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
                  |f α₁ - f α₂| ≤ L_fW * supCubeDist d_W γ_W α₁ α₂) →
                ∀ α ∈ W, |f α - ∑ p, f (α_p p) * l p (sampleAtCenters y α)| ≤ ε / 2 := by
  obtain ⟨C''_2, C_L3_0, C_K3_0, C_κ3_0, hC''2, hCL3, hCK3, hCκ3, hW_approx⟩ :=
    exists_functional_scaling_approx hβ_W (mul_pos two_pos hLfW)
  set C'' : ℝ := C''_2 / 2
  have hC'' : 0 < C'' := by dsimp [C'']; positivity
  refine ⟨C'', C_L3_0, C_K3_0, C_κ3_0, hC'', hCL3, hCK3, hCκ3, ?_⟩
  intro ε hε hε_half n_cW y hy_mem hy_cov P ε₁
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW := one_le_pow₀ (by exact_mod_cast hP1)
  have hε₁_pos : 0 < ε₁ := by change 0 < ε / (2 * (P : ℝ) ^ n_cW); positivity
  have hε₁_half : ε₁ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by
    change ε ≤ 1 / 2 * (2 * (P : ℝ) ^ n_cW); linarith)
  let P' := max 2 ⌈C''_2 * Real.sqrt n_cW / ε⌉₊
  have hPP' : P = P' := by
    change max 2 ⌈2 * (C''_2 / 2) * Real.sqrt n_cW / ε⌉₊ = max 2 ⌈C''_2 * Real.sqrt n_cW / ε⌉₊
    rw [show 2 * (C''_2 / 2) * Real.sqrt n_cW / ε = C''_2 * Real.sqrt n_cW / ε by ring]
  obtain ⟨L_3, K_3, κ_3, l', α_p', hL3', hK3', hκ3', hl_class', hl_bdd', _, hαp', hfW_appr'⟩ :=
    hW_approx hγ_W hL_W hε hε_half y hy_mem fun α_x hα ↦ by
      obtain ⟨m, hm⟩ := hy_cov α_x hα; exact ⟨m, by convert hm using 2; ring⟩
  have hP_le : (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ :=
    ceil_max_le''' le_rfl (by positivity) hε hε_half
  let eP : Fin (P ^ n_cW) ≃ Fin (P' ^ n_cW) := Fin.castOrderIso (congrArg (· ^ n_cW) hPP')
  refine ⟨hP1, hε₁_pos, hε₁_half, L_3, K_3, κ_3, fun p ↦ l' (eP p), fun p ↦ α_p' (eP p),
    hP_le, hL3'.trans_eq (by ring), hK3'.trans_eq (by ring), hκ3',
    inReluClass_iff.mpr fun p ↦ (inReluClass_iff.mp hl_class') (eP p),
    fun p z ↦ hl_bdd' (eP p) z, fun p ↦ hαp' (eP p), fun f hf α hα ↦ ?_⟩
  rw [Equiv.sum_comp eP fun p' ↦ f (α_p' p') * l' p' (sampleAtCenters y α)]
  have h2 := hfW_appr' hW (fun w ↦ 2 * f w) (fun w₁ hw₁ w₂ hw₂ ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos two_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf w₁ hw₁ w₂ hw₂) zero_le_two) α hα
  have hpull : 2 * f α - ∑ p', 2 * f (α_p' p') * l' p' (sampleAtCenters y α) =
      2 * (f α - ∑ p', f (α_p' p') * l' p' (sampleAtCenters y α)) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, abs_mul, abs_of_pos two_pos] at h2; linarith

private lemma mno_variant_combine' {d_W d_U d_V n_cW P : ℕ}
    {γ_W γ_V_eval β_W_ball L_G r_G ε : ℝ} (hγ_W : 0 < γ_W) (hγ_V_eval : 0 < γ_V_eval)
    (hL_G : 0 < L_G) (hr_G : 1 ≤ r_G) (hP1 : 1 ≤ P) (hε : 0 < ε)
    {U_eval : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    {V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {γ_V L_V β_V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ}
    (hγ_V_le : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W_ball, γ_V_eval ≤ γ_V α')
    (hV : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W_ball,
      IsLipschitzBoundedSet d_V (γ_V α') (L_V α') (β_V α') (V α'))
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      EuclideanSpace ℝ (Fin d_V) → ℝ}
    (hG_V : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W_ball, ∀ u ∈ U_eval, G α' u ∈ V α')
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W_ball, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W_ball,
      ∀ u ∈ U_eval,
        supCubeDist d_V γ_V_eval (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W))
    (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
    (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ)
    (hl_abs : ∀ p, ∀ α ∈ W, |l p (sampleAtCenters y α)| ≤ 1)
    (hfW_appr : ∀ f : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ,
      (∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W_ball, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W_ball,
        |f α₁ - f α₂| ≤ (L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)) * supCubeDist d_W γ_W α₁ α₂) →
      ∀ α ∈ W, |f α - ∑ p, f (α_p p) * l p (sampleAtCenters y α)| ≤ ε / 2)
    (approx : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_U) → ℝ) → EuclideanSpace ℝ (Fin d_V) → ℝ)
    (happrox : ∀ p, ∀ u ∈ U_eval, ∀ x ∈ hypercube d_V γ_V_eval,
      |G (α_p p) u x - approx p u x| ≤ ε / (2 * (P : ℝ) ^ n_cW)) :
    (∀ α ∈ W, ∀ u ∈ U_eval, supCubeDist d_V γ_V_eval (G α u)
        (fun x ↦ ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x) ≤ ε ∧
      ∀ x ∈ hypercube d_V γ_V_eval,
        |G α u x - ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x| ≤ ε) ∧
    sSup (Set.range fun q : W × U_eval × hypercube d_V γ_V_eval ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
      ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y q.1.1) * approx p q.2.1.1 q.2.2.1|) ≤ ε := by
  have hpt : ∀ α ∈ W, ∀ u ∈ U_eval, ∀ x ∈ hypercube d_V γ_V_eval,
      |G α u x - ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x| ≤ ε := by
    intro α hα u hu x hx
    have hstep1 : |G α u x - ∑ p, G (α_p p) u x * l p (sampleAtCenters y α)| ≤ ε / 2 := by
      refine hfW_appr (fun α' ↦ G α' u x) (fun α₁ h₁ α₂ h₂ ↦ ?_) α hα
      have hbdd : ∀ y' ∈ hypercube d_V γ_V_eval, |G α₁ u y' - G α₂ u y'| ≤ β_V α₁ + β_V α₂ := by
        intro y' hy'
        have hb1 := (isLipschitzBoundedSet_iff.mp (hV α₁ h₁)).2 (G α₁ u) (hG_V α₁ h₁ u hu) y'
          (hypercube_mono'' (hγ_V_le α₁ h₁) hy')
        have hb2 := (isLipschitzBoundedSet_iff.mp (hV α₂ h₂)).2 (G α₂ u) (hG_V α₂ h₂ u hu) y'
          (hypercube_mono'' (hγ_V_le α₂ h₂) hy')
        exact (abs_sub _ _).trans (by linarith only [hb1, hb2])
      calc |G α₁ u x - G α₂ u x|
          ≤ supCubeDist d_V γ_V_eval (G α₁ u) (G α₂ u) := le_supCubeDist hbdd hx
        _ ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂ := hG_lip α₁ h₁ α₂ h₂ u hu
        _ ≤ L_G * (((2 * γ_W) ^ d_W) ^ (1 / r_G) * supCubeDist d_W γ_W α₁ α₂) :=
            mul_le_mul_of_nonneg_left (lpCubeDist_le_meas_mul_supCubeDist hγ_W.le hr_G h₁ h₂)
              hL_G.le
        _ = _ := by ring
    rw [show (∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x) =
        ∑ p : Fin (P ^ n_cW), approx p u x * l p (sampleAtCenters y α) from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact weighted_sum_approx_err''' (Nat.one_le_pow n_cW P hP1) (fun p ↦ hl_abs p α hα) hstep1
      fun p ↦ by simpa only [Nat.cast_pow] using happrox p u hu x hx
  exact ⟨fun α hα u hu ↦ ⟨supCubeDist_le hγ_V_eval.le (hpt α hα u hu), hpt α hα u hu⟩,
    Real.sSup_le (by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact hpt α.1 α.2 u.1 u.2 x.1 x.2) hε.le⟩

/-! ### Section 2: Remark 3.19 Varying-Input-Domain Variants (Tables 3–4 Cases III & I) -/

/-- Remark 3.19, Tables 3–4, Case III (distinct input domains `U^{(α)}`, shared output range `V`):
discretizing `W` first yields `p`-independent `(N, τ_ℓ, v_ℓ)` and `p`-dependent
`(c^{(p)}, H^{(p)}, b_{pk}, u_k^{(p)})` in exact and trunk-absorbed alternative forms. -/
theorem exists_mno_scaling_approx_shared_range {d_W d_U d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_W γ_V β_W β_V L_W L_V L_G r_G : ℝ} (hγ_W : 0 < γ_W) (hγ_V : 0 < γ_V) (hβ_W : 0 < β_W)
    (hL_W : 0 < L_W) (hL_V : 0 < L_V) (hL_G : 0 < L_G) (hr_G : 1 ≤ r_G)
    {γ_U β_U L_U L_calG r_calG : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ}
    (hγ_U : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < γ_U α')
    (hβ_U : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < β_U α')
    (hL_U : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_U α')
    (hL_calG : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_calG α')
    (hr_calG : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 1 ≤ r_calG α')
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W)
    {U : (EuclideanSpace ℝ (Fin d_W) → ℝ) → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      IsLipschitzBoundedSet d_U (γ_U α') (L_U α') (β_U α') (U α'))
    {U_eval : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU_eval : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, U_eval ⊆ U α')
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      (∀ u ∈ BoundedCubeBall d_U (γ_U α') (β_U α'), G α' u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U (γ_U α') (β_U α'), ∀ u₂ ∈ BoundedCubeBall d_U (γ_U α') (β_U α'),
        supCubeDist d_V γ_V (G α' u₁) (G α' u₂) ≤
          L_calG α' * lpCubeDist d_U (γ_U α') (r_calG α') u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ U_eval, supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ (C_V : ℝ) (C_δ C' : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ)
      (C_L1 C_K1 C_κ1 C_ζ C'' C_L3 C_K3 C_κ3 : ℝ)
      (C_L2 C_K2 C_κ2 : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ),
      0 < C_V ∧ 0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧ 0 < C_ζ ∧ 0 < C'' ∧ 0 < C_L3 ∧ 0 < C_K3 ∧
      0 < C_κ3 ∧ (∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
        0 < C_δ α' ∧ 0 < C' α' ∧ 0 < C_L2 α' ∧ 0 < C_K2 α' ∧ 0 < C_κ2 α') ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let ζ := C_ζ * ε
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)), (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W, ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ζ) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊; let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
          let N := max 2 ⌈2 * C_V * Real.sqrt d_V / ε₁⌉₊; let M_N := 2 * C_V * Real.sqrt d_V + 1
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
            (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ),
            (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ ∧
            (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
              (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
              (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            κ_3 ≤ C_κ3 * (n_cW : ℝ) ^ ((n_cW : ℝ) / 2 + 1) *
              ε ^ (-(n_cW : ℝ) - 1) ∧
            InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
            (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧ (N : ℝ) ≤ M_N * ε₁⁻¹ ∧
            (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹)) ∧
            (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹)) ∧
            κ_1 ≤ C_κ1 * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * ε₁ ^ (-(d_V : ℝ) - 1) ∧
            InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
            ∀ {n_cU : Fin (P ^ n_cW) → ℕ} (c : ∀ p, Fin (n_cU p) → EuclideanSpace ℝ (Fin d_U)),
              (∀ p m, c p m ∈ hypercube d_U (γ_U (α_p p))) →
              (∀ p, ∀ u_x ∈ hypercube d_U (γ_U (α_p p)),
                ∃ m : Fin (n_cU p), u_x ∈ Metric.ball (c p m) (C_δ (α_p p) * ε₁ ^ (d_V + 1))) →
              let H : Fin (P ^ n_cW) → ℕ :=
                fun p ↦ max 2 ⌈2 * C' (α_p p) * Real.sqrt (n_cU p) * (N : ℝ) ^ d_V / ε₁⌉₊
              ∃ (L_2 K_2 : Fin (P ^ n_cW) → ℕ) (κ_2 : Fin (P ^ n_cW) → ℝ)
                (b : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin (n_cU p)) → ℝ)
                (u_k : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_U) → ℝ)
                (τHat : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_V) → ℝ),
                (∀ p, (H p : ℝ) ≤ (2 * C' (α_p p) * M_N ^ d_V + 1) * Real.sqrt (n_cU p) *
                  ε₁ ^ (-(d_V : ℝ) - 1)) ∧
                (∀ p, (L_2 p : ℝ) ≤ C_L2 (α_p p) * ((n_cU p : ℝ) ^ 2 * Real.log (n_cU p) +
                  (n_cU p : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
                  (n_cU p : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V))) ∧
                (∀ p, (K_2 p : ℝ) ≤ C_K2 (α_p p) * ((n_cU p : ℝ) ^ 2 * Real.log (n_cU p) +
                  (n_cU p : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
                  (n_cU p : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V))) ∧
                (∀ p, κ_2 p ≤ C_κ2 (α_p p) * (n_cU p : ℝ) ^ ((n_cU p : ℝ) / 2 + 1) *
                  (2 * M_N ^ d_V) ^ ((n_cU p : ℝ) + 1) *
                  ε₁ ^ (-((d_V : ℝ) + 1) * ((n_cU p : ℝ) + 1))) ∧
                (∀ p, InReluClass (hypercube (n_cU p) (β_U (α_p p))) (L_2 p) (2 * n_cU p) (K_2 p)
                  (κ_2 p) 1 (b p)) ∧ (∀ p k, InLinearCombReluClass (N ^ d_V) (hypercube d_V γ_V)
                  L_1 (2 * d_V) K_1 κ_1 1 (τHat p k)) ∧
                (∀ p k, u_k p k ∈ BoundedCubeBall d_U (γ_U (α_p p)) (β_U (α_p p))) ∧
                (∀ p α u x, (∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
                    b p k (sampleAtCenters (c p) u) * τHat p k x) =
                  ∑ ℓ : Fin (N ^ d_V), ∑ k : Fin (H p ^ n_cU p), G (α_p p) (u_k p k)
                    (uniformGridPoint d_V γ_V N ℓ) * l p (sampleAtCenters y α) *
                      b p k (sampleAtCenters (c p) u) * τ ℓ x) ∧
                (∀ α ∈ W, ∀ u ∈ U_eval, supCubeDist d_V γ_V (G α u) (fun x ↦ ∑ p : Fin (P ^ n_cW),
                    ∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
                      b p k (sampleAtCenters (c p) u) * τHat p k x) ≤ ε ∧
                  ∀ x ∈ hypercube d_V γ_V, |G α u x - ∑ p : Fin (P ^ n_cW),
                    ∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
                      b p k (sampleAtCenters (c p) u) * τHat p k x| ≤ ε) ∧
                sSup (Set.range fun q : W × U_eval × hypercube d_V γ_V ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
                  ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y q.1.1) *
                    b p k (sampleAtCenters (c p) q.2.1.1) * τHat p k q.2.2.1|) ≤ ε := by
  classical
  let J := BoundedCubeBall d_W γ_W β_W; set L_fW : ℝ := L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)
  have hLfW : 0 < L_fW := by positivity
  obtain ⟨C'', C_L3, C_K3, C_κ3, hC'', hCL3, hCK3, hCκ3, hW_disc⟩ :=
    mno_w_discretize_step' hγ_W hβ_W hL_W hLfW hW
  obtain ⟨C_V, C_L1_0, C_K1_0, C_κ1_0, hCV, hCL1, hCK1, hCκ1, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  set M_N : ℝ := 2 * C_V * Real.sqrt d_V + 1
  have hMN1 : 1 ≤ M_N := by dsimp [M_N]; linarith [mul_nonneg hCV.le (Real.sqrt_nonneg d_V)]
  let L_f : J → ℝ := fun j ↦ L_calG j.1 * ((2 * γ_U j.1) ^ d_U) ^ (1 / r_calG j.1)
  have hLf : ∀ j, 0 < L_f j := fun j ↦ by
    dsimp [L_f]; have := hL_calG j.1 j.2; have := hγ_U j.1 j.2; positivity
  choose C_func' C_L2' C_K2' C_κ2' hCf' hCL2' hCK2' hCκ2' hfunc' using
    fun j : J ↦ exists_functional_scaling_approx (hβ_U j.1 j.2) (hLf j)
  let C_δ := wrapJ J fun j ↦ 1 / (4 * L_f j * L_U j.1 * M_N ^ d_V)
  let C_pr := wrapJ J C_func'; let C_L2 := wrapJ J C_L2'
  let C_K2 := wrapJ J C_K2'; let C_κ2 := wrapJ J C_κ2'
  refine ⟨C_V, C_δ, C_pr, 2 * C_L1_0, 2 * C_K1_0, 2 ^ ((d_V : ℝ) + 1) * C_κ1_0,
    1 / (4 * L_fW * L_W), C'', C_L3, C_K3, C_κ3, C_L2, C_K2, C_κ2,
    hCV, by positivity, by positivity, by positivity, by positivity, hC'', hCL3, hCK3, hCκ3,
    fun α' _ ↦ ⟨wrapJ_pos (fun j ↦ by have := hL_U j.1 j.2; have := hLf j; positivity) α',
      wrapJ_pos hCf' α', wrapJ_pos hCL2' α', wrapJ_pos hCK2' α', wrapJ_pos hCκ2' α'⟩, ?_⟩
  intro ε hε hε_half ζ n_cW y hy_mem hy_cov P ε₁ N _
  obtain ⟨hP1, hε₁_pos, hε₁_half, L_3, K_3, κ_3, l, α_p, hP_le, hL3', hK3', hκ3', hl_class,
    hl_bdd, hαp, hfW_appr⟩ := hW_disc hε hε_half y hy_mem hy_cov
  let N' := max 2 ⌈C_V * Real.sqrt d_V / (ε₁ / 2)⌉₊
  have hNN' : N = N' := by dsimp only [N, N']; ring_nf
  obtain ⟨L_1, K_1, κ_1, τ', hL1, hK1, hκ1, hτ_class', hτ_bdd', _, hτ_appr'⟩ :=
    hV_approx hd_V (half_pos hε₁_pos) (by linarith)
  have hN_le : (N : ℝ) ≤ M_N * ε₁⁻¹ := by
    change ((max 2 ⌈2 * C_V * Real.sqrt d_V / ε₁⌉₊ : ℕ) : ℝ) ≤ M_N * ε₁⁻¹
    exact ceil_max_le''' le_rfl (by positivity) hε₁_pos hε₁_half
  obtain ⟨hL1', hK1', hκ1'⟩ := half_eps_bounds''' hd_V hCL1.le hCK1.le hε₁_pos hε₁_half hL1 hK1 hκ1
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  let τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ := fun ℓ ↦ τ' (eN ℓ)
  have hτ_class : InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ := by
    rw [inReluClass_iff]; exact fun ℓ ↦ (inReluClass_iff.mp hτ_class') (eN ℓ)
  refine ⟨L_1, K_1, κ_1, τ, L_3, K_3, κ_3, l, α_p, hP_le, hL3'.trans_eq (by ring),
    hK3'.trans_eq (by ring), hκ3', hl_class, hαp, hN_le,
    hL1', hK1', hκ1'.trans_eq (by ring), hτ_class, ?_⟩
  intro n_cU c hc_mem hc_cov H
  have hn_cU : ∀ p, 1 ≤ n_cU p := fun p ↦ by
    obtain ⟨x₀, hx₀⟩ := nonempty_hypercube d_U (hγ_U (α_p p) (hαp p)).le
    exact Fin.pos (hc_cov p x₀ hx₀).choose
  set ε₂ : ℝ := ε₁ / (2 * (N : ℝ) ^ d_V)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε₂_half : ε₂ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [one_le_pow₀ (n := d_V) (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)])
  have hc_cov' : ∀ p, ∀ u_x ∈ hypercube d_U (γ_U (α_p p)), ∃ m : Fin (n_cU p),
      u_x ∈ Metric.ball (c p m) ((1 / (2 * L_f ⟨α_p p, hαp p⟩ * L_U (α_p p))) * ε₂) := by
    intro p u_x hu_x; obtain ⟨m, hm⟩ := hc_cov p u_x hu_x
    have hpowN : (N : ℝ) ^ d_V ≤ M_N ^ d_V * (ε₁⁻¹) ^ d_V := by
      simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le d_V
    have hnum : ε₁ ^ (d_V + 1) / (2 * M_N ^ d_V) ≤ ε₂ := by
      dsimp only [ε₂]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ε₁ ^ (d_V + 1) * (2 * (N : ℝ) ^ d_V)
          ≤ ε₁ ^ (d_V + 1) * (2 * M_N ^ d_V * (ε₁⁻¹) ^ d_V) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hε₁_pos.le _)
        _ = ε₁ * (ε₁ * ε₁⁻¹) ^ d_V * (2 * M_N ^ d_V) := by rw [pow_succ', mul_pow]; ring
        _ = ε₁ * (2 * M_N ^ d_V) := by rw [mul_inv_cancel₀ hε₁_pos.ne', one_pow, mul_one]
    have hLf0 := hLf ⟨α_p p, hαp p⟩; have hLU0 := hL_U (α_p p) (hαp p)
    have hrad : C_δ (α_p p) * ε₁ ^ (d_V + 1) ≤
        1 / (2 * L_f ⟨α_p p, hαp p⟩ * L_U (α_p p)) * ε₂ := by
      dsimp only [C_δ]; rw [wrapJ_mem _ (hαp p)]
      exact (mul_le_mul_of_nonneg_left hnum (by positivity :
        0 ≤ 1 / (2 * L_f ⟨α_p p, hαp p⟩ * L_U (α_p p)))).trans_eq' (by ring)
    exact ⟨m, Metric.ball_subset_ball hrad hm⟩
  let H' : Fin (P ^ n_cW) → ℕ :=
    fun p ↦ max 2 ⌈C_func' ⟨α_p p, hαp p⟩ * Real.sqrt (n_cU p) / ε₂⌉₊
  have hH_eq : ∀ p, H p = H' p := fun p ↦ by
    dsimp only [H, H', C_pr, ε₂]; rw [wrapJ_mem _ (hαp p)]
    congr 1; congr 1; field_simp [hε₁_pos.ne']
  choose L_2 K_2 κ_2 b' u_k' hL2_0 hK2_0 hκ2_0 hb_class' _ _ huk' hfU_appr' using
    fun p : Fin (P ^ n_cW) ↦ hfunc' ⟨α_p p, hαp p⟩ (hγ_U (α_p p) (hαp p))
      (hL_U (α_p p) (hαp p)) hε₂_pos hε₂_half (c p) (hc_mem p) (hc_cov' p)
  let eH : ∀ p, Fin (H p ^ n_cU p) ≃ Fin (H' p ^ n_cU p) :=
    fun p ↦ Fin.castOrderIso (congrArg (· ^ n_cU p) (hH_eq p))
  let b : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin (n_cU p)) → ℝ := fun p k ↦ b' p (eH p k)
  let u_k : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_U) → ℝ := fun p k ↦ u_k' p (eH p k)
  let τHat : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_V) → ℝ :=
    fun p k ↦ altTrunk (G (α_p p)) (u_k p) (uniformGridPoint d_V γ_V N) τ k
  have hH_le : ∀ p, (H p : ℝ) ≤ (2 * C_pr (α_p p) * M_N ^ d_V + 1) * Real.sqrt (n_cU p) *
      ε₁ ^ (-(d_V : ℝ) - 1) := fun p ↦ by
    have hH_def : H p = max 2 ⌈2 * C_func' ⟨α_p p, hαp p⟩ * Real.sqrt (n_cU p) *
        (N : ℝ) ^ d_V / ε₁⌉₊ := by dsimp only [H, C_pr]; rw [wrapJ_mem _ (hαp p)]
    have hCeq : C_pr (α_p p) = C_func' ⟨α_p p, hαp p⟩ := wrapJ_mem _ (hαp p)
    rw [hH_def, hCeq]
    exact compose_grid_mul_le''' (hn_cU p) (hCf' ⟨α_p p, hαp p⟩).le (by positivity)
      hε₁_pos hε₁_half hN_le
  have hLKK2 : ∀ p, (L_2 p : ℝ) ≤ C_L2 (α_p p) * ((n_cU p : ℝ) ^ 2 * Real.log (n_cU p) +
        (n_cU p : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
        (n_cU p : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) ∧
      (K_2 p : ℝ) ≤ C_K2 (α_p p) * ((n_cU p : ℝ) ^ 2 * Real.log (n_cU p) +
        (n_cU p : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
        (n_cU p : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) ∧
      κ_2 p ≤ C_κ2 (α_p p) * (n_cU p : ℝ) ^ ((n_cU p : ℝ) / 2 + 1) *
        (2 * M_N ^ d_V) ^ ((n_cU p : ℝ) + 1) *
        ε₁ ^ (-((d_V : ℝ) + 1) * ((n_cU p : ℝ) + 1)) := fun p ↦ by
    dsimp only [C_L2, C_K2, C_κ2]
    rw [wrapJ_mem _ (hαp p), wrapJ_mem _ (hαp p), wrapJ_mem _ (hαp p)]
    exact compose_eps_div_bounds''' (hCL2' ⟨α_p p, hαp p⟩).le (hCK2' ⟨α_p p, hαp p⟩).le
      (hCκ2' ⟨α_p p, hαp p⟩).le hMN1 hN1 hε₁_pos hN_le (hL2_0 p) (hK2_0 p) (hκ2_0 p)
  have hinner : ∀ p : Fin (P ^ n_cW), ∀ u ∈ U_eval, ∀ x ∈ hypercube d_V γ_V,
      |G (α_p p) u x - ∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x| ≤
        ε / (2 * (P : ℝ) ^ n_cW) := fun p u hu x hx ↦ by
    have hu_p := hU_eval (α_p p) (hαp p) hu
    have hu_ball := subset_boundedCubeBall_of_isLipschitzBoundedSet (hL_U (α_p p) (hαp p)).le
      (hU (α_p p) (hαp p)) hu_p
    have hsum1 : (∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x) =
        ∑ ℓ : Fin (N ^ d_V), (∑ k : Fin (H p ^ n_cU p), G (α_p p) (u_k p k)
          (uniformGridPoint d_V γ_V N ℓ) * b p k (sampleAtCenters (c p) u)) * τ ℓ x := by
      rw [sum_mul_altTrunk_eq]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have h1 : |G (α_p p) u x - ∑ ℓ : Fin (N ^ d_V),
        G (α_p p) u (uniformGridPoint d_V γ_V N ℓ) * τ ℓ x| ≤ ε₁ / 2 := by
      have heN_eq : ∀ (M : ℕ) (hM : M = N') (e : Fin (M ^ d_V) ≃ Fin (N' ^ d_V)),
          (∀ ℓ, (e ℓ : ℕ) = ℓ) → (∑ ℓ : Fin (M ^ d_V), G (α_p p) u
            (uniformGridPoint d_V γ_V M ℓ) * τ' (e ℓ) x) =
          ∑ ℓ : Fin (N' ^ d_V), G (α_p p) u (uniformGridPoint d_V γ_V N' ℓ) * τ' ℓ x := by
        intro M hM e he; subst hM; rw [(Equiv.ext fun k ↦ Fin.ext (he k) : e = Equiv.refl _)]
        simp only [Equiv.refl_apply]
      rw [heN_eq N hNN' eN fun _ ↦ rfl]
      exact (hτ_appr' hV (G (α_p p) u) ((hG_range (α_p p) (hαp p)).1 u hu_ball)).2 x hx
    have h2 : ∀ ℓ : Fin (N ^ d_V), |G (α_p p) u (uniformGridPoint d_V γ_V N ℓ) -
        ∑ k : Fin (H p ^ n_cU p), G (α_p p) (u_k p k) (uniformGridPoint d_V γ_V N ℓ) *
          b p k (sampleAtCenters (c p) u)| ≤ ε₁ / (2 * ((N ^ d_V : ℕ) : ℝ)) := fun ℓ ↦ by
      rw [Equiv.sum_comp (eH p) fun k' ↦ G (α_p p) (u_k' p k')
        (uniformGridPoint d_V γ_V N ℓ) * b' p k' (sampleAtCenters (c p) u), Nat.cast_pow]
      refine hfU_appr' p (hU (α_p p) (hαp p))
        (fun w ↦ G (α_p p) w (uniformGridPoint d_V γ_V N ℓ)) (fun u₁ hu₁ u₂ hu₂ ↦ ?_) u hu_p
      have hbdd : ∀ y' ∈ hypercube d_V γ_V, |G (α_p p) u₁ y' - G (α_p p) u₂ y'| ≤ 2 * β_V := by
        intro y' hy'; have hrng := (hG_range (α_p p) (hαp p)).1
        have ha := (isLipschitzBoundedSet_iff.mp hV).2 _ (hrng u₁ hu₁) y' hy'
        have hb := (isLipschitzBoundedSet_iff.mp hV).2 _ (hrng u₂ hu₂) y' hy'
        exact (abs_sub _ _).trans (by linarith only [ha, hb])
      calc |G (α_p p) u₁ (uniformGridPoint d_V γ_V N ℓ) -
            G (α_p p) u₂ (uniformGridPoint d_V γ_V N ℓ)|
          ≤ supCubeDist d_V γ_V (G (α_p p) u₁) (G (α_p p) u₂) :=
            le_supCubeDist hbdd (uniformGridPoint_mem_hypercube hγ_V.le ℓ)
        _ ≤ L_calG (α_p p) * lpCubeDist d_U (γ_U (α_p p)) (r_calG (α_p p)) u₁ u₂ :=
            (hG_range (α_p p) (hαp p)).2 u₁ hu₁ u₂ hu₂
        _ ≤ L_calG (α_p p) * (((2 * γ_U (α_p p)) ^ d_U) ^ (1 / r_calG (α_p p)) *
              supCubeDist d_U (γ_U (α_p p)) u₁ u₂) :=
            mul_le_mul_of_nonneg_left (lpCubeDist_le_meas_mul_supCubeDist
              (hγ_U (α_p p) (hαp p)).le (hr_calG (α_p p) (hαp p)) hu₁ hu₂)
              (hL_calG (α_p p) (hαp p)).le
        _ = L_f ⟨α_p p, hαp p⟩ * supCubeDist d_U (γ_U (α_p p)) u₁ u₂ := by dsimp [L_f]; ring
    rw [hsum1]
    exact (weighted_sum_approx_err''' (Nat.one_le_pow d_V N hN1)
      (fun ℓ ↦ abs_le.mpr ⟨by linarith [(hτ_bdd' (eN ℓ) x).1], (hτ_bdd' (eN ℓ) x).2⟩) h1 h2
      ).trans_eq rfl
  have hcomb := mno_variant_combine' (U_eval := U_eval) hγ_W hγ_V hL_G hr_G hP1 hε
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ hV) (fun α' hα' u hu ↦ (hG_range α' hα').1 u
      (subset_boundedCubeBall_of_isLipschitzBoundedSet (hL_U α' hα').le (hU α' hα')
        (hU_eval α' hα' hu)))
    hG_lip y l α_p (fun p α _ ↦ abs_le.mpr ⟨by linarith [(hl_bdd p (sampleAtCenters y α)).1],
      (hl_bdd p (sampleAtCenters y α)).2⟩) hfW_appr
    (fun p u x ↦ ∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x) hinner
  have hsum_rew : ∀ α u x, (∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) *
      ∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x) =
      ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
        b p k (sampleAtCenters (c p) u) * τHat p k x := fun α u x ↦
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨L_2, K_2, κ_2, b, u_k, τHat, hH_le, fun p ↦ (hLKK2 p).1, fun p ↦ (hLKK2 p).2.1,
    fun p ↦ (hLKK2 p).2.2, fun p ↦ inReluClass_iff.mpr fun k ↦
      (inReluClass_iff.mp (hb_class' p)) (eH p k),
    fun p k ↦ altTrunk_mem_inLinearCombReluClass hτ_class k, fun p k ↦ huk' p (eH p k),
    fun p α u x ↦ sum_altTrunk_mul_l_eq' (G (α_p p)) (u_k p) (uniformGridPoint d_V γ_V N) τ
      (b p) (l p (sampleAtCenters y α)) (sampleAtCenters (c p) u) x,
    fun α hα u hu ↦ ⟨(hcomb.1 α hα u hu).1.trans_eq' (congrArg _ (funext fun x ↦ hsum_rew α u x)),
      fun x hx ↦ ((hcomb.1 α hα u hu).2 x hx).trans_eq' (by rw [hsum_rew])⟩,
    hcomb.2.trans_eq' (by
      congr 1; ext r; simp only [Set.mem_range, Prod.exists, Subtype.exists]
      constructor <;> rintro ⟨α, hα, u, hu, x, hx, rfl⟩ <;>
        exact ⟨α, hα, u, hu, x, hx, by rw [hsum_rew]⟩)⟩

/-- Remark 3.19, Tables 3–4, Case I (distinct input domains `U^{(α)}` and distinct output ranges
`V^{(α)}`): discretizing `W` first yields `p`-dependent
`(N^{(p)}, τ_{pℓ}, c^{(p)}, H^{(p)}, b_{pk}, u_k^{(p)})` in exact and alternative forms. -/
theorem exists_mno_scaling_approx_distinct {d_W d_U d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_W β_W L_W L_G r_G γ_V_eval : ℝ} (hγ_W : 0 < γ_W) (hβ_W : 0 < β_W) (hL_W : 0 < L_W)
    (hL_G : 0 < L_G) (hr_G : 1 ≤ r_G) (hγ_V_eval : 0 < γ_V_eval)
    {γ_U γ_V β_U β_V L_U L_V L_calG r_calG : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ}
    (hγ_U : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < γ_U α')
    (hγ_V : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, γ_V_eval ≤ γ_V α')
    (hβ_U : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < β_U α')
    (hL_U : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_U α')
    (hL_V : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_V α')
    (hL_calG : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_calG α')
    (hr_calG : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 1 ≤ r_calG α')
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W)
    {U : (EuclideanSpace ℝ (Fin d_W) → ℝ) → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      IsLipschitzBoundedSet d_U (γ_U α') (L_U α') (β_U α') (U α'))
    {U_eval : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU_eval : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, U_eval ⊆ U α')
    {V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      IsLipschitzBoundedSet d_V (γ_V α') (L_V α') (β_V α') (V α'))
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      (∀ u ∈ BoundedCubeBall d_U (γ_U α') (β_U α'), G α' u ∈ V α') ∧
      ∀ u₁ ∈ BoundedCubeBall d_U (γ_U α') (β_U α'), ∀ u₂ ∈ BoundedCubeBall d_U (γ_U α') (β_U α'),
        supCubeDist d_V (γ_V α') (G α' u₁) (G α' u₂) ≤
          L_calG α' * lpCubeDist d_U (γ_U α') (r_calG α') u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ U_eval,
        supCubeDist d_V γ_V_eval (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ (C_V C_δ C' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ)
      (C_ζ C'' C_L3 C_K3 C_κ3 : ℝ), 0 < C_ζ ∧ 0 < C'' ∧ 0 < C_L3 ∧ 0 < C_K3 ∧ 0 < C_κ3 ∧
      (∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < C_V α' ∧ 0 < C_δ α' ∧ 0 < C' α' ∧ 0 < C_L1 α' ∧
        0 < C_K1 α' ∧ 0 < C_κ1 α' ∧ 0 < C_L2 α' ∧ 0 < C_K2 α' ∧ 0 < C_κ2 α') ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let ζ := C_ζ * ε
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)), (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W, ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ζ) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊; let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
          ∃ (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
            (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ),
            (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ ∧
            (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
              (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
              (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            κ_3 ≤ C_κ3 * (n_cW : ℝ) ^ ((n_cW : ℝ) / 2 + 1) *
              ε ^ (-(n_cW : ℝ) - 1) ∧
            InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
            (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧
            let N : Fin (P ^ n_cW) → ℕ := fun p ↦ max 2 ⌈2 * C_V (α_p p) * Real.sqrt d_V / ε₁⌉₊
            ∀ {n_cU : Fin (P ^ n_cW) → ℕ} (c : ∀ p, Fin (n_cU p) → EuclideanSpace ℝ (Fin d_U)),
              (∀ p m, c p m ∈ hypercube d_U (γ_U (α_p p))) →
              (∀ p, ∀ u_x ∈ hypercube d_U (γ_U (α_p p)),
                ∃ m : Fin (n_cU p), u_x ∈ Metric.ball (c p m) (C_δ (α_p p) * ε₁ ^ (d_V + 1))) →
              let H : Fin (P ^ n_cW) → ℕ :=
                fun p ↦ max 2 ⌈2 * C' (α_p p) * Real.sqrt (n_cU p) * (N p : ℝ) ^ d_V / ε₁⌉₊
              ∃ (L_1 K_1 : Fin (P ^ n_cW) → ℕ) (κ_1 : Fin (P ^ n_cW) → ℝ)
                (τ : ∀ p, Fin (N p ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
                (L_2 K_2 : Fin (P ^ n_cW) → ℕ) (κ_2 : Fin (P ^ n_cW) → ℝ)
                (b : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin (n_cU p)) → ℝ)
                (u_k : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_U) → ℝ)
                (τHat : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_V) → ℝ),
                (∀ p, (N p : ℝ) ≤ (2 * C_V (α_p p) * Real.sqrt d_V + 1) * ε₁⁻¹) ∧
                (∀ p, (L_1 p : ℝ) ≤ C_L1 (α_p p) * ((d_V : ℝ) ^ 2 * Real.log d_V +
                  (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹))) ∧
                (∀ p, (K_1 p : ℝ) ≤ C_K1 (α_p p) * ((d_V : ℝ) ^ 2 * Real.log d_V +
                  (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹))) ∧
                (∀ p, κ_1 p ≤ C_κ1 (α_p p) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
                  ε₁ ^ (-(d_V : ℝ) - 1)) ∧
                (∀ p, InReluClass (hypercube d_V (γ_V (α_p p)))
                  (L_1 p) (2 * d_V) (K_1 p) (κ_1 p) 1 (τ p)) ∧
                (∀ p, (H p : ℝ) ≤ (2 * C' (α_p p) * (2 * C_V (α_p p) * Real.sqrt d_V + 1) ^ d_V +
                  1) * Real.sqrt (n_cU p) * ε₁ ^ (-(d_V : ℝ) - 1)) ∧
                (∀ p, (L_2 p : ℝ) ≤ C_L2 (α_p p) * ((n_cU p : ℝ) ^ 2 * Real.log (n_cU p) +
                  (n_cU p : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
                  (n_cU p : ℝ) ^ 2 * Real.log (2 * (2 * C_V (α_p p) * Real.sqrt d_V + 1) ^
                    d_V))) ∧
                (∀ p, (K_2 p : ℝ) ≤ C_K2 (α_p p) * ((n_cU p : ℝ) ^ 2 * Real.log (n_cU p) +
                  (n_cU p : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
                  (n_cU p : ℝ) ^ 2 * Real.log (2 * (2 * C_V (α_p p) * Real.sqrt d_V + 1) ^
                    d_V))) ∧
                (∀ p, κ_2 p ≤ C_κ2 (α_p p) * (n_cU p : ℝ) ^ ((n_cU p : ℝ) / 2 + 1) *
                  (2 * (2 * C_V (α_p p) * Real.sqrt d_V + 1) ^ d_V) ^ ((n_cU p : ℝ) + 1) *
                  ε₁ ^ (-((d_V : ℝ) + 1) * ((n_cU p : ℝ) + 1))) ∧
                (∀ p, InReluClass (hypercube (n_cU p) (β_U (α_p p))) (L_2 p) (2 * n_cU p) (K_2 p)
                  (κ_2 p) 1 (b p)) ∧ (∀ p k, InLinearCombReluClass (N p ^ d_V) (hypercube d_V
                  (γ_V (α_p p))) (L_1 p) (2 * d_V) (K_1 p) (κ_1 p) 1 (τHat p k)) ∧
                (∀ p k, u_k p k ∈ BoundedCubeBall d_U (γ_U (α_p p)) (β_U (α_p p))) ∧
                (∀ p α u x, (∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
                    b p k (sampleAtCenters (c p) u) * τHat p k x) =
                  ∑ ℓ : Fin (N p ^ d_V), ∑ k : Fin (H p ^ n_cU p), G (α_p p) (u_k p k)
                    (uniformGridPoint d_V (γ_V (α_p p)) (N p) ℓ) * l p (sampleAtCenters y α) *
                      b p k (sampleAtCenters (c p) u) * τ p ℓ x) ∧
                (∀ α ∈ W, ∀ u ∈ U_eval, supCubeDist d_V γ_V_eval (G α u)
                    (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
                      l p (sampleAtCenters y α) * b p k (sampleAtCenters (c p) u) * τHat p k x) ≤
                    ε ∧ ∀ x ∈ hypercube d_V γ_V_eval, |G α u x - ∑ p : Fin (P ^ n_cW),
                    ∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
                      b p k (sampleAtCenters (c p) u) * τHat p k x| ≤ ε) ∧
                sSup (Set.range fun q : W × U_eval × hypercube d_V γ_V_eval ↦
                  |G q.1.1 q.2.1.1 q.2.2.1 - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p),
                    l p (sampleAtCenters y q.1.1) * b p k (sampleAtCenters (c p) q.2.1.1) *
                      τHat p k q.2.2.1|) ≤ ε := by
  classical
  let J := BoundedCubeBall d_W γ_W β_W; set L_fW : ℝ := L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)
  have hLfW : 0 < L_fW := by positivity
  obtain ⟨C'', C_L3, C_K3, C_κ3, hC'', hCL3, hCK3, hCκ3, hW_disc⟩ :=
    mno_w_discretize_step' hγ_W hβ_W hL_W hLfW hW
  choose C_V' C_δ' C_pr' C_L1' C_K1' C_κ1' C_L2' C_K2' C_κ2' hCV' hCδ' hCpr' hCL1' hCK1' hCκ1'
    hCL2' hCK2' hCκ2' hmain' using fun j : J ↦ exists_single_operator_scaling_approx hd_V
      (hγ_U j.1 j.2) (lt_of_lt_of_le hγ_V_eval (hγ_V j.1 j.2)) (hβ_U j.1 j.2)
      (hL_U j.1 j.2) (hL_V j.1 j.2) (hL_calG j.1 j.2) (hr_calG j.1 j.2) (hU j.1 j.2)
      (hV j.1 j.2) (fun u hu ↦ (hG_range j.1 j.2).1 u hu)
      (fun u₁ hu₁ u₂ hu₂ ↦ (hG_range j.1 j.2).2 u₁ hu₁ u₂ hu₂)
  refine ⟨wrapJ J C_V', wrapJ J C_δ', wrapJ J C_pr', wrapJ J C_L1', wrapJ J C_K1', wrapJ J C_κ1',
    wrapJ J C_L2', wrapJ J C_K2', wrapJ J C_κ2', 1 / (4 * L_fW * L_W), C'', C_L3, C_K3, C_κ3,
    by positivity, hC'', hCL3, hCK3, hCκ3, fun α' _ ↦ ⟨wrapJ_pos hCV' α', wrapJ_pos hCδ' α',
      wrapJ_pos hCpr' α', wrapJ_pos hCL1' α', wrapJ_pos hCK1' α', wrapJ_pos hCκ1' α',
      wrapJ_pos hCL2' α', wrapJ_pos hCK2' α', wrapJ_pos hCκ2' α'⟩, ?_⟩
  intro ε hε hε_half ζ n_cW y hy_mem hy_cov P ε₁
  obtain ⟨hP1, hε₁_pos, hε₁_half, L_3, K_3, κ_3, l, α_p, hP_le, hL3', hK3', hκ3', hl_class,
    hl_bdd, hαp, hfW_appr⟩ := hW_disc hε hε_half y hy_mem hy_cov
  refine ⟨L_3, K_3, κ_3, l, α_p, hP_le, hL3'.trans_eq (by ring), hK3'.trans_eq (by ring),
    hκ3', hl_class, hαp, ?_⟩
  intro N n_cU c hc_mem hc_cov H
  let N' : Fin (P ^ n_cW) → ℕ := fun p ↦ max 2 ⌈2 * C_V' ⟨α_p p, hαp p⟩ * Real.sqrt d_V / ε₁⌉₊
  have hN_eq : ∀ p, N p = N' p := fun p ↦ by dsimp only [N, N']; rw [wrapJ_mem _ (hαp p)]
  let H' : Fin (P ^ n_cW) → ℕ :=
    fun p ↦ max 2 ⌈2 * C_pr' ⟨α_p p, hαp p⟩ * Real.sqrt (n_cU p) * (N' p : ℝ) ^ d_V / ε₁⌉₊
  have hH_eq : ∀ p, H p = H' p := fun p ↦ by
    dsimp only [H, H']; rw [wrapJ_mem _ (hαp p), hN_eq p]
  have hc_cov' : ∀ p, ∀ u_x ∈ hypercube d_U (γ_U (α_p p)),
      ∃ m : Fin (n_cU p), u_x ∈ Metric.ball (c p m) (C_δ' ⟨α_p p, hαp p⟩ * ε₁ ^ (d_V + 1)) :=
    fun p u_x hu ↦ by rw [← wrapJ_mem C_δ' (hαp p)]; exact hc_cov p u_x hu
  choose L_1 K_1 κ_1 τ' L_2 K_2 κ_2 b' u_k' hN' hL1' hK1' hκ1' hτ_class' _ _ hH' hL2' hK2' hκ2'
    hb_class' _ _ huk' happr' _ using fun p : Fin (P ^ n_cW) ↦
      hmain' ⟨α_p p, hαp p⟩ hε₁_pos hε₁_half (c p) (hc_mem p) (hc_cov' p)
  let eN : ∀ p, Fin (N p ^ d_V) ≃ Fin (N' p ^ d_V) :=
    fun p ↦ Fin.castOrderIso (congrArg (· ^ d_V) (hN_eq p))
  let eH : ∀ p, Fin (H p ^ n_cU p) ≃ Fin (H' p ^ n_cU p) :=
    fun p ↦ Fin.castOrderIso (congrArg (· ^ n_cU p) (hH_eq p))
  let τ : ∀ p, Fin (N p ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ := fun p ℓ ↦ τ' p (eN p ℓ)
  let b : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin (n_cU p)) → ℝ := fun p k ↦ b' p (eH p k)
  let u_k : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_U) → ℝ := fun p k ↦ u_k' p (eH p k)
  let τHat : ∀ p, Fin (H p ^ n_cU p) → EuclideanSpace ℝ (Fin d_V) → ℝ :=
    fun p k ↦ altTrunk (G (α_p p)) (u_k p) (uniformGridPoint d_V (γ_V (α_p p)) (N p)) (τ p) k
  have hτ_class : ∀ p,
      InReluClass (hypercube d_V (γ_V (α_p p))) (L_1 p) (2 * d_V) (K_1 p) (κ_1 p) 1 (τ p) :=
    fun p ↦ inReluClass_iff.mpr fun ℓ ↦ (inReluClass_iff.mp (hτ_class' p)) (eN p ℓ)
  have hinner : ∀ p : Fin (P ^ n_cW), ∀ u ∈ U_eval, ∀ x ∈ hypercube d_V γ_V_eval,
      |G (α_p p) u x - ∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x| ≤
        ε / (2 * (P : ℝ) ^ n_cW) := fun p u hu x hx ↦
    transport_op_approx' (hN_eq p) (hH_eq p) (hγ_V (α_p p) (hαp p)) (eN p) (eH p) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hx fun y hy ↦ (happr' p u (hU_eval (α_p p) (hαp p) hu)).2 y hy
  have hcomb := mno_variant_combine' (U_eval := U_eval) hγ_W hγ_V_eval hL_G hr_G hP1 hε hγ_V hV
    (fun α' hα' u hu ↦ (hG_range α' hα').1 u (subset_boundedCubeBall_of_isLipschitzBoundedSet
      (hL_U α' hα').le (hU α' hα') (hU_eval α' hα' hu)))
    hG_lip y l α_p (fun p α _ ↦ abs_le.mpr ⟨by linarith [(hl_bdd p (sampleAtCenters y α)).1],
      (hl_bdd p (sampleAtCenters y α)).2⟩) hfW_appr
    (fun p u x ↦ ∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x) hinner
  have hsum_rew : ∀ α u x, (∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) *
      ∑ k : Fin (H p ^ n_cU p), b p k (sampleAtCenters (c p) u) * τHat p k x) =
      ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H p ^ n_cU p), l p (sampleAtCenters y α) *
        b p k (sampleAtCenters (c p) u) * τHat p k x := fun α u x ↦
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, τHat,
    fun p ↦ by rw [hN_eq p, wrapJ_mem _ (hαp p)]; exact hN' p,
    fun p ↦ by rw [wrapJ_mem _ (hαp p)]; exact hL1' p,
    fun p ↦ by rw [wrapJ_mem _ (hαp p)]; exact hK1' p,
    fun p ↦ by rw [wrapJ_mem _ (hαp p)]; exact hκ1' p, hτ_class,
    fun p ↦ by rw [hH_eq p, wrapJ_mem _ (hαp p), wrapJ_mem _ (hαp p)]; exact hH' p,
    fun p ↦ by rw [wrapJ_mem _ (hαp p), wrapJ_mem _ (hαp p)]; exact hL2' p,
    fun p ↦ by rw [wrapJ_mem _ (hαp p), wrapJ_mem _ (hαp p)]; exact hK2' p,
    fun p ↦ by rw [wrapJ_mem _ (hαp p), wrapJ_mem _ (hαp p)]; exact hκ2' p,
    fun p ↦ inReluClass_iff.mpr fun k ↦ (inReluClass_iff.mp (hb_class' p)) (eH p k),
    fun p k ↦ altTrunk_mem_inLinearCombReluClass (hτ_class p) k, fun p k ↦ huk' p (eH p k),
    fun p α u x ↦ sum_altTrunk_mul_l_eq' (G (α_p p)) (u_k p)
      (uniformGridPoint d_V (γ_V (α_p p)) (N p)) (τ p) (b p) (l p (sampleAtCenters y α))
      (sampleAtCenters (c p) u) x,
    fun α hα u hu ↦ ⟨(hcomb.1 α hα u hu).1.trans_eq' (congrArg _ (funext fun x ↦ hsum_rew α u x)),
      fun x hx ↦ ((hcomb.1 α hα u hu).2 x hx).trans_eq' (by rw [hsum_rew])⟩,
    hcomb.2.trans_eq' (by
      congr 1; ext r; simp only [Set.mem_range, Prod.exists, Subtype.exists]
      constructor <;> rintro ⟨α, hα, u, hu, x, hx, rfl⟩ <;>
        exact ⟨α, hα, u, hu, x, hx, by rw [hsum_rew]⟩)⟩

end Papers.arxiv_2510_25379
