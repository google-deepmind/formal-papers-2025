module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02132.LocalErrorBound

/-!
# Global Finite-Horizon Error Bound for the Memoryless Approximation

Finite-horizon `O(h^2)` global error bound between the memoryful optimization trajectory
`memoryIter` and the second-order memoryless approximation `memorylessIter`, proved via the
two-quantity induction on `‖θ^{(n)} - θ̃^{(n)}‖_∞` and
`‖θ^{(n+1)} - θ̃^{(n+1)} - θ^{(n)} + θ̃^{(n)}‖_∞` under standard Lean axioms.

## Main declarations

- `globalErrorExpRate`, `globalErrorExpRate_ge_one`, `globalErrorExpRate_pos`: exponential
  growth rate `d₂ = 1 + d * ∑_{k=0}^∞ γ_k` and its lower bound.
- `globalErrorConst`, `globalErrorConst_pos`, `globalErrorConst_mono`: explicit global error
  constant `C₂(T) = C₁ * exp(d₂ * T)` and its positivity and monotonicity in `T`.
- `memory_sub_memoryless_induct`: inductive two-part bound on iterate discrepancy and step
  increment discrepancy for all `n ≤ N`.
- `global_memoryless_error_le_of_bounds`, `global_memoryless_error_sup'_le_of_bounds`,
  `global_memoryless_error_bound`: explicit and existential `O(h^2)` finite-horizon global
  error bounds (`cor:global-error`).

## Source correspondence

- `momentum.tex:701-703`:
  `global_memoryless_error_bound`.
- `momentum.tex:1002-1058`:
  `globalErrorExpRate`, `globalErrorConst`, `memory_sub_memoryless_induct`,
  `global_memoryless_error_le_of_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

/-! ### Exponential growth rate and global error constant -/

section GlobalConstants

/-- Exponential growth rate `1 + d * ∑_{k=0}^∞ γ_k` appearing in the finite-horizon global
error induction. -/
noncomputable def globalErrorExpRate (d : ℕ) (γ₁ : ℕ → ℝ) : ℝ :=
  1 + (d : ℝ) * ∑' k : ℕ, γ₁ k

/-- Definitional unfolding of `globalErrorExpRate`. -/
theorem globalErrorExpRate_def (d : ℕ) (γ₁ : ℕ → ℝ) :
    globalErrorExpRate d γ₁ = 1 + (d : ℝ) * ∑' k : ℕ, γ₁ k := by
  rw [globalErrorExpRate]

/-- Lower bound `1 ≤ globalErrorExpRate d γ₁` when `0 ≤ γ₁ k` for all `k`. -/
theorem globalErrorExpRate_ge_one (d : ℕ) {γ₁ : ℕ → ℝ} (hγ₁ : ∀ k, 0 ≤ γ₁ k) :
    1 ≤ globalErrorExpRate d γ₁ := by
  rw [globalErrorExpRate_def]
  have htsum : 0 ≤ ∑' k : ℕ, γ₁ k := tsum_nonneg hγ₁
  have hprod : 0 ≤ (d : ℝ) * ∑' k : ℕ, γ₁ k := mul_nonneg (Nat.cast_nonneg d) htsum
  linarith

/-- Positivity of `globalErrorExpRate` when `0 ≤ γ₁ k` for all `k`. -/
theorem globalErrorExpRate_pos (d : ℕ) {γ₁ : ℕ → ℝ} (hγ₁ : ∀ k, 0 ≤ γ₁ k) :
    0 < globalErrorExpRate d γ₁ :=
  lt_of_lt_of_le zero_lt_one (globalErrorExpRate_ge_one d hγ₁)

/-- Explicit finite-horizon global error constant
`localErrorConst d γNeg1 γ₁ γ₂ * exp (globalErrorExpRate d γ₁ * T)` for the `O(h^2)` global
approximation bound on `[0, ⌊T / h⌋]`. -/
noncomputable def globalErrorConst (d : ℕ) (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) (γ₂ : ℕ → ℕ → ℝ)
    (T : ℝ) : ℝ :=
  localErrorConst d γNeg1 γ₁ γ₂ * Real.exp (globalErrorExpRate d γ₁ * T)

/-- Definitional unfolding of `globalErrorConst`. -/
theorem globalErrorConst_def (d : ℕ) (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) (γ₂ : ℕ → ℕ → ℝ)
    (T : ℝ) :
    globalErrorConst d γNeg1 γ₁ γ₂ T =
      localErrorConst d γNeg1 γ₁ γ₂ * Real.exp (globalErrorExpRate d γ₁ * T) := by
  rw [globalErrorConst]

/-- Positivity of `globalErrorConst` whenever `0 < γNeg1` and `∀ k, 0 ≤ γ₁ k`. -/
theorem globalErrorConst_pos (d : ℕ) {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} (γ₂ : ℕ → ℕ → ℝ) (T : ℝ)
    (hγNeg1 : 0 < γNeg1) (hγ₁ : ∀ k, 0 ≤ γ₁ k) :
    0 < globalErrorConst d γNeg1 γ₁ γ₂ T := by
  rw [globalErrorConst_def]
  exact mul_pos (localErrorConst_pos d γ₂ hγNeg1 hγ₁) (Real.exp_pos _)

/-- Monotonicity of `globalErrorConst` in the horizon `T` when `0 < γNeg1` and
`∀ k, 0 ≤ γ₁ k`. -/
theorem globalErrorConst_mono (d : ℕ) {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} (γ₂ : ℕ → ℕ → ℝ)
    (hγNeg1 : 0 < γNeg1) (hγ₁ : ∀ k, 0 ≤ γ₁ k) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    globalErrorConst d γNeg1 γ₁ γ₂ T₁ ≤ globalErrorConst d γNeg1 γ₁ γ₂ T₂ := by
  rw [globalErrorConst_def, globalErrorConst_def]
  have hd₁ : 0 ≤ localErrorConst d γNeg1 γ₁ γ₂ :=
    (localErrorConst_pos d γ₂ hγNeg1 hγ₁).le
  have hd₂ : 0 ≤ globalErrorExpRate d γ₁ := (globalErrorExpRate_pos d hγ₁).le
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hd₂)) hd₁

end GlobalConstants

/-! ### Finite-horizon induction helpers -/

section AuxInduct

private lemma sum_fin_val_le_tsum {n : ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : Summable f) :
    ∑ k : Fin n, f k.1 ≤ ∑' k : ℕ, f k := by
  classical
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Fin.ext h)]
  exact hs.sum_le_tsum _ fun k _ ↦ hf k

private lemma memory_sub_memoryless_base {d : ℕ}
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} (γ₂ : ℕ → ℕ → ℝ)
    (hγNeg1 : 0 < γNeg1) (hγ₁ : ∀ k, 0 ≤ γ₁ k)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) :
    ‖memoryIter F h θ₀ 0 - memorylessIter F h θ₀ 0‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ *
        Real.exp (globalErrorExpRate d γ₁ * ((0 : ℕ) : ℝ) * h) * h ^ 2 ∧
    ‖memoryIter F h θ₀ 1 - memorylessIter F h θ₀ 1 -
        memoryIter F h θ₀ 0 + memorylessIter F h θ₀ 0‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ * globalErrorExpRate d γ₁ *
        Real.exp (globalErrorExpRate d γ₁ * ((0 : ℕ) : ℝ) * h) * h ^ 3 := by
  have hd₁ : 0 ≤ localErrorConst d γNeg1 γ₁ γ₂ :=
    (localErrorConst_pos d γ₂ hγNeg1 hγ₁).le
  have hd₂ : 0 ≤ globalErrorExpRate d γ₁ := (globalErrorExpRate_pos d hγ₁).le
  refine ⟨?_, ?_⟩
  · rw [memoryIter_zero, memorylessIter_zero, sub_self, norm_zero]
    positivity
  · rw [memorylessIter_one_eq_memoryIter_one, memoryIter_zero, memorylessIter_zero]
    have hzero : memoryIter F h θ₀ 1 - memoryIter F h θ₀ 1 - θ₀ + θ₀ = 0 := by abel
    rw [hzero, norm_zero]
    positivity

private lemma memory_sub_memoryless_step_part1 {d : ℕ}
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} (γ₂ : ℕ → ℕ → ℝ)
    (hγNeg1 : 0 < γNeg1) (hγ₁ : ∀ k, 0 ≤ γ₁ k)
    (h : ℝ) (θ₀ : Fin d → ℝ) (m : ℕ)
    (ih1 : ‖memoryIter F h θ₀ m - memorylessIter F h θ₀ m‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ *
        Real.exp (globalErrorExpRate d γ₁ * (m : ℝ) * h) * h ^ 2)
    (ih2 : ‖memoryIter F h θ₀ (m + 1) - memorylessIter F h θ₀ (m + 1) -
        memoryIter F h θ₀ m + memorylessIter F h θ₀ m‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ * globalErrorExpRate d γ₁ *
        Real.exp (globalErrorExpRate d γ₁ * (m : ℝ) * h) * h ^ 3) :
    ‖memoryIter F h θ₀ (m + 1) - memorylessIter F h θ₀ (m + 1)‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ *
        Real.exp (globalErrorExpRate d γ₁ * ((m + 1 : ℕ) : ℝ) * h) * h ^ 2 := by
  set d₁ := localErrorConst d γNeg1 γ₁ γ₂
  set d₂ := globalErrorExpRate d γ₁
  have hd₁ : 0 ≤ d₁ := (localErrorConst_pos d γ₂ hγNeg1 hγ₁).le
  have hsplit : memoryIter F h θ₀ (m + 1) - memorylessIter F h θ₀ (m + 1) =
      (memoryIter F h θ₀ m - memorylessIter F h θ₀ m) +
      (memoryIter F h θ₀ (m + 1) - memorylessIter F h θ₀ (m + 1) -
        memoryIter F h θ₀ m + memorylessIter F h θ₀ m) := by abel
  have hexp_le : (d₂ * h + 1) * Real.exp (d₂ * (m : ℝ) * h) ≤
      Real.exp (d₂ * ((m + 1 : ℕ) : ℝ) * h) := by
    have h1 := Real.add_one_le_exp (d₂ * h)
    have hm1 : Real.exp (d₂ * h) * Real.exp (d₂ * (m : ℝ) * h) =
        Real.exp (d₂ * ((m + 1 : ℕ) : ℝ) * h) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc (d₂ * h + 1) * Real.exp (d₂ * (m : ℝ) * h)
        ≤ Real.exp (d₂ * h) * Real.exp (d₂ * (m : ℝ) * h) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (d₂ * ((m + 1 : ℕ) : ℝ) * h) := hm1
  calc ‖memoryIter F h θ₀ (m + 1) - memorylessIter F h θ₀ (m + 1)‖
      ≤ ‖memoryIter F h θ₀ m - memorylessIter F h θ₀ m‖ +
          ‖memoryIter F h θ₀ (m + 1) - memorylessIter F h θ₀ (m + 1) -
            memoryIter F h θ₀ m + memorylessIter F h θ₀ m‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
    _ ≤ d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 +
          d₁ * d₂ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 := add_le_add ih1 ih2
    _ = d₁ * ((d₂ * h + 1) * Real.exp (d₂ * (m : ℝ) * h)) * h ^ 2 := by ring
    _ ≤ d₁ * Real.exp (d₂ * ((m + 1 : ℕ) : ℝ) * h) * h ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le hd₁) (sq_nonneg h)

private lemma memory_sub_memoryless_step_part2 {d : ℕ} {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) (n : ℕ)
    (hmemθ : ∀ k ≤ n, memoryIter F h θ₀ k ∈ D)
    (hmemθtilde : ∀ k ≤ n, memorylessIter F h θ₀ k ∈ D)
    (hdiff : ∀ k ≤ n,
      ‖memoryIter F h θ₀ k - memorylessIter F h θ₀ k‖ ≤
        localErrorConst d γNeg1 γ₁ γ₂ *
          Real.exp (globalErrorExpRate d γ₁ * (k : ℝ) * h) * h ^ 2) :
    ‖memoryIter F h θ₀ (n + 1) - memorylessIter F h θ₀ (n + 1) -
        memoryIter F h θ₀ n + memorylessIter F h θ₀ n‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ * globalErrorExpRate d γ₁ *
        Real.exp (globalErrorExpRate d γ₁ * (n : ℝ) * h) * h ^ 3 := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with
    ⟨hγNeg1, hγ₁, _, hbound, _, _⟩
  let θ := memoryIter F h θ₀
  let θtilde := memorylessIter F h θ₀
  set d₁ := localErrorConst d γNeg1 γ₁ γ₂
  set d₂ := globalErrorExpRate d γ₁
  have hd₁ : 0 ≤ d₁ := (localErrorConst_pos d γ₂ hγNeg1 (fun k ↦ (hγ₁ k).le)).le
  have hd₂ : 0 ≤ d₂ := (globalErrorExpRate_pos d (fun k ↦ (hγ₁ k).le)).le
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs]
  have hrew : (θ (n + 1) - θtilde (n + 1) - θ n + θtilde n) r =
      h * (F n (historyVec θtilde n) r - F n (historyVec θ n) r) -
        (θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r := by
    simp only [θ, memoryIter_succ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htri : |h * (F n (historyVec θtilde n) r - F n (historyVec θ n) r) -
      (θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r| ≤
      h * |F n (historyVec θtilde n) r - F n (historyVec θ n) r| +
        |(θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hh]
  have hloc_vec := memoryless_oneStep_error_le_of_mem_le hD_open hD_conv hF_c2 hB hh θ₀
    hmemθtilde
  have hloc_r : |(θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r| ≤
      d₁ * h ^ 3 := by
    have hnorm := norm_le_pi_norm (θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans hloc_vec
  have hloc_exp : |(θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r| ≤
      d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
    refine hloc_r.trans ?_
    have hexp1 : 1 ≤ Real.exp (d₂ * (n : ℝ) * h) := Real.one_le_exp (by positivity)
    calc d₁ * h ^ 3 = d₁ * 1 * h ^ 3 := by ring
      _ ≤ d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hd₁) (pow_nonneg hh 3)
  have hu_mem : historyVec θtilde n ∈ historyDomain D n :=
    (historyVec_mem_historyDomain_iff D θtilde n).mpr hmemθtilde
  have hv_mem : historyVec θ n ∈ historyDomain D n :=
    (historyVec_mem_historyDomain_iff D θ n).mpr hmemθ
  have hmvt := abs_sub_le_sum_lagPartial hD_open hD_conv
    ((hF_c2 n).differentiableOn (by simp))
    (fun z hz s k i ↦ (hbound n z hz).2.1 s k i) hu_mem hv_mem r
  have hlag_diff : ∀ k : Fin (n + 1),
      ‖historyVec θtilde n k - historyVec θ n k‖ ≤
        d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 := fun k ↦ by
    have hkn : n - k.1 ≤ n := Nat.sub_le n k.1
    rw [historyVec_apply, historyVec_apply, norm_sub_rev]
    have hk_le : ((n - k.1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    have hexp_mono : Real.exp (d₂ * ((n - k.1 : ℕ) : ℝ) * h) ≤
        Real.exp (d₂ * (n : ℝ) * h) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hd₂) hh)
    exact (hdiff (n - k.1) hkn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono hd₁) (sq_nonneg h))
  have hF_diff : |F n (historyVec θtilde n) r - F n (historyVec θ n) r| ≤
      (d : ℝ) * (∑' k : ℕ, γ₁ k) * (d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2) := by
    calc |F n (historyVec θtilde n) r - F n (historyVec θ n) r|
        ≤ (d : ℝ) * ∑ k : Fin (n + 1),
            γ₁ k.1 * ‖historyVec θtilde n k - historyVec θ n k‖ := hmvt
      _ ≤ (d : ℝ) * ∑ k : Fin (n + 1),
            γ₁ k.1 * (d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (Nat.cast_nonneg d)
          exact mul_le_mul_of_nonneg_left (hlag_diff k) (hγ₁ k.1).le
      _ = (d : ℝ) * (∑ k : Fin (n + 1), γ₁ k.1) *
            (d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2) := by
          rw [← Finset.sum_mul, ← mul_assoc]
      _ ≤ (d : ℝ) * (∑' k : ℕ, γ₁ k) *
            (d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (sum_fin_val_le_tsum (fun k ↦ (hγ₁ k).le) hB.summable_γ₁)
            (Nat.cast_nonneg d)
  have hmem_term : h * |F n (historyVec θtilde n) r - F n (historyVec θ n) r| ≤
      (d : ℝ) * (∑' k : ℕ, γ₁ k) * d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 :=
    (mul_le_mul_of_nonneg_left hF_diff hh).trans_eq (by ring)
  rw [hrew]
  calc |h * (F n (historyVec θtilde n) r - F n (historyVec θ n) r) -
          (θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r|
      ≤ h * |F n (historyVec θtilde n) r - F n (historyVec θ n) r| +
          |(θtilde (n + 1) - θtilde n + h • F n (historyVec θtilde n)) r| := htri
    _ ≤ (d : ℝ) * (∑' k : ℕ, γ₁ k) * d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 +
          d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := add_le_add hmem_term hloc_exp
    _ = d₁ * d₂ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
          simp only [d₂, globalErrorExpRate_def]
          ring

end AuxInduct

/-! ### Finite-horizon induction and Corollary (`cor:global-error`) -/

section GlobalError

variable {d : ℕ}

/-- Finite-horizon two-part inductive bound on the global iterate error
`‖θ^{(n)} - θ̃^{(n)}‖_∞` and its first difference
`‖θ^{(n+1)} - θ̃^{(n+1)} - θ^{(n)} + θ̃^{(n)}‖_∞` for all `n ≤ N` when `0 ≤ h` and
both trajectories remain in `D` up to index `N`. -/
theorem memory_sub_memoryless_induct {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) (N : ℕ)
    (hmemθ : ∀ m ≤ N, memoryIter F h θ₀ m ∈ D)
    (hmemθtilde : ∀ m ≤ N, memorylessIter F h θ₀ m ∈ D) :
    ∀ n ≤ N,
      ‖memoryIter F h θ₀ n - memorylessIter F h θ₀ n‖ ≤
        localErrorConst d γNeg1 γ₁ γ₂ *
          Real.exp (globalErrorExpRate d γ₁ * (n : ℝ) * h) * h ^ 2 ∧
      ‖memoryIter F h θ₀ (n + 1) - memorylessIter F h θ₀ (n + 1) -
          memoryIter F h θ₀ n + memorylessIter F h θ₀ n‖ ≤
        localErrorConst d γNeg1 γ₁ γ₂ * globalErrorExpRate d γ₁ *
          Real.exp (globalErrorExpRate d γ₁ * (n : ℝ) * h) * h ^ 3 := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with ⟨hγNeg1, hγ₁, _⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN
    cases n with
    | zero =>
      exact memory_sub_memoryless_base F γ₂ hγNeg1 (fun k ↦ (hγ₁ k).le) hh θ₀
    | succ m =>
      have hmN : m ≤ N := Nat.le_of_succ_le hnN
      have ihm := ih m (Nat.lt_succ_self m) hmN
      have hpart1 := memory_sub_memoryless_step_part1 F γ₂ hγNeg1
        (fun k ↦ (hγ₁ k).le) h θ₀ m ihm.1 ihm.2
      have hdiff : ∀ k ≤ m + 1,
          ‖memoryIter F h θ₀ k - memorylessIter F h θ₀ k‖ ≤
            localErrorConst d γNeg1 γ₁ γ₂ *
              Real.exp (globalErrorExpRate d γ₁ * (k : ℝ) * h) * h ^ 2 := by
        intro k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact hpart1
        · exact (ih k hlt (hk.trans hnN)).1
      have hpart2 := memory_sub_memoryless_step_part2 hD_open hD_conv hF_c2 hB hh θ₀
        (m + 1) (fun k hk ↦ hmemθ k (hk.trans hnN))
        (fun k hk ↦ hmemθtilde k (hk.trans hnN)) hdiff
      exact ⟨hpart1, hpart2⟩

/-- Explicit pointwise finite-horizon `O(h^2)` global error bound under
`HasMemoryDecayBounds` for all `0 < h`, `0 ≤ T`, and `n ≤ ⌊T / h⌋`. -/
theorem global_memoryless_error_le_of_bounds {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 < h) {T : ℝ} (hT : 0 ≤ T) (θ₀ : Fin d → ℝ)
    (hmemθ : ∀ m ≤ Nat.floor (T / h), memoryIter F h θ₀ m ∈ D)
    (hmemθtilde : ∀ m ≤ Nat.floor (T / h), memorylessIter F h θ₀ m ∈ D)
    {n : ℕ} (hn : n ≤ Nat.floor (T / h)) :
    ‖memoryIter F h θ₀ n - memorylessIter F h θ₀ n‖ ≤
      globalErrorConst d γNeg1 γ₁ γ₂ T * h ^ 2 := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with ⟨hγNeg1, hγ₁, _⟩
  have hind := (memory_sub_memoryless_induct hD_open hD_conv hF_c2 hB hh.le θ₀
    (Nat.floor (T / h)) hmemθ hmemθtilde n hn).1
  have hnh : (n : ℝ) * h ≤ T := by
    have hfl : ((Nat.floor (T / h) : ℕ) : ℝ) ≤ T / h := Nat.floor_le (div_nonneg hT hh.le)
    have hn_le : (n : ℝ) ≤ T / h := (Nat.cast_le.mpr hn).trans hfl
    calc (n : ℝ) * h ≤ (T / h) * h := mul_le_mul_of_nonneg_right hn_le hh.le
      _ = T := div_mul_cancel₀ T hh.ne'
  have hd₁ : 0 ≤ localErrorConst d γNeg1 γ₁ γ₂ :=
    (localErrorConst_pos d γ₂ hγNeg1 (fun k ↦ (hγ₁ k).le)).le
  have hd₂ : 0 ≤ globalErrorExpRate d γ₁ :=
    (globalErrorExpRate_pos d (fun k ↦ (hγ₁ k).le)).le
  have hexp : Real.exp (globalErrorExpRate d γ₁ * (n : ℝ) * h) ≤
      Real.exp (globalErrorExpRate d γ₁ * T) := by
    rw [mul_assoc (globalErrorExpRate d γ₁) (n : ℝ) h]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnh hd₂)
  rw [globalErrorConst_def]
  exact hind.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp hd₁) (sq_nonneg h))

/-- Explicit finite-horizon `O(h^2)` uniform maximum error bound over `{0, …, ⌊T / h⌋}` under
`HasMemoryDecayBounds`. -/
theorem global_memoryless_error_sup'_le_of_bounds {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 < h) {T : ℝ} (hT : 0 ≤ T) (θ₀ : Fin d → ℝ)
    (hmemθ : ∀ m ≤ Nat.floor (T / h), memoryIter F h θ₀ m ∈ D)
    (hmemθtilde : ∀ m ≤ Nat.floor (T / h), memorylessIter F h θ₀ m ∈ D) :
    (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter F h θ₀ n - memorylessIter F h θ₀ n‖) ≤
      globalErrorConst d γNeg1 γ₁ γ₂ T * h ^ 2 := by
  rw [Finset.sup'_le_iff]
  intro n hn
  rw [Finset.mem_range, Nat.lt_succ_iff] at hn
  exact global_memoryless_error_le_of_bounds hD_open hD_conv hF_c2 hB hh hT θ₀
    hmemθ hmemθtilde hn

/-- Global finite-horizon `O(h^2)` error bound (`cor:global-error`): under `IsMemoryDecaying`,
for any horizon `T ≥ 0` there exists `C₂ > 0` independent of `h` and `θ₀` such that whenever
both `memoryIter` and `memorylessIter` stay in `D` up to step `⌊T / h⌋`, their `ℓ_∞` distance
is at most `C₂ * h ^ 2` uniformly over `0 ≤ n ≤ ⌊T / h⌋`. -/
theorem global_memoryless_error_bound {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    (hDecay : IsMemoryDecaying D F) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter F h θ₀ n ∈ D ∧ memorylessIter F h θ₀ n ∈ D) →
      (∀ n ≤ Nat.floor (T / h),
        ‖memoryIter F h θ₀ n - memorylessIter F h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter F h θ₀ n - memorylessIter F h θ₀ n‖) ≤ C₂ * h ^ 2 := by
  rw [isMemoryDecaying_def] at hDecay
  rcases hDecay with ⟨hD_open, hD_conv, hF_c2, γNeg1, γ₁, γ₂, hB⟩
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with ⟨hγNeg1, hγ₁, _⟩
  refine ⟨globalErrorConst d γNeg1 γ₁ γ₂ T,
    globalErrorConst_pos d γ₂ T hγNeg1 (fun k ↦ (hγ₁ k).le), ?_⟩
  intro h hh θ₀ hmem
  have hmemθ : ∀ m ≤ Nat.floor (T / h), memoryIter F h θ₀ m ∈ D := fun m hm ↦ (hmem m hm).1
  have hmemθtilde : ∀ m ≤ Nat.floor (T / h), memorylessIter F h θ₀ m ∈ D :=
    fun m hm ↦ (hmem m hm).2
  exact ⟨fun n hn ↦ global_memoryless_error_le_of_bounds hD_open hD_conv hF_c2 hB hh hT θ₀
      hmemθ hmemθtilde hn,
    global_memoryless_error_sup'_le_of_bounds hD_open hD_conv hF_c2 hB hh hT θ₀
      hmemθ hmemθtilde⟩

end GlobalError

end Papers.arxiv_2502_02132
