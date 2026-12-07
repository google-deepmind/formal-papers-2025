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

public import Papers.arxiv_2502_02132.Defs

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Local One-Step Error Bound for the Memoryless Approximation

Coordinatewise mean-value and second-order Taylor integral bounds on `historyDomain D n`,
uniform bounds on `correctionTerm` and trajectory increments of `memorylessIter`, and the uniform
`O(h^3)` one-step local approximation theorem (`memoryless_oneStep_error_bound`).

## Main declarations

- `abs_sub_le_sum_lagPartial`: coordinatewise mean-value inequality on `historyDomain D n`.
- `abs_taylorRemainder_history_le`: second-order Taylor remainder bound on `historyDomain D n`
  when the lag-`0` coordinates agree.
- `correctionBound`, `abs_correctionTerm_le`: uniform `|h| * B` bound on `correctionTerm`.
- `norm_memorylessIter_succ_sub_le`, `norm_memorylessIter_sub_le`, `abs_F_constHistory_sub_le`:
  one-step increment, telescoping, and single-step variation bounds along `memorylessIter`.
- `localErrorConst`, `memoryless_oneStep_error_le_of_mem_le`, `memoryless_oneStep_error_bound`:
  explicit constant `C₁ > 0` and uniform `O(h^3)` one-step error bound for all `h ≥ 0`.

## Source correspondence

- `momentum.tex:688-695`:
  `memoryless_oneStep_error_bound`.
- `momentum.tex:964-1000`:
  `abs_taylorRemainder_history_le` through `memoryless_oneStep_error_le_of_mem_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Auxiliary summation and telescoping lemmas -/

section AuxLemmas

private lemma sum_Ico_sub_succ {E : Type*} [AddCommGroup E] (θ : ℕ → E) :
    ∀ {a b : ℕ}, a ≤ b → ∑ s ∈ Finset.Ico a b, (θ s - θ (s + 1)) = θ a - θ b := by
  intro a b hab
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']; abel

private lemma sum_fin_map_le_tsum {α β : Type*} [Fintype α]
    (g : α → β) (hg : Function.Injective g) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b)
    (hs : Summable f) : ∑ a : α, f (g a) ≤ ∑' b : β, f b := by
  classical
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ hg h)]
  exact hs.sum_le_tsum _ fun b _ ↦ hf b

private lemma card_Ico_sub {n k : ℕ} (hk : k ≤ n) : (Finset.Ico (n - k) n).card = k := by
  rw [Nat.card_Ico, Nat.sub_sub_self hk]

private lemma add_smul_sub_mem_historyDomain {d n : ℕ} {D : Set (Fin d → ℝ)}
    (hD_conv : Convex ℝ D) {u v : Fin (n + 1) → Fin d → ℝ}
    (hu : u ∈ historyDomain D n) (hv : v ∈ historyDomain D n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : v + t • (u - v) ∈ historyDomain D n := by
  have hseg : v + t • (u - v) ∈ segment ℝ v u :=
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
  exact (convex_historyDomain hD_conv n).segment_subset hv hu hseg

private lemma abs_sum_lagPartial_mul_le {d n : ℕ}
    {F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ} {γ₁ : ℕ → ℝ}
    {v : Fin (n + 1) → Fin d → ℝ} {r : Fin d} (hγ₁ : ∀ k, 0 ≤ γ₁ k)
    (hLag : ∀ (k : Fin n) (i : Fin d), |lagPartial F v r k.succ i| ≤ γ₁ k.succ.1)
    {X : Fin n → Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hX : ∀ k i, |X k i| ≤ C * (k.succ.1 : ℝ) ^ p)
    (hsum : Summable (fun m : ℕ ↦ γ₁ m * (m : ℝ) ^ p)) :
    |∑ k : Fin n, ∑ i : Fin d, lagPartial F v r k.succ i * X k i| ≤
      (d : ℝ) * C * ∑' m : ℕ, γ₁ m * (m : ℝ) ^ p := by
  have heq : ∀ k : Fin n, (d : ℝ) * (γ₁ k.succ.1 * (C * (k.succ.1 : ℝ) ^ p)) =
      ((d : ℝ) * C) * (γ₁ k.succ.1 * (k.succ.1 : ℝ) ^ p) := fun k ↦ by ring
  calc |∑ k : Fin n, ∑ i : Fin d, lagPartial F v r k.succ i * X k i|
      ≤ ∑ k : Fin n, ∑ i : Fin d, |lagPartial F v r k.succ i * X k i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k : Fin n, ∑ _i : Fin d, γ₁ k.succ.1 * (C * (k.succ.1 : ℝ) ^ p) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hLag k i) (hX k i) (abs_nonneg _) (hγ₁ _)
    _ = (d : ℝ) * C * ∑ k : Fin n, γ₁ k.succ.1 * (k.succ.1 : ℝ) ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp_rw [heq, ← Finset.mul_sum]
    _ ≤ (d : ℝ) * C * ∑' m : ℕ, γ₁ m * (m : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left
            (sum_fin_map_le_tsum (fun k : Fin n ↦ k.succ.1)
              (fun _ _ h ↦ Fin.ext (Nat.succ.inj h)) (fun m : ℕ ↦ γ₁ m * (m : ℝ) ^ p)
              (fun m ↦ mul_nonneg (hγ₁ m) (pow_nonneg (Nat.cast_nonneg m) p)) hsum)
            (mul_nonneg (Nat.cast_nonneg d) hC)

end AuxLemmas

/-! ### Coordinatewise MVT and second-order Taylor remainder bounds -/

section HistoryTaylorBounds

variable {d n : ℕ}

/-- Coordinatewise mean-value inequality on `historyDomain D n` for differentiable maps
`F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ`. -/
theorem abs_sub_le_sum_lagPartial {D : Set (Fin d → ℝ)}
    {F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ} {γ₁ : ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_diff : DifferentiableOn ℝ F (historyDomain D n))
    (hγ₁ : ∀ z ∈ historyDomain D n, ∀ r (k : Fin (n + 1)) (i : Fin d),
      |lagPartial F z r k i| ≤ γ₁ k.1)
    {u v : Fin (n + 1) → Fin d → ℝ}
    (hu : u ∈ historyDomain D n) (hv : v ∈ historyDomain D n) (r : Fin d) :
    |F u r - F v r| ≤ (d : ℝ) * ∑ k : Fin (n + 1), γ₁ k.1 * ‖u k - v k‖ := by
  let g : ℝ → ℝ := fun t ↦ F (v + t • (u - v)) r
  have hline_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ (fun w ↦ F w r) (v + t • (u - v)) (u - v)) t := by
    intro t ht
    have hzt := add_smul_sub_mem_historyDomain hD_conv hu hv ht
    have hFr_at : DifferentiableAt ℝ (fun w ↦ F w r) (v + t • (u - v)) :=
      (differentiableAt_pi.mp (hF_diff.differentiableAt
        ((isOpen_historyDomain hD_open n).mem_nhds hzt))) r
    have hlin : HasDerivAt (fun s : ℝ ↦ v + s • (u - v)) (u - v) t := by
      simpa using ((hasDerivAt_id t).smul_const (u - v)).const_add v
    exact hFr_at.hasFDerivAt.comp_hasDerivAt t hlin
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ fderiv ℝ (fun w ↦ F w r) (v + t • (u - v)) (u - v)) zero_lt_one
    (fun t ht ↦ (hline_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hline_diff t (Set.Ioo_subset_Icc_self ht))
  simp only [g, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
  let z := v + c • (u - v)
  have hz := add_smul_sub_mem_historyDomain hD_conv hu hv (Set.Ioo_subset_Icc_self hc)
  have hdiff_eq : F u r - F v r =
      ∑ k : Fin (n + 1), ∑ i : Fin d, (u k i - v k i) * lagPartial F z r k i := by
    rw [← hslope]; exact fderiv_comp_apply_eq_sum F z r (u - v)
  rw [hdiff_eq]
  calc |∑ k : Fin (n + 1), ∑ i : Fin d, (u k i - v k i) * lagPartial F z r k i|
      ≤ ∑ k : Fin (n + 1), ∑ i : Fin d, |(u k i - v k i) * lagPartial F z r k i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k : Fin (n + 1), ∑ _i : Fin d, γ₁ k.1 * ‖u k - v k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, mul_comm (γ₁ k.1)]
          have hnorm : |u k i - v k i| ≤ ‖u k - v k‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k - v k) i
          exact mul_le_mul hnorm (hγ₁ z hz r k i) (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ∑ k : Fin (n + 1), γ₁ k.1 * ‖u k - v k‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

/-- Second-order Taylor remainder bound on `historyDomain D n` when the lag-`0` blocks agree
(`u 0 = v 0`). -/
theorem abs_taylorRemainder_history_le {D : Set (Fin d → ℝ)}
    {F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ContDiffOn ℝ 2 F (historyDomain D n))
    (hγ₂ : ∀ z ∈ historyDomain D n, ∀ r (k₁ k₂ : Fin (n + 1)) (i j : Fin d),
      |lagPartial2 F z r k₁ k₂ i j| ≤ γ₂ k₁.1 k₂.1)
    {u v : Fin (n + 1) → Fin d → ℝ}
    (hu : u ∈ historyDomain D n) (hv : v ∈ historyDomain D n) (h0 : u 0 = v 0)
    (r : Fin d) :
    |F u r - F v r - ∑ k : Fin n, ∑ i : Fin d,
        (u k.succ i - v k.succ i) * lagPartial F v r k.succ i| ≤
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        γ₂ k₁.succ.1 k₂.succ.1 * ‖u k₁.succ - v k₁.succ‖ * ‖u k₂.succ - v k₂.succ‖ := by
  let f : (Fin (n + 1) → Fin d → ℝ) → ℝ := fun w ↦ F w r
  have hf_c2 : ContDiffOn ℝ 2 f (historyDomain D n) := fun w hw ↦
    (contDiffAt_component_of_contDiffOn (isOpen_historyDomain hD_open n) hF_c2 hw
      r).contDiffWithinAt
  have h1st : fderiv ℝ f v (u - v) =
      ∑ k : Fin n, ∑ i : Fin d, (u k.succ i - v k.succ i) * lagPartial F v r k.succ i := by
    rw [fderiv_comp_apply_eq_sum F v r (u - v), Fin.sum_univ_succ]; simp [Pi.sub_apply, h0]
  have hrem_eq : Convex.taylorRemainder f u v =
      F u r - F v r - ∑ k : Fin n, ∑ i : Fin d,
        (u k.succ i - v k.succ i) * lagPartial F v r k.succ i := by
    rw [Convex.taylorRemainder_def, h1st]
  rw [← hrem_eq, ← Real.norm_eq_abs, Convex.taylorRemainder_eq_integral_fderiv_fderiv_of_convex
    (isOpen_historyDomain hD_open n) (convex_historyDomain hD_conv n) hf_c2 hu hv]
  let M : ℝ := (d : ℝ) ^ 2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n,
    γ₂ k₁.succ.1 k₂.succ.1 * ‖u k₁.succ - v k₁.succ‖ * ‖u k₂.succ - v k₂.succ‖
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - s) • fderiv ℝ (fderiv ℝ f) (v + s • (u - v)) (u - v) (u - v)‖ ≤ (1 - s) * M := by
    intro s hs
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_of_nonneg h1s, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ h1s
    let z := v + s • (u - v)
    have hz := add_smul_sub_mem_historyDomain hD_conv hu hv ⟨hs.1.le, hs.2⟩
    have h2nd : fderiv ℝ (fderiv ℝ f) z (u - v) (u - v) =
        ∑ k₁ : Fin n, ∑ i : Fin d, ∑ k₂ : Fin n, ∑ j : Fin d,
          (u k₁.succ i - v k₁.succ i) * (u k₂.succ j - v k₂.succ j) *
            lagPartial2 F z r k₁.succ k₂.succ i j := by
      rw [fderiv_two_comp_apply_eq_sum F z r (u - v) (u - v), Fin.sum_univ_succ]
      simp only [Pi.sub_apply, h0, sub_self, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]; simp [h0]
    rw [h2nd]
    calc |∑ k₁ : Fin n, ∑ i : Fin d, ∑ k₂ : Fin n, ∑ j : Fin d,
            (u k₁.succ i - v k₁.succ i) * (u k₂.succ j - v k₂.succ j) *
              lagPartial2 F z r k₁.succ k₂.succ i j|
        ≤ ∑ k₁ : Fin n, ∑ i : Fin d, ∑ k₂ : Fin n, ∑ j : Fin d,
            |(u k₁.succ i - v k₁.succ i) * (u k₂.succ j - v k₂.succ j) *
              lagPartial2 F z r k₁.succ k₂.succ i j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ k₁ : Fin n, ∑ _i : Fin d, ∑ k₂ : Fin n, ∑ _j : Fin d,
            γ₂ k₁.succ.1 k₂.succ.1 * ‖u k₁.succ - v k₁.succ‖ * ‖u k₂.succ - v k₂.succ‖ := by
            refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hni : |u k₁.succ i - v k₁.succ i| ≤ ‖u k₁.succ - v k₁.succ‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k₁.succ - v k₁.succ) i
            have hnj : |u k₂.succ j - v k₂.succ j| ≤ ‖u k₂.succ - v k₂.succ‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k₂.succ - v k₂.succ) j
            have hmul := mul_le_mul (mul_le_mul hni hnj (abs_nonneg _) (norm_nonneg _))
              (hγ₂ z hz r k₁.succ k₂.succ i j) (abs_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            linarith [mul_comm (‖u k₁.succ - v k₁.succ‖ * ‖u k₂.succ - v k₂.succ‖)
              (γ₂ k₁.succ.1 k₂.succ.1)]
      _ = M := by
            simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]; ring
  have hint_norm : ‖∫ s in (0 : ℝ)..1,
      (1 - s) • fderiv ℝ (fderiv ℝ f) (v + s • (u - v)) (u - v) (u - v)‖ ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * M :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hbound)
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * M).intervalIntegrable 0 1)
  have hint_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t * t / 2) (1 - x) x := fun x _ ↦
      ((hasDerivAt_id x).sub (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)).congr_deriv
        (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).intervalIntegrable 0 1)]; norm_num
  exact hint_norm.trans_eq <| by
    rw [intervalIntegral.integral_mul_const, hint_one_sub]
    simp only [M]
    ring

end HistoryTaylorBounds

/-! ### Uniform bounds on the correction term and memoryless trajectory -/

section CorrectionAndTrajectory

variable {d : ℕ}

/-- Uniform constant `B = d * γ_{-1} * ∑_{k=0}^∞ k * γ_k` bounding `‖M^{(n)}(θ)‖_∞ / |h|`. -/
noncomputable def correctionBound (d : ℕ) (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) : ℝ :=
  (d : ℝ) * γNeg1 * ∑' k : ℕ, γ₁ k * (k : ℝ)

/-- Definitional unfolding of `correctionBound`. -/
theorem correctionBound_def (d : ℕ) (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) :
    correctionBound d γNeg1 γ₁ = (d : ℝ) * γNeg1 * ∑' k : ℕ, γ₁ k * (k : ℝ) := by
  rw [correctionBound]

/-- Nonnegativity of `correctionBound` when `0 ≤ γNeg1` and `0 ≤ γ₁ k`. -/
theorem correctionBound_nonneg (d : ℕ) {γNeg1 : ℝ} {γ₁ : ℕ → ℝ}
    (hγNeg1 : 0 ≤ γNeg1) (hγ₁ : ∀ k, 0 ≤ γ₁ k) :
    0 ≤ correctionBound d γNeg1 γ₁ := by
  rw [correctionBound_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hγNeg1)
    (tsum_nonneg fun k ↦ mul_nonneg (hγ₁ k) (Nat.cast_nonneg k))

/-- Uniform bound `|M_r^{(n)}(θ)| ≤ |h| * correctionBound d γNeg1 γ₁` for `θ ∈ D`. -/
theorem abs_correctionTerm_le {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    (h : ℝ) (n : ℕ) {θ : Fin d → ℝ} (hθ : θ ∈ D) (r : Fin d) :
    |correctionTerm F h n θ r| ≤ |h| * correctionBound d γNeg1 γ₁ := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with
    ⟨hγNeg1, hγ₁, _, hbound, _, _⟩
  rw [correctionTerm_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
  have hsum_bd : ∀ (k : Fin n) (i : Fin d),
      |∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s θ) i| ≤
        γNeg1 * (k.succ.1 : ℝ) ^ 1 := fun k i ↦ by
    calc |∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s θ) i|
        ≤ ∑ s ∈ Finset.Ico (n - k.succ.1) n, |F s (constHistory s θ) i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.Ico (n - k.succ.1) n, γNeg1 :=
            Finset.sum_le_sum fun s _ ↦ (hbound s (constHistory s θ)
              ((constHistory_mem_historyDomain_iff D s θ).mpr hθ)).1 i
      _ = γNeg1 * (k.succ.1 : ℝ) ^ 1 := by
            rw [Finset.sum_const, card_Ico_sub (Nat.le_of_lt_succ k.succ.isLt), nsmul_eq_mul,
              pow_one, mul_comm]
  have hmain := abs_sum_lagPartial_mul_le (fun k ↦ (hγ₁ k).le)
    (fun k i ↦ (hbound n (constHistory n θ)
      ((constHistory_mem_historyDomain_iff D n θ).mpr hθ)).2.1 r k.succ i)
    hγNeg1.le (p := 1) hsum_bd (by simpa using hB.summable_γ₁_mul)
  simpa [correctionBound_def] using hmain

/-- One-step increment bound for the memoryless trajectory when `0 ≤ h` and `θ̃^{(s)} ∈ D`. -/
theorem norm_memorylessIter_succ_sub_le {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) {s : ℕ}
    (hs : memorylessIter F h θ₀ s ∈ D) :
    ‖memorylessIter F h θ₀ (s + 1) - memorylessIter F h θ₀ s‖ ≤
      h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁ := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with ⟨hγNeg1, hγ₁, _, hbound, _, _⟩
  have hBnn := correctionBound_nonneg d hγNeg1.le (fun k ↦ (hγ₁ k).le)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, memorylessIter_succ]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hsub : memorylessIter F h θ₀ s r -
      h * (F s (constHistory s (memorylessIter F h θ₀ s)) r +
        correctionTerm F h s (memorylessIter F h θ₀ s) r) -
      memorylessIter F h θ₀ s r =
      -(h * (F s (constHistory s (memorylessIter F h θ₀ s)) r +
        correctionTerm F h s (memorylessIter F h θ₀ s) r)) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg hh]
  have hF_bd := (hbound s (constHistory s (memorylessIter F h θ₀ s))
    ((constHistory_mem_historyDomain_iff D s _).mpr hs)).1 r
  have hM_bd : |correctionTerm F h s (memorylessIter F h θ₀ s) r| ≤
      h * correctionBound d γNeg1 γ₁ := by
    simpa [abs_of_nonneg hh] using abs_correctionTerm_le hB h s hs r
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hF_bd hM_bd)) hh).trans_eq
    (by ring)

/-- Telescoping bound `‖θ̃^{(n - k)} - θ̃^{(n)}‖ ≤ k * (h * γ_{-1} + h^2 * B)` for `k ≤ n`. -/
theorem norm_memorylessIter_sub_le {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) {n k : ℕ} (hk : k ≤ n)
    (hmem : ∀ j ≤ n, memorylessIter F h θ₀ j ∈ D) :
    ‖memorylessIter F h θ₀ (n - k) - memorylessIter F h θ₀ n‖ ≤
      (k : ℝ) * (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁) := by
  let θtilde := memorylessIter F h θ₀
  rw [← sum_Ico_sub_succ θtilde (Nat.sub_le n k)]
  calc ‖∑ s ∈ Finset.Ico (n - k) n, (θtilde s - θtilde (s + 1))‖
      ≤ ∑ s ∈ Finset.Ico (n - k) n, ‖θtilde s - θtilde (s + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.Ico (n - k) n, (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [norm_sub_rev]
        exact norm_memorylessIter_succ_sub_le hB hh θ₀ (hmem s (Finset.mem_Ico.mp hs).2.le)
    _ = (k : ℝ) * (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁) := by
        rw [Finset.sum_const, card_Ico_sub hk, nsmul_eq_mul]

/-- Bound on `|F_i^{(s)}(θ̃^{(s)}) - F_i^{(s)}(θ̃^{(n)})|` for `s ≤ n`. -/
theorem abs_F_constHistory_sub_le {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) {n s : ℕ} (hs : s ≤ n)
    (hmem : ∀ j ≤ n, memorylessIter F h θ₀ j ∈ D) (i : Fin d) :
    |F s (constHistory s (memorylessIter F h θ₀ s)) i -
        F s (constHistory s (memorylessIter F h θ₀ n)) i| ≤
      (d : ℝ) * (∑' m : ℕ, γ₁ m) * ((n - s : ℕ) : ℝ) *
        (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁) := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with ⟨_, hγ₁, _, hbound, _, _⟩
  have hmvt := abs_sub_le_sum_lagPartial hD_open hD_conv ((hF_c2 s).differentiableOn (by simp))
    (fun z hz r k j ↦ (hbound s z hz).2.1 r k j)
    ((constHistory_mem_historyDomain_iff D s _).mpr (hmem s hs))
    ((constHistory_mem_historyDomain_iff D s _).mpr (hmem n le_rfl)) i
  have htele : ‖memorylessIter F h θ₀ s - memorylessIter F h θ₀ n‖ ≤
      ((n - s : ℕ) : ℝ) * (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁) := by
    have hsn : n - (n - s) = s := Nat.sub_sub_self hs
    simpa [hsn] using norm_memorylessIter_sub_le hB hh θ₀ (Nat.sub_le n s) hmem
  calc |F s (constHistory s (memorylessIter F h θ₀ s)) i -
          F s (constHistory s (memorylessIter F h θ₀ n)) i|
      ≤ (d : ℝ) * ∑ m : Fin (s + 1),
          γ₁ m.1 * ‖constHistory s (memorylessIter F h θ₀ s) m -
            constHistory s (memorylessIter F h θ₀ n) m‖ := hmvt
    _ = (d : ℝ) * (∑ m : Fin (s + 1), γ₁ m.1) *
          ‖memorylessIter F h θ₀ s - memorylessIter F h θ₀ n‖ := by
        simp [constHistory_apply, ← Finset.sum_mul, mul_assoc]
    _ ≤ (d : ℝ) * (∑' m : ℕ, γ₁ m) *
          (((n - s : ℕ) : ℝ) * (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
            (sum_fin_map_le_tsum Fin.val Fin.val_injective γ₁ (fun m ↦ (hγ₁ m).le) hB.summable_γ₁)
            (Nat.cast_nonneg d))
          htele (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg fun m ↦ (hγ₁ m).le))
    _ = (d : ℝ) * (∑' m : ℕ, γ₁ m) * ((n - s : ℕ) : ℝ) *
          (h * γNeg1 + h ^ 2 * correctionBound d γNeg1 γ₁) := by ring

end CorrectionAndTrajectory

/-! ### Explicit local error constant and Theorem 3.2 -/

section MainTheorem

variable {d : ℕ}

/-- Explicit constant `C₁(d, γ_{-1}, γ₁, γ₂) > 0` for the uniform `O(h^3)` one-step local error
bound of the memoryless iteration, valid for all `h ≥ 0`. -/
noncomputable def localErrorConst (d : ℕ) (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) (γ₂ : ℕ → ℕ → ℝ) : ℝ :=
  let B := correctionBound d γNeg1 γ₁
  let A := γNeg1 + B
  let S₀ := ∑' m : ℕ, γ₁ m
  let S₁₁ := ∑' m : ℕ, γ₁ m * (m : ℝ)
  let S₁₂ := ∑' m : ℕ, γ₁ m * (m : ℝ) ^ 2
  let S₂ := ∑' p : ℕ × ℕ, γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ)
  let cSmall := (1 / 2 : ℝ) * (d : ℝ) ^ 2 * A ^ 2 * S₂ +
    (d : ℝ) ^ 2 * S₀ * S₁₂ * A + (d : ℝ) * B * S₁₁
  max cSmall (2 * γNeg1 + B)

/-- Definitional unfolding of `localErrorConst`. -/
theorem localErrorConst_def (d : ℕ) (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) (γ₂ : ℕ → ℕ → ℝ) :
    localErrorConst d γNeg1 γ₁ γ₂ =
      max ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * (γNeg1 + correctionBound d γNeg1 γ₁) ^ 2 *
          (∑' p : ℕ × ℕ, γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ)) +
        (d : ℝ) ^ 2 * (∑' m : ℕ, γ₁ m) * (∑' m : ℕ, γ₁ m * (m : ℝ) ^ 2) *
          (γNeg1 + correctionBound d γNeg1 γ₁) +
        (d : ℝ) * correctionBound d γNeg1 γ₁ * (∑' m : ℕ, γ₁ m * (m : ℝ)))
        (2 * γNeg1 + correctionBound d γNeg1 γ₁) := by
  rw [localErrorConst]

/-- Positivity of `localErrorConst` whenever `0 < γNeg1` and `∀ k, 0 ≤ γ₁ k`. -/
theorem localErrorConst_pos (d : ℕ) {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} (γ₂ : ℕ → ℕ → ℝ)
    (hγNeg1 : 0 < γNeg1) (hγ₁ : ∀ k, 0 ≤ γ₁ k) :
    0 < localErrorConst d γNeg1 γ₁ γ₂ := by
  have hB := correctionBound_nonneg d hγNeg1.le hγ₁
  rw [localErrorConst_def]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

private lemma memoryless_oneStep_error_le_large {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh1 : 1 ≤ h) (θ₀ : Fin d → ℝ) (n : ℕ)
    (hmem : ∀ m ≤ n, memorylessIter F h θ₀ m ∈ D) :
    ‖memorylessIter F h θ₀ (n + 1) - memorylessIter F h θ₀ n +
        h • F n (historyVec (memorylessIter F h θ₀) n)‖ ≤
      (2 * γNeg1 + correctionBound d γNeg1 γ₁) * h ^ 3 := by
  have hh0 : 0 ≤ h := zero_le_one.trans hh1
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with ⟨hγNeg1, hγ₁, _, hbound, _, _⟩
  have hBnn := correctionBound_nonneg d hγNeg1.le (fun k ↦ (hγ₁ k).le)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, memorylessIter_succ]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : memorylessIter F h θ₀ n r -
      h * (F n (constHistory n (memorylessIter F h θ₀ n)) r +
        correctionTerm F h n (memorylessIter F h θ₀ n) r) -
      memorylessIter F h θ₀ n r + h * F n (historyVec (memorylessIter F h θ₀) n) r =
      h * (F n (historyVec (memorylessIter F h θ₀) n) r -
        F n (constHistory n (memorylessIter F h θ₀ n)) r -
        correctionTerm F h n (memorylessIter F h θ₀ n) r) := by ring
  rw [hrew, abs_mul, abs_of_nonneg hh0]
  have hFu := (hbound n (historyVec (memorylessIter F h θ₀) n)
    ((historyVec_mem_historyDomain_iff D (memorylessIter F h θ₀) n).mpr hmem)).1 r
  have hFv := (hbound n (constHistory n (memorylessIter F h θ₀ n))
    ((constHistory_mem_historyDomain_iff D n (memorylessIter F h θ₀ n)).mpr
      (hmem n le_rfl))).1 r
  have hM : |correctionTerm F h n (memorylessIter F h θ₀ n) r| ≤
      h * correctionBound d γNeg1 γ₁ := by
    simpa [abs_of_nonneg hh0] using abs_correctionTerm_le hB h n (hmem n le_rfl) r
  have htri : |F n (historyVec (memorylessIter F h θ₀) n) r -
      F n (constHistory n (memorylessIter F h θ₀ n)) r -
      correctionTerm F h n (memorylessIter F h θ₀ n) r| ≤
      2 * γNeg1 + h * correctionBound d γNeg1 γ₁ :=
    (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
      ((add_le_add (add_le_add hFu hFv) hM).trans_eq (by ring)))
  have hh2 : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  have hh_le_h3 : h ≤ h ^ 3 := by nlinarith
  have hh2_le_h3 : h ^ 2 ≤ h ^ 3 := by nlinarith
  calc h * |F n (historyVec (memorylessIter F h θ₀) n) r -
          F n (constHistory n (memorylessIter F h θ₀ n)) r -
          correctionTerm F h n (memorylessIter F h θ₀ n) r|
      ≤ 2 * γNeg1 * h + correctionBound d γNeg1 γ₁ * h ^ 2 :=
          (mul_le_mul_of_nonneg_left htri hh0).trans_eq (by ring)
    _ ≤ 2 * γNeg1 * h ^ 3 + correctionBound d γNeg1 γ₁ * h ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_left hh_le_h3 (by linarith))
            (mul_le_mul_of_nonneg_left hh2_le_h3 hBnn)
    _ = (2 * γNeg1 + correctionBound d γNeg1 γ₁) * h ^ 3 := by ring

private lemma memoryless_oneStep_error_le_small {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (θ₀ : Fin d → ℝ) (n : ℕ)
    (hmem : ∀ m ≤ n, memorylessIter F h θ₀ m ∈ D) :
    ‖memorylessIter F h θ₀ (n + 1) - memorylessIter F h θ₀ n +
        h • F n (historyVec (memorylessIter F h θ₀) n)‖ ≤
      ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * (γNeg1 + correctionBound d γNeg1 γ₁) ^ 2 *
          (∑' p : ℕ × ℕ, γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ)) +
        (d : ℝ) ^ 2 * (∑' m : ℕ, γ₁ m) * (∑' m : ℕ, γ₁ m * (m : ℝ) ^ 2) *
          (γNeg1 + correctionBound d γNeg1 γ₁) +
        (d : ℝ) * correctionBound d γNeg1 γ₁ * (∑' m : ℕ, γ₁ m * (m : ℝ))) * h ^ 3 := by
  rcases (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB with
    ⟨hγNeg1, hγ₁, hγ₂, hbound, hsum12, hsum2⟩
  let B := correctionBound d γNeg1 γ₁; let A := γNeg1 + B
  let S₀ := ∑' m : ℕ, γ₁ m; let S₁₁ := ∑' m : ℕ, γ₁ m * (m : ℝ)
  let S₁₂ := ∑' m : ℕ, γ₁ m * (m : ℝ) ^ 2
  let S₂ := ∑' p : ℕ × ℕ, γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ)
  have hBnn := correctionBound_nonneg d hγNeg1.le (fun k ↦ (hγ₁ k).le)
  have hAnn : 0 ≤ A := add_nonneg hγNeg1.le hBnn
  have hS₀nn : 0 ≤ S₀ := tsum_nonneg fun m ↦ (hγ₁ m).le
  have hS₁₁nn : 0 ≤ S₁₁ := tsum_nonneg fun m ↦ mul_nonneg (hγ₁ m).le (Nat.cast_nonneg m)
  have hS₁₂nn : 0 ≤ S₁₂ := tsum_nonneg fun m ↦ mul_nonneg (hγ₁ m).le (sq_nonneg _)
  have hS₂nn : 0 ≤ S₂ := tsum_nonneg fun p ↦
    mul_nonneg (mul_nonneg (hγ₂ p.1 p.2).le (Nat.cast_nonneg p.1)) (Nat.cast_nonneg p.2)
  have hstep_le : h * γNeg1 + h ^ 2 * B ≤ A * h := by
    have hh2 : h ^ 2 ≤ h := by nlinarith
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh2 hBnn)).trans_eq (by ring)
  let cSmall := (1 / 2 : ℝ) * (d : ℝ) ^ 2 * A ^ 2 * S₂ +
    (d : ℝ) ^ 2 * S₀ * S₁₂ * A + (d : ℝ) * B * S₁₁
  have hcSmall_nn : 0 ≤ cSmall := by positivity
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hcSmall_nn (pow_nonneg hh0 3))]
  intro r
  rw [Real.norm_eq_abs, memorylessIter_succ]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  let θtilde := memorylessIter F h θ₀
  let u := historyVec θtilde n; let v := constHistory n (θtilde n)
  have hrew : θtilde n r - h * (F n v r + correctionTerm F h n (θtilde n) r) -
      θtilde n r + h * F n u r =
      h * (F n u r - F n v r - correctionTerm F h n (θtilde n) r) := by ring
  change |θtilde n r - h * (F n v r + correctionTerm F h n (θtilde n) r) -
      θtilde n r + h * F n u r| ≤ cSmall * h ^ 3
  rw [hrew, abs_mul, abs_of_nonneg hh0]
  have hu_mem : u ∈ historyDomain D n := (historyVec_mem_historyDomain_iff D θtilde n).mpr hmem
  have hv_mem : v ∈ historyDomain D n :=
    (constHistory_mem_historyDomain_iff D n (θtilde n)).mpr (hmem n le_rfl)
  have h0 : u 0 = v 0 := by simp [u, v, constHistory_apply]
  let L₁ : ℝ := ∑ k : Fin n, ∑ i : Fin d,
    (u k.succ i - v k.succ i) * lagPartial (F n) v r k.succ i
  let α : Fin n → Fin d → ℝ := fun k i ↦
    ∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s (θtilde n)) i
  let β : Fin n → Fin d → ℝ := fun k i ↦
    ∑ s ∈ Finset.Ico (n - k.succ.1) n,
      (F s (constHistory s (θtilde s)) i - F s (constHistory s (θtilde n)) i)
  let δ : Fin n → Fin d → ℝ := fun k i ↦
    ∑ s ∈ Finset.Ico (n - k.succ.1) n, correctionTerm F h s (θtilde s) i
  have hdiff_coord : ∀ (k : Fin n) (i : Fin d),
      u k.succ i - v k.succ i = h * (α k i + β k i + δ k i) := fun k i ↦ by
    have htele := congrFun (sum_Ico_sub_succ θtilde (Nat.sub_le n k.succ.1)) i
    rw [Finset.sum_apply, Pi.sub_apply] at htele
    have hlhs : u k.succ i - v k.succ i = θtilde (n - k.succ.1) i - θtilde n i := by
      simp [u, v, historyVec_apply, constHistory_apply]
    rw [hlhs, ← htele, show α k i + β k i + δ k i = ∑ s ∈ Finset.Ico (n - k.succ.1) n,
      (F s (constHistory s (θtilde n)) i +
        (F s (constHistory s (θtilde s)) i - F s (constHistory s (θtilde n)) i) +
        correctionTerm F h s (θtilde s) i) by simp only [α, β, δ, ← Finset.sum_add_distrib],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [θtilde, memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    ring
  have hL₁_split : L₁ - correctionTerm F h n (θtilde n) r =
      h * ∑ k : Fin n, ∑ i : Fin d, lagPartial (F n) v r k.succ i * β k i +
      h * ∑ k : Fin n, ∑ i : Fin d, lagPartial (F n) v r k.succ i * δ k i := by
    have hL₁_eq : L₁ = correctionTerm F h n (θtilde n) r +
        h * ∑ k : Fin n, ∑ i : Fin d, lagPartial (F n) v r k.succ i * β k i +
        h * ∑ k : Fin n, ∑ i : Fin d, lagPartial (F n) v r k.succ i * δ k i := by
      rw [correctionTerm_apply]; simp only [L₁]
      have hterm : ∀ k i, (u k.succ i - v k.succ i) * lagPartial (F n) v r k.succ i =
          h * (lagPartial (F n) v r k.succ i * α k i) +
          h * (lagPartial (F n) v r k.succ i * β k i) +
          h * (lagPartial (F n) v r k.succ i * δ k i) := fun k i ↦ by rw [hdiff_coord k i]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [hL₁_eq]; ring
  have hp1 : |F n u r - F n v r - L₁| ≤ ((1 / 2 : ℝ) * (d : ℝ) ^ 2 * A ^ 2 * S₂) * h ^ 2 := by
    have hnorm_uv : ∀ k : Fin n, ‖u k.succ - v k.succ‖ ≤ (k.succ.1 : ℝ) * (A * h) := fun k ↦ by
      have hk := norm_memorylessIter_sub_le hB hh0 θ₀ (Nat.le_of_lt_succ k.succ.isLt) hmem
      rw [show u k.succ - v k.succ = θtilde (n - k.succ.1) - θtilde n by
        ext i; simp [u, v, historyVec_apply, constHistory_apply]]
      exact hk.trans (mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg _))
    have htay := abs_taylorRemainder_history_le hD_open hD_conv (hF_c2 n)
      (fun z hz s k₁ k₂ i j ↦ (hbound n z hz).2.2 s k₁ k₂ i j) hu_mem hv_mem h0 r
    have hsum_bd : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          γ₂ k₁.succ.1 k₂.succ.1 * ‖u k₁.succ - v k₁.succ‖ * ‖u k₂.succ - v k₂.succ‖ ≤
        (A ^ 2 * h ^ 2) * S₂ := by
      have heq : ∀ k₁ k₂ : Fin n, γ₂ k₁.succ.1 k₂.succ.1 * ((k₁.succ.1 : ℝ) * (A * h)) *
          ((k₂.succ.1 : ℝ) * (A * h)) =
          (A ^ 2 * h ^ 2) * (γ₂ k₁.succ.1 k₂.succ.1 * (k₁.succ.1 : ℝ) * (k₂.succ.1 : ℝ)) :=
        fun k₁ k₂ ↦ by ring
      have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (p.1.succ.1, p.2.succ.1)) := by
        intro a b h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (Nat.succ.inj h1)) (Fin.ext (Nat.succ.inj h2))
      calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              γ₂ k₁.succ.1 k₂.succ.1 * ‖u k₁.succ - v k₁.succ‖ * ‖u k₂.succ - v k₂.succ‖
          ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n, γ₂ k₁.succ.1 k₂.succ.1 *
              ((k₁.succ.1 : ℝ) * (A * h)) * ((k₂.succ.1 : ℝ) * (A * h)) :=
              Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦
                mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_uv k₁) (hγ₂ _ _).le)
                  (hnorm_uv k₂) (norm_nonneg _)
                  (mul_nonneg (hγ₂ _ _).le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hAnn hh0)))
        _ = (A ^ 2 * h ^ 2) * ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              γ₂ k₁.succ.1 k₂.succ.1 * (k₁.succ.1 : ℝ) * (k₂.succ.1 : ℝ) := by
              simp_rw [heq, ← Finset.mul_sum]
        _ = (A ^ 2 * h ^ 2) * ∑ p : Fin n × Fin n,
              γ₂ p.1.succ.1 p.2.succ.1 * (p.1.succ.1 : ℝ) * (p.2.succ.1 : ℝ) := by
              rw [Fintype.sum_prod_type]
        _ ≤ (A ^ 2 * h ^ 2) * S₂ := mul_le_mul_of_nonneg_left (sum_fin_map_le_tsum
              (fun p : Fin n × Fin n ↦ (p.1.succ.1, p.2.succ.1)) hinj
              (fun p : ℕ × ℕ ↦ γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ))
              (fun p ↦ mul_nonneg (mul_nonneg (hγ₂ p.1 p.2).le (Nat.cast_nonneg p.1))
                (Nat.cast_nonneg p.2)) hsum2) (by positivity)
    exact htay.trans ((mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring))
  have hp2 : |h * ∑ k : Fin n, ∑ i : Fin d, lagPartial (F n) v r k.succ i * β k i| ≤
      ((d : ℝ) ^ 2 * S₀ * S₁₂ * A) * h ^ 2 := by
    have hβ : ∀ k : Fin n, ∀ i : Fin d, |β k i| ≤ ((d : ℝ) * S₀ * A * h) * (k.succ.1 : ℝ) ^ 2 :=
      fun k i ↦ by
        calc |β k i|
            ≤ ∑ s ∈ Finset.Ico (n - k.succ.1) n,
                |F s (constHistory s (θtilde s)) i - F s (constHistory s (θtilde n)) i| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s ∈ Finset.Ico (n - k.succ.1) n, (d : ℝ) * S₀ * (k.succ.1 : ℝ) * (A * h) :=
                Finset.sum_le_sum fun s hs ↦ by
                  have hsn : s < n := (Finset.mem_Ico.mp hs).2
                  have hns : ((n - s : ℕ) : ℝ) ≤ (k.succ.1 : ℝ) := by
                    exact_mod_cast Nat.sub_le_of_le_add
                      (by have h1 : n - k.succ.1 ≤ s := (Finset.mem_Ico.mp hs).1; omega)
                  exact (abs_F_constHistory_sub_le hD_open hD_conv hF_c2 hB hh0 θ₀ hsn.le hmem i
                    ).trans (mul_le_mul (mul_le_mul_of_nonneg_left hns
                      (mul_nonneg (Nat.cast_nonneg d) hS₀nn)) hstep_le
                      (by positivity) (by positivity))
          _ = ((d : ℝ) * S₀ * A * h) * (k.succ.1 : ℝ) ^ 2 := by
                rw [Finset.sum_const, card_Ico_sub (Nat.le_of_lt_succ k.succ.isLt), nsmul_eq_mul]
                ring
    rw [abs_mul, abs_of_nonneg hh0]
    exact (mul_le_mul_of_nonneg_left (abs_sum_lagPartial_mul_le (fun m ↦ (hγ₁ m).le)
      (fun k i ↦ (hbound n v hv_mem).2.1 r k.succ i) (by positivity) hβ hsum12) hh0).trans_eq
      (by ring)
  have hp3 : |h * ∑ k : Fin n, ∑ i : Fin d, lagPartial (F n) v r k.succ i * δ k i| ≤
      ((d : ℝ) * B * S₁₁) * h ^ 2 := by
    have hδ : ∀ k : Fin n, ∀ i : Fin d, |δ k i| ≤ (h * B) * (k.succ.1 : ℝ) ^ 1 := fun k i ↦ by
      calc |δ k i|
          ≤ ∑ s ∈ Finset.Ico (n - k.succ.1) n, |correctionTerm F h s (θtilde s) i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ Finset.Ico (n - k.succ.1) n, h * B := Finset.sum_le_sum fun s hs ↦ by
              simpa [abs_of_nonneg hh0] using
                abs_correctionTerm_le hB h s (hmem s (Finset.mem_Ico.mp hs).2.le) i
        _ = (h * B) * (k.succ.1 : ℝ) ^ 1 := by
              rw [Finset.sum_const, card_Ico_sub (Nat.le_of_lt_succ k.succ.isLt), nsmul_eq_mul,
                pow_one, mul_comm]
    rw [abs_mul, abs_of_nonneg hh0]
    exact (mul_le_mul_of_nonneg_left (abs_sum_lagPartial_mul_le (fun m ↦ (hγ₁ m).le)
      (fun k i ↦ (hbound n v hv_mem).2.1 r k.succ i) (mul_nonneg hh0 hBnn) hδ
      (by simpa using hB.summable_γ₁_mul)) hh0).trans_eq
      (by simp only [B, S₁₁, pow_one]; ring)
  have htot : |F n u r - F n v r - correctionTerm F h n (θtilde n) r| ≤ cSmall * h ^ 2 := by
    rw [show F n u r - F n v r - correctionTerm F h n (θtilde n) r =
      (F n u r - F n v r - L₁) + (L₁ - correctionTerm F h n (θtilde n) r) by ring, hL₁_split]
    exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans
      ((add_le_add hp1 (add_le_add hp2 hp3)).trans_eq (by simp only [cSmall]; ring))
  exact (mul_le_mul_of_nonneg_left htot hh0).trans_eq (by ring)

/-- One-step local approximation bound at step `n` assuming iterates up to `n` stay in `D`. -/
theorem memoryless_oneStep_error_le_of_mem_le {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hF_c2 : ∀ m, ContDiffOn ℝ 2 (F m) (historyDomain D m))
    (hB : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂)
    {h : ℝ} (hh : 0 ≤ h) (θ₀ : Fin d → ℝ) {n : ℕ}
    (hmem : ∀ m ≤ n, memorylessIter F h θ₀ m ∈ D) :
    ‖memorylessIter F h θ₀ (n + 1) - memorylessIter F h θ₀ n +
        h • F n (historyVec (memorylessIter F h θ₀) n)‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ * h ^ 3 := by
  rcases le_total h 1 with hh1 | hh1
  · refine (memoryless_oneStep_error_le_small hD_open hD_conv hF_c2 hB hh hh1 θ₀ n hmem).trans ?_
    rw [localErrorConst_def]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh 3)
  · refine (memoryless_oneStep_error_le_large hB hh1 θ₀ n hmem).trans ?_
    rw [localErrorConst_def]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hh1) 3)

/-- **Theorem 3.2 (`th:general-momentum-methods`)**: Under Assumption `ass:form-of-fn`
(`IsMemoryDecaying D F`), there exists `C₁ > 0` independent of `h`, `n`, and `θ₀` such that
for all `h ≥ 0` and all `θ₀` whose memoryless trajectory stays in `D`, the one-step local
approximation error in `ℓ_∞` norm is bounded by `C₁ * h ^ 3` uniformly over `n : ℕ`. -/
theorem memoryless_oneStep_error_bound {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    (hDecay : IsMemoryDecaying D F) :
    ∃ C₁ > 0, ∀ (h : ℝ), 0 ≤ h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n, memorylessIter F h θ₀ n ∈ D) →
      (∀ n, ‖memorylessIter F h θ₀ (n + 1) - memorylessIter F h θ₀ n +
          h • F n (historyVec (memorylessIter F h θ₀) n)‖ ≤ C₁ * h ^ 3) ∧
      (⨆ n : ℕ, ‖memorylessIter F h θ₀ (n + 1) - memorylessIter F h θ₀ n +
          h • F n (historyVec (memorylessIter F h θ₀) n)‖) ≤ C₁ * h ^ 3 := by
  rw [isMemoryDecaying_def] at hDecay
  rcases hDecay with ⟨hD_open, hD_conv, hF_c2, γNeg1, γ₁, γ₂, hB⟩
  have hB' := (hasMemoryDecayBounds_def D F γNeg1 γ₁ γ₂).mp hB
  refine ⟨localErrorConst d γNeg1 γ₁ γ₂,
    localErrorConst_pos d γ₂ hB'.1 (fun k ↦ (hB'.2.1 k).le), ?_⟩
  intro h hh θ₀ hmem
  have hpoint : ∀ n : ℕ, ‖memorylessIter F h θ₀ (n + 1) - memorylessIter F h θ₀ n +
      h • F n (historyVec (memorylessIter F h θ₀) n)‖ ≤
      localErrorConst d γNeg1 γ₁ γ₂ * h ^ 3 := fun n ↦
    memoryless_oneStep_error_le_of_mem_le hD_open hD_conv hF_c2 hB hh θ₀ (fun m _ ↦ hmem m)
  exact ⟨hpoint, ciSup_le hpoint⟩

end MainTheorem

end Papers.arxiv_2502_02132
