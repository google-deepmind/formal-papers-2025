module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Resonant Fourier Tail Estimates for the Ring-Shaped LLE

This module establishes non-resonant Fourier divisor-sum bounds used in Proposition `prop:2219`
for steady-state solutions of the ring-shaped LLE across all positive normalized detunings
$\mu = 2\alpha_{RS}/\beta$:

1. `nonres_sum_all_le_four`: for $\mu \le 1/2$, $\sum_{n \ne 0} n^{-2} \le 4$.
2. `nonres_sum_mid_mu_le_four`: for $1/2 < \mu < 4$, omitting $\{0, \pm n_0\}$ gives sum $\le 4$.
3. `resonant_nonres_sum_bound_sharp`: for $\mu \ge 4$, omitting $\{0, \pm n_0\}$ gives sum
   $\le 15 / \sqrt{m}$ with $m = \lfloor\sqrt{\mu}\rfloor$.

## Main declarations

- `nonres_sum_all_le_four`
- `nonres_sum_mid_mu_le_four`
- `resonant_nonres_sum_bound_sharp`

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:2219`.
-/

public section

namespace Papers.arxiv_2502_02136

open Real

/-! ### 1. Shared Tail Helpers -/

private lemma sum_range_inv_nat_sq_tail_le (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ Finset.range M, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (N : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((N + k : ℕ) : ℝ)
  have hterm : ∀ k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ≤ f k - f (k + 1) := fun k ↦ by
    have hk0 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast1 : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hsub : 1 / ((N + k : ℕ) : ℝ) - 1 / (((N + k : ℕ) : ℝ) + 1) =
        1 / (((N + k : ℕ) : ℝ) * (((N + k : ℕ) : ℝ) + 1)) := by
      field_simp [hk0.ne', (by linarith only [hk0] : ((N + k : ℕ) : ℝ) + 1 ≠ 0)]
      ring
    dsimp only [f]
    rw [hcast, hcast1, hsub, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hk0])
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [Finset.sum_range_sub' f M]
  have hfm : 0 ≤ f M := by dsimp only [f]; positivity
  have hf0 : f 0 = 1 / (N : ℝ) := by dsimp only [f]; simp
  linarith only [hfm, hf0]

private lemma summable_inv_nat_sq_tail (N : ℕ) :
    Summable (fun k : ℕ ↦ (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) := by
  by_cases hN : 1 ≤ N
  · exact summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_nat_sq_tail_le N hN)
  · have hN0 : N = 0 := by omega
    subst hN0
    have h1 : Summable (fun k : ℕ ↦ (((1 + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) :=
      summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_nat_sq_tail_le 1 le_rfl)
    refine (summable_nat_add_iff 1).1 ?_
    refine h1.congr fun k ↦ ?_
    rw [show (0 + 1 + (k + 1) : ℕ) = 1 + 1 + k by omega]

private lemma tsum_inv_nat_sq_tail_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (N : ℝ) :=
  (summable_inv_nat_sq_tail N).tsum_le_of_sum_range_le (sum_range_inv_nat_sq_tail_le N hN)

private lemma tsum_int_outside_Icc_le {g : ℤ → ℝ} (hg : Summable g) (N : ℕ) :
    ∑' n : ℤ, g n ≤ (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n) +
      (∑' k : ℕ, g ((N + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, g (-((N + 1 + k : ℕ) : ℤ))) := by
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsplit : ∑' n : ℤ, g n = (∑ n ∈ S, g n) + ∑' x : ↑(S : Set ℤ)ᶜ, g x :=
    (hg.sum_add_tsum_compl (s := S)).symm
  let e : ℕ ⊕ ℕ ≃ ↑(S : Set ℤ)ᶜ :=
    { toFun := Sum.elim
        (fun k ↦ ⟨((N + 1 + k : ℕ) : ℤ), by simp [S]; omega⟩)
        (fun k ↦ ⟨-((N + 1 + k : ℕ) : ℤ), by simp [S]; omega⟩)
      invFun := fun x ↦
        if h : (N : ℤ) < x.1 then Sum.inl (Int.toNat (x.1 - (N + 1)))
        else Sum.inr (Int.toNat (-x.1 - (N + 1)))
      left_inv := fun s ↦ by
        rcases s with k | k <;> simp <;> omega
      right_inv := fun x ↦ by
        have hx := x.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, S, not_and, not_le] at hx
        by_cases h : (N : ℤ) < x.1
        · ext; simp [h]; omega
        · have hx' : x.1 < -(N : ℤ) := by omega
          ext; simp [h]; omega }
  have hsub : Summable (fun x : ↑(S : Set ℤ)ᶜ ↦ g x) := hg.subtype _
  have he : Summable (fun s : ℕ ⊕ ℕ ↦ g (e s)) := (Equiv.summable_iff e).2 hsub
  have h1 : Summable ((fun s : ℕ ⊕ ℕ ↦ g (e s)) ∘ Sum.inl) :=
    he.comp_injective Sum.inl_injective
  have h2 : Summable ((fun s : ℕ ⊕ ℕ ↦ g (e s)) ∘ Sum.inr) :=
    he.comp_injective Sum.inr_injective
  have hcompl : (∑' x : ↑(S : Set ℤ)ᶜ, g x) =
      (∑' k : ℕ, g ((N + 1 + k : ℕ) : ℤ)) + (∑' k : ℕ, g (-((N + 1 + k : ℕ) : ℤ))) := by
    rw [← e.tsum_eq (fun x : ↑(S : Set ℤ)ᶜ ↦ g x), Summable.tsum_sum h1 h2]
    rfl
  rw [hsplit, hcompl, add_assoc]

private lemma summable_of_ite_zero {g : ℤ → ℝ} (hg_nn : ∀ n : ℤ, 0 ≤ g n)
    (hg_sum : Summable g) (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun n : ℤ ↦ if P n then 0 else g n) := by
  have hnn : ∀ n : ℤ, 0 ≤ if P n then 0 else g n := fun n ↦ by
    split_ifs <;> [exact le_rfl; exact hg_nn n]
  exact Summable.of_nonneg_of_le hnn
    (fun n ↦ by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg_sum

private lemma tsum_pos_neg_tail_le {g' : ℤ → ℝ} (hg'_sum : Summable g')
    {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (hpos : ∀ k : ℕ, g' ((N + 1 + k : ℕ) : ℤ) ≤ C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹)
    (hneg : ∀ k : ℕ, g' (-((N + 1 + k : ℕ) : ℤ)) ≤ C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) :
    (∑' k : ℕ, g' ((N + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, g' (-((N + 1 + k : ℕ) : ℤ))) ≤ 2 * C / (N : ℝ) := by
  have hsingle : ∀ (f : ℕ → ℤ), Function.Injective f →
      (∀ k : ℕ, g' (f k) ≤ C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) →
      ∑' k : ℕ, g' (f k) ≤ C * (1 / (N : ℝ)) := fun f hf hbd ↦
    ((hg'_sum.comp_injective hf).tsum_le_tsum hbd ((summable_inv_nat_sq_tail N).mul_left C)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N hN) hC)
  have h1 := hsingle _ (fun a b (hab : ((N + 1 + a : ℕ) : ℤ) =
    ((N + 1 + b : ℕ) : ℤ)) ↦ by omega) hpos
  have h2 := hsingle _ (fun a b (hab : -((N + 1 + a : ℕ) : ℤ) =
    -((N + 1 + b : ℕ) : ℤ)) ↦ by omega) hneg
  linarith only [h1, h2, show C * (1 / (N : ℝ)) + C * (1 / (N : ℝ)) = 2 * C / (N : ℝ) by ring]

private lemma nonres_term_le_inv_of_ge {μ L : ℝ} {n n₀ : ℤ} {g : ℤ → ℝ}
    (hL : 0 < L) (hne : n ≠ 0 ∧ n ≠ n₀ ∧ n ≠ -n₀) (habs : L ≤ |μ - (n : ℝ) ^ 2|)
    (hg : g n ≤ 1 / |μ - (n : ℝ) ^ 2|) :
    (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n) ≤ 1 / L := by
  rw [ite_eq_right_iff.mpr fun h ↦ by tauto]
  exact hg.trans (div_le_div_of_nonneg_left zero_le_one hL habs)

private lemma tsum_nonres_tail_le {μ : ℝ} (c C : ℝ) (hc : 0 < c) (hC : c⁻¹ = C)
    {n₀ : ℤ} {N : ℕ} (hN : 1 ≤ N) (hn₀_lo : -(N : ℤ) ≤ n₀) (hn₀_hi : n₀ ≤ (N : ℤ))
    {g : ℤ → ℝ}
    (hg'_sum : Summable (fun n : ℤ ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n))
    (hg_bound : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ → g n ≤ 1 / |μ - (n : ℝ) ^ 2|)
    (hdiff : ∀ k : ℕ, c * ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤ ((N + 1 + k : ℕ) : ℝ) ^ 2 - μ) :
    (∑' k : ℕ, if ((N + 1 + k : ℕ) : ℤ) = 0 ∨ ((N + 1 + k : ℕ) : ℤ) = n₀ ∨
        ((N + 1 + k : ℕ) : ℤ) = -n₀ then 0 else g ((N + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, if -((N + 1 + k : ℕ) : ℤ) = 0 ∨ -((N + 1 + k : ℕ) : ℤ) = n₀ ∨
        -((N + 1 + k : ℕ) : ℤ) = -n₀ then 0 else g (-((N + 1 + k : ℕ) : ℤ))) ≤
      2 * C / (N : ℝ) := by
  have htail_pt : ∀ k : ℕ,
      (if ((N + 1 + k : ℕ) : ℤ) = 0 ∨ ((N + 1 + k : ℕ) : ℤ) = n₀ ∨
          ((N + 1 + k : ℕ) : ℤ) = -n₀ then 0 else g ((N + 1 + k : ℕ) : ℤ)) ≤
        C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ∧
      (if -((N + 1 + k : ℕ) : ℤ) = 0 ∨ -((N + 1 + k : ℕ) : ℤ) = n₀ ∨
          -((N + 1 + k : ℕ) : ℤ) = -n₀ then 0 else g (-((N + 1 + k : ℕ) : ℤ))) ≤
        C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
    have hm_pos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < ((N + 1 + k : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    have habs_diff : c * ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤ |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| := by
      rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le (mul_pos hc hsq_pos) (hdiff k))]; exact hdiff k
    have hinv : 1 / |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| ≤ C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [← hC, div_le_iff₀ (lt_of_lt_of_le (mul_pos hc hsq_pos) habs_diff)]
      calc (1 : ℝ) = c⁻¹ * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ * (c * ((N + 1 + k : ℕ) : ℝ) ^ 2) := by
            field_simp [hc.ne', hm_pos.ne']
        _ ≤ c⁻¹ * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ * |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| :=
            mul_le_mul_of_nonneg_left habs_diff (by positivity)
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      exact (hg_bound _ (by omega) (by omega) (by omega)).trans (by simpa using hinv)
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      have hb := hg_bound (-((N + 1 + k : ℕ) : ℤ)) (by omega) (by omega) (by omega)
      simp only [Int.cast_neg, neg_sq, Int.cast_natCast] at hb; exact hb.trans hinv
  exact tsum_pos_neg_tail_le hg'_sum hN (hC ▸ inv_nonneg.mpr hc.le)
    (fun k ↦ (htail_pt k).1) (fun k ↦ (htail_pt k).2)

/-! ### 2. Small and Intermediate Detuning Divisor-Sum Bounds -/

/-- Any non-negative summable sequence $g : \mathbb{Z} \to \mathbb{R}$ dominated by $n^{-2}$ for
$n \ne 0$ satisfies $\sum_{n \ne 0} g(n) \le 4$. -/
theorem nonres_sum_all_le_four {g : ℤ → ℝ} (hg_nn : ∀ n : ℤ, 0 ≤ g n) (hg_sum : Summable g)
    (hg_bound : ∀ n : ℤ, n ≠ 0 → g n ≤ ((n : ℝ) ^ 2)⁻¹) :
    ∑' n : ℤ, (if n = 0 then 0 else g n) ≤ 4 := by
  let g' : ℤ → ℝ := fun n ↦ if n = 0 then 0 else g n
  change ∑' n : ℤ, g' n ≤ 4
  have hg'_sum : Summable g' := summable_of_ite_zero hg_nn hg_sum (fun n ↦ n = 0)
  have hsplit := tsum_int_outside_Icc_le hg'_sum 1
  have hhead : ∑ n ∈ Finset.Icc (-(1 : ℕ) : ℤ) ((1 : ℕ) : ℤ), g' n ≤ 2 := by
    have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = ({-1, 0, 1} : Finset ℤ) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hm1 : g' (-1) ≤ 1 := by
      rw [show g' (-1) = g (-1) from ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact (hg_bound (-1) (by omega)).trans (by norm_num)
    have h0 : g' 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hp1 : g' 1 ≤ 1 := by
      rw [show g' 1 = g 1 from ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact (hg_bound 1 (by omega)).trans (by norm_num)
    linarith only [hm1, h0, hp1]
  have htail : (∑' k : ℕ, g' ((1 + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, g' (-((1 + 1 + k : ℕ) : ℤ))) ≤ 2 := by
    have hpos : ∀ k : ℕ, g' ((1 + 1 + k : ℕ) : ℤ) ≤ 1 * (((1 + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
      dsimp only [g']; rw [ite_eq_right_iff.mpr (by omega), one_mul]
      exact_mod_cast hg_bound ((1 + 1 + k : ℕ) : ℤ) (by omega)
    have hneg : ∀ k : ℕ, g' (-((1 + 1 + k : ℕ) : ℤ)) ≤ 1 * (((1 + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ :=
      fun k ↦ by
      dsimp only [g']; rw [ite_eq_right_iff.mpr (by omega), one_mul]
      simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using hg_bound (-((1 + 1 +
        k : ℕ) : ℤ)) (by omega)
    simpa only [Nat.cast_one, mul_one, div_one] using
      tsum_pos_neg_tail_le hg'_sum (N := 1) (by omega) zero_le_one hpos hneg
  linarith only [hsplit, hhead, htail]

/-- Intermediate non-resonant divisor sum bound: for $1/2 < \mu < 4$, omitting the zero mode and
the nearest resonant pair $\pm n_0$ ($n_0 \in \{1, 2\}$) gives
$\sum_{n \notin \{0, \pm n_0\}} g(n) \le 4$. -/
theorem nonres_sum_mid_mu_le_four {μ : ℝ} (_hμ_lo : 1 / 2 < μ) (hμ_hi : μ < 4) :
    let n₀ : ℤ := if μ ≤ 5 / 2 then 1 else 2
    (n₀ = 1 ∨ n₀ = 2) ∧
      ∀ g : ℤ → ℝ, (∀ n : ℤ, 0 ≤ g n) → Summable g →
        (∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ → g n ≤ 1 / |μ - (n : ℝ) ^ 2|) →
        ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n) ≤ 4 := by
  intro n₀
  refine ⟨by dsimp only [n₀]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl],
    fun g hg_nn hg_sum hg_bound ↦ ?_⟩
  let g' : ℤ → ℝ := fun n ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n
  change ∑' n : ℤ, g' n ≤ 4
  have hg'_sum : Summable g' :=
    summable_of_ite_zero hg_nn hg_sum (fun n ↦ n = 0 ∨ n = n₀ ∨ n = -n₀)
  have hsplit := tsum_int_outside_Icc_le hg'_sum 3
  have hIcc_sum : ∑ n ∈ Finset.Icc (-(3 : ℕ) : ℤ) ((3 : ℕ) : ℤ), g' n =
      g' (-3) + g' (-2) + g' (-1) + g' 0 + g' 1 + g' 2 + g' 3 := by
    rw [show Finset.Icc (-(3 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    ring
  have hz : ∀ {n : ℤ}, n = 0 ∨ n = n₀ ∨ n = -n₀ → g' n = 0 :=
    fun h ↦ ite_eq_left_iff.mpr fun h' ↦ absurd h h'
  have hpair : ∀ {a : ℤ} {L : ℝ}, 0 < L → a ≠ 0 → a ≠ n₀ → a ≠ -n₀ →
      L ≤ |μ - (a : ℝ) ^ 2| → g' a ≤ 1 / L ∧ g' (-a) ≤ 1 / L :=
    fun hL h0 h1 h2 habs ↦
      ⟨nonres_term_le_inv_of_ge hL ⟨h0, h1, h2⟩ habs (hg_bound _ h0 h1 h2),
       nonres_term_le_inv_of_ge hL ⟨by omega, by omega, by omega⟩
         (by simpa only [Int.cast_neg, neg_sq] using habs)
         (hg_bound _ (by omega) (by omega) (by omega))⟩
  by_cases hμ_mid : μ ≤ 5 / 2
  · have hn₀_eq : n₀ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hμ_mid h
    obtain ⟨hp2, hm2⟩ := hpair (a := 2) (L := 3 / 2) (by norm_num) (by omega) (by omega) (by omega)
      (by norm_num; rw [abs_sub_comm,
        abs_of_pos (by linarith only [hμ_mid])]; linarith only [hμ_mid])
    obtain ⟨hp3, hm3⟩ := hpair (a := 3) (L := 13 / 2) (by norm_num) (by omega) (by omega) (by omega)
      (by norm_num; rw [abs_sub_comm,
        abs_of_pos (by linarith only [hμ_mid])]; linarith only [hμ_mid])
    have hhead : ∑ n ∈ Finset.Icc (-(3 : ℕ) : ℤ) ((3 : ℕ) : ℤ), g' n ≤ 4 / 3 + 4 / 13 := by
      rw [hIcc_sum, hz (by omega : (-1 : ℤ) = 0 ∨ (-1 : ℤ) = n₀ ∨ (-1 : ℤ) = -n₀),
        hz (Or.inl rfl), hz (by omega : (1 : ℤ) = 0 ∨ (1 : ℤ) = n₀ ∨ (1 : ℤ) = -n₀)]
      linarith only [hm3, hm2, hp2, hp3]
    have htail : (∑' k : ℕ, g' ((3 + 1 + k : ℕ) : ℤ)) +
        (∑' k : ℕ, g' (-((3 + 1 + k : ℕ) : ℤ))) ≤ 4 / 3 :=
      (tsum_nonres_tail_le (1 / 2) 2 (by norm_num) (by norm_num) (N := 3) (by omega) (by omega)
        (by omega) hg'_sum hg_bound fun k ↦ by
          have hk4 : (4 : ℝ) ≤ ((3 + 1 + k : ℕ) : ℝ) := by push_cast; linarith
          nlinarith only [hk4, hμ_mid]).trans (by norm_num)
    exact (hsplit.trans_eq (add_assoc _ _ _)).trans ((add_le_add hhead htail).trans (by norm_num))
  · have hμ_gt : 5 / 2 < μ := lt_of_not_ge hμ_mid
    have hn₀_eq : n₀ = 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hμ_mid
    obtain ⟨hp1, hm1⟩ := hpair (a := 1) (L := 3 / 2) (by norm_num) (by omega) (by omega) (by omega)
      (by norm_num; rw [abs_of_pos (by linarith only [hμ_gt])]; linarith only [hμ_gt])
    obtain ⟨hp3, hm3⟩ := hpair (a := 3) (L := 5) (by norm_num) (by omega) (by omega) (by omega)
      (by norm_num; rw [abs_sub_comm, abs_of_pos (by linarith only [hμ_hi])]; linarith only [hμ_hi])
    have hhead : ∑ n ∈ Finset.Icc (-(3 : ℕ) : ℤ) ((3 : ℕ) : ℤ), g' n ≤ 4 / 3 + 2 / 5 := by
      rw [hIcc_sum, hz (by omega : (-2 : ℤ) = 0 ∨ (-2 : ℤ) = n₀ ∨ (-2 : ℤ) = -n₀),
        hz (Or.inl rfl), hz (by omega : (2 : ℤ) = 0 ∨ (2 : ℤ) = n₀ ∨ (2 : ℤ) = -n₀)]
      linarith only [hm3, hm1, hp1, hp3]
    have htail : (∑' k : ℕ, g' ((3 + 1 + k : ℕ) : ℤ)) +
        (∑' k : ℕ, g' (-((3 + 1 + k : ℕ) : ℤ))) ≤ 8 / 9 :=
      (tsum_nonres_tail_le (3 / 4) (4 / 3) (by norm_num) (by norm_num) (N := 3) (by omega)
        (by omega) (by omega) hg'_sum hg_bound fun k ↦ by
          have hk4 : (4 : ℝ) ≤ ((3 + 1 + k : ℕ) : ℝ) := by push_cast; linarith
          nlinarith only [hk4, hμ_hi]).trans (by norm_num)
    exact (hsplit.trans_eq (add_assoc _ _ _)).trans ((add_le_add hhead htail).trans (by norm_num))

/-! ### 3. Sharpened Asymptotic Resonant Divisor-Sum Bound -/

private lemma resonant_dist_lower {μ : ℝ} {m : ℕ} (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_sq_le : (m : ℝ) ^ 2 ≤ μ) (hlt_mp1_sq : μ < ((m : ℝ) + 1) ^ 2) {n n₀ : ℤ}
    (hn₀_def : n₀ = if μ ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ))
    (hn0 : n ≠ 0) (hnp : n ≠ n₀) (hnm : n ≠ -n₀) :
    (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) * (m : ℝ) ≤ |μ - (n : ℝ) ^ 2| := by
  set k : ℕ := Int.natAbs n
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
  have hnsq : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
    rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  set d : ℕ := min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀))
  rw [hnsq, show (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) * (m : ℝ) =
    (d : ℝ) * (m : ℝ) by rw [Nat.cast_min]]
  have hd_le_diff : d ≤ Int.natAbs ((k : ℤ) - n₀) := by dsimp only [d, k]; omega
  by_cases hle : μ ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2
  · have hn₀_eq : n₀ = (m : ℤ) := hn₀_def.trans (ite_eq_left_iff.mpr fun h ↦ absurd hle h)
    have hk_ne : k ≠ m := by dsimp only [k]; omega
    by_cases hk_lt : k < m
    · have hkm1 : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m - k)
      have h1 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : (d : ℤ) ≤ m - k) : (d : ℝ) ≤ (m : ℝ) - (k : ℝ)) hm_pos.le
      have h2 := mul_le_mul_of_nonneg_left hk_ge1 (zero_le_one.trans hkm1)
      have hring : ((m : ℝ) - (k : ℝ)) * (m : ℝ) + ((m : ℝ) - (k : ℝ)) * (k : ℝ) =
          (m : ℝ) ^ 2 - (k : ℝ) ^ 2 := by ring
      have hpos : (0 : ℝ) < (d : ℝ) * (m : ℝ) :=
        mul_pos (by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < (d : ℝ)) hm_pos
      rw [abs_of_pos (by linarith only [hm_sq_le, h1, h2, hkm1, hring, hpos])]
      linarith only [hm_sq_le, h1, h2, hkm1, hring]
    · by_cases hk_eq : k = m + 1
      · rw [show d = 1 by omega, hk_eq]; push_cast
        rw [abs_sub_comm, abs_of_pos (by linarith only [hle, hm_pos])]; linarith only [hle]
      · have hkm2 : (0 : ℝ) ≤ (k : ℝ) - (m : ℝ) - 2 := by
          exact_mod_cast (by omega : (0 : ℤ) ≤ k - m - 2)
        have h1 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : (d : ℤ) ≤ k - m) : (d : ℝ) ≤ (k : ℝ) - (m : ℝ)) hm_pos.le
        have h2 := mul_nonneg hkm2 (zero_le_one.trans hk_ge1)
        have hring : ((k : ℝ) ^ 2 - ((m : ℝ) + 1) ^ 2) -
            (((k : ℝ) - (m : ℝ)) * (m : ℝ) + ((k : ℝ) - (m : ℝ) - 2) * (k : ℝ)) =
            2 * ((k : ℝ) - (m : ℝ) - 2) + 3 := by ring
        have hpos : (0 : ℝ) < (d : ℝ) * (m : ℝ) :=
          mul_pos (by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < (d : ℝ)) hm_pos
        rw [abs_sub_comm, abs_of_pos (by linarith only [hlt_mp1_sq, h1, h2, hkm2, hring, hpos])]
        linarith only [hlt_mp1_sq, h1, h2, hkm2, hring]
  · have hgt : (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 < μ := lt_of_not_ge hle
    have hn₀_eq : n₀ = (m : ℤ) + 1 := hn₀_def.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hle)
    have hk_ne : k ≠ m + 1 := by dsimp only [k]; omega
    by_cases hk_lt : k < m
    · have hkm1 : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m - k)
      have h1 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : (d : ℤ) ≤ m + 1 - k) : (d : ℝ) ≤ (m : ℝ) + 1 - (k : ℝ))
        hm_pos.le
      have h2 := mul_nonneg (zero_le_one.trans hkm1) (zero_le_one.trans hk_ge1)
      have hpos : (0 : ℝ) < (d : ℝ) * (m : ℝ) :=
        mul_pos (by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < (d : ℝ)) hm_pos
      have hdiff : ((m : ℝ) ^ 2 + (m : ℝ) - (k : ℝ) ^ 2) - ((m : ℝ) + 1 - (k : ℝ)) * (m : ℝ) =
          ((m : ℝ) - (k : ℝ)) * (k : ℝ) := by ring
      rw [abs_of_pos (by linarith only [hgt, h1, h2, hpos, hdiff])]
      linarith only [hgt, h1, h2, hdiff]
    · by_cases hk_eq : k = m
      · rw [show d = 1 by omega, hk_eq]; push_cast
        rw [abs_of_pos (by linarith only [hgt, hm_pos])]; linarith only [hgt]
      · have hkm_ge1 : (1 : ℝ) ≤ (k : ℝ) - ((m : ℝ) + 1) := by
          exact_mod_cast (by omega : (1 : ℤ) ≤ k - (m + 1))
        have h1 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : (d : ℤ) ≤ k - (m + 1)) :
            (d : ℝ) ≤ (k : ℝ) - ((m : ℝ) + 1)) hm_pos.le
        have h2 := mul_le_mul_of_nonneg_left hk_ge1 (zero_le_one.trans hkm_ge1)
        have hring : ((k : ℝ) ^ 2 - ((m : ℝ) + 1) ^ 2) -
            (((k : ℝ) - ((m : ℝ) + 1)) * (m : ℝ) + ((k : ℝ) - ((m : ℝ) + 1)) * (k : ℝ)) =
            (k : ℝ) - ((m : ℝ) + 1) := by ring
        have hpos : (0 : ℝ) < (d : ℝ) * (m : ℝ) :=
          mul_pos (by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < (d : ℝ)) hm_pos
        rw [abs_sub_comm, abs_of_pos (by linarith only [hlt_mp1_sq, h1, h2, hkm_ge1, hring, hpos])]
        linarith only [hlt_mp1_sq, h1, h2, hkm_ge1, hring]

/-- Sharpened non-resonant divisor sum bound: for $\mu \ge 4$, let $m = \lfloor\sqrt{\mu}\rfloor$
and let $n_0 \in \{m, m+1\}$ be the integer closest to $\sqrt{\mu}$. Any non-negative summable
sequence $g : \mathbb{Z} \to \mathbb{R}$ dominated by $|\mu - n^2|^{-1}$ away from
$\{0, \pm n_0\}$ satisfies $\sum_{n \notin \{0, \pm n_0\}} g(n) \le 15 / \sqrt{m}$. -/
theorem resonant_nonres_sum_bound_sharp {μ : ℝ} (hμ : 4 ≤ μ) :
    let m : ℕ := Nat.floor (Real.sqrt μ)
    let n₀ : ℤ := if μ ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
    2 ≤ m ∧ 2 ≤ n₀ ∧ n₀ ≤ (m : ℤ) + 1 ∧
      ∀ g : ℤ → ℝ, (∀ n : ℤ, 0 ≤ g n) → Summable g →
        (∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ → g n ≤ 1 / |μ - (n : ℝ) ^ 2|) →
        ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n) ≤ 15 / Real.sqrt (m : ℝ) := by
  intro m n₀
  have hm_ge2 : 2 ≤ m := (Nat.le_floor_iff (Real.sqrt_nonneg μ)).mpr <|
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num :
      ((2 : ℕ) : ℝ) = Real.sqrt 4).symm ▸ Real.sqrt_le_sqrt hμ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hm_sq_le : (m : ℝ) ^ 2 ≤ μ :=
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (Real.sqrt_nonneg μ)) 2).trans_eq
      (Real.sq_sqrt (by linarith only [hμ]))
  have hlt_mp1_sq : μ < ((m : ℝ) + 1) ^ 2 :=
    (Real.sq_sqrt (by linarith only [hμ])).symm.trans_lt
      (pow_lt_pow_left₀ (Nat.lt_floor_add_one (Real.sqrt μ)) (Real.sqrt_nonneg μ) (by decide))
  have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := Real.sqrt_le_iff.mpr ⟨hm_pos.le,
    ((one_mul (m : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 1 ≤ m by omega) : (1 : ℝ) ≤ (m : ℝ)) hm_pos.le)).trans_eq
      (sq (m : ℝ)).symm⟩
  have hn₀_bounds : 2 ≤ n₀ ∧ n₀ ≤ (m : ℤ) + 1 := by dsimp only [n₀]; split_ifs <;> omega
  refine ⟨hm_ge2, hn₀_bounds.1, hn₀_bounds.2, fun g hg_nn hg_sum hg_bound ↦ ?_⟩
  let g' : ℤ → ℝ := fun n ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n
  change ∑' n : ℤ, g' n ≤ 15 / Real.sqrt (m : ℝ)
  have hg'_sum : Summable g' :=
    summable_of_ite_zero hg_nn hg_sum (fun n ↦ n = 0 ∨ n = n₀ ∨ n = -n₀)
  set N : ℕ := 2 * m + 2
  have hsplit := tsum_int_outside_Icc_le hg'_sum N
  have htail_both : (∑' k : ℕ, g' ((N + 1 + k : ℕ) : ℤ)) +
      (∑' k : ℕ, g' (-((N + 1 + k : ℕ) : ℤ))) ≤ 2 / Real.sqrt (m : ℝ) :=
    (tsum_nonres_tail_le (1 / 2) 2 (by norm_num) (by norm_num) (N := N) (by omega) (by omega)
      (by omega) hg'_sum hg_bound fun k ↦ by
        have hk_sq : (2 * ((m : ℝ) + 1)) ^ 2 ≤ ((N + 1 + k : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by dsimp only [N]; push_cast; linarith) 2
        linarith only [hk_sq, hlt_mp1_sq, sq_nonneg ((m : ℝ) + 1),
          show (2 * ((m : ℝ) + 1)) ^ 2 = 4 * ((m : ℝ) + 1) ^ 2 by ring]).trans (by
      rw [div_le_div_iff₀ (by positivity) hsqrtm_pos]
      have hN_ge : (2 * (m : ℝ) + 2) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
      linarith only [hsqrt_le_m, hN_ge])
  set s : ℕ := Nat.floor (Real.sqrt (m : ℝ))
  have hs_le : (s : ℝ) ≤ Real.sqrt (m : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hs_gt : Real.sqrt (m : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let I_near := I.filter fun n ↦ min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) ≤ s
  let I_far := I.filter fun n ↦ ¬(min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) ≤ s)
  have hI_split : ∑ n ∈ I, g' n = (∑ n ∈ I_near, g' n) + (∑ n ∈ I_far, g' n) :=
    (Finset.sum_filter_add_sum_filter_not I _ g').symm
  have hnear_card : I_near.card ≤ 4 * s + 2 :=
    (Finset.card_le_card (fun n hn ↦ by
      simp only [I_near, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hn ⊢; omega :
        I_near ⊆ Finset.Icc (n₀ - (s : ℤ)) (n₀ + (s : ℤ)) ∪
          Finset.Icc (-n₀ - (s : ℤ)) (-n₀ + (s : ℤ)))).trans
      ((Finset.card_union_le _ _).trans (by rw [Int.card_Icc, Int.card_Icc]; omega))
  have hnear_sum : ∑ n ∈ I_near, g' n ≤ 6 / Real.sqrt (m : ℝ) := by
    have hterm : ∀ n ∈ I_near, g' n ≤ 1 / (m : ℝ) := fun n _ ↦ by
      dsimp only [g']; split_ifs with hres
      · positivity
      · push Not at hres
        have hd1 : (1 : ℝ) ≤ (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) := by
          exact_mod_cast (show 1 ≤ min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) by omega)
        have hden := resonant_dist_lower hm_pos hm_sq_le hlt_mp1_sq rfl hres.1 hres.2.1 hres.2.2
        exact (hg_bound n hres.1 hres.2.1 hres.2.2).trans (div_le_div_of_nonneg_left zero_le_one
          hm_pos (((one_mul (m : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right hd1 hm_pos.le)).trans
            hden))
    refine (((Finset.sum_le_card_nsmul I_near g' (1 / (m : ℝ)) hterm).trans_eq
      (nsmul_eq_mul _ _)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hnear_card : (I_near.card : ℝ) ≤ 4 * (s : ℝ) + 2)
        (by positivity))).trans (by
      rw [mul_one_div, div_le_div_iff₀ hm_pos hsqrtm_pos]
      have h1 : (s : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right hs_le hsqrtm_pos.le).trans_eq (Real.mul_self_sqrt hm_pos.le)
      have hexp : (4 * (s : ℝ) + 2) * Real.sqrt (m : ℝ) =
          4 * ((s : ℝ) * Real.sqrt (m : ℝ)) + 2 * Real.sqrt (m : ℝ) := by ring
      linarith only [hexp, h1, hsqrt_le_m])
  have hfar_sum : ∑ n ∈ I_far, g' n ≤ 7 / Real.sqrt (m : ℝ) := by
    have hcard : I_far.card ≤ 4 * m + 5 :=
      (Finset.card_filter_le _ _).trans_eq (by dsimp only [I, N]; rw [Int.card_Icc]; omega)
    have hterm : ∀ n ∈ I_far, g' n ≤ 1 / (Real.sqrt (m : ℝ) * (m : ℝ)) := fun n hn ↦ by
      simp only [I_far, Finset.mem_filter, not_le] at hn; dsimp only [g']; split_ifs with hres
      · positivity
      · push Not at hres
        have hdg : Real.sqrt (m : ℝ) ≤
            (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) :=
          hs_gt.le.trans (by exact_mod_cast Nat.succ_le_of_lt hn.2)
        have hden := resonant_dist_lower hm_pos hm_sq_le hlt_mp1_sq rfl hres.1 hres.2.1 hres.2.2
        exact (hg_bound n hres.1 hres.2.1 hres.2.2).trans (div_le_div_of_nonneg_left zero_le_one
          (mul_pos hsqrtm_pos hm_pos) ((mul_le_mul_of_nonneg_right hdg hm_pos.le).trans hden))
    refine (((Finset.sum_le_card_nsmul I_far g' (1 / (Real.sqrt (m : ℝ) * (m : ℝ)))
      hterm).trans_eq (nsmul_eq_mul _ _)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcard : (I_far.card : ℝ) ≤ 4 * (m : ℝ) + 5) (by positivity))).trans (by
      rw [mul_one_div, div_le_div_iff₀ (mul_pos hsqrtm_pos hm_pos) hsqrtm_pos]
      have h4m5 : 4 * (m : ℝ) + 5 ≤ 7 * (m : ℝ) := by
        linarith only [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge2]
      linarith only [mul_le_mul_of_nonneg_right h4m5 hsqrtm_pos.le,
        show 7 * (Real.sqrt (m : ℝ) * (m : ℝ)) = 7 * (m : ℝ) * Real.sqrt (m : ℝ) by ring])
  linarith only [hsplit, hI_split, hnear_sum, hfar_sum, htail_both,
    show 6 / Real.sqrt (m : ℝ) + 7 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (m : ℝ) =
      15 / Real.sqrt (m : ℝ) by ring]

end Papers.arxiv_2502_02136
