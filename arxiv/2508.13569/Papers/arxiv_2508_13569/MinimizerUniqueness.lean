module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, "Revisiting the Geometrically
   Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions", arXiv:2508.13569,
   https://arxiv.org/abs/2508.13569. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13569.ConditionNumber
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Minimizer Uniqueness in Dimension at Least Two

Uniqueness of the global minimizer of a function with a positive Clarke condition number in
Hilbert spaces of dimension at least two. This geometric companion result supports the
sublevel-set invariance and all-step convergence analysis for Section 3 (Theorems 1 and 2) of
`arXiv:2508.13569v3` when $n \ge 2$ and $x_0 \notin \mathcal{X}^*$.

## Main declarations

- `Papers.arxiv_2508_13569.subsingleton_minimizers_of_hasPositiveConditionNumber_of_two_le`:
  uniqueness (`Set.Subsingleton`) of global minimizers in any Hilbert space of dimension `≥ 2`.
- `Papers.arxiv_2508_13569.unique_minimizer_of_hasPositiveConditionNumber_of_two_le`:
  specialization to `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`.

## Source correspondence

- Geometric companion supporting `revisit.tex`
  (`arXiv:2508.13569v3`), Section 3 (`\label{theorem1}` and `\label{theorem2}`) in dimension
  $n \ge 2$:
  `subsingleton_minimizers_of_hasPositiveConditionNumber_of_two_le`,
  `unique_minimizer_of_hasPositiveConditionNumber_of_two_le`.
-/

@[expose] public section

namespace Papers.arxiv_2508_13569

open Filter Set
open scoped Topology RealInnerProductSpace

section MinimizerUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_unit_orthogonal_of_two_le_finrank
    (hdim : 2 ≤ Module.finrank ℝ E) (d : E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪v, d⟫ = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hnontriv : Nontrivial E := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
      linarith
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact ⟨(‖w‖)⁻¹ • w, norm_smul_inv_norm hw, inner_zero_right _⟩
  · have hlt : Module.finrank ℝ (Submodule.span ℝ {d}) < Module.finrank ℝ E := by
      rw [finrank_span_singleton hd]
      exact lt_of_lt_of_le one_lt_two hdim
    have hne_top : Submodule.span ℝ {d} ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ {d} := by
      by_contra hall
      push Not at hall
      exact hne_top (eq_top_iff.2 fun x _ ↦ hall x)
    set w₀ : E := w - (⟪w, d⟫ / ‖d‖ ^ 2) • d
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hw_eq : w = (⟪w, d⟫ / ‖d‖ ^ 2) • d := sub_eq_zero.1 h0
      exact hw (hw_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton d)))
    have hd_norm_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
    have hw₀_orth : ⟪w₀, d⟫ = 0 := by
      simp only [w₀, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hd_norm_ne]
      ring
    refine ⟨(‖w₀‖)⁻¹ • w₀, norm_smul_inv_norm hw₀_ne, ?_⟩
    rw [real_inner_smul_left, hw₀_orth, mul_zero]

private lemma sum_Ico_sub_prev (g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico 1 N, (g k - g (k - 1)) = g (N - 1) - g 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction m with
  | zero => simp
  | succ m ih =>
    have hle_m : 1 ≤ 1 + m := Nat.le_add_right 1 m
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hle_m, ih]
    have hsub1 : 1 + m - 1 = m := Nat.add_sub_cancel_left 1 m
    have hsub2 : 1 + m + 1 - 1 = 1 + m := Nat.add_sub_cancel (1 + m) 1
    rw [hsub1, hsub2]
    ring

/-- In any Hilbert space of dimension `≥ 2`, if `HasPositiveConditionNumber f x₀` and
`x₀ ∉ minimizers f`, then `minimizers f` has at most one element (`Set.Subsingleton`). -/
theorem subsingleton_minimizers_of_hasPositiveConditionNumber_of_two_le [CompleteSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) (hx₀ : x₀ ∉ minimizers f) :
    (minimizers f).Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hconv : Convex ℝ (minimizers f) := convex_minimizers_of_hasPositiveConditionNumber hpos hx₀
  have hclosed : IsClosed (minimizers f) :=
    isClosed_minimizers_of_locallyLipschitzOn hpos.locallyLipschitzOn
  have hR₀_pos : 0 < Metric.infDist x₀ (minimizers f) :=
    (hclosed.notMem_iff_infDist_pos ⟨a, ha⟩).1 hx₀
  obtain ⟨μ, hμ_pos, hμ_le⟩ := lt_clarkeConditionNumber_iff_exists.1 hpos.pos
  have hμ_le_one : μ ≤ 1 := by
    have h1 := clarkeConditionNumber_le_one_of_notMem hpos hx₀
    exact EReal.coe_le_coe_iff.1 (hμ_le.trans h1)
  set d : E := b - a
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
  obtain ⟨v₀, hv₀_norm, hv₀_orth⟩ := exists_unit_orthogonal_of_two_le_finrank hdim d
  set m : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm_mem : m ∈ minimizers f := hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  have hex_escape : ∃ v : E, ‖v‖ = 1 ∧ ⟪v, d⟫ = 0 ∧
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ m + T₀ • v ∉ minimizers f := by
    by_contra hnone
    push Not at hnone
    have hpos_ray : ∀ t : ℝ, 0 ≤ t → m + t • v₀ ∈ minimizers f := hnone v₀ hv₀_norm hv₀_orth
    have hneg_ray : ∀ t : ℝ, 0 ≤ t → m + t • (-v₀) ∈ minimizers f :=
      hnone (-v₀) (by simpa using hv₀_norm) (by simpa using hv₀_orth)
    obtain ⟨u₀, hu₀⟩ := hpos.nonempty_clarkeGradSubdiff (self_mem_sublevelDistSet f x₀)
    have hu₀_ne : u₀ ≠ 0 :=
      fun h0 ↦ hpos.zero_notMem x₀ ⟨self_mem_sublevelDistSet f x₀, hx₀⟩ (h0 ▸ hu₀)
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀_ne
    obtain ⟨T, hT⟩ := exists_nat_gt (⟪u₀, x₀ - m⟫ / (μ * ‖u₀‖))
    have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have h1 := hpos.mul_norm_le_inner hμ_le (hpos_ray ((T : ℝ) + 1) hT_pos.le)
      ⟨self_mem_sublevelDistSet f x₀, hx₀⟩ hu₀
    have h2 := hpos.mul_norm_le_inner hμ_le (hneg_ray ((T : ℝ) + 1) hT_pos.le)
      ⟨self_mem_sublevelDistSet f x₀, hx₀⟩ hu₀
    have htri : 2 * ((T : ℝ) + 1) ≤
        ‖x₀ - (m + ((T : ℝ) + 1) • v₀)‖ + ‖x₀ - (m + ((T : ℝ) + 1) • (-v₀))‖ := by
      have hdiff : (x₀ - (m + ((T : ℝ) + 1) • (-v₀))) - (x₀ - (m + ((T : ℝ) + 1) • v₀)) =
          (2 * ((T : ℝ) + 1)) • v₀ := by module
      calc 2 * ((T : ℝ) + 1)
          = ‖(2 * ((T : ℝ) + 1)) • v₀‖ := by
              rw [norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖x₀ - (m + ((T : ℝ) + 1) • (-v₀))‖ + ‖x₀ - (m + ((T : ℝ) + 1) • v₀)‖ := by
              rw [← hdiff]; exact norm_sub_le _ _
        _ = ‖x₀ - (m + ((T : ℝ) + 1) • v₀)‖ + ‖x₀ - (m + ((T : ℝ) + 1) • (-v₀))‖ := add_comm _ _
    have hinner_sum : ⟪u₀, x₀ - (m + ((T : ℝ) + 1) • v₀)⟫ +
        ⟪u₀, x₀ - (m + ((T : ℝ) + 1) • (-v₀))⟫ = 2 * ⟪u₀, x₀ - m⟫ := by
      rw [← inner_add_right]
      have hvec : (x₀ - (m + ((T : ℝ) + 1) • v₀)) + (x₀ - (m + ((T : ℝ) + 1) • (-v₀))) =
          (2 : ℝ) • (x₀ - m) := by module
      rw [hvec, real_inner_smul_right]
    have hbound1 : μ * ‖u₀‖ * (2 * ((T : ℝ) + 1)) ≤
        μ * (‖u₀‖ * ‖x₀ - (m + ((T : ℝ) + 1) • v₀)‖) +
        μ * (‖u₀‖ * ‖x₀ - (m + ((T : ℝ) + 1) • (-v₀))‖) := by
      calc μ * ‖u₀‖ * (2 * ((T : ℝ) + 1))
          ≤ μ * ‖u₀‖ *
              (‖x₀ - (m + ((T : ℝ) + 1) • v₀)‖ + ‖x₀ - (m + ((T : ℝ) + 1) • (-v₀))‖) :=
            mul_le_mul_of_nonneg_left htri (mul_nonneg hμ_pos.le hu₀_pos.le)
        _ = _ := by ring
    have hT_lt : ⟪u₀, x₀ - m⟫ < μ * ‖u₀‖ * ((T : ℝ) + 1) := by
      rw [← div_lt_iff₀' (mul_pos hμ_pos hu₀_pos)]
      linarith
    linarith
  obtain ⟨v, hv_norm, hv_orth, T₀, hT₀_nn, hT₀_not⟩ := hex_escape
  have hray_not : ∀ t : ℝ, T₀ ≤ t → m + t • v ∉ minimizers f := by
    intro t ht hmem
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · exact hT₀_not hmem
    · have ht_pos : 0 < t := hT₀_nn.trans_lt ht_gt
      have hcomb : m + T₀ • v = (1 - T₀ / t) • m + (T₀ / t) • (m + t • v) := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        rw [smul_add (T₀ / t) m (t • v), smul_smul, div_mul_cancel₀ T₀ ht_ne, ← add_assoc,
          ← add_smul, sub_add_cancel, one_smul]
      exact hT₀_not (hcomb ▸ hconv hm_mem hmem (sub_nonneg.2 ((div_le_one ht_pos).2 ht))
        (div_nonneg hT₀_nn ht_pos.le) (sub_add_cancel 1 (T₀ / t)))
  let S_ray : ℝ → Set ℝ := fun s ↦ {t : ℝ | m + s • d + t • v ∈ minimizers f}
  have hS_ne : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (S_ray s).Nonempty := by
    intro s hs
    refine ⟨0, ?_⟩
    have heq : m + s • d + (0 : ℝ) • v = (1 / 2 - s) • a + (1 / 2 + s) • b := by
      simp only [m, d]; module
    dsimp [S_ray]
    rw [Set.mem_ofPred_eq, heq]
    exact hconv ha hb (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
  have hS_bdd : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), BddAbove (S_ray s) := by
    intro s hs
    refine ⟨2 * T₀, fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht_nn | ht_neg
    · by_cases hs_nn : 0 ≤ s
      · have hden_pos : 0 < 1 + 2 * s := by linarith
        have hcomb : m + (t / (1 + 2 * s)) • v =
            (1 / (1 + 2 * s)) • (m + s • d + t • v) + (2 * s / (1 + 2 * s)) • a := by
          have hden_ne : 1 + 2 * s ≠ 0 := hden_pos.ne'
          have ca : (1 / (1 + 2 * s)) * (1 / 2 - s) + (2 * s / (1 + 2 * s)) = 1 / 2 := by
            field_simp [hden_ne]; ring
          have cb : (1 / (1 + 2 * s)) * (1 / 2 + s) = 1 / 2 := by
            field_simp [hden_ne]
          calc m + (t / (1 + 2 * s)) • v
              = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (t / (1 + 2 * s)) • v := by simp only [m]
            _ = ((1 / (1 + 2 * s)) * (1 / 2 - s) + (2 * s / (1 + 2 * s))) • a +
                  ((1 / (1 + 2 * s)) * (1 / 2 + s)) • b + (t / (1 + 2 * s)) • v := by
                rw [ca, cb]
            _ = (1 / (1 + 2 * s)) • (((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + s • (b - a) + t • v) +
                  (2 * s / (1 + 2 * s)) • a := by module
        have hmem_ray : m + (t / (1 + 2 * s)) • v ∈ minimizers f :=
          hcomb ▸ hconv ht ha (div_nonneg zero_le_one hden_pos.le)
            (div_nonneg (by linarith) hden_pos.le) (by field_simp [hden_pos.ne'])
        have hle_T₀ : t / (1 + 2 * s) ≤ T₀ := by
          by_contra hgt
          push Not at hgt
          exact hray_not _ hgt.le hmem_ray
        have hle_two : 1 + 2 * s ≤ 2 := by linarith [hs.2]
        calc t = (t / (1 + 2 * s)) * (1 + 2 * s) := (div_mul_cancel₀ t hden_pos.ne').symm
          _ ≤ T₀ * 2 := mul_le_mul hle_T₀ hle_two hden_pos.le hT₀_nn
          _ = 2 * T₀ := by ring
      · have hs_neg : s < 0 := lt_of_not_ge hs_nn
        have hden_pos : 0 < 1 - 2 * s := by linarith
        have hcomb : m + (t / (1 - 2 * s)) • v =
            (1 / (1 - 2 * s)) • (m + s • d + t • v) + (-2 * s / (1 - 2 * s)) • b := by
          have hden_ne : 1 - 2 * s ≠ 0 := hden_pos.ne'
          have ca : (1 / (1 - 2 * s)) * (1 / 2 - s) = 1 / 2 := by
            field_simp [hden_ne]
          have cb : (1 / (1 - 2 * s)) * (1 / 2 + s) + (-2 * s / (1 - 2 * s)) = 1 / 2 := by
            field_simp [hden_ne]; ring
          calc m + (t / (1 - 2 * s)) • v
              = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (t / (1 - 2 * s)) • v := by simp only [m]
            _ = ((1 / (1 - 2 * s)) * (1 / 2 - s)) • a +
                  ((1 / (1 - 2 * s)) * (1 / 2 + s) + (-2 * s / (1 - 2 * s))) • b +
                  (t / (1 - 2 * s)) • v := by
                rw [ca, cb]
            _ = (1 / (1 - 2 * s)) • (((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + s • (b - a) + t • v) +
                  (-2 * s / (1 - 2 * s)) • b := by module
        have hmem_ray : m + (t / (1 - 2 * s)) • v ∈ minimizers f :=
          hcomb ▸ hconv ht hb (div_nonneg zero_le_one hden_pos.le)
            (div_nonneg (by linarith) hden_pos.le) (by field_simp [hden_pos.ne']; ring)
        have hle_T₀ : t / (1 - 2 * s) ≤ T₀ := by
          by_contra hgt
          push Not at hgt
          exact hray_not _ hgt.le hmem_ray
        have hle_two : 1 - 2 * s ≤ 2 := by linarith [hs.1]
        calc t = (t / (1 - 2 * s)) * (1 - 2 * s) := (div_mul_cancel₀ t hden_pos.ne').symm
          _ ≤ T₀ * 2 := mul_le_mul hle_T₀ hle_two hden_pos.le hT₀_nn
          _ = 2 * T₀ := by ring
    · linarith
  let φ : ℝ → ℝ := fun s ↦ sSup (S_ray s)
  have hφ_nonneg : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ φ s := fun s hs ↦
    le_csSup (hS_bdd s hs) (by
      have heq : m + s • d + (0 : ℝ) • v = (1 / 2 - s) • a + (1 / 2 + s) • b := by
        simp only [m, d]; module
      dsimp [S_ray]
      rw [Set.mem_ofPred_eq, heq]
      exact hconv ha hb (by linarith [hs.2]) (by linarith [hs.1]) (by ring))
  have hφ_mem : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), m + s • d + φ s • v ∈ minimizers f := by
    intro s hs
    have hclosed_ray : IsClosed (S_ray s) := by
      have hcont : Continuous (fun t : ℝ ↦ m + s • d + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hclosed.preimage hcont
    exact hclosed_ray.csSup_mem (hS_ne s hs) (hS_bdd s hs)
  have hφ_concave : ∀ s₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ s₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
        α * φ s₁ + β * φ s₂ ≤ φ (α * s₁ + β * s₂) := by
    intro s₁ hs₁ s₂ hs₂ α β hα hβ hsum
    have hs_mid : α * s₁ + β * s₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      convex_Icc (-1 / 2 : ℝ) (1 / 2) hs₁ hs₂ hα hβ hsum
    refine le_csSup (hS_bdd _ hs_mid) ?_
    have hcomb : m + (α * s₁ + β * s₂) • d + (α * φ s₁ + β * φ s₂) • v =
        α • (m + s₁ • d + φ s₁ • v) + β • (m + s₂ • d + φ s₂ • v) := by
      calc m + (α * s₁ + β * s₂) • d + (α * φ s₁ + β * φ s₂) • v
          = (α + β) • m + (α * s₁ + β * s₂) • d + (α * φ s₁ + β * φ s₂) • v := by
              rw [hsum, one_smul]
        _ = α • (m + s₁ • d + φ s₁ • v) + β • (m + s₂ • d + φ s₂ • v) := by module
    dsimp [S_ray]
    rw [Set.mem_ofPred_eq, hcomb]
    exact hconv (hφ_mem s₁ hs₁) (hφ_mem s₂ hs₂) hα hβ hsum
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max ((2 * φ 0 + 4 * φ (1 / 4)) / (μ * ‖d‖ / 4) + 1)
      (μ * ‖d‖ / (2 * Metric.infDist x₀ (minimizers f))))
  have hN2 : 2 ≤ N := by
    have h0_nn : 0 ≤ φ 0 := hφ_nonneg 0 (by norm_num)
    have h14_nn : 0 ≤ φ (1 / 4) := hφ_nonneg (1 / 4) (by norm_num)
    have hnum_nn : 0 ≤ 2 * φ 0 + 4 * φ (1 / 4) := by linarith
    have hden_pos : 0 < μ * ‖d‖ / 4 := by positivity
    have hge1 : 1 ≤ (2 * φ 0 + 4 * φ (1 / 4)) / (μ * ‖d‖ / 4) + 1 :=
      le_add_of_nonneg_left (div_nonneg hnum_nn hden_pos.le)
    have hltN : (1 : ℝ) < N := lt_of_le_of_lt (hge1.trans (le_max_left _ _)) hN
    exact Nat.succ_le_of_lt (by exact_mod_cast hltN : 1 < N)
  have hN_pos : (0 : ℝ) < N := by positivity
  set h : ℝ := 1 / (4 * (N : ℝ))
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hs_mem : ∀ k ≤ N, s k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
    have hk_nn : 0 ≤ s k := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have hk_le : s k ≤ 1 / 4 := by
      calc s k = (k : ℝ) / (4 * (N : ℝ)) := by simp only [s, h]; ring
        _ ≤ (N : ℝ) / (4 * (N : ℝ)) := div_le_div_of_nonneg_right hkN (by positivity)
        _ = 1 / 4 := by field_simp [hN_pos.ne']
    exact ⟨by linarith, by linarith⟩
  let δ : ℕ → ℝ := fun k ↦ (φ (s k) - φ (s (k - 1))) / h - (φ (s (k + 1)) - φ (s k)) / h
  have hδ_nonneg : ∀ k ∈ Finset.Ico 1 N, 0 ≤ δ k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hs_mid : s k = (1 / 2 : ℝ) * s (k - 1) + (1 / 2 : ℝ) * s (k + 1) := by
      simp only [s]
      rw [Nat.cast_sub hk.1, Nat.cast_one]
      push_cast
      ring
    have hconc := hφ_concave (s (k - 1)) (hs_mem (k - 1) (by omega))
      (s (k + 1)) (hs_mem (k + 1) (by omega)) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    rw [← hs_mid] at hconc
    dsimp [δ]
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (by linarith) hh_pos.le
  have hleft_slope : (φ (s 1) - φ (s 0)) / h ≤ 2 * φ 0 := by
    have hs0_eq : s 0 = 0 := by simp [s]
    have hs1_eq : s 1 = h := by simp [s]
    rw [hs0_eq, hs1_eq]
    have hden_pos : 0 < 1 + 2 * h := by linarith
    have hcomb : (0 : ℝ) = (2 * h / (1 + 2 * h)) * (-1 / 2 : ℝ) + (1 / (1 + 2 * h)) * h := by
      field_simp [hden_pos.ne']
      ring
    have hconc := hφ_concave (-1 / 2) (by norm_num) h ⟨by linarith, by linarith⟩
      (2 * h / (1 + 2 * h)) (1 / (1 + 2 * h))
      (div_nonneg (by positivity) hden_pos.le) (div_nonneg zero_le_one hden_pos.le)
      (by field_simp [hden_pos.ne']; ring)
    rw [← hcomb] at hconc
    have hmul : φ h - φ 0 ≤ 2 * h * (φ 0 - φ (-1 / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hconc hden_pos.le
      have heq1 : (1 + 2 * h) * (2 * h / (1 + 2 * h) * φ (-1 / 2) + 1 / (1 + 2 * h) * φ h) =
          2 * h * φ (-1 / 2) + φ h := by
        field_simp [hden_pos.ne']
      rw [heq1] at h1
      linarith
    have hneg_nn : 0 ≤ φ (-1 / 2) := hφ_nonneg (-1 / 2) (by norm_num)
    rw [div_le_iff₀ hh_pos]
    nlinarith
  have hright_slope : -4 * φ (1 / 4) ≤ (φ (s N) - φ (s (N - 1))) / h := by
    have hsN_eq : s N = 1 / 4 := by simp only [s, h]; field_simp [hN_pos.ne']
    have hsN1_eq : s (N - 1) = 1 / 4 - h := by
      simp only [s, h]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      field_simp [hN_pos.ne']
    rw [hsN_eq, hsN1_eq]
    have hden_pos : 0 < 1 + 4 * h := by linarith
    have hcomb : (1 / 4 : ℝ) =
        (1 / (1 + 4 * h)) * (1 / 4 - h) + (4 * h / (1 + 4 * h)) * (1 / 2) := by
      field_simp [hden_pos.ne']
      ring
    have hconc := hφ_concave (1 / 4 - h) ⟨by linarith, by linarith⟩ (1 / 2) (by norm_num)
      (1 / (1 + 4 * h)) (4 * h / (1 + 4 * h))
      (div_nonneg zero_le_one hden_pos.le) (div_nonneg (by positivity) hden_pos.le)
      (by field_simp [hden_pos.ne'])
    rw [← hcomb] at hconc
    have hmul : -4 * h * (φ (1 / 4) - φ (1 / 2)) ≤ φ (1 / 4) - φ (1 / 4 - h) := by
      have h1 := mul_le_mul_of_nonneg_left hconc hden_pos.le
      have heq1 : (1 + 4 * h) *
          (1 / (1 + 4 * h) * φ (1 / 4 - h) + 4 * h / (1 + 4 * h) * φ (1 / 2)) =
          φ (1 / 4 - h) + 4 * h * φ (1 / 2) := by
        field_simp [hden_pos.ne']
      rw [heq1] at h1
      linarith
    have hhalf_nn : 0 ≤ φ (1 / 2) := hφ_nonneg (1 / 2) (by norm_num)
    rw [le_div_iff₀ hh_pos]
    nlinarith
  have hsum_δ : ∑ k ∈ Finset.Ico 1 N, δ k ≤ 2 * φ 0 + 4 * φ (1 / 4) := by
    let g : ℕ → ℝ := fun k ↦ -(φ (s (k + 1)) - φ (s k)) / h
    have hterm : ∀ k ∈ Finset.Ico 1 N, δ k = g k - g (k - 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      dsimp [δ, g]
      rw [hk1]
      ring
    rw [Finset.sum_congr rfl hterm, sum_Ico_sub_prev g (by omega : 1 ≤ N)]
    have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel (by omega : 1 ≤ N)
    dsimp [g]
    rw [hN_sub, neg_div, neg_div]
    linarith
  have hδ_lt_bound : ∃ k ∈ Finset.Ico 1 N, δ k < μ * ‖d‖ / 4 := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.Ico 1 N).card = N - 1 := by simp
    have hsum_ge : ((N - 1 : ℕ) : ℝ) * (μ * ‖d‖ / 4) ≤ ∑ k ∈ Finset.Ico 1 N, δ k := by
      calc ((N - 1 : ℕ) : ℝ) * (μ * ‖d‖ / 4)
          = ∑ _k ∈ Finset.Ico 1 N, (μ * ‖d‖ / 4) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico 1 N, δ k := Finset.sum_le_sum hall
    have hN_sub_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      have : 1 < N := by omega
      exact_mod_cast Nat.sub_pos_of_lt this
    have hcast_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hlt_N : (2 * φ 0 + 4 * φ (1 / 4)) / (μ * ‖d‖ / 4) < (N : ℝ) - 1 := by
      linarith [lt_of_le_of_lt (le_max_left _ _) hN]
    have hlt_mul : 2 * φ 0 + 4 * φ (1 / 4) < ((N - 1 : ℕ) : ℝ) * (μ * ‖d‖ / 4) := by
      rw [hcast_sub, ← div_lt_iff₀ (by positivity : 0 < μ * ‖d‖ / 4)]
      exact hlt_N
    linarith
  obtain ⟨k, hk_mem, hk_δ⟩ := hδ_lt_bound
  rw [Finset.mem_Ico] at hk_mem
  have hδk_nn : 0 ≤ δ k := hδ_nonneg k (Finset.mem_Ico.2 hk_mem)
  set p_prev : E := m + s (k - 1) • d + φ (s (k - 1)) • v
  set p_curr : E := m + s k • d + φ (s k) • v
  set p_next : E := m + s (k + 1) • d + φ (s (k + 1)) • v
  have hp_prev : p_prev ∈ minimizers f := hφ_mem (s (k - 1)) (hs_mem (k - 1) (by omega))
  have hp_curr : p_curr ∈ minimizers f := hφ_mem (s k) (hs_mem k (by omega))
  have hp_next : p_next ∈ minimizers f := hφ_mem (s (k + 1)) (hs_mem (k + 1) (by omega))
  set ε : ℝ := μ * h * ‖d‖ / 4
  have hε_pos : 0 < ε := by positivity
  have hε_lt_R₀ : ε < Metric.infDist x₀ (minimizers f) := by
    have hlt_N : μ * ‖d‖ / (2 * Metric.infDist x₀ (minimizers f)) < N :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have h1 : μ * ‖d‖ < 2 * (N : ℝ) * Metric.infDist x₀ (minimizers f) := by
      rw [div_lt_iff₀ (by positivity)] at hlt_N
      linarith
    calc ε = (μ * ‖d‖) / (16 * (N : ℝ)) := by simp only [ε, h]; ring
      _ < (2 * (N : ℝ) * Metric.infDist x₀ (minimizers f)) / (16 * (N : ℝ)) :=
          div_lt_div_of_pos_right h1 (by positivity)
      _ = Metric.infDist x₀ (minimizers f) / 8 := by field_simp [hN_pos.ne']; ring
      _ < Metric.infDist x₀ (minimizers f) := by linarith
  set z : E := p_curr + ε • v
  have hz_not : z ∉ minimizers f := by
    intro hz_mem
    have hz_eq : z = m + s k • d + (φ (s k) + ε) • v := by simp only [z, p_curr]; module
    have hle_sup : φ (s k) + ε ≤ φ (s k) := by
      refine le_csSup (hS_bdd (s k) (hs_mem k (by omega))) ?_
      dsimp [S_ray]
      rw [Set.mem_ofPred_eq, ← hz_eq]
      exact hz_mem
    linarith
  have hz_sub : z ∈ sublevelDistSet f x₀ := by
    rw [mem_sublevelDistSet_iff]
    have hle_dist : Metric.infDist z (minimizers f) ≤ dist z p_curr :=
      Metric.infDist_le_dist_of_mem hp_curr
    have hdist_eq : dist z p_curr = ε := by
      rw [dist_eq_norm, show z - p_curr = ε • v by simp only [z]; module, norm_smul, hv_norm,
        mul_one, Real.norm_of_nonneg hε_pos.le]
    exact (hle_dist.trans_eq hdist_eq).trans hε_lt_R₀.le
  obtain ⟨u, hu⟩ := hpos.nonempty_clarkeGradSubdiff hz_sub
  have hu_ne : u ≠ 0 := fun h0 ↦ hpos.zero_notMem z ⟨hz_sub, hz_not⟩ (h0 ▸ hu)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
  set m_slope : ℝ := ((φ (s k) - φ (s (k - 1))) / h + (φ (s (k + 1)) - φ (s k)) / h) / 2
  set w : E := d + m_slope • v
  have hw_norm_ge : ‖d‖ ≤ ‖w‖ := by
    have hsq : ‖d‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hvw : ⟪d, v⟫ = 0 := by rw [real_inner_comm]; exact hv_orth
      rw [show w = d + m_slope • v from rfl, norm_add_sq_real, real_inner_smul_right, hvw, mul_zero,
        mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg w)
  have hsk1 : s (k + 1) - s k = h := by simp only [s]; push_cast; ring
  have hsk0 : s k - s (k - 1) = h := by
    simp only [s]
    rw [Nat.cast_sub hk_mem.1, Nat.cast_one]
    ring
  have hdiff_next : z - p_next = h • (-w + (ε / h + δ k / 2) • v) := by
    have h1 : z - p_next = (ε - (φ (s (k + 1)) - φ (s k))) • v - (s (k + 1) - s k) • d := by
      simp only [z, p_next, p_curr]; module
    rw [h1, hsk1]
    have hcoeff : ε - (φ (s (k + 1)) - φ (s k)) = h * (-m_slope + (ε / h + δ k / 2)) := by
      dsimp [m_slope, δ]
      field_simp [hh_pos.ne']
      ring
    rw [hcoeff]
    simp only [w]
    module
  have hdiff_prev : z - p_prev = h • (w + (ε / h + δ k / 2) • v) := by
    have h1 : z - p_prev = (ε + (φ (s k) - φ (s (k - 1)))) • v + (s k - s (k - 1)) • d := by
      simp only [z, p_prev, p_curr]; module
    rw [h1, hsk0]
    have hcoeff : ε + (φ (s k) - φ (s (k - 1))) = h * (m_slope + (ε / h + δ k / 2)) := by
      dsimp [m_slope, δ]
      field_simp [hh_pos.ne']
      ring
    rw [hcoeff]
    simp only [w]
    module
  have herr_lt : ε / h + δ k / 2 < (μ / 2) * ‖d‖ := by
    have hεh : ε / h = (μ / 4) * ‖d‖ := by dsimp [ε]; field_simp [hh_pos.ne']
    linarith
  have hnorm_next : (1 - μ / 2) * ‖d‖ < ‖z - p_next‖ / h := by
    rw [hdiff_next, norm_smul, Real.norm_of_nonneg hh_pos.le, mul_div_cancel_left₀ _ hh_pos.ne']
    have htri : ‖w‖ - ‖(ε / h + δ k / 2) • v‖ ≤ ‖-w + (ε / h + δ k / 2) • v‖ := by
      simpa [neg_add_eq_sub, norm_neg] using norm_sub_norm_le (-w) (-((ε / h + δ k / 2) • v))
    have herr_norm : ‖(ε / h + δ k / 2) • v‖ = ε / h + δ k / 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [herr_norm] at htri
    linarith
  have hnorm_prev : (1 - μ / 2) * ‖d‖ < ‖z - p_prev‖ / h := by
    rw [hdiff_prev, norm_smul, Real.norm_of_nonneg hh_pos.le, mul_div_cancel_left₀ _ hh_pos.ne']
    have htri : ‖w‖ - ‖(ε / h + δ k / 2) • v‖ ≤ ‖w + (ε / h + δ k / 2) • v‖ := by
      simpa using norm_sub_norm_le w (-((ε / h + δ k / 2) • v))
    have herr_norm : ‖(ε / h + δ k / 2) • v‖ = ε / h + δ k / 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [herr_norm] at htri
    linarith
  have hinner_next := hpos.mul_norm_le_inner hμ_le hp_next ⟨hz_sub, hz_not⟩ hu
  have hinner_prev := hpos.mul_norm_le_inner hμ_le hp_prev ⟨hz_sub, hz_not⟩ hu
  have hlow_sum : μ * (2 - μ) * ‖u‖ * ‖d‖ < (⟪u, z - p_next⟫ + ⟪u, z - p_prev⟫) / h := by
    have h1 : μ * ‖u‖ * (‖z - p_next‖ / h) ≤ ⟪u, z - p_next⟫ / h := by
      rw [le_div_iff₀ hh_pos]
      calc μ * ‖u‖ * (‖z - p_next‖ / h) * h
          = μ * (‖u‖ * ‖z - p_next‖) := by field_simp [hh_pos.ne']
        _ ≤ ⟪u, z - p_next⟫ := hinner_next
    have h2 : μ * ‖u‖ * (‖z - p_prev‖ / h) ≤ ⟪u, z - p_prev⟫ / h := by
      rw [le_div_iff₀ hh_pos]
      calc μ * ‖u‖ * (‖z - p_prev‖ / h) * h
          = μ * (‖u‖ * ‖z - p_prev‖) := by field_simp [hh_pos.ne']
        _ ≤ ⟪u, z - p_prev⟫ := hinner_prev
    have hstrict1 : μ * ‖u‖ * ((1 - μ / 2) * ‖d‖) < μ * ‖u‖ * (‖z - p_next‖ / h) :=
      mul_lt_mul_of_pos_left hnorm_next (mul_pos hμ_pos hu_pos)
    have hstrict2 : μ * ‖u‖ * ((1 - μ / 2) * ‖d‖) < μ * ‖u‖ * (‖z - p_prev‖ / h) :=
      mul_lt_mul_of_pos_left hnorm_prev (mul_pos hμ_pos hu_pos)
    calc μ * (2 - μ) * ‖u‖ * ‖d‖
        = μ * ‖u‖ * ((1 - μ / 2) * ‖d‖) + μ * ‖u‖ * ((1 - μ / 2) * ‖d‖) := by ring
      _ < ⟪u, z - p_next⟫ / h + ⟪u, z - p_prev⟫ / h := add_lt_add (hstrict1.trans_le h1)
          (hstrict2.trans_le h2)
      _ = (⟪u, z - p_next⟫ + ⟪u, z - p_prev⟫) / h := (add_div _ _ _).symm
  have hup_sum : (⟪u, z - p_next⟫ + ⟪u, z - p_prev⟫) / h < μ * ‖u‖ * ‖d‖ := by
    have hsum_vec : (z - p_next) + (z - p_prev) = (2 * ε + h * δ k) • v := by
      rw [hdiff_next, hdiff_prev]
      have hcoeff : h * ((ε / h + δ k / 2) + (ε / h + δ k / 2)) = 2 * ε + h * δ k := by
        field_simp [hh_pos.ne']
        ring
      calc h • (-w + (ε / h + δ k / 2) • v) + h • (w + (ε / h + δ k / 2) • v)
          = (h * ((ε / h + δ k / 2) + (ε / h + δ k / 2))) • v := by module
        _ = (2 * ε + h * δ k) • v := by rw [hcoeff]
    rw [← inner_add_right, hsum_vec, real_inner_smul_right]
    have hcs : ⟪u, v⟫ ≤ ‖u‖ := by
      simpa [hv_norm] using real_inner_le_norm u v
    have hcoeff_nn : 0 ≤ (2 * ε + h * δ k) / h := by positivity
    have hle1 : (2 * ε + h * δ k) * ⟪u, v⟫ / h ≤ ((2 * ε + h * δ k) / h) * ‖u‖ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hcs hcoeff_nn
    have hcoeff_lt : (2 * ε + h * δ k) / h < μ * ‖d‖ := by
      have heq : (2 * ε + h * δ k) / h = (μ / 2) * ‖d‖ + δ k := by
        dsimp [ε]
        field_simp [hh_pos.ne']
        ring
      linarith
    have hlt2 : ((2 * ε + h * δ k) / h) * ‖u‖ < (μ * ‖d‖) * ‖u‖ :=
      mul_lt_mul_of_pos_right hcoeff_lt hu_pos
    exact hle1.trans_lt (hlt2.trans_eq (by ring))
  have hge_one : μ * ‖u‖ * ‖d‖ ≤ μ * (2 - μ) * ‖u‖ * ‖d‖ := by
    have h12 : (1 : ℝ) ≤ 2 - μ := by linarith
    calc μ * ‖u‖ * ‖d‖ = μ * 1 * ‖u‖ * ‖d‖ := by ring
      _ ≤ μ * (2 - μ) * ‖u‖ * ‖d‖ := by gcongr
  linarith

/-- In `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, if `HasPositiveConditionNumber f x₀` and
`x₀ ∉ minimizers f`, then `minimizers f` has at most one element (`Set.Subsingleton`). -/
theorem unique_minimizer_of_hasPositiveConditionNumber_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hx₀ : x₀ ∉ minimizers f) :
    (minimizers f).Subsingleton :=
  subsingleton_minimizers_of_hasPositiveConditionNumber_of_two_le
    (by simpa [finrank_euclideanSpace_fin] using hn) hpos hx₀


end MinimizerUniqueness

end Papers.arxiv_2508_13569
