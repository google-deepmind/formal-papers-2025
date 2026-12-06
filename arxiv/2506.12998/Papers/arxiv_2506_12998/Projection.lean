module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Projection Approximation for SWAMP (Section 5.2 & Appendix B)

Formalizes Section 5.2 (`prop:hat`, `eq:propk`, and the projection approximation theorem at
`main.tex:527–529`) and Appendix B (`eq:propkapp`, `main.tex:977–1025`) of `arXiv:2506.12998`.

## Main definitions

* `Papers.arxiv_2506_12998.SwampHypergraph.maxRewardRatio`: the maximum reward ratio
  `ρ = max_{e ∈ E} max_{i ∈ {1, ..., |e|}} r_e(i) / r̂_e(i)` from Proposition `prop:hat`.
* `Papers.arxiv_2506_12998.lowerConvexHull`: the constructive lower convex hull projection
  of a monotonic reward function `r` on `{0, ..., k}` from Appendix B (`eq:propkapp`).
* `Papers.arxiv_2506_12998.SwampHypergraph.projectConvex`: hypergraph obtained by replacing
  every edge reward `r_e` with its lower convex hull `lowerConvexHull |e| r_e`.

## Main results

* `Papers.arxiv_2506_12998.SwampHypergraph.density_le_and_le_mul_maxRewardRatio`:
  Proposition `prop:hat` (`main.tex:497–504`).
* `Papers.arxiv_2506_12998.prop_hat_tight`: tightness of Proposition `prop:hat`
  (`main.tex:506–510`).
* `Papers.arxiv_2506_12998.exists_convex_projection`: Proposition `eq:propk` / `eq:propkapp`
  (`main.tex:521–524, 978–1025`).
* `Papers.arxiv_2506_12998.convex_projection_tight`: tightness on the step function
  `r(0) = 0, r(i) = 1` (`main.tex:525`).
* `Papers.arxiv_2506_12998.lowerConvexHull_factorial_int`: integrality and `k^k` scaling
  bound when `r` is integer-valued (`main.tex:530`).
* `Papers.arxiv_2506_12998.SwampHypergraph.approx_of_projected_approx`: Theorem at
  `main.tex:527–529` — a `β`-approximate solution for `Γ̂` is a `β / k`-approximate solution
  for `Γ`.
-/

public section

namespace Papers.arxiv_2506_12998

/-! ### Proposition `prop:hat`: density comparison under reward ratios -/

namespace SwampHypergraph

variable {V E : Type*}

/-- General multiplicative comparison: if two hypergraphs share edges and weights and
`r̂_e(i) ≤ r_e(i) ≤ ρ · r̂_e(i)` on `{1, ..., |e|}`, then `Γ̂(S) ≤ Γ(S) ≤ ρ · Γ̂(S)`. -/
theorem density_le_and_le_mul_of_reward_bounds [Fintype E] [DecidableEq V]
    (H Hhat : SwampHypergraph V E)
    (hedge : ∀ e, Hhat.edge e = H.edge e)
    (hweight : ∀ e, Hhat.weight e = H.weight e)
    {ρ : ℝ}
    (hbounds : ∀ e i, 1 ≤ i → i ≤ (H.edge e).card →
      Hhat.reward e i ≤ H.reward e i ∧ H.reward e i ≤ ρ * Hhat.reward e i)
    (S : Finset V) :
    Hhat.density S ≤ H.density S ∧ H.density S ≤ ρ * Hhat.density S := by
  have hscore_le : Hhat.score S ≤ H.score S := by
    rw [Hhat.score_eq_sum, H.score_eq_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [hedge e, hweight e]
    refine mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e)
    rcases Nat.eq_zero_or_pos (H.edge e ∩ S).card with hz | hpos
    · rw [hz, Hhat.reward_zero, H.reward_zero]
    · exact (hbounds e _ hpos (Finset.card_le_card Finset.inter_subset_left)).1
  have hscore_mul : H.score S ≤ ρ * Hhat.score S := by
    rw [H.score_eq_sum, Hhat.score_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [hedge e, hweight e, ← mul_assoc, mul_comm ρ (H.weight e), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e)
    rcases Nat.eq_zero_or_pos (H.edge e ∩ S).card with hz | hpos
    · rw [hz, Hhat.reward_zero, H.reward_zero, mul_zero]
    · exact (hbounds e _ hpos (Finset.card_le_card Finset.inter_subset_left)).2
  have hcard_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [Hhat.density_eq_div, H.density_eq_div]
    exact div_le_div_of_nonneg_right hscore_le hcard_nonneg
  · rw [H.density_eq_div, Hhat.density_eq_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hscore_mul hcard_nonneg

/-- Maximum ratio `ρ = max_{e ∈ E} max_{i ∈ {1, ..., |e|}} r_e(i) / r̂_e(i)` (or `0` when all
hyperedges are empty), as defined in Proposition `prop:hat` (`main.tex:500`). -/
noncomputable def maxRewardRatio [Fintype E] (H Hhat : SwampHypergraph V E) : ℝ :=
  let ratios : Finset ℝ :=
    Finset.univ.biUnion fun e : E ↦
      (Finset.Icc 1 (H.edge e).card).image (fun i ↦ H.reward e i / Hhat.reward e i)
  if h : ratios.Nonempty then ratios.max' h else 0

theorem maxRewardRatio_nonneg [Fintype E] (H Hhat : SwampHypergraph V E)
    (hedge : ∀ e, Hhat.edge e = H.edge e) :
    0 ≤ H.maxRewardRatio Hhat := by
  unfold maxRewardRatio
  dsimp only
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    have hy0 : 0 ≤ y := by
      obtain ⟨e, _, hi⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hi
      have hle : i ≤ (H.edge e).card := (Finset.mem_Icc.mp hi_mem).2
      exact div_nonneg (H.reward_nonneg e hle)
        (Hhat.reward_nonneg e (by rw [hedge e]; exact hle))
    exact hy0.trans (Finset.le_max' _ y hy)
  · exact le_rfl

/-- **Proposition `prop:hat`** (`main.tex:497–504`): if `r_e(i) ≥ r̂_e(i)` for every `e ∈ E`
and `i ∈ {1, ..., |e|}` (with `r̂_e(i) = 0 → r_e(i) = 0` so ratios are finite), then
`Γ̂(S) ≤ Γ(S) ≤ ρ · Γ̂(S)` for every `S ⊆ V`, where `ρ = max_{e, i} r_e(i) / r̂_e(i)`. -/
theorem density_le_and_le_mul_maxRewardRatio [Fintype E] [DecidableEq V]
    (H Hhat : SwampHypergraph V E)
    (hedge : ∀ e, Hhat.edge e = H.edge e)
    (hweight : ∀ e, Hhat.weight e = H.weight e)
    (hle : ∀ e i, 1 ≤ i → i ≤ (H.edge e).card → Hhat.reward e i ≤ H.reward e i)
    (hzero : ∀ e i, 1 ≤ i → i ≤ (H.edge e).card → Hhat.reward e i = 0 → H.reward e i = 0)
    (S : Finset V) :
    Hhat.density S ≤ H.density S ∧ H.density S ≤ H.maxRewardRatio Hhat * Hhat.density S := by
  refine H.density_le_and_le_mul_of_reward_bounds Hhat hedge hweight
    (fun e i hi1 hik ↦ ⟨hle e i hi1 hik, ?_⟩) S
  have hrhat_nn : 0 ≤ Hhat.reward e i := Hhat.reward_nonneg e (by rw [hedge e]; exact hik)
  rcases eq_or_lt_of_le hrhat_nn with hr0 | hrpos
  · rw [← hr0, hzero e i hi1 hik hr0.symm, mul_zero]
  · have hmem : H.reward e i / Hhat.reward e i ∈
        Finset.univ.biUnion (fun e' : E ↦
          (Finset.Icc 1 (H.edge e').card).image (fun j ↦ H.reward e' j / Hhat.reward e' j)) :=
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
        Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hik⟩, rfl⟩⟩
    have hdiv_le : H.reward e i / Hhat.reward e i ≤ H.maxRewardRatio Hhat := by
      unfold maxRewardRatio
      dsimp only
      have hne : (Finset.univ.biUnion fun e' : E ↦
          (Finset.Icc 1 (H.edge e').card).image
            (fun j ↦ H.reward e' j / Hhat.reward e' j)).Nonempty := ⟨_, hmem⟩
      simp only [hne, ↓reduceDIte]
      exact Finset.le_max' _ _ hmem
    rwa [div_le_iff₀ hrpos] at hdiv_le

end SwampHypergraph

/-- Tightness of Proposition `prop:hat` (`main.tex:506–510`): for any reward pair `(r, r̂)` on
`{0, ..., k}` achieving ratio `ρ = r(t) / r̂(t)` at some `1 ≤ t ≤ k` with `r̂(t) > 0`, there is
a `k`-uniform hypergraph and subset `S` with `Γ(S) = ρ · Γ̂(S)`. -/
theorem prop_hat_tight {k t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) {r rHat : ℕ → ℝ}
    (hr : IsMonotoneReward k r) (hrHat : IsMonotoneReward k rHat)
    (htpos : 0 < rHat t) :
    let H : SwampHypergraph (Fin k) Unit :=
      ⟨fun _ ↦ Finset.univ, fun _ ↦ 1, fun _ ↦ by positivity, fun _ ↦ r,
        fun _ ↦ hr.zero, fun _ i j hij hjk ↦ hr.mono i j hij (by simpa using hjk)⟩
    let Hhat : SwampHypergraph (Fin k) Unit :=
      ⟨fun _ ↦ Finset.univ, fun _ ↦ 1, fun _ ↦ by positivity, fun _ ↦ rHat,
        fun _ ↦ hrHat.zero, fun _ i j hij hjk ↦ hrHat.mono i j hij (by simpa using hjk)⟩
    let S : Finset (Fin k) := Finset.univ.filter (fun v : Fin k ↦ v.1 < t)
    S.Nonempty ∧ H.density S = (r t / rHat t) * Hhat.density S := by
  intro H Hhat S
  have hScard : S.card = t := by
    have heq : S = (Finset.range t).attach.map
        ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) htk⟩,
          fun a b h ↦ Subtype.ext (by simpa [Fin.ext_iff] using h)⟩ := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hv
        exact ⟨v.1, Finset.mem_range.mpr hv, Fin.ext rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact Finset.mem_range.mp hm
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  rw [H.density_eq_div, Hhat.density_eq_div, H.score_eq_sum, Hhat.score_eq_sum]
  simp only [H, Hhat, Finset.univ_inter, Fintype.sum_unique, one_mul, hScard]
  have hrHat_ne : rHat t ≠ 0 := ne_of_gt htpos
  field_simp

/-! ### Proposition `eq:propk` / `eq:propkapp`: constructive lower convex hull projection -/

/-- Minimum-slope next breakpoint `t ∈ {a + 1, ..., k}` from `(a, r(a))`
(Appendix B, Eq. `eq:slope`). -/
noncomputable def nextHullBreakpoint (k : ℕ) (r : ℕ → ℝ) (a : ℕ) (ha : a < k) : ℕ :=
  ((Finset.Ioc a k).exists_min_image (fun j ↦ (r j - r a) / ((j - a : ℕ) : ℝ))
    ⟨k, Finset.mem_Ioc.mpr ⟨ha, le_rfl⟩⟩).choose

theorem nextHullBreakpoint_mem (k : ℕ) (r : ℕ → ℝ) (a : ℕ) (ha : a < k) :
    nextHullBreakpoint k r a ha ∈ Finset.Ioc a k :=
  ((Finset.Ioc a k).exists_min_image (fun j ↦ (r j - r a) / ((j - a : ℕ) : ℝ))
    ⟨k, Finset.mem_Ioc.mpr ⟨ha, le_rfl⟩⟩).choose_spec.1

theorem nextHullBreakpoint_min (k : ℕ) (r : ℕ → ℝ) (a : ℕ) (ha : a < k)
    {j : ℕ} (hja : a < j) (hjk : j ≤ k) :
    let t := nextHullBreakpoint k r a ha
    (r t - r a) / ((t - a : ℕ) : ℝ) ≤ (r j - r a) / ((j - a : ℕ) : ℝ) :=
  ((Finset.Ioc a k).exists_min_image (fun j ↦ (r j - r a) / ((j - a : ℕ) : ℝ))
    ⟨k, Finset.mem_Ioc.mpr ⟨ha, le_rfl⟩⟩).choose_spec.2 j (Finset.mem_Ioc.mpr ⟨hja, hjk⟩)

/-- Piecewise-linear lower convex hull on `[a, k]` built inductively by greedy minimum-slope
segments (Appendix B, `main.tex:985–991`). -/
noncomputable def lowerHullAux (k : ℕ) (r : ℕ → ℝ) (a : ℕ) (_ha : a ≤ k) (x : ℕ) : ℝ :=
  if hlt : a < k then
    let t := nextHullBreakpoint k r a hlt
    have ht_mem : t ∈ Finset.Ioc a k := nextHullBreakpoint_mem k r a hlt
    if x ≤ t then
      r a + ((r t - r a) / ((t - a : ℕ) : ℝ)) * ((x - a : ℕ) : ℝ)
    else
      lowerHullAux k r t (Finset.mem_Ioc.mp ht_mem).2 x
  else
    r k
termination_by k - a
decreasing_by
  have h1 := (Finset.mem_Ioc.mp ht_mem).1
  omega

/-- Lower convex hull projection `r̂` of a reward function `r` on `{0, ..., k}`
(Appendix B, `eq:propkapp`). -/
noncomputable def lowerConvexHull (k : ℕ) (r : ℕ → ℝ) (x : ℕ) : ℝ :=
  lowerHullAux k r 0 (Nat.zero_le k) x

private theorem lowerHullAux_self (k : ℕ) (r : ℕ → ℝ) (a : ℕ) (ha : a ≤ k) :
    lowerHullAux k r a ha a = r a := by
  unfold lowerHullAux
  by_cases hlt : a < k
  · simp only [hlt, ↓reduceDIte]
    have ht : a ≤ nextHullBreakpoint k r a hlt :=
      (Finset.mem_Ioc.mp (nextHullBreakpoint_mem k r a hlt)).1.le
    simp [ht]
  · have heq : a = k := by omega
    simp [heq]

private theorem lowerHullAux_rec (k : ℕ) (r : ℕ → ℝ) (P : ℕ → ℝ → Prop)
    (hseg : ∀ (a : ℕ) (_ha : a ≤ k) (hlt : a < k) (x : ℕ),
      a < nextHullBreakpoint k r a hlt → nextHullBreakpoint k r a hlt ≤ k →
      a ≤ x → x ≤ nextHullBreakpoint k r a hlt →
        P x (r a + (r (nextHullBreakpoint k r a hlt) - r a) /
          ((nextHullBreakpoint k r a hlt - a : ℕ) : ℝ) * ((x - a : ℕ) : ℝ)))
    (hend : ∀ (a : ℕ) (_ha : a ≤ k), ¬a < k → ∀ x, a ≤ x → x ≤ k → P x (r k))
    (a : ℕ) (ha : a ≤ k) {x : ℕ} (hax : a ≤ x) (hxk : x ≤ k) :
    P x (lowerHullAux k r a ha x) := by
  induction hn : k - a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    unfold lowerHullAux
    by_cases hlt : a < k
    · simp only [hlt, ↓reduceDIte]
      set t := nextHullBreakpoint k r a hlt
      have ht_mem := nextHullBreakpoint_mem k r a hlt
      have hat : a < t := (Finset.mem_Ioc.mp ht_mem).1
      have htk : t ≤ k := (Finset.mem_Ioc.mp ht_mem).2
      split_ifs with hxt
      · exact hseg a ha hlt x hat htk hax hxt
      · exact ih (k - t) (by omega) t htk (by omega) rfl
    · simp only [hlt, ↓reduceDIte]
      exact hend a ha hlt x hax hxk

private theorem lowerHullAux_le_self (k : ℕ) {r : ℕ → ℝ} (a : ℕ) (ha : a ≤ k)
    {x : ℕ} (hax : a ≤ x) (hxk : x ≤ k) :
    lowerHullAux k r a ha x ≤ r x := by
  refine lowerHullAux_rec k r (fun x y ↦ y ≤ r x) ?_ ?_ a ha hax hxk
  · intro a _ hlt x _ htk hax' hxt
    rcases eq_or_lt_of_le hax' with rfl | hlt_x
    · simp
    · have hmin := nextHullBreakpoint_min k r a hlt hlt_x (hxt.trans htk)
      have hxa_pos : (0 : ℝ) < ((x - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul : ((r (nextHullBreakpoint k r a hlt) - r a) /
          ((nextHullBreakpoint k r a hlt - a : ℕ) : ℝ)) * ((x - a : ℕ) : ℝ) ≤ r x - r a := by
        have := mul_le_mul_of_nonneg_right hmin hxa_pos.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hxa_pos)] at this
      linarith
  · intro a _ hlt x hax' hxk'
    have : x = k := by omega
    rw [this]

private theorem slope_le_next_slope {a t t' : ℕ} (hat : a < t) (htt' : t < t') {r : ℕ → ℝ}
    (hmin : (r t - r a) / ((t - a : ℕ) : ℝ) ≤ (r t' - r a) / ((t' - a : ℕ) : ℝ)) :
    (r t - r a) / ((t - a : ℕ) : ℝ) ≤ (r t' - r t) / ((t' - t : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < ((t - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((t' - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : (0 : ℝ) < ((t' - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ((t' - a : ℕ) : ℝ) = ((t' - t : ℕ) : ℝ) + ((t - a : ℕ) : ℝ) := by
    exact_mod_cast (show t' - a = (t' - t) + (t - a) by omega)
  rw [div_le_div_iff₀ h1 h3] at hmin
  rw [div_le_div_iff₀ h1 h2]
  rw [hsum] at hmin
  nlinarith

private theorem lowerHullAux_step_ge_initial_slope (k : ℕ) {r : ℕ → ℝ} (a : ℕ) (ha : a < k) :
    let t := nextHullBreakpoint k r a ha
    let σ := (r t - r a) / ((t - a : ℕ) : ℝ)
    ∀ x, a ≤ x → x + 1 ≤ k →
      σ ≤ lowerHullAux k r a ha.le (x + 1) - lowerHullAux k r a ha.le x := by
  induction hn : k - a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro t σ x hax hxk
    have ht_mem := nextHullBreakpoint_mem k r a ha
    have hat : a < t := (Finset.mem_Ioc.mp ht_mem).1
    have htk : t ≤ k := (Finset.mem_Ioc.mp ht_mem).2
    by_cases hx1 : x + 1 ≤ t
    · have hx : x ≤ t := by omega
      have hval1 : lowerHullAux k r a ha.le (x + 1) =
          r a + σ * (((x + 1 - a : ℕ) : ℝ)) := by
        conv_lhs => unfold lowerHullAux
        simp only [ha, ↓reduceDIte, hx1, ↓reduceIte, t, σ]
      have hval0 : lowerHullAux k r a ha.le x =
          r a + σ * (((x - a : ℕ) : ℝ)) := by
        conv_lhs => unfold lowerHullAux
        simp only [ha, ↓reduceDIte, hx, ↓reduceIte, t, σ]
      have hcast : ((x + 1 - a : ℕ) : ℝ) = ((x - a : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show x + 1 - a = (x - a) + 1 by omega)
      rw [hval1, hval0, hcast]
      linarith
    · have hxt : t ≤ x := by omega
      have htk_lt : t < k := by omega
      have hval1 : lowerHullAux k r a ha.le (x + 1) = lowerHullAux k r t htk (x + 1) := by
        conv_lhs => unfold lowerHullAux
        simp only [ha, ↓reduceDIte, hx1, ↓reduceIte, t]
      have hval0 : lowerHullAux k r a ha.le x = lowerHullAux k r t htk x := by
        rcases eq_or_lt_of_le hxt with rfl | htx
        · conv_lhs => unfold lowerHullAux
          simp only [ha, ↓reduceDIte, le_refl, ↓reduceIte, t]
          have hpos : ((t - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [div_mul_cancel₀ _ hpos, lowerHullAux_self]
          ring
        · have hnot : ¬ x ≤ t := by omega
          conv_lhs => unfold lowerHullAux
          simp only [ha, ↓reduceDIte, hnot, ↓reduceIte, t]
      rw [hval1, hval0]
      set t' := nextHullBreakpoint k r t htk_lt
      have ht'_mem := nextHullBreakpoint_mem k r t htk_lt
      have htt' : t < t' := (Finset.mem_Ioc.mp ht'_mem).1
      have ht'k : t' ≤ k := (Finset.mem_Ioc.mp ht'_mem).2
      have hσ_le : σ ≤ (r t' - r t) / ((t' - t : ℕ) : ℝ) :=
        slope_le_next_slope hat htt' (nextHullBreakpoint_min k r a ha (hat.trans htt') ht'k)
      exact hσ_le.trans (ih (k - t) (by omega) t htk_lt rfl x hxt hxk)

private theorem lowerHullAux_convex (k : ℕ) {r : ℕ → ℝ} (a : ℕ) (ha : a ≤ k) :
    ∀ x, a < x → x + 1 ≤ k →
      lowerHullAux k r a ha x - lowerHullAux k r a ha (x - 1) ≤
        lowerHullAux k r a ha (x + 1) - lowerHullAux k r a ha x := by
  induction hn : k - a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro x hax hxk
    have hlt : a < k := by omega
    set t := nextHullBreakpoint k r a hlt
    set σ := (r t - r a) / ((t - a : ℕ) : ℝ)
    have ht_mem := nextHullBreakpoint_mem k r a hlt
    have hat : a < t := (Finset.mem_Ioc.mp ht_mem).1
    have htk : t ≤ k := (Finset.mem_Ioc.mp ht_mem).2
    by_cases hxt : x ≤ t
    · have hx0 : x - 1 ≤ t := by omega
      have hvalx : lowerHullAux k r a ha x = r a + σ * (((x - a : ℕ) : ℝ)) := by
        conv_lhs => unfold lowerHullAux
        simp only [hlt, ↓reduceDIte, hxt, ↓reduceIte, t, σ]
      have hvalp : lowerHullAux k r a ha (x - 1) = r a + σ * (((x - 1 - a : ℕ) : ℝ)) := by
        conv_lhs => unfold lowerHullAux
        simp only [hlt, ↓reduceDIte, hx0, ↓reduceIte, t, σ]
      have hcast : ((x - a : ℕ) : ℝ) = ((x - 1 - a : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show x - a = (x - 1 - a) + 1 by omega)
      have hlhs : lowerHullAux k r a ha x - lowerHullAux k r a ha (x - 1) = σ := by
        rw [hvalx, hvalp, hcast]
        ring
      rw [hlhs]
      exact lowerHullAux_step_ge_initial_slope k a hlt x hax.le hxk
    · have htx : t < x := by omega
      have hx1_not : ¬ x + 1 ≤ t := by omega
      have hval1 : lowerHullAux k r a ha (x + 1) = lowerHullAux k r t htk (x + 1) := by
        conv_lhs => unfold lowerHullAux
        simp only [hlt, ↓reduceDIte, hx1_not, ↓reduceIte, t]
      have hval0 : lowerHullAux k r a ha x = lowerHullAux k r t htk x := by
        conv_lhs => unfold lowerHullAux
        simp only [hlt, ↓reduceDIte, hxt, ↓reduceIte, t]
      have hvalp : lowerHullAux k r a ha (x - 1) = lowerHullAux k r t htk (x - 1) := by
        rcases eq_or_lt_of_le (show t ≤ x - 1 by omega) with heq | hltp
        · rw [← heq]
          conv_lhs => unfold lowerHullAux
          simp only [hlt, ↓reduceDIte, le_refl, ↓reduceIte, t]
          have hpos : ((t - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [div_mul_cancel₀ _ hpos, lowerHullAux_self]
          ring
        · have hnot : ¬ x - 1 ≤ t := by omega
          conv_lhs => unfold lowerHullAux
          simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, t]
      rw [hval1, hval0, hvalp]
      exact ih (k - t) (by omega) t htk rfl x htx hxk

private theorem lowerHullAux_mono (k : ℕ) {r : ℕ → ℝ} (hr : IsMonotoneReward k r)
    (a : ℕ) (ha : a ≤ k) {x y : ℕ} (hax : a ≤ x) (hxy : x ≤ y) (hyk : y ≤ k) :
    lowerHullAux k r a ha x ≤ lowerHullAux k r a ha y := by
  induction y with
  | zero =>
    have hx : x = 0 := Nat.eq_zero_of_le_zero hxy
    subst hx
    exact le_rfl
  | succ y ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hxy' : x ≤ y := Nat.lt_succ_iff.mp hlt
      have hprev := ih hxy' (by omega)
      have hlt_a : a < k := by omega
      set t := nextHullBreakpoint k r a hlt_a
      have ht_mem := nextHullBreakpoint_mem k r a hlt_a
      have hσ_nn : 0 ≤ (r t - r a) / ((t - a : ℕ) : ℝ) :=
        div_nonneg (sub_nonneg.mpr (hr.mono a t (Finset.mem_Ioc.mp ht_mem).1.le
          (Finset.mem_Ioc.mp ht_mem).2)) (Nat.cast_nonneg _)
      have hstep := lowerHullAux_step_ge_initial_slope (r := r) k a hlt_a y (hax.trans hxy') hyk
      linarith

private theorem reward_le_mul_lowerHullAux (k : ℕ) (hk : 1 ≤ k) {r : ℕ → ℝ}
    (hr : IsMonotoneReward k r) (a : ℕ) (ha : a ≤ k)
    {x : ℕ} (hax : a ≤ x) (hxk : x ≤ k) :
    r x ≤ (k : ℝ) * lowerHullAux k r a ha x := by
  refine lowerHullAux_rec k r (fun x y ↦ r x ≤ (k : ℝ) * y) ?_ ?_ a ha hax hxk
  · intro a ha' hlt x hat htk hax' hxt
    set t := nextHullBreakpoint k r a hlt
    rcases eq_or_lt_of_le hax' with rfl | hax_lt
    · simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hrnn : 0 ≤ r a := hr.nonneg ha'
      nlinarith
    · have hta_pos : (0 : ℝ) < ((t - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hta_le : ((t - a : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show t - a ≤ k by omega)
      have hxa_ge : (1 : ℝ) ≤ ((x - a : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ x - a by omega)
      have htx_nn : (0 : ℝ) ≤ ((t - x : ℕ) : ℝ) := Nat.cast_nonneg _
      have hra_nn : 0 ≤ r a := hr.nonneg ha'
      have hrx_le_rt : r x ≤ r t := hr.mono x t hxt htk
      have hrt_nn : 0 ≤ r t := hr.nonneg htk
      have hcast : ((t - a : ℕ) : ℝ) = ((x - a : ℕ) : ℝ) + ((t - x : ℕ) : ℝ) := by
        exact_mod_cast (show t - a = (x - a) + (t - x) by omega)
      have hcomb : r a + (r t - r a) / ((t - a : ℕ) : ℝ) * ((x - a : ℕ) : ℝ) =
          (r t * ((x - a : ℕ) : ℝ) + r a * ((t - x : ℕ) : ℝ)) / ((t - a : ℕ) : ℝ) := by
        field_simp [ne_of_gt hta_pos]
        rw [hcast]
        ring
      rw [hcomb, mul_div_assoc', le_div_iff₀ hta_pos]
      have h1 : r x * ((t - a : ℕ) : ℝ) ≤ r t * (k : ℝ) := by
        have : r x * ((t - a : ℕ) : ℝ) ≤ r t * ((t - a : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hrx_le_rt hta_pos.le
        have : r t * ((t - a : ℕ) : ℝ) ≤ r t * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hta_le hrt_nn
        linarith
      have h2 : r t ≤ r t * ((x - a : ℕ) : ℝ) + r a * ((t - x : ℕ) : ℝ) := by nlinarith
      have h3 : r t * (k : ℝ) ≤ (k : ℝ) * (r t * ((x - a : ℕ) : ℝ) +
          r a * ((t - x : ℕ) : ℝ)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      linarith
  · intro a _ hlt x hax' hxk'
    have hxk_eq : x = k := by omega
    rw [hxk_eq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrnn : 0 ≤ r k := hr.nonneg le_rfl
    nlinarith

/-- The lower convex hull `lowerConvexHull k r` is monotonic on `{0, ..., k}` with
`r̂(0) = 0`. -/
theorem isMonotoneReward_lowerConvexHull {k : ℕ} {r : ℕ → ℝ} (hr : IsMonotoneReward k r) :
    IsMonotoneReward k (lowerConvexHull k r) :=
  ⟨by rw [lowerConvexHull, lowerHullAux_self, hr.zero],
    fun _ _ hij hjk ↦ lowerHullAux_mono k hr 0 (Nat.zero_le k) (Nat.zero_le _) hij hjk⟩

/-- The lower convex hull `lowerConvexHull k r` is discrete convex on `{0, ..., k}`. -/
theorem isConvexReward_lowerConvexHull {k : ℕ} {r : ℕ → ℝ} :
    IsConvexReward k (lowerConvexHull k r) :=
  ⟨fun i hi1 hik ↦ lowerHullAux_convex k 0 (Nat.zero_le k) i hi1 hik⟩

/-- Upper bound `r̂(i) ≤ r(i)` for all `i ≤ k`. -/
theorem lowerConvexHull_le {k : ℕ} {r : ℕ → ℝ} {i : ℕ} (hi : i ≤ k) :
    lowerConvexHull k r i ≤ r i :=
  lowerHullAux_le_self k 0 (Nat.zero_le k) (Nat.zero_le i) hi

/-- Worst-case ratio bound `r(i) ≤ k · r̂(i)` for all `i ≤ k` (`k ≥ 1`). -/
theorem reward_le_mul_lowerConvexHull {k : ℕ} (hk : 1 ≤ k) {r : ℕ → ℝ}
    (hr : IsMonotoneReward k r) {i : ℕ} (hi : i ≤ k) :
    r i ≤ (k : ℝ) * lowerConvexHull k r i :=
  reward_le_mul_lowerHullAux k hk hr 0 (Nat.zero_le k) (Nat.zero_le i) hi

/-- **Proposition `eq:propk` / `eq:propkapp`** (`main.tex:521–524, 978–1025`): for every
monotonic reward function `r` on `{0, ..., k}` with `r(0) = 0`, there exists a nonnegative
monotonic convex function `r̂` satisfying `r̂(i) ≤ r(i) ≤ k · r̂(i)` for all `i ∈ {1, ..., k}`. -/
theorem exists_convex_projection {k : ℕ} {r : ℕ → ℝ} (hr : IsMonotoneReward k r) :
    ∃ rHat : ℕ → ℝ, IsMonotoneReward k rHat ∧ IsConvexReward k rHat ∧
      ∀ i, 1 ≤ i → i ≤ k → rHat i ≤ r i ∧ r i ≤ (k : ℝ) * rHat i := by
  refine ⟨lowerConvexHull k r, isMonotoneReward_lowerConvexHull hr,
    isConvexReward_lowerConvexHull, fun i hi1 hik ↦ ?_⟩
  exact ⟨lowerConvexHull_le hik, reward_le_mul_lowerConvexHull (hi1.trans hik) hr hik⟩

/-- Tightness of Proposition `eq:propk` (`main.tex:525`): for the step reward `r(0) = 0` and
`r(i) = 1` (`1 ≤ i ≤ k`), any monotonic convex lower bound `r̂ ≤ r` satisfies
`r(1) ≥ k · r̂(1)`, with equality achieved by `r̂(i) = i / k`. -/
theorem convex_projection_tight {k : ℕ} (hk : 1 ≤ k) :
    let r : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    let rHat : ℕ → ℝ := fun i ↦ (i : ℝ) / (k : ℝ)
    (∀ g : ℕ → ℝ, IsMonotoneReward k g → IsConvexReward k g →
      (∀ i ≤ k, g i ≤ r i) → (k : ℝ) * g 1 ≤ r 1) ∧
    (IsMonotoneReward k rHat ∧ IsConvexReward k rHat ∧
      (∀ i ≤ k, rHat i ≤ r i) ∧ (k : ℝ) * rHat 1 = r 1) := by
  intro r rHat
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro g hg_mono hg_conv hle
    have hstep : ∀ m ≤ k, (m : ℝ) * g 1 ≤ g m := by
      intro m hm
      induction m with
      | zero => simp [hg_mono.zero]
      | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        have hdiff : g 1 - g 0 ≤ g (m + 1) - g m :=
          hg_conv.step_mono (Nat.zero_le m) hm
        rw [hg_mono.zero, sub_zero] at hdiff
        push_cast
        linarith
    have h1 := hstep k le_rfl
    have h2 : g k ≤ r k := hle k le_rfl
    have hrk : r k = 1 := by simp [r, show k ≠ 0 by omega]
    have hr1 : r 1 = 1 := by simp [r]
    linarith
  · refine ⟨⟨by simp [rHat], fun i j hij _ ↦ ?_⟩, ⟨fun i hi1 _ ↦ ?_⟩, fun i hik ↦ ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hk_pos.le
    · have hsub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub hi1, Nat.cast_one]
      simp only [rHat, Nat.cast_add, Nat.cast_one, hsub]
      rw [show ((i : ℝ) + 1) / (k : ℝ) - (i : ℝ) / (k : ℝ) =
        (i : ℝ) / (k : ℝ) - ((i : ℝ) - 1) / (k : ℝ) by ring]
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp [rHat, r]
      · simp only [rHat, r, show i ≠ 0 by omega, ↓reduceIte]
        rw [div_le_one hk_pos]
        exact_mod_cast hik
    · simp only [rHat, r, Nat.cast_one, one_ne_zero, ↓reduceIte]
      exact mul_div_cancel₀ 1 (ne_of_gt hk_pos)

/-- Scaling integrality remark (`main.tex:530`): if `r` is integer-valued on `{0, ..., k}`, then
`k! · lowerConvexHull k r` is integer-valued and bounded above by `k^k · r`. -/
theorem lowerConvexHull_factorial_int {k : ℕ} {r : ℕ → ℝ} (hr : IsMonotoneReward k r)
    (hint : ∀ i ≤ k, ∃ n : ℕ, r i = (n : ℝ)) {i : ℕ} (hi : i ≤ k) :
    (∃ m : ℕ, (Nat.factorial k : ℝ) * lowerConvexHull k r i = (m : ℝ)) ∧
      (Nat.factorial k : ℝ) * lowerConvexHull k r i ≤ (k : ℝ) ^ k * r i := by
  have haux : ∃ m : ℕ, (Nat.factorial k : ℝ) * lowerConvexHull k r i = (m : ℝ) := by
    refine lowerHullAux_rec k r (fun _ y ↦ ∃ m : ℕ, (Nat.factorial k : ℝ) * y = (m : ℝ))
      ?_ ?_ 0 (Nat.zero_le k) (Nat.zero_le i) hi
    · intro a ha hlt x hat htk _ _
      set t := nextHullBreakpoint k r a hlt
      obtain ⟨na, hna⟩ := hint a ha
      obtain ⟨nt, hnt⟩ := hint t htk
      have hna_le_nt : na ≤ nt := by
        have : (na : ℝ) ≤ (nt : ℝ) := hna ▸ hnt ▸ hr.mono a t hat.le htk
        exact_mod_cast this
      have hdvd : (t - a) ∣ Nat.factorial k :=
        Nat.dvd_factorial (by omega) (by omega)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨Nat.factorial k * na + q * (nt - na) * (x - a), ?_⟩
      have hta_ne : ((t - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_real : (Nat.factorial k : ℝ) = ((t - a : ℕ) : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      have hsub_real : ((nt - na : ℕ) : ℝ) = (nt : ℝ) - (na : ℝ) := Nat.cast_sub hna_le_nt
      rw [hna, hnt]
      push_cast
      rw [hsub_real]
      calc (Nat.factorial k : ℝ) *
            ((na : ℝ) + ((nt : ℝ) - (na : ℝ)) / ((t - a : ℕ) : ℝ) * ((x - a : ℕ) : ℝ))
          = (Nat.factorial k : ℝ) * (na : ℝ) +
              ((t - a : ℕ) : ℝ) * (q : ℝ) *
                (((nt : ℝ) - (na : ℝ)) / ((t - a : ℕ) : ℝ) * ((x - a : ℕ) : ℝ)) := by
            rw [mul_add]; congr 1; rw [← hq_real]
        _ = (Nat.factorial k : ℝ) * (na : ℝ) +
              (q : ℝ) * ((nt : ℝ) - (na : ℝ)) * ((x - a : ℕ) : ℝ) := by
            field_simp [hta_ne]
    · intro _ _ _ _ _ _
      obtain ⟨nk, hnk⟩ := hint k le_rfl
      exact ⟨Nat.factorial k * nk, by rw [hnk]; push_cast; ring⟩
  refine ⟨haux, ?_⟩
  have hfac_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hle : lowerConvexHull k r i ≤ r i := lowerConvexHull_le hi
  have hrnn : 0 ≤ r i := hr.nonneg hi
  calc (Nat.factorial k : ℝ) * lowerConvexHull k r i
      ≤ (Nat.factorial k : ℝ) * r i := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ ≤ (k : ℝ) ^ k * r i := mul_le_mul_of_nonneg_right hfac_le hrnn

/-! ### Theorem (`main.tex:527–529`): projection approximation guarantee -/

namespace SwampHypergraph

variable {V E : Type*}

/-- Hypergraph `Ĥ` obtained by projecting every edge reward `r_e` onto its lower convex hull
`lowerConvexHull |e| r_e` (Section 5.2). -/
noncomputable def projectConvex (H : SwampHypergraph V E) : SwampHypergraph V E where
  edge := H.edge
  weight := H.weight
  weight_nonneg := H.weight_nonneg
  reward e := lowerConvexHull (H.edge e).card (H.reward e)
  reward_zero e := (isMonotoneReward_lowerConvexHull (H.isMonotoneReward_edge e)).zero
  reward_mono e i j hij hjk :=
    (isMonotoneReward_lowerConvexHull (H.isMonotoneReward_edge e)).mono i j hij hjk

/-- Every edge reward of `H.projectConvex` is convex. -/
theorem hasConvexRewards_projectConvex (H : SwampHypergraph V E) :
    H.projectConvex.HasConvexRewards :=
  ⟨fun _ ↦ isConvexReward_lowerConvexHull⟩

/-- **Theorem (`main.tex:527–529`)**: a `β`-approximate solution `S` to `max_{T ⊆ V} Γ̂(T)`
yields a `(β / k)`-approximate solution to `max_{T ⊆ V} Γ(T)`, where `Ĥ` is any convex
projection satisfying `r̂_e(i) ≤ r_e(i) ≤ k · r̂_e(i)` (in particular `H.projectConvex`). -/
theorem approx_of_projected_approx [Fintype E] [DecidableEq V]
    (H Hhat : SwampHypergraph V E) {k : ℕ} (hk_pos : 1 ≤ k)
    (hedge : ∀ e, Hhat.edge e = H.edge e)
    (hweight : ∀ e, Hhat.weight e = H.weight e)
    (hproj : ∀ e i, 1 ≤ i → i ≤ (H.edge e).card →
      Hhat.reward e i ≤ H.reward e i ∧ H.reward e i ≤ (k : ℝ) * Hhat.reward e i)
    {β : ℝ} (hβ : 0 ≤ β) {S : Finset V} (hS : Hhat.IsApprox β S) :
    H.IsApprox (β / (k : ℝ)) S := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  refine ⟨hS.nonempty, fun T hT ↦ ?_⟩
  have hcompS := H.density_le_and_le_mul_of_reward_bounds Hhat hedge hweight hproj S
  have hcompT := H.density_le_and_le_mul_of_reward_bounds Hhat hedge hweight hproj T
  have happroxT : β * Hhat.density T ≤ Hhat.density S := hS.approx T hT
  have hT_div : H.density T / (k : ℝ) ≤ Hhat.density T := by
    rw [div_le_iff₀ hk_real]
    linarith [hcompT.2]
  calc (β / (k : ℝ)) * H.density T
      = β * (H.density T / (k : ℝ)) := by ring
    _ ≤ β * Hhat.density T := mul_le_mul_of_nonneg_left hT_div hβ
    _ ≤ Hhat.density S := happroxT
    _ ≤ H.density S := hcompS.1

/-- Instantiation of Theorem `main.tex:527–529` with the constructive lower convex hull
`H.projectConvex`: any `β`-approximation on `H.projectConvex` is a `(β / k)`-approximation on
`H` whenever `H.HasMaxEdgeSize k` (`k ≥ 1`). -/
theorem approx_of_projectConvex_approx [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {k : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k)
    {β : ℝ} (hβ : 0 ≤ β) {S : Finset V} (hS : H.projectConvex.IsApprox β S) :
    H.IsApprox (β / (k : ℝ)) S := by
  refine H.approx_of_projected_approx H.projectConvex hk_pos (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e i hi1 hie ↦ ?_) hβ hS
  have he_pos : 1 ≤ (H.edge e).card := hi1.trans hie
  have hle_k : ((H.edge e).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.card_le e
  have hnn : 0 ≤ H.projectConvex.reward e i :=
    (isMonotoneReward_lowerConvexHull (H.isMonotoneReward_edge e)).nonneg hie
  refine ⟨lowerConvexHull_le hie, ?_⟩
  calc H.reward e i
      ≤ ((H.edge e).card : ℝ) * lowerConvexHull (H.edge e).card (H.reward e) i :=
        reward_le_mul_lowerConvexHull he_pos (H.isMonotoneReward_edge e) hie
    _ ≤ (k : ℝ) * H.projectConvex.reward e i := mul_le_mul_of_nonneg_right hle_k hnn

end SwampHypergraph

end Papers.arxiv_2506_12998
