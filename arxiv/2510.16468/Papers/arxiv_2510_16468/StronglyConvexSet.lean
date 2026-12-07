module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Strongly Convex Sets and Scaling Conditions

Formalization of strongly convex sets, positive/negative witnesses, and the scaling condition
from A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth
functions* (`arXiv:2510.16468v5`, compiled source `FW_L0,L1.tex`),
on real normed and inner product spaces `E`.

## Main declarations

- **Strongly convex sets and midpoint/convexity properties**:
  `Papers.arxiv_2510_16468.IsStronglyConvexSet` (`_def`, `_iff`, `.pos`,
  `.mem_of_norm_sub_midpoint_le`, `.midpoint_mem`, `.mono`, `.convex_of_isClosed`).
- **Positive and negative witnesses**:
  `Papers.arxiv_2510_16468.isStronglyConvexSet_closedBall` (closed ball witness with modulus
  `(8 * R)⁻¹`), `Papers.arxiv_2510_16468.not_isStronglyConvexSet_box`,
  `Papers.arxiv_2510_16468.not_exists_isStronglyConvexSet_box` (closed unit box negative
  witness in `EuclideanSpace ℝ (Fin 2)`).
- **Scaling conditions and LMO uniqueness**:
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.two_mul_le_neg_inner`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.scaling_ineq`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.eq_of_isMinOn_inner`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 3.1, Definition 3 (`FW_L0,L1.tex`, lines 308–315):
  `Papers.arxiv_2510_16468.IsStronglyConvexSet`,
  `Papers.arxiv_2510_16468.isStronglyConvexSet_def`,
  `Papers.arxiv_2510_16468.isStronglyConvexSet_iff`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.pos`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.mem_of_norm_sub_midpoint_le`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.midpoint_mem`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.mono`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.convex_of_isClosed`,
  `Papers.arxiv_2510_16468.isStronglyConvexSet_closedBall`,
  `Papers.arxiv_2510_16468.not_isStronglyConvexSet_box`,
  `Papers.arxiv_2510_16468.not_exists_isStronglyConvexSet_box`.
- Section 3.1, Proposition 1 (`FW_L0,L1.tex`, lines 319–329):
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.two_mul_le_neg_inner`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.scaling_ineq`,
  `Papers.arxiv_2510_16468.IsStronglyConvexSet.eq_of_isMinOn_inner`.
-/

public section

namespace Papers.arxiv_2510_16468

open Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Strongly convex sets and positive/negative witnesses -/

section StronglyConvexSetBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `Q ⊆ E` is *strongly convex* with parameter `lam > 0` if for all `x, y ∈ Q`, the closed
ball of radius `lam * ‖x - y‖ ^ 2` centered at the midpoint `(1 / 2 : ℝ) • (x + y)` is contained
in `Q`. -/
def IsStronglyConvexSet (Q : Set E) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ z : E,
    ‖z - (1 / 2 : ℝ) • (x + y)‖ ≤ lam * ‖x - y‖ ^ 2 → z ∈ Q

/-- Definitional unfolding of `IsStronglyConvexSet`. -/
theorem isStronglyConvexSet_def (Q : Set E) (lam : ℝ) :
    IsStronglyConvexSet Q lam =
      (0 < lam ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ z : E,
        ‖z - (1 / 2 : ℝ) • (x + y)‖ ≤ lam * ‖x - y‖ ^ 2 → z ∈ Q) := by rfl

/-- Characterization of `IsStronglyConvexSet`. -/
@[grind =]
theorem isStronglyConvexSet_iff {Q : Set E} {lam : ℝ} :
    IsStronglyConvexSet Q lam ↔
      0 < lam ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ z : E,
        ‖z - (1 / 2 : ℝ) • (x + y)‖ ≤ lam * ‖x - y‖ ^ 2 → z ∈ Q :=
  Iff.rfl

namespace IsStronglyConvexSet

/-- The strong-convexity parameter `lam` is strictly positive. -/
theorem pos {Q : Set E} {lam : ℝ} (h : IsStronglyConvexSet Q lam) : 0 < lam :=
  (isStronglyConvexSet_iff.1 h).1

/-- Membership criterion for points within distance `lam * ‖x - y‖ ^ 2` of the midpoint of
`x, y ∈ Q`. -/
theorem mem_of_norm_sub_midpoint_le {Q : Set E} {lam : ℝ} (h : IsStronglyConvexSet Q lam)
    {x y z : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hz : ‖z - (1 / 2 : ℝ) • (x + y)‖ ≤ lam * ‖x - y‖ ^ 2) : z ∈ Q :=
  (isStronglyConvexSet_iff.1 h).2 x hx y hy z hz

/-- Every strongly convex set is midpoint-closed. -/
theorem midpoint_mem {Q : Set E} {lam : ℝ} (h : IsStronglyConvexSet Q lam)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) : (1 / 2 : ℝ) • (x + y) ∈ Q :=
  h.mem_of_norm_sub_midpoint_le hx hy (by
    rw [sub_self, norm_zero]
    exact mul_nonneg h.pos.le (sq_nonneg _))

/-- Monotonicity of `IsStronglyConvexSet` under decreasing the positive parameter
`0 < lam' ≤ lam`. -/
theorem mono {Q : Set E} {lam lam' : ℝ} (h : IsStronglyConvexSet Q lam)
    (hlam' : 0 < lam') (hle : lam' ≤ lam) : IsStronglyConvexSet Q lam' :=
  isStronglyConvexSet_iff.2 ⟨hlam', fun _ hx _ hy _ hz ↦ h.mem_of_norm_sub_midpoint_le hx hy
    (hz.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)))⟩

/-- Every closed strongly convex set is convex. -/
theorem convex_of_isClosed {Q : Set E} {lam : ℝ} (h : IsStronglyConvexSet Q lam)
    (hclosed : IsClosed Q) : Convex ℝ Q := by
  intro x hx y hy a b ha hb hab
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Q}
  have hS_closed : IsClosed S := by
    have hS_eq : S = Icc (0 : ℝ) 1 ∩ γ ⁻¹' Q := rfl
    rw [hS_eq]
    exact isClosed_Icc.inter (hclosed.preimage hγ_cont)
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ, hx]⟩
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simp [γ, hy]⟩
  have hS_mid : ∀ s ∈ S, ∀ t ∈ S, (s + t) / 2 ∈ S := by
    intro s hs t ht
    refine ⟨⟨by linarith [hs.1.1, ht.1.1], by linarith [hs.1.2, ht.1.2]⟩, ?_⟩
    have hmid_eq : γ ((s + t) / 2) = (1 / 2 : ℝ) • (γ s + γ t) := by
      simp only [γ]
      module
    rw [hmid_eq]
    exact h.midpoint_mem hs.2 ht.2
  have hdyad : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → (k : ℝ) / (2 : ℝ) ^ n ∈ S := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · simpa using h0S
      · simpa using h1S
    | succ n ihn =>
      intro k hk
      by_cases hev : k % 2 = 0
      · let m := k / 2
        have hm_eq : k = 2 * m := by omega
        have hm_le : m ≤ 2 ^ n := by
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        have hcast : (k : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          rw [hm_eq, pow_succ']
          push_cast
          field_simp
        rw [hcast]
        exact ihn m hm_le
      · let m := k / 2
        have hm_eq : k = 2 * m + 1 := by omega
        have hm0 : m ≤ 2 ^ n := by
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        have hm1 : m + 1 ≤ 2 ^ n := by
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        have hcast : (k : ℝ) / (2 : ℝ) ^ (n + 1) =
            ((m : ℝ) / (2 : ℝ) ^ n + ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) / 2 := by
          rw [hm_eq, pow_succ']
          push_cast
          field_simp
          ring
        rw [hcast]
        exact hS_mid _ (ihn m hm0) _ (ihn (m + 1) hm1)
  have hb_Icc : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hb_clos : b ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hn_pow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n))
    have hpow_inv : (1 : ℝ) / (2 : ℝ) ^ n < ε := by
      have hdiv : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn_pow
      exact hdiv.trans_lt hn
    let k : ℕ := Nat.floor (b * (2 : ℝ) ^ n)
    have hk_le : k ≤ 2 ^ n := by
      rw [← Nat.floor_natCast (R := ℝ) (2 ^ n)]
      exact Nat.floor_mono (by
        have hmul := mul_le_mul_of_nonneg_right hb_Icc.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        simpa using hmul)
    have htS : (k : ℝ) / (2 : ℝ) ^ n ∈ S := hdyad n k hk_le
    refine ⟨(k : ℝ) / (2 : ℝ) ^ n, htS, ?_⟩
    have hfloor_le : (k : ℝ) ≤ b * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hb (by positivity))
    have hlt_floor : b * (2 : ℝ) ^ n < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one (b * (2 : ℝ) ^ n)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlo : (k : ℝ) / (2 : ℝ) ^ n ≤ b := (div_le_iff₀ hpow_pos).2 hfloor_le
    have hhi : b < (k : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
      rw [← add_div, lt_div_iff₀ hpow_pos]
      exact hlt_floor
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]
    linarith
  rw [hS_closed.closure_eq] at hb_clos
  have ha_eq : a = 1 - b := by linarith
  simpa only [γ, ha_eq] using hb_clos.2

end IsStronglyConvexSet

end StronglyConvexSetBasic

section StronglyConvexSetWitnesses

/-- In any real inner product space `E`, every closed ball `Metric.closedBall c R` of radius
`R > 0` is strongly convex with modulus `(8 * R)⁻¹`. -/
theorem isStronglyConvexSet_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) {R : ℝ} (hR : 0 < R) :
    IsStronglyConvexSet (Metric.closedBall c R) (8 * R)⁻¹ := by
  refine isStronglyConvexSet_iff.2 ⟨by positivity, fun x hx y hy z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
  let m : E := (1 / 2 : ℝ) • (x + y)
  have hxy : ‖x - y‖ ≤ 2 * R := by
    have hsub : x - y = (x - c) - (y - c) := by abel
    rw [hsub]
    exact (norm_sub_le (x - c) (y - c)).trans (by linarith)
  have hm_eq : (x - c) + (y - c) = (2 : ℝ) • (m - c) := by
    simp only [m]
    module
  have hpar := parallelogram_law_with_norm ℝ (x - c) (y - c)
  have hsub_eq : (x - c) - (y - c) = x - y := by abel
  rw [hm_eq, hsub_eq, norm_smul, Real.norm_of_nonneg zero_le_two] at hpar
  have hx_sq : ‖x - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - c)]
  have hy_sq : ‖y - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (y - c)]
  have h4m : 4 * ‖m - c‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 4 * R ^ 2 := by
    linarith [hpar, hx_sq, hy_sq]
  let d : ℝ := R - (8 * R)⁻¹ * ‖x - y‖ ^ 2
  have hd_nn : 0 ≤ d := by
    have hxy_sq : ‖x - y‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hterm : (8 * R)⁻¹ * ‖x - y‖ ^ 2 ≤ R / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hxy_sq (by positivity : 0 ≤ (8 * R)⁻¹)
      have heq : (8 * R)⁻¹ * (4 * R ^ 2) = R / 2 := by field_simp; ring
      linarith
    dsimp [d]
    linarith
  have hm_sq : ‖m - c‖ ^ 2 ≤ d ^ 2 := by
    have hd_sq : d ^ 2 = R ^ 2 - ‖x - y‖ ^ 2 / 4 + ((8 * R)⁻¹ * ‖x - y‖ ^ 2) ^ 2 := by
      dsimp [d]
      field_simp
      ring
    have hsq_nn : 0 ≤ ((8 * R)⁻¹ * ‖x - y‖ ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hm_le : ‖m - c‖ ≤ d :=
    (sq_le_sq₀ (norm_nonneg _) hd_nn).mp hm_sq
  have hzc : z - c = (z - m) + (m - c) := by abel
  rw [hzc]
  exact (norm_add_le (z - m) (m - c)).trans (by dsimp [d] at hm_le; linarith)

/-- Negative witness: the closed unit box `{x | ∀ i : Fin 2, |x i| ≤ 1}` in
`EuclideanSpace ℝ (Fin 2)` is not strongly convex for any `lam : ℝ`. -/
theorem not_isStronglyConvexSet_box (lam : ℝ) :
    ¬ IsStronglyConvexSet {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ 1} lam := by
  intro hsc
  have hlam : 0 < lam := hsc.pos
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1
  have hx : x ∈ {v : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |v i| ≤ 1} := fun i ↦ by
    simp [x]
  have hy : y ∈ {v : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |v i| ≤ 1} := fun i ↦ by
    fin_cases i <;> simp [y]
  let z : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 + 4 * lam else 0
  have hmid : (1 / 2 : ℝ) • (x + y) =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [x, y]
    norm_num
  have hxy_sq : ‖x - y‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, x, y]
    norm_num
  have hzm : ‖z - (1 / 2 : ℝ) • (x + y)‖ = 4 * lam := by
    rw [hmid]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, z]
  have hz_le : ‖z - (1 / 2 : ℝ) • (x + y)‖ ≤ lam * ‖x - y‖ ^ 2 := by
    rw [hzm, hxy_sq]
    linarith
  have hz_mem := hsc.mem_of_norm_sub_midpoint_le hx hy hz_le
  have hz0 : |z 0| ≤ 1 := hz_mem 0
  have hz0_val : z 0 = 1 + 4 * lam := by simp [z]
  rw [hz0_val, abs_of_pos (by linarith)] at hz0
  linarith

/-- Existential negative witness: no `lam : ℝ` makes the closed unit box in
`EuclideanSpace ℝ (Fin 2)` strongly convex. -/
theorem not_exists_isStronglyConvexSet_box :
    ¬ ∃ lam : ℝ, IsStronglyConvexSet
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ 1} lam := by
  rintro ⟨lam, h⟩
  exact not_isStronglyConvexSet_box lam h

end StronglyConvexSetWitnesses

/-! ### Scaling conditions for strongly convex sets and interior minimizers -/

section ScalingConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Scaling condition for strongly convex sets**: if `Q` is strongly convex with modulus `lam`
and `s ∈ Q` minimizes `⟪ψ, y⟫_ℝ` over `y ∈ Q`, then for every `x ∈ Q`,
`2 * lam * ‖ψ‖ * ‖s - x‖ ^ 2 ≤ -⟪ψ, s - x⟫_ℝ`. -/
theorem IsStronglyConvexSet.two_mul_le_neg_inner {Q : Set E} {lam : ℝ}
    (hQ : IsStronglyConvexSet Q lam) {ψ s x : E}
    (hs : s ∈ Q) (hlmo : ∀ y ∈ Q, ⟪ψ, s⟫_ℝ ≤ ⟪ψ, y⟫_ℝ) (hx : x ∈ Q) :
    2 * lam * ‖ψ‖ * ‖s - x‖ ^ 2 ≤ -⟪ψ, s - x⟫_ℝ := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    let z : E := (1 / 2 : ℝ) • (s + x) - (lam * ‖s - x‖ ^ 2 / ‖ψ‖) • ψ
    have hz_norm : ‖z - (1 / 2 : ℝ) • (s + x)‖ ≤ lam * ‖s - x‖ ^ 2 := by
      have hsub : z - (1 / 2 : ℝ) • (s + x) = -((lam * ‖s - x‖ ^ 2 / ‖ψ‖) • ψ) := by
        simp [z]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by have := hQ.pos; positivity),
        div_mul_cancel₀ _ hψ_pos.ne']
    have hzQ : z ∈ Q := hQ.mem_of_norm_sub_midpoint_le hs hx hz_norm
    have hineq : ⟪ψ, s⟫_ℝ ≤ ⟪ψ, z⟫_ℝ := hlmo z hzQ
    have hinner_z : ⟪ψ, z⟫_ℝ =
        (1 / 2 : ℝ) * (⟪ψ, s⟫_ℝ + ⟪ψ, x⟫_ℝ) - lam * ‖s - x‖ ^ 2 * ‖ψ‖ := by
      simp only [z, inner_sub_right, inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq]
      field_simp [hψ_pos.ne']
    have hneg_sx : -⟪ψ, s - x⟫_ℝ = ⟪ψ, x⟫_ℝ - ⟪ψ, s⟫_ℝ := by
      rw [inner_sub_right]
      ring
    rw [hinner_z] at hineq
    linarith

/-- Ratio scaling inequality for Frank–Wolfe descent on strongly convex sets: when `s ≠ x`,
`2 * lam * ‖ψ‖ * (-⟪ψ, s - x⟫_ℝ) ≤ (-⟪ψ, s - x⟫_ℝ) ^ 2 / ‖s - x‖ ^ 2`. -/
theorem IsStronglyConvexSet.scaling_ineq {Q : Set E} {lam : ℝ}
    (hQ : IsStronglyConvexSet Q lam) {ψ s x : E}
    (hs : s ∈ Q) (hlmo : ∀ y ∈ Q, ⟪ψ, s⟫_ℝ ≤ ⟪ψ, y⟫_ℝ) (hx : x ∈ Q) (hsx : s ≠ x) :
    2 * lam * ‖ψ‖ * (-⟪ψ, s - x⟫_ℝ) ≤ (-⟪ψ, s - x⟫_ℝ) ^ 2 / ‖s - x‖ ^ 2 := by
  have h1 := hQ.two_mul_le_neg_inner hs hlmo hx
  have hpos_norm : 0 < ‖s - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hsx))
  have hnn_gap : 0 ≤ -⟪ψ, s - x⟫_ℝ := by
    have h := hlmo x hx
    rw [inner_sub_right]
    linarith
  rw [le_div_iff₀ hpos_norm]
  nlinarith

/-- On a strongly convex set, any nonzero direction `ψ ≠ 0` admits at most one linear
minimization oracle point in `Q`. -/
theorem IsStronglyConvexSet.eq_of_isMinOn_inner {Q : Set E} {lam : ℝ}
    (hQ : IsStronglyConvexSet Q lam) {ψ s₁ s₂ : E} (hψ : ψ ≠ 0)
    (hs₁ : s₁ ∈ Q) (hlmo₁ : ∀ y ∈ Q, ⟪ψ, s₁⟫_ℝ ≤ ⟪ψ, y⟫_ℝ)
    (hs₂ : s₂ ∈ Q) (hlmo₂ : ∀ y ∈ Q, ⟪ψ, s₂⟫_ℝ ≤ ⟪ψ, y⟫_ℝ) :
    s₁ = s₂ := by
  have hscale := hQ.two_mul_le_neg_inner hs₁ hlmo₁ hs₂
  have heq : ⟪ψ, s₁⟫_ℝ = ⟪ψ, s₂⟫_ℝ := le_antisymm (hlmo₁ s₂ hs₂) (hlmo₂ s₁ hs₁)
  have hzero : -⟪ψ, s₁ - s₂⟫_ℝ = 0 := by rw [inner_sub_right, heq]; ring
  rw [hzero] at hscale
  have hlam : 0 < lam := hQ.pos
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hcoef : 0 < 2 * lam * ‖ψ‖ := by positivity
  have hsq : ‖s₁ - s₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hscale hcoef
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

end ScalingConditions

end Papers.arxiv_2510_16468

end
