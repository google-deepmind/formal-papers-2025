module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman G. Aksoy, Qidi Peng, "On a theorem
   of Nikol'skii", arXiv:2509.16344, https://arxiv.org/abs/2509.16344. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16344.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Finite Bernstein Lethargy and Borodin's Lethargy Theorems

This module formalizes the finite Bernstein lethargy lemma (for strictly decreasing distances and
for proximinal, finite-dimensional, or reflexive subspaces), together with Borodin's two lethargy
theorems in Banach spaces over `RCLike 𝕜`, the geometric sequence examples and counterexamples
for Borodin's condition, and sharp errata counterexamples, all proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2509_16344.finite_bernstein_lethargy_strict`: finite Bernstein lethargy
  theorem for strictly decreasing prescribed distances.
* `Papers.arxiv_2509_16344.finite_bernstein_lethargy_proximinal`: finite Bernstein lethargy
  theorem for proximinal subspaces and arbitrary antitone prescribed distances.
* `Papers.arxiv_2509_16344.finite_bernstein_lethargy_finiteDimensional` and
  `Papers.arxiv_2509_16344.finite_bernstein_lethargy_reflexive`: finite-dimensional and
  reflexive corollaries of the proximinal finite lethargy theorem.
* `Papers.arxiv_2509_16344.lemma1_counterexample_lambda_pos_when_dn_zero` and
  `Papers.arxiv_2509_16344.lemma1_counterexample_nonclosed`: sharpness counterexamples for the
  finite lethargy theorem.
* `Papers.arxiv_2509_16344.borodin_theorem_one`: Borodin's first lethargy theorem under the
  fast-decay condition `SatisfiesBorodinCondition`.
* `Papers.arxiv_2509_16344.satisfiesBorodinCondition_two_add_eps_inv_pow`,
  `Papers.arxiv_2509_16344.not_satisfiesBorodinCondition_two_inv_pow`, and
  `Papers.arxiv_2509_16344.borodin_theorem_one_counterexample_nonmonotone`: remarks and
  monotonicity necessity for Borodin's first theorem.
* `Papers.arxiv_2509_16344.borodin_theorem_two`: Borodin's second lethargy theorem under the
  subspace norm-to-distance inequality.
-/

public section

namespace Papers.arxiv_2509_16344

section FiniteLethargy

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem finite_bernstein_lethargy_aux {n : ℕ} {Y : Fin (n + 1) → Submodule 𝕜 X}
    {d : Fin (n + 1) → ℝ} {z : X} (hY_mono : Monotone Y)
    (hY_step : ∀ k : Fin n, ∃ v ∈ Y k.succ, v ∉ closure (Y k.castSucc : Set X))
    (hz : z ∉ closure (Y (Fin.last n) : Set X)) (hd_nonneg : 0 ≤ d (Fin.last n))
    (hstep : ∀ (k : Fin n) (x' : X), Metric.infDist x' (Y k.succ : Set X) = d k.succ →
      ∃ y₀ ∈ Y k.succ, ‖x' - y₀‖ ≤ d k.castSucc) :
    ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
      (∀ k : Fin (n + 1), Metric.infDist x (Y k : Set X) = d k) ∧
      ‖x‖ ≤ d 0 + 1 ∧ x - (lam : 𝕜) • z ∈ Y (Fin.last n) := by
  have hind : ∀ m : ℕ, m ≤ n →
      ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
        (∀ j : Fin (n + 1), n - m ≤ j.val → Metric.infDist x (Y j : Set X) = d j) ∧
        x - (lam : 𝕜) • z ∈ Y (Fin.last n) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hr_pos : 0 < Metric.infDist z (Y (Fin.last n) : Set X) :=
        (infDist_submodule_pos_iff z (Y (Fin.last n))).mpr hz
      let lam : ℝ := d (Fin.last n) / Metric.infDist z (Y (Fin.last n) : Set X)
      refine ⟨(lam : 𝕜) • z, lam, div_nonneg hd_nonneg hr_pos.le,
        fun hdpos ↦ div_pos hdpos hr_pos, ?_, ?_⟩
      · intro j hj
        have hjeq : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst hjeq
        rw [infDist_submodule_real_smul, abs_of_nonneg (div_nonneg hd_nonneg hr_pos.le),
          div_mul_cancel₀ _ hr_pos.ne']
      · rw [sub_self]
        exact (Y (Fin.last n)).zero_mem
    | succ m ih =>
      intro hm1
      rcases ih (Nat.le_of_succ_le hm1) with ⟨x', lam, hlam0, hlam_pos, hx'_dist, hx'_mem⟩
      let k : Fin n := ⟨n - (m + 1), by omega⟩
      have hk_succ_val : k.succ.val = n - m := by
        simp only [k, Fin.val_succ]
        omega
      have hx'_succ : Metric.infDist x' (Y k.succ : Set X) = d k.succ :=
        hx'_dist k.succ (by omega)
      rcases hstep k x' hx'_succ with ⟨y₀, hy₀_mem, hy₀_norm⟩
      rcases hY_step k with ⟨v, hv_mem, hv_not_cl⟩
      have hle_dk : Metric.infDist (x' - y₀) (Y k.castSucc : Set X) ≤ d k.castSucc :=
        (infDist_submodule_le_norm (x' - y₀) (Y k.castSucc)).trans hy₀_norm
      rcases exists_infDist_add_smul_eq (x' - y₀) hv_not_cl hle_dk with ⟨t, _, ht_dist⟩
      let x : X := (x' - y₀) + (t : 𝕜) • v
      have hdiff_mem : (t : 𝕜) • v - y₀ ∈ Y k.succ :=
        (Y k.succ).sub_mem ((Y k.succ).smul_mem (t : 𝕜) hv_mem) hy₀_mem
      have hx_eq : x = x' + ((t : 𝕜) • v - y₀) := by
        dsimp [x]
        abel
      refine ⟨x, lam, hlam0, hlam_pos, ?_, ?_⟩
      · intro j hj
        by_cases hjeq : j.val = n - (m + 1)
        · have hj' : j = k.castSucc := Fin.ext hjeq
          subst hj'
          exact ht_dist
        · have hjgt : n - m ≤ j.val := by omega
          have hkj : k.succ ≤ j := by
            change k.succ.val ≤ j.val
            omega
          rw [hx_eq, infDist_submodule_add_mem x' (hY_mono hkj hdiff_mem)]
          exact hx'_dist j hjgt
      · have hle_last : Y k.succ ≤ Y (Fin.last n) := hY_mono (Fin.le_last k.succ)
        have hsub : x - (lam : 𝕜) • z = (x' - (lam : 𝕜) • z) + ((t : 𝕜) • v - y₀) := by
          rw [hx_eq]
          abel
        rw [hsub]
        exact (Y (Fin.last n)).add_mem hx'_mem (hle_last hdiff_mem)
  rcases hind n le_rfl with ⟨x₀, lam, hlam0, hlam_pos, hx₀_dist, hx₀_mem⟩
  have hx₀_0 : Metric.infDist x₀ (Y 0 : Set X) < d 0 + 1 := by
    rw [hx₀_dist 0 (by simp)]
    linarith
  rcases (Metric.infDist_lt_iff ⟨0, (Y 0).zero_mem⟩).mp hx₀_0 with ⟨w, hw_mem, hw_dist⟩
  refine ⟨x₀ - w, lam, hlam0, hlam_pos, ?_, ?_, ?_⟩
  · intro j
    have hwj : w ∈ Y j := hY_mono (Fin.zero_le j) hw_mem
    rw [infDist_submodule_sub_mem x₀ hwj]
    exact hx₀_dist j (by simp)
  · rw [← dist_eq_norm]
    exact hw_dist.le
  · have hsub : x₀ - w - (lam : 𝕜) • z = (x₀ - (lam : 𝕜) • z) - w := by abel
    rw [hsub]
    exact (Y (Fin.last n)).sub_mem hx₀_mem (hY_mono (Fin.zero_le _) hw_mem)

private theorem finite_bernstein_lethargy_closed_proximinal {n : ℕ}
    {Y : Fin (n + 1) → Submodule 𝕜 X} {d : Fin (n + 1) → ℝ} {z : X}
    (hY_strict : StrictMono Y) (hY_closed : ∀ k : Fin (n + 1), IsClosed (Y k : Set X))
    (hY_prox : ∀ k : Fin (n + 1), NormedSpace.IsProximinal (Y k : Set X))
    (hz : z ∉ Y (Fin.last n)) (hd_anti : Antitone d) (hd_nonneg : 0 ≤ d (Fin.last n)) :
    ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
      (∀ k : Fin (n + 1), Metric.infDist x (Y k : Set X) = d k) ∧
      ‖x‖ ≤ d 0 + 1 ∧ x - (lam : 𝕜) • z ∈ Y (Fin.last n) := by
  have hY_step : ∀ k : Fin n, ∃ v ∈ Y k.succ, v ∉ closure (Y k.castSucc : Set X) := by
    intro k
    have hlt : Y k.castSucc < Y k.succ := hY_strict k.castSucc_lt_succ
    rcases IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt) with ⟨v, hv_succ, hv_not⟩
    exact ⟨v, hv_succ, by rwa [(hY_closed k.castSucc).closure_eq]⟩
  have hz_cl : z ∉ closure (Y (Fin.last n) : Set X) := by
    rwa [(hY_closed (Fin.last n)).closure_eq]
  refine finite_bernstein_lethargy_aux hY_strict.monotone hY_step hz_cl hd_nonneg
    fun k x' hx' ↦ ?_
  rcases NormedSpace.isProximinal_iff.mp (hY_prox k.succ) x' with ⟨y₀, hy₀_mem, hy₀_dist⟩
  refine ⟨y₀, hy₀_mem, ?_⟩
  rw [← dist_eq_norm, hy₀_dist, hx']
  exact hd_anti k.castSucc_le_succ

/-- Finite Bernstein lethargy theorem for strictly decreasing prescribed distances: given
nested subspaces `Y` with each `closure (Y k)` strictly contained in `Y (k + 1)`, a point
`z ∉ closure (Y n)`, and strictly decreasing distances `d` with `0 ≤ d n`, there exist `x : X`
and `lam ≥ 0` (with `0 < lam` whenever `0 < d n`) realizing all distances `d k`, satisfying
`‖x‖ ≤ d 0 + 1`, and with `x - lam • z ∈ Y n`. -/
theorem finite_bernstein_lethargy_strict {n : ℕ} {Y : Fin (n + 1) → Submodule 𝕜 X}
    {d : Fin (n + 1) → ℝ} {z : X} (hY_mono : Monotone Y)
    (hY_step : ∀ k : Fin n, ∃ v ∈ Y k.succ, v ∉ closure (Y k.castSucc : Set X))
    (hz : z ∉ closure (Y (Fin.last n) : Set X)) (hd_strict : StrictAnti d)
    (hd_nonneg : 0 ≤ d (Fin.last n)) :
    ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
      (∀ k : Fin (n + 1), Metric.infDist x (Y k : Set X) = d k) ∧
      ‖x‖ ≤ d 0 + 1 ∧ x - (lam : 𝕜) • z ∈ Y (Fin.last n) := by
  refine finite_bernstein_lethargy_aux hY_mono hY_step hz hd_nonneg fun k x' hx' ↦ ?_
  have hlt : Metric.infDist x' (Y k.succ : Set X) < d k.castSucc := by
    rw [hx']
    exact hd_strict k.castSucc_lt_succ
  rcases (Metric.infDist_lt_iff ⟨0, (Y k.succ).zero_mem⟩).mp hlt with ⟨y₀, hy₀_mem, hy₀_dist⟩
  exact ⟨y₀, hy₀_mem, by simpa [dist_eq_norm] using hy₀_dist.le⟩

/-- Finite Bernstein lethargy theorem for strictly nested closed subspaces of a reflexive
seminormed space and arbitrary antitone nonnegative prescribed distances. -/
theorem finite_bernstein_lethargy_reflexive {n : ℕ} {Y : Fin (n + 1) → Submodule 𝕜 X}
    {d : Fin (n + 1) → ℝ} {z : X}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (hY_strict : StrictMono Y) (hY_closed : ∀ k : Fin (n + 1), IsClosed (Y k : Set X))
    (hz : z ∉ Y (Fin.last n)) (hd_anti : Antitone d) (hd_nonneg : 0 ≤ d (Fin.last n)) :
    ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
      (∀ k : Fin (n + 1), Metric.infDist x (Y k : Set X) = d k) ∧
      ‖x‖ ≤ d 0 + 1 ∧ x - (lam : 𝕜) • z ∈ Y (Fin.last n) :=
  finite_bernstein_lethargy_closed_proximinal hY_strict hY_closed
    (fun k ↦ Submodule.isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual (Y k)
      (hY_closed k) hX)
    hz hd_anti hd_nonneg

/-- Counterexample showing that strict positivity `0 < lam` in the finite Bernstein lethargy
theorem cannot hold when the final prescribed distance is zero. -/
theorem lemma1_counterexample_lambda_pos_when_dn_zero :
    (1 : ℝ) ∉ (⊥ : Submodule ℝ ℝ) ∧
      ¬ ∃ (x : ℝ) (lam : ℝ), 0 < lam ∧
        Metric.infDist x ((⊥ : Submodule ℝ ℝ) : Set ℝ) = 0 ∧
        x - lam • (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨x, lam, hlam, hdist, hmem⟩
  rw [infDist_bot, norm_eq_zero] at hdist
  rw [Submodule.mem_bot, hdist, smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at hmem
  linarith

/-- Obstruction showing that no point can simultaneously satisfy `Metric.infDist x Y = 1` and
`x - lam • z ∈ Y` when `z` lies in the topological closure of `Y`. -/
theorem lemma1_counterexample_nonclosed (Y : Submodule 𝕜 X) (z : X)
    (hz : z ∈ closure (Y : Set X)) :
    ¬ ∃ (x : X) (lam : ℝ),
      Metric.infDist x (Y : Set X) = 1 ∧ x - (lam : 𝕜) • z ∈ Y := by
  rintro ⟨x, lam, hdist, hmem⟩
  have hz_tc : z ∈ Y.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hz
  have hmem_tc : x - (lam : 𝕜) • z ∈ Y.topologicalClosure :=
    Submodule.le_topologicalClosure Y hmem
  have hx_tc : x ∈ Y.topologicalClosure := by
    have hx_eq : x = (x - (lam : 𝕜) • z) + (lam : 𝕜) • z := by abel
    rw [hx_eq]
    exact Y.topologicalClosure.add_mem hmem_tc (Y.topologicalClosure.smul_mem (lam : 𝕜) hz_tc)
  have hx_cl : x ∈ closure (Y : Set X) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx_tc
  have hzero : Metric.infDist x (Y : Set X) = 0 :=
    (infDist_submodule_eq_zero_iff x Y).mpr hx_cl
  linarith

end FiniteLethargy

section FiniteLethargyNormed

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Finite Bernstein lethargy theorem for proximinal subspaces of a normed space and arbitrary
antitone nonnegative prescribed distances. -/
theorem finite_bernstein_lethargy_proximinal {n : ℕ} {Y : Fin (n + 1) → Submodule 𝕜 X}
    {d : Fin (n + 1) → ℝ} {z : X} (hY_strict : StrictMono Y)
    (hY_prox : ∀ k : Fin (n + 1), NormedSpace.IsProximinal (Y k : Set X))
    (hz : z ∉ Y (Fin.last n)) (hd_anti : Antitone d) (hd_nonneg : 0 ≤ d (Fin.last n)) :
    ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
      (∀ k : Fin (n + 1), Metric.infDist x (Y k : Set X) = d k) ∧
      ‖x‖ ≤ d 0 + 1 ∧ x - (lam : 𝕜) • z ∈ Y (Fin.last n) :=
  finite_bernstein_lethargy_closed_proximinal hY_strict (fun k ↦ (hY_prox k).isClosed) hY_prox
    hz hd_anti hd_nonneg

/-- Finite Bernstein lethargy theorem for strictly nested finite-dimensional subspaces and
arbitrary antitone nonnegative prescribed distances. -/
theorem finite_bernstein_lethargy_finiteDimensional {n : ℕ} {Y : Fin (n + 1) → Submodule 𝕜 X}
    {d : Fin (n + 1) → ℝ} {z : X} (hY_strict : StrictMono Y)
    (hY_fin : ∀ k : Fin (n + 1), FiniteDimensional 𝕜 (Y k)) (hz : z ∉ Y (Fin.last n))
    (hd_anti : Antitone d) (hd_nonneg : 0 ≤ d (Fin.last n)) :
    ∃ (x : X) (lam : ℝ), 0 ≤ lam ∧ (0 < d (Fin.last n) → 0 < lam) ∧
      (∀ k : Fin (n + 1), Metric.infDist x (Y k : Set X) = d k) ∧
      ‖x‖ ≤ d 0 + 1 ∧ x - (lam : 𝕜) • z ∈ Y (Fin.last n) := by
  refine finite_bernstein_lethargy_proximinal hY_strict ?_ hz hd_anti hd_nonneg
  intro k
  have := hY_fin k
  exact Submodule.isProximinal_of_finiteDimensional (Y k)

end FiniteLethargyNormed

section BorodinTheoremOne

private theorem sum_Icc_eq_sum_range_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ j ∈ Finset.range (b + 1 - a), f (a + j) := by
  refine (Finset.sum_nbij (fun j ↦ a + j) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    dsimp at h
    omega
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    exact ⟨k - a, by simp only [Finset.coe_range, Set.mem_Iio]; omega, by dsimp; omega⟩
  · intro _ _
    rfl

private theorem sum_Icc_insert_left {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n b : ℕ}
    (h : n ≤ b) :
    ∑ k ∈ Finset.Icc n b, f k = f n + ∑ k ∈ Finset.Icc (n + 1) b, f k := by
  have hIcc : Finset.Icc n b = insert n (Finset.Icc (n + 1) b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

private theorem sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ Finset.Ico a c, f k + ∑ k ∈ Finset.Icc c b, f k := by
  have hsplit : Finset.Icc a b = Finset.Ico a c ∪ Finset.Icc c b := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico a c) (Finset.Icc c b) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2; omega
  rw [hsplit, Finset.sum_union hdisj]

private theorem borodin_choose_slack {d : ℕ → ℝ} {n₀ : ℕ}
    (hd_pos : ∀ n, 0 < d n) (hbor : SatisfiesBorodinCondition d n₀) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧
      (∀ n, n₀ ≤ n → Summable (fun j : ℕ ↦ (1 + ε (n + 1 + j)) * d (n + 1 + j))) ∧
      (∀ n, n₀ ≤ n → ∑' j : ℕ, (1 + ε (n + 1 + j)) * d (n + 1 + j) < d n) := by
  rcases satisfiesBorodinCondition_iff d n₀ |>.mp hbor with ⟨hd_sum, hbor_lt⟩
  let δ : ℕ → ℝ := fun n ↦ d n - ∑' k : ℕ, d (n + 1 + k)
  have hδ_pos : ∀ n, n₀ ≤ n → 0 < δ n := fun n hn ↦ sub_pos.mpr (hbor_lt n hn (hd_pos n))
  let ε : ℕ → ℝ := fun k ↦
    if hk : n₀ < k then
      (2 : ℝ)⁻¹ ^ (k - n₀ + 1) *
        ((Finset.Ico n₀ k).inf' (Finset.nonempty_Ico.mpr hk) δ) / d k
    else 1
  have hε_pos : ∀ k, 0 < ε k := by
    intro k
    dsimp [ε]
    split_ifs with hk
    · have hmin_pos : 0 < (Finset.Ico n₀ k).inf' (Finset.nonempty_Ico.mpr hk) δ :=
        (Finset.lt_inf'_iff _).mpr fun i hi ↦ hδ_pos i (Finset.mem_Ico.mp hi).1
      exact div_pos (mul_pos (pow_pos (by norm_num) _) hmin_pos) (hd_pos k)
    · norm_num
  have hεd_le : ∀ n, n₀ ≤ n → ∀ j : ℕ,
      ε (n + 1 + j) * d (n + 1 + j) ≤ (2 : ℝ)⁻¹ ^ (j + 2) * δ n := by
    intro n hn j
    have hk : n₀ < n + 1 + j := by omega
    have hmem : n ∈ Finset.Ico n₀ (n + 1 + j) := Finset.mem_Ico.mpr ⟨hn, by omega⟩
    have hinf_le : (Finset.Ico n₀ (n + 1 + j)).inf' (Finset.nonempty_Ico.mpr hk) δ ≤ δ n :=
      Finset.inf'_le δ hmem
    have hexp : j + 2 ≤ n + 1 + j - n₀ + 1 := by omega
    have hpow : (2 : ℝ)⁻¹ ^ (n + 1 + j - n₀ + 1) ≤ (2 : ℝ)⁻¹ ^ (j + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    have hmin_nonneg : 0 ≤ (Finset.Ico n₀ (n + 1 + j)).inf' (Finset.nonempty_Ico.mpr hk) δ :=
      le_of_lt ((Finset.lt_inf'_iff _).mpr fun i hi ↦ hδ_pos i (Finset.mem_Ico.mp hi).1)
    dsimp [ε]
    rw [dite_eq_left_of_eq_true (eq_true hk), div_mul_cancel₀ _ (hd_pos _).ne']
    exact mul_le_mul hpow hinf_le hmin_nonneg (by positivity)
  have hgeom_sum : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 2)) := by
    have h : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 2)) = fun j ↦ (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ j := by
      ext j
      rw [pow_add, mul_comm]
    rw [h]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom_tsum : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 2) = (2 : ℝ)⁻¹ := by
    have h : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 2)) = fun j ↦ (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ j := by
      ext j
      rw [pow_add, mul_comm]
    rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htail_sum : ∀ n : ℕ, Summable (fun j : ℕ ↦ d (n + 1 + j)) := fun n ↦
    hd_sum.comp_injective (add_right_injective (n + 1))
  have hεd_sum : ∀ n, n₀ ≤ n → Summable (fun j : ℕ ↦ ε (n + 1 + j) * d (n + 1 + j)) := by
    intro n hn
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hε_pos _).le (hd_pos _).le)
      (hεd_le n hn) (hgeom_sum.mul_right (δ n))
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · intro n hn
    have heq : (fun j : ℕ ↦ (1 + ε (n + 1 + j)) * d (n + 1 + j)) =
        fun j ↦ d (n + 1 + j) + ε (n + 1 + j) * d (n + 1 + j) := by
      ext j
      ring
    rw [heq]
    exact (htail_sum n).add (hεd_sum n hn)
  · intro n hn
    have heq : (fun j : ℕ ↦ (1 + ε (n + 1 + j)) * d (n + 1 + j)) =
        fun j ↦ d (n + 1 + j) + ε (n + 1 + j) * d (n + 1 + j) := by
      ext j
      ring
    rw [heq, (htail_sum n).tsum_add (hεd_sum n hn)]
    have hle : ∑' j : ℕ, ε (n + 1 + j) * d (n + 1 + j) ≤
        ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 2) * δ n :=
      (hεd_sum n hn).tsum_le_tsum (hεd_le n hn) (hgeom_sum.mul_right (δ n))
    rw [tsum_mul_right, hgeom_tsum] at hle
    have hδp : 0 < δ n := hδ_pos n hn
    dsimp [δ] at hle hδp
    linarith

private theorem borodin_finite_block {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Y : ℕ → Submodule 𝕜 X} {d ε : ℕ → ℝ} {u : ℕ → X} {n₀ : ℕ}
    (hd_pos : ∀ n, 0 < d n) (hε_pos : ∀ k, 0 < ε k)
    (hu_dist : ∀ k, Metric.infDist (u k) (Y k : Set X) = 1)
    (hu_norm : ∀ k, ‖u k‖ ≤ 1 + ε k)
    (hsum : ∀ n, n₀ ≤ n → Summable (fun j : ℕ ↦ (1 + ε (n + 1 + j)) * d (n + 1 + j)))
    (hlt : ∀ n, n₀ ≤ n → ∑' j : ℕ, (1 + ε (n + 1 + j)) * d (n + 1 + j) < d n)
    (M : ℕ) :
    ∃ a : ℕ → ℝ, (∀ k, M < k → a k = 0) ∧ (∀ k, k < n₀ → a k = 0) ∧ (∀ k, |a k| ≤ d k) ∧
      (∀ n, n₀ ≤ n → n ≤ M →
        Metric.infDist (∑ k ∈ Finset.Icc n M, (a k : 𝕜) • u k) (Y n : Set X) = d n) := by
  have hind : ∀ m : ℕ, ∀ n : ℕ, n₀ ≤ n → n + m = M + 1 →
      ∃ a : ℕ → ℝ, (∀ k, M < k → a k = 0) ∧ (∀ k, k < n → a k = 0) ∧ (∀ k, |a k| ≤ d k) ∧
        (∀ j, n ≤ j → j ≤ M →
          Metric.infDist (∑ k ∈ Finset.Icc j M, (a k : 𝕜) • u k) (Y j : Set X) = d j) := by
    intro m
    induction m with
    | zero =>
      intro n _ hnm
      refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k ↦ by simpa using (hd_pos k).le, ?_⟩
      intro j hnj hjM
      omega
    | succ m ih =>
      intro n hn hnm
      rcases ih (n + 1) (by omega) (by omega) with ⟨a', ha'_hi, ha'_lo, ha'_bd, ha'_dist⟩
      let w : X := ∑ k ∈ Finset.Icc (n + 1) M, (a' k : 𝕜) • u k
      have hw_norm_le : ‖w‖ < d n := by
        have h1 : ‖w‖ ≤ ∑ k ∈ Finset.Icc (n + 1) M, (1 + ε k) * d k := by
          calc
            ‖w‖ ≤ ∑ k ∈ Finset.Icc (n + 1) M, ‖(a' k : 𝕜) • u k‖ := norm_sum_le _ _
            _ = ∑ k ∈ Finset.Icc (n + 1) M, |a' k| * ‖u k‖ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [norm_smul, RCLike.norm_ofReal]
            _ ≤ ∑ k ∈ Finset.Icc (n + 1) M, d k * (1 + ε k) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              exact mul_le_mul (ha'_bd k) (hu_norm k) (norm_nonneg _) (hd_pos k).le
            _ = ∑ k ∈ Finset.Icc (n + 1) M, (1 + ε k) * d k := by
              refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        have h2 : ∑ k ∈ Finset.Icc (n + 1) M, (1 + ε k) * d k ≤
            ∑' j : ℕ, (1 + ε (n + 1 + j)) * d (n + 1 + j) := by
          rw [sum_Icc_eq_sum_range_add]
          exact (hsum n hn).sum_le_tsum (Finset.range (M + 1 - (n + 1))) fun j _ ↦
            mul_nonneg (by linarith [hε_pos (n + 1 + j)]) (hd_pos _).le
        exact (h1.trans h2).trans_lt (hlt n hn)
      have hw_dist_le : Metric.infDist w (Y n : Set X) ≤ d n :=
        (infDist_submodule_le_norm w (Y n)).trans hw_norm_le.le
      have hsum_ge : 2 * d n ≤
          Metric.infDist (w + (d n : 𝕜) • u n) (Y n : Set X) +
            Metric.infDist (w + ((-d n : ℝ) : 𝕜) • u n) (Y n : Set X) := by
        have hdecomp : ((2 * d n : ℝ) : 𝕜) • u n =
            (w + (d n : 𝕜) • u n) + -(w + ((-d n : ℝ) : 𝕜) • u n) := by
          push_cast
          module
        calc
          2 * d n = Metric.infDist (((2 * d n : ℝ) : 𝕜) • u n) (Y n : Set X) := by
            rw [infDist_submodule_real_smul, hu_dist n, mul_one,
              abs_of_nonneg (by linarith [hd_pos n])]
          _ = Metric.infDist ((w + (d n : 𝕜) • u n) + -(w + ((-d n : ℝ) : 𝕜) • u n))
                (Y n : Set X) := by rw [hdecomp]
          _ ≤ Metric.infDist (w + (d n : 𝕜) • u n) (Y n : Set X) +
                Metric.infDist (-(w + ((-d n : ℝ) : 𝕜) • u n)) (Y n : Set X) :=
            infDist_submodule_add_le _ _ (Y n)
          _ = Metric.infDist (w + (d n : 𝕜) • u n) (Y n : Set X) +
                Metric.infDist (w + ((-d n : ℝ) : 𝕜) • u n) (Y n : Set X) := by
            rw [infDist_submodule_neg]
      have hsign : ∃ σ : ℝ, |σ| = 1 ∧
          d n ≤ Metric.infDist (w + (d n : 𝕜) • ((σ : 𝕜) • u n)) (Y n : Set X) := by
        by_cases hpos_side : d n ≤ Metric.infDist (w + (d n : 𝕜) • u n) (Y n : Set X)
        · exact ⟨1, by norm_num, by simpa using hpos_side⟩
        · refine ⟨-1, by norm_num, ?_⟩
          have hneg_side : d n ≤ Metric.infDist (w + ((-d n : ℝ) : 𝕜) • u n) (Y n : Set X) := by
            linarith
          have heq : w + (d n : 𝕜) • ((-1 : 𝕜) • u n) = w + ((-d n : ℝ) : 𝕜) • u n := by
            push_cast
            module
          simpa [heq] using hneg_side
      rcases hsign with ⟨σ, hσ_abs, hσ_ge⟩
      let f : ℝ → ℝ := fun t ↦ Metric.infDist (w + (t : 𝕜) • ((σ : 𝕜) • u n)) (Y n : Set X)
      have hf_cont : ContinuousOn f (Set.Icc 0 (d n)) :=
        (continuous_infDist_add_smul w ((σ : 𝕜) • u n) (Y n)).continuousOn
      have hdn_mem : d n ∈ Set.Icc (f 0) (f (d n)) := by
        refine ⟨?_, hσ_ge⟩
        simpa [f] using hw_dist_le
      rcases intermediate_value_Icc (hd_pos n).le hf_cont hdn_mem with ⟨t, ⟨ht0, htd⟩, hft⟩
      let a : ℕ → ℝ := Function.update a' n (t * σ)
      refine ⟨a, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hkn : k ≠ n := by omega
        simp [a, hkn, ha'_hi k hk]
      · intro k hk
        have hkn : k ≠ n := by omega
        simp [a, hkn, ha'_lo k (by omega)]
      · intro k
        by_cases hkn : k = n
        · subst hkn
          simp [a, abs_mul, hσ_abs, abs_of_nonneg ht0, htd]
        · simp [a, hkn, ha'_bd k]
      · intro j hnj hjM
        by_cases hjn : j = n
        · subst j
          rw [sum_Icc_insert_left (fun k ↦ (a k : 𝕜) • u k) hjM]
          have hrest : ∑ k ∈ Finset.Icc (n + 1) M, (a k : 𝕜) • u k = w := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkn : k ≠ n := by rw [Finset.mem_Icc] at hk; omega
            simp [a, hkn]
          rw [hrest, add_comm]
          have hterm : (a n : 𝕜) • u n = (t : 𝕜) • ((σ : 𝕜) • u n) := by
            simp only [a, Function.update_self, RCLike.ofReal_mul, mul_smul]
          rw [hterm]
          exact hft
        · have hj1 : n + 1 ≤ j := by omega
          have hrest : ∑ k ∈ Finset.Icc j M, (a k : 𝕜) • u k =
              ∑ k ∈ Finset.Icc j M, (a' k : 𝕜) • u k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkn : k ≠ n := by rw [Finset.mem_Icc] at hk; omega
            simp [a, hkn]
          rw [hrest]
          exact ha'_dist j hj1 hjM
  by_cases hM : n₀ ≤ M
  · rcases hind (M + 1 - n₀) n₀ le_rfl (by omega) with ⟨a, h1, h2, h3, h4⟩
    exact ⟨a, h1, h2, h3, h4⟩
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k ↦ by simpa using (hd_pos k).le, ?_⟩
    intro n hn1 hn2
    omega

private theorem borodin_theorem_one_pos {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {Y : ℕ → Submodule 𝕜 X} {d : ℕ → ℝ} {n₀ : ℕ}
    (hY_mono : Monotone Y)
    (hY_step : ∀ n : ℕ, ∃ v ∈ Y (n + 1), v ∉ closure (Y n : Set X))
    (hd_pos : ∀ n, 0 < d n) (hd_strict : ∀ n < n₀, 0 < d n → d (n + 1) < d n)
    (hbor : SatisfiesBorodinCondition d n₀) :
    ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n := by
  rcases borodin_choose_slack hd_pos hbor with ⟨ε, hε_pos, hsum, hlt⟩
  have hu_ex : ∀ k : ℕ, ∃ u ∈ Y (k + 1),
      Metric.infDist u (Y k : Set X) = 1 ∧ ‖u‖ ≤ 1 + ε k := by
    intro k
    rcases hY_step k with ⟨v, hv_mem, hv_not_cl⟩
    have hr_pos : 0 < Metric.infDist v (Y k : Set X) :=
      (infDist_submodule_pos_iff v (Y k)).mpr hv_not_cl
    let v' : X := (((Metric.infDist v (Y k : Set X))⁻¹ : ℝ) : 𝕜) • v
    have hv'_mem : v' ∈ Y (k + 1) := (Y (k + 1)).smul_mem _ hv_mem
    have hv'_dist : Metric.infDist v' (Y k : Set X) = 1 := by
      dsimp [v']
      rw [infDist_submodule_real_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hv'_lt : Metric.infDist v' (Y k : Set X) < 1 + ε k := by
      rw [hv'_dist]
      linarith [hε_pos k]
    rcases (Metric.infDist_lt_iff ⟨0, (Y k).zero_mem⟩).mp hv'_lt with ⟨y, hy_mem, hy_dist⟩
    refine ⟨v' - y, (Y (k + 1)).sub_mem hv'_mem (hY_mono (Nat.le_succ k) hy_mem), ?_, ?_⟩
    · rw [infDist_submodule_sub_mem v' hy_mem, hv'_dist]
    · rw [← dist_eq_norm]
      exact hy_dist.le
  choose u hu_mem hu_dist hu_norm using hu_ex
  have hblock : ∀ m : ℕ, ∃ a : ℕ → ℝ, (∀ k, n₀ + m < k → a k = 0) ∧
      (∀ k, k < n₀ → a k = 0) ∧ (∀ k, |a k| ≤ d k) ∧
      (∀ n, n₀ ≤ n → n ≤ n₀ + m →
        Metric.infDist (∑ k ∈ Finset.Icc n (n₀ + m), (a k : 𝕜) • u k) (Y n : Set X) = d n) :=
    fun m ↦ borodin_finite_block hd_pos hε_pos hu_dist hu_norm hsum hlt (n₀ + m)
  choose aSeq haSeq_hi haSeq_lo haSeq_bd haSeq_dist using hblock
  let K : Set (ℕ → ℝ) := Set.univ.pi fun k ↦ Set.Icc (-d k) (d k)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have haSeq_mem : ∀ m : ℕ, aSeq m ∈ K := fun m k _ ↦ abs_le.mp (haSeq_bd m k)
  rcases hK_compact.tendsto_subseq haSeq_mem with ⟨a, _, φ, hφ_strict, hφ_tendsto⟩
  have hbound_sum : Summable (fun k : ℕ ↦ (1 + ε (n₀ + k)) * d (n₀ + k)) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ ↦ (1 + ε (n₀ + (j + 1))) * d (n₀ + (j + 1))) =
        fun j : ℕ ↦ (1 + ε (n₀ + 1 + j)) * d (n₀ + 1 + j) := by
      ext j
      have hidx : n₀ + (j + 1) = n₀ + 1 + j := by omega
      rw [hidx]
    rw [heq]
    exact hsum n₀ le_rfl
  let f : ℕ → ℕ → X := fun j k ↦ (aSeq (φ j) (n₀ + k) : 𝕜) • u (n₀ + k)
  let g : ℕ → X := fun k ↦ (a (n₀ + k) : 𝕜) • u (n₀ + k)
  have hf_tendsto : ∀ k : ℕ, Filter.Tendsto (fun j ↦ f j k) Filter.atTop (nhds (g k)) := by
    intro k
    have hcoord : Filter.Tendsto (fun j ↦ aSeq (φ j) (n₀ + k)) Filter.atTop (nhds (a (n₀ + k))) :=
      (tendsto_pi_nhds.mp hφ_tendsto) (n₀ + k)
    exact (RCLike.continuous_ofReal.continuousAt.tendsto.comp hcoord).smul tendsto_const_nhds
  have hf_bound : ∀ k : ℕ, ∀ j : ℕ, ‖f j k‖ ≤ (1 + ε (n₀ + k)) * d (n₀ + k) := by
    intro k j
    dsimp [f]
    rw [norm_smul, RCLike.norm_ofReal, mul_comm (1 + ε (n₀ + k))]
    exact mul_le_mul (haSeq_bd (φ j) (n₀ + k)) (hu_norm (n₀ + k)) (norm_nonneg _)
      (hd_pos (n₀ + k)).le
  let s : X := ∑' k : ℕ, g k
  have hs_tendsto : Filter.Tendsto (fun j ↦ ∑' k : ℕ, f j k) Filter.atTop (nhds s) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hf_tendsto
      (Filter.Eventually.of_forall fun j k ↦ hf_bound k j)
  have htsum_eq_fin : ∀ j : ℕ,
      ∑' k : ℕ, f j k = ∑ k ∈ Finset.Icc n₀ (n₀ + φ j), (aSeq (φ j) k : 𝕜) • u k := by
    intro j
    rw [tsum_eq_sum (s := Finset.range (φ j + 1))]
    · rw [sum_Icc_eq_sum_range_add]
      have hlen : n₀ + φ j + 1 - n₀ = φ j + 1 := by omega
      rw [hlen]
    · intro k hk
      rw [Finset.mem_range] at hk
      dsimp [f]
      rw [haSeq_hi (φ j) (n₀ + k) (by omega), RCLike.ofReal_zero, zero_smul]
  have hs_dist : ∀ n : ℕ, n₀ ≤ n → Metric.infDist s (Y n : Set X) = d n := by
    intro n hn
    have hdist_tendsto :
        Filter.Tendsto (fun j ↦ Metric.infDist (∑' k : ℕ, f j k) (Y n : Set X))
          Filter.atTop (nhds (Metric.infDist s (Y n : Set X))) :=
      (continuous_infDist_submodule (Y n)).continuousAt.tendsto.comp hs_tendsto
    have hev : ∀ᶠ j in Filter.atTop,
        Metric.infDist (∑' k : ℕ, f j k) (Y n : Set X) = d n := by
      filter_upwards [Filter.eventually_ge_atTop (n - n₀)] with j hj
      have hφj : j ≤ φ j := hφ_strict.id_le j
      have hnM : n ≤ n₀ + φ j := by omega
      rw [htsum_eq_fin j, sum_Icc_split (fun k ↦ (aSeq (φ j) k : 𝕜) • u k) hn hnM, add_comm]
      have hpref_mem : ∑ k ∈ Finset.Ico n₀ n, (aSeq (φ j) k : 𝕜) • u k ∈ Y n := by
        refine Submodule.sum_mem (Y n) fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        exact (Y n).smul_mem _ (hY_mono (by omega : k + 1 ≤ n) (hu_mem k))
      rw [infDist_submodule_add_mem _ hpref_mem]
      exact haSeq_dist (φ j) n hn hnM
    have hconst :
        Filter.Tendsto (fun j ↦ Metric.infDist (∑' k : ℕ, f j k) (Y n : Set X))
          Filter.atTop (nhds (d n)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hdist_tendsto hconst
  have hback : ∀ m : ℕ, m ≤ n₀ →
      ∃ x : X, ∀ n : ℕ, n₀ - m ≤ n → Metric.infDist x (Y n : Set X) = d n := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨s, fun n hn ↦ hs_dist n (by omega)⟩
    | succ m ih =>
      intro hm1
      rcases ih (Nat.le_of_succ_le hm1) with ⟨x', hx'⟩
      let k : ℕ := n₀ - (m + 1)
      have hk1 : k + 1 = n₀ - m := by omega
      have hlt_k : Metric.infDist x' (Y (k + 1) : Set X) < d k := by
        rw [hx' (k + 1) (by omega)]
        exact hd_strict k (by omega) (hd_pos k)
      rcases (Metric.infDist_lt_iff ⟨0, (Y (k + 1)).zero_mem⟩).mp hlt_k with ⟨y₀, hy₀_mem, hy₀_dist⟩
      rcases hY_step k with ⟨v, hv_mem, hv_not_cl⟩
      have hle_dk : Metric.infDist (x' - y₀) (Y k : Set X) ≤ d k :=
        (infDist_submodule_le_norm (x' - y₀) (Y k)).trans
          (by simpa [dist_eq_norm] using hy₀_dist.le)
      rcases exists_infDist_add_smul_eq (x' - y₀) hv_not_cl hle_dk with ⟨t, _, ht_dist⟩
      let x : X := (x' - y₀) + (t : 𝕜) • v
      have hdiff_mem : (t : 𝕜) • v - y₀ ∈ Y (k + 1) :=
        (Y (k + 1)).sub_mem ((Y (k + 1)).smul_mem (t : 𝕜) hv_mem) hy₀_mem
      have hx_eq : x = x' + ((t : 𝕜) • v - y₀) := by
        dsimp [x]
        abel
      refine ⟨x, fun n hn ↦ ?_⟩
      by_cases hnk : n = k
      · subst hnk
        exact ht_dist
      · have hn1 : k + 1 ≤ n := by omega
        rw [hx_eq, infDist_submodule_add_mem x' (hY_mono hn1 hdiff_mem)]
        exact hx' n (by omega)
  rcases hback n₀ le_rfl with ⟨x, hx⟩
  exact ⟨x, fun n ↦ hx n (by simp)⟩

/-- Borodin's first lethargy theorem: in a Banach space over `RCLike 𝕜`, if `Y` is a monotone
sequence of subspaces with each `closure (Y n)` strictly contained in `Y (n + 1)` and `d` is an
antitone nonnegative sequence that is strictly decreasing while positive on the prefix `n < n₀`
and satisfies Borodin's fast-decay condition from `n₀`, then there exists `x : X` with
`Metric.infDist x (Y n : Set X) = d n` for all `n`. -/
theorem borodin_theorem_one {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {Y : ℕ → Submodule 𝕜 X} {d : ℕ → ℝ} {n₀ : ℕ} (hY_mono : Monotone Y)
    (hY_step : ∀ n : ℕ, ∃ v ∈ Y (n + 1), v ∉ closure (Y n : Set X))
    (hd_nonneg : ∀ n, 0 ≤ d n) (hd_anti : Antitone d)
    (hd_strict : ∀ n < n₀, 0 < d n → d (n + 1) < d n)
    (hbor : SatisfiesBorodinCondition d n₀) :
    ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n := by
  classical
  by_cases hzero : ∃ m : ℕ, d m = 0
  · let m : ℕ := Nat.find hzero
    have hm_zero : d m = 0 := Nat.find_spec hzero
    have hm_pos : ∀ j < m, 0 < d j := fun j hj ↦
      lt_of_le_of_ne (hd_nonneg j) (Ne.symm (Nat.find_min hzero hj))
    cases hmeq : m with
    | zero =>
      refine ⟨0, fun n ↦ ?_⟩
      rw [Metric.infDist_zero_of_mem (Y n).zero_mem]
      have hdn_le : d n ≤ 0 := by
        have := hd_anti (Nat.zero_le n)
        rw [← hmeq, hm_zero] at this
        exact this
      exact (le_antisymm hdn_le (hd_nonneg n)).symm
    | succ k =>
      let Y' : Fin (k + 1) → Submodule 𝕜 X := fun i ↦ Y i.val
      let d' : Fin (k + 1) → ℝ := fun i ↦ d i.val
      have hY'_mono : Monotone Y' := fun _ _ hij ↦ hY_mono hij
      have hY'_step : ∀ i : Fin k, ∃ v ∈ Y' i.succ, v ∉ closure (Y' i.castSucc : Set X) :=
        fun i ↦ hY_step i.val
      rcases hY_step k with ⟨z, hz_mem, hz_not_cl⟩
      have hd'_strict : StrictAnti d' := by
        intro i j hij
        have hi_lt : i.val < m := by omega
        have hstep : d (i.val + 1) < d i.val := by
          by_cases hin0 : i.val < n₀
          · exact hd_strict i.val hin0 (hm_pos i.val hi_lt)
          · rcases (satisfiesBorodinCondition_iff d n₀).mp hbor with ⟨hsum_d, htail_d⟩
            have hsum_shift : Summable (fun j : ℕ ↦ d (i.val + 1 + j)) := by
              simpa [add_comm] using (summable_nat_add_iff (i.val + 1)).mpr hsum_d
            have hle_tsum : d (i.val + 1) ≤ ∑' j : ℕ, d (i.val + 1 + j) :=
              Summable.le_tsum hsum_shift 0 (fun j _ ↦ hd_nonneg _)
            exact lt_of_le_of_lt hle_tsum (htail_d i.val (by omega) (hm_pos i.val hi_lt))
        exact lt_of_le_of_lt (hd_anti (Nat.succ_le_of_lt hij)) hstep
      have hd'_nonneg : 0 ≤ d' (Fin.last k) := hd_nonneg k
      rcases finite_bernstein_lethargy_strict hY'_mono hY'_step hz_not_cl hd'_strict hd'_nonneg
        with ⟨x, lam, _, _, hx_dist, _, hx_mem⟩
      have hx_in : x ∈ Y (k + 1) := by
        have hx_eq : x = (x - (lam : 𝕜) • z) + (lam : 𝕜) • z := by abel
        rw [hx_eq]
        exact (Y (k + 1)).add_mem (hY_mono (Nat.le_succ k) hx_mem) ((Y (k + 1)).smul_mem _ hz_mem)
      refine ⟨x, fun n ↦ ?_⟩
      by_cases hnk : n ≤ k
      · exact hx_dist ⟨n, Nat.lt_succ_of_le hnk⟩
      · have hkn : k + 1 ≤ n := by omega
        rw [Metric.infDist_zero_of_mem (hY_mono hkn hx_in)]
        have hdn_le : d n ≤ 0 := by
          have := hd_anti hkn
          rw [← hmeq, hm_zero] at this
          exact this
        exact (le_antisymm hdn_le (hd_nonneg n)).symm
  · push Not at hzero
    have hd_pos : ∀ n, 0 < d n := fun n ↦ lt_of_le_of_ne (hd_nonneg n) (Ne.symm (hzero n))
    exact borodin_theorem_one_pos hY_mono hY_step hd_pos hd_strict hbor

/-- For any `ε > 0`, the geometric sequence `n ↦ (2 + ε)⁻¹ ^ n` satisfies Borodin's fast-decay
condition from index `0`. -/
theorem satisfiesBorodinCondition_two_add_eps_inv_pow {ε : ℝ} (hε : 0 < ε) :
    SatisfiesBorodinCondition (fun n : ℕ ↦ (2 + ε)⁻¹ ^ n) 0 := by
  let r : ℝ := (2 + ε)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt_half : r < (2 : ℝ)⁻¹ := by
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hr_lt_one : r < 1 := by linarith
  rw [satisfiesBorodinCondition_iff]
  refine ⟨summable_geometric_of_lt_one hr_pos.le hr_lt_one, fun n _ _ ↦ ?_⟩
  have hshift : (fun k : ℕ ↦ r ^ (n + 1 + k)) = fun k ↦ r ^ (n + 1) * r ^ k := by
    ext k
    rw [pow_add]
  change ∑' k : ℕ, r ^ (n + 1 + k) < r ^ n
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one, pow_succ]
  have h1r_pos : 0 < 1 - r := by linarith
  have hfrac : r * (1 - r)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ h1r_pos, one_mul]
    linarith
  have hmul := mul_lt_mul_of_pos_left hfrac (pow_pos hr_pos n)
  simpa [mul_assoc] using hmul

/-- The geometric sequence `n ↦ 2⁻¹ ^ n` does not satisfy Borodin's fast-decay condition for any
starting index `n₀`. -/
theorem not_satisfiesBorodinCondition_two_inv_pow (n₀ : ℕ) :
    ¬ SatisfiesBorodinCondition (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) n₀ := by
  intro hbor
  rcases satisfiesBorodinCondition_iff _ n₀ |>.mp hbor with ⟨_, hlt⟩
  have h0 : 0 < (2 : ℝ)⁻¹ ^ n₀ := pow_pos (by norm_num) n₀
  have h := hlt n₀ le_rfl h0
  have hshift : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (n₀ + 1 + k)) =
      fun k ↦ (2 : ℝ)⁻¹ ^ (n₀ + 1) * (2 : ℝ)⁻¹ ^ k := by
    ext k
    rw [pow_add]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ] at h
  norm_num at h
  linarith

/-- Necessity of monotonicity of prescribed distances for nested subspaces: if `Y 0 ≤ Y 1` and
`d 0 < d 1`, then no vector can realize distances `d n` to `Y n`. -/
theorem borodin_theorem_one_counterexample_nonmonotone {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {Y : ℕ → Submodule 𝕜 X} {d : ℕ → ℝ}
    (hY : Y 0 ≤ Y 1) (hd : d 0 < d 1) :
    ¬ ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n := by
  rintro ⟨x, hx⟩
  have hle : Metric.infDist x (Y 1 : Set X) ≤ Metric.infDist x (Y 0 : Set X) :=
    infDist_submodule_anti hY x
  rw [hx 1, hx 0] at hle
  linarith

end BorodinTheoremOne

section BorodinTheoremTwo

private theorem borodin_two_finite_block {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {d : ℕ → ℝ} {Y : ℕ → Submodule 𝕜 X} {q e : ℕ → X}
    (hd_anti : Antitone d) (hd_pos : ∀ n, 0 < d n)
    (he_norm : ∀ k, ‖e k‖ = 1) (he_not_cl : ∀ k, e k ∉ closure (Y k : Set X))
    (he_span : ∀ k j, k ≤ j → e j ∈ Submodule.span 𝕜 {x | ∃ i ≥ k, x = q i})
    (hbound : ∀ (k : ℕ) (v : X), v ∈ Submodule.span 𝕜 {x | ∃ j ≥ k, x = q j} →
      ‖v‖ ≤ (d k / d (k + 1)) * Metric.infDist v (Y k : Set X))
    (M : ℕ) :
    ∃ c : ℕ → ℝ, (∀ k, M < k → c k = 0) ∧ (∀ k, 0 ≤ c k ∧ c k ≤ 2 * d k) ∧
      (∀ n, n ≤ M →
        Metric.infDist (∑ k ∈ Finset.Icc n M, (c k : 𝕜) • e k) (Y n : Set X) = d (n + 1) ∧
          ‖∑ k ∈ Finset.Icc n M, (c k : 𝕜) • e k‖ ≤ d n) := by
  have hind : ∀ m : ℕ, ∀ n : ℕ, n + m = M + 1 →
      ∃ c : ℕ → ℝ, (∀ k, M < k → c k = 0) ∧ (∀ k, k < n → c k = 0) ∧
        (∀ k, 0 ≤ c k ∧ c k ≤ 2 * d k) ∧
        (∀ j, n ≤ j → j ≤ M →
          Metric.infDist (∑ k ∈ Finset.Icc j M, (c k : 𝕜) • e k) (Y j : Set X) = d (j + 1) ∧
            ‖∑ k ∈ Finset.Icc j M, (c k : 𝕜) • e k‖ ≤ d j) := by
    intro m
    induction m with
    | zero =>
      intro n hnm
      refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun k ↦ ⟨le_rfl, by linarith [hd_pos k]⟩, ?_⟩
      intro j hnj hjM
      omega
    | succ m ih =>
      intro n hnm
      rcases ih (n + 1) (by omega) with ⟨c', hc'_hi, hc'_lo, hc'_bd, hc'_prop⟩
      let w : X := ∑ k ∈ Finset.Icc (n + 1) M, (c' k : 𝕜) • e k
      have hw_norm : ‖w‖ ≤ d (n + 1) := by
        by_cases hlt : n + 1 ≤ M
        · exact (hc'_prop (n + 1) le_rfl hlt).2
        · have hemp : Finset.Icc (n + 1) M = ∅ := Finset.Icc_eq_empty hlt
          simp [w, hemp, (hd_pos (n + 1)).le]
      have hw_dist : Metric.infDist w (Y n : Set X) ≤ d (n + 1) :=
        (infDist_submodule_le_norm w (Y n)).trans hw_norm
      rcases exists_infDist_add_smul_eq w (he_not_cl n) hw_dist with ⟨t, ht0, ht_dist⟩
      let c : ℕ → ℝ := Function.update c' n t
      have hsn_eq : ∑ k ∈ Finset.Icc n M, (c k : 𝕜) • e k = w + (t : 𝕜) • e n := by
        rw [sum_Icc_insert_left (fun k ↦ (c k : 𝕜) • e k) (by omega)]
        have hrest : ∑ k ∈ Finset.Icc (n + 1) M, (c k : 𝕜) • e k = w := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≠ n := by rw [Finset.mem_Icc] at hk; omega
          simp [c, hkn]
        rw [hrest, add_comm]
        simp [c]
      have hsn_span : w + (t : 𝕜) • e n ∈ Submodule.span 𝕜 {x | ∃ j ≥ n, x = q j} := by
        rw [← hsn_eq]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        exact Submodule.smul_mem _ _ (he_span n k hk.1)
      have hsn_norm : ‖w + (t : 𝕜) • e n‖ ≤ d n := by
        have hb := hbound n (w + (t : 𝕜) • e n) hsn_span
        rw [ht_dist, div_mul_cancel₀ _ (hd_pos (n + 1)).ne'] at hb
        exact hb
      have ht_le : t ≤ 2 * d n := by
        have hteq : t = ‖(w + (t : 𝕜) • e n) - w‖ := by
          rw [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, he_norm n, mul_one,
            abs_of_nonneg ht0]
        have hsub : ‖(w + (t : 𝕜) • e n) - w‖ ≤ ‖w + (t : 𝕜) • e n‖ + ‖w‖ := norm_sub_le _ _
        have hanti : d (n + 1) ≤ d n := hd_anti (Nat.le_succ n)
        linarith
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hkn : k ≠ n := by omega
        simp [c, hkn, hc'_hi k hk]
      · intro k hk
        have hkn : k ≠ n := by omega
        simp [c, hkn, hc'_lo k (by omega)]
      · intro k
        by_cases hkn : k = n
        · subst hkn
          simp [c, ht0, ht_le]
        · simp [c, hkn, hc'_bd k]
      · intro j hnj hjM
        by_cases hjn : j = n
        · subst j
          rw [hsn_eq]
          exact ⟨ht_dist, hsn_norm⟩
        · have hj1 : n + 1 ≤ j := by omega
          have hrest : ∑ k ∈ Finset.Icc j M, (c k : 𝕜) • e k =
              ∑ k ∈ Finset.Icc j M, (c' k : 𝕜) • e k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkn : k ≠ n := by rw [Finset.mem_Icc] at hk; omega
            simp [c, hkn]
          rw [hrest]
          exact hc'_prop j hj1 hjM
  rcases hind (M + 1) 0 (by omega) with ⟨c, h1, _, h3, h4⟩
  exact ⟨c, h1, h3, fun n hn ↦ h4 n (Nat.zero_le n) hn⟩

/-- Borodin's second lethargy theorem: given an antitone positive null sequence `d`, nested
subspaces `Y`, and vectors `q n ∈ Y (n + 1) \ Y n` satisfying the tail norm-to-distance bound
`‖v‖ ≤ (d k / d (k + 1)) * Metric.infDist v (Y k : Set X)` on the span of `{q j | j ≥ k}`,
there exists `x` in the closed linear span of `q` with `Metric.infDist x (Y n : Set X) = d (n + 1)`
for all `n`. -/
theorem borodin_theorem_two {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {d : ℕ → ℝ} {Y : ℕ → Submodule 𝕜 X} {q : ℕ → X}
    (hd_anti : Antitone d) (hd_pos : ∀ n, 0 < d n)
    (hd_tendsto : Filter.Tendsto d Filter.atTop (nhds 0)) (hY_mono : Monotone Y)
    (hq_mem : ∀ n, q n ∈ Y (n + 1)) (hq_not_mem : ∀ n, q n ∉ Y n)
    (hbound : ∀ (k : ℕ) (v : X), v ∈ Submodule.span 𝕜 {x | ∃ j ≥ k, x = q j} →
      ‖v‖ ≤ (d k / d (k + 1)) * Metric.infDist v (Y k : Set X)) :
    ∃ x ∈ (Submodule.span 𝕜 (Set.range q)).topologicalClosure,
      ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d (n + 1) := by
  have hq_ne : ∀ n, q n ≠ 0 := fun n h0 ↦ hq_not_mem n (h0 ▸ (Y n).zero_mem)
  let e : ℕ → X := fun k ↦ ((‖q k‖⁻¹ : ℝ) : 𝕜) • q k
  have he_norm : ∀ k, ‖e k‖ = 1 := by
    intro k
    have hpos : 0 < ‖q k‖ := norm_pos_iff.mpr (hq_ne k)
    dsimp [e]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have he_mem : ∀ k, e k ∈ Y (k + 1) := fun k ↦ (Y (k + 1)).smul_mem _ (hq_mem k)
  have he_span : ∀ k j, k ≤ j → e j ∈ Submodule.span 𝕜 {x | ∃ i ≥ k, x = q i} := by
    intro k j hkj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hkj, rfl⟩)
  have he_not_cl : ∀ k, e k ∉ closure (Y k : Set X) := by
    intro k
    rw [← infDist_submodule_pos_iff]
    have hb := hbound k (e k) (he_span k k le_rfl)
    rw [he_norm k] at hb
    by_contra hle
    push Not at hle
    have hzero : Metric.infDist (e k) (Y k : Set X) = 0 :=
      le_antisymm hle Metric.infDist_nonneg
    rw [hzero, mul_zero] at hb
    linarith
  have hblock : ∀ M : ℕ, ∃ c : ℕ → ℝ, (∀ k, M < k → c k = 0) ∧
      (∀ k, 0 ≤ c k ∧ c k ≤ 2 * d k) ∧
      (∀ n, n ≤ M →
        Metric.infDist (∑ k ∈ Finset.Icc n M, (c k : 𝕜) • e k) (Y n : Set X) = d (n + 1) ∧
          ‖∑ k ∈ Finset.Icc n M, (c k : 𝕜) • e k‖ ≤ d n) :=
    fun M ↦ borodin_two_finite_block hd_anti hd_pos he_norm he_not_cl he_span hbound M
  choose cSeq hcSeq_hi hcSeq_bd hcSeq_prop using hblock
  let K : Set (ℕ → ℝ) := Set.univ.pi fun k ↦ Set.Icc 0 (2 * d k)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcSeq_mem : ∀ M : ℕ, cSeq M ∈ K := fun M k _ ↦ hcSeq_bd M k
  rcases hK_compact.tendsto_subseq hcSeq_mem with ⟨cLim, _, φ, hφ_strict, hφ_tendsto⟩
  let xSeq : ℕ → X := fun j ↦ ∑ k ∈ Finset.Icc 0 (φ j), (cSeq (φ j) k : 𝕜) • e k
  have hxSeq_cauchy : CauchySeq xSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hd_ev : ∀ᶠ N in Filter.atTop, d N < ε / 3 := by
      rcases (Metric.tendsto_atTop.mp hd_tendsto) (ε / 3) (by linarith) with ⟨N₀, hN₀⟩
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hdist := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_pos (hd_pos N)] at hdist
      exact hdist
    rcases hd_ev.exists with ⟨N, hN_lt⟩
    let pSeq : ℕ → X := fun j ↦ ∑ k ∈ Finset.range N, (cSeq (φ j) k : 𝕜) • e k
    have hp_tendsto :
        Filter.Tendsto pSeq Filter.atTop
          (nhds (∑ k ∈ Finset.range N, (cLim k : 𝕜) • e k)) := by
      have hrange : ∀ n : ℕ,
          Filter.Tendsto (fun j ↦ ∑ k ∈ Finset.range n, (cSeq (φ j) k : 𝕜) • e k)
            Filter.atTop (nhds (∑ k ∈ Finset.range n, (cLim k : 𝕜) • e k)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [Finset.sum_range_succ]
          have hcoord : Filter.Tendsto (fun j ↦ cSeq (φ j) n) Filter.atTop (nhds (cLim n)) :=
            (tendsto_pi_nhds.mp hφ_tendsto) n
          exact ih.add ((RCLike.continuous_ofReal.continuousAt.tendsto.comp hcoord).smul
            tendsto_const_nhds)
      exact hrange N
    rcases Metric.cauchySeq_iff.mp hp_tendsto.cauchySeq (ε / 3) (by linarith) with ⟨J₁, hJ₁⟩
    refine ⟨max J₁ N, fun j hj l hl ↦ ?_⟩
    have hjJ₁ : J₁ ≤ j := le_trans (le_max_left _ _) hj
    have hlJ₁ : J₁ ≤ l := le_trans (le_max_left _ _) hl
    have hjN : N ≤ φ j := le_trans (le_trans (le_max_right _ _) hj) (hφ_strict.id_le j)
    have hlN : N ≤ φ l := le_trans (le_trans (le_max_right _ _) hl) (hφ_strict.id_le l)
    have hsplit_fn : ∀ r : ℕ, N ≤ φ r →
        xSeq r = pSeq r + ∑ k ∈ Finset.Icc N (φ r), (cSeq (φ r) k : 𝕜) • e k := by
      intro r hrN
      dsimp [xSeq, pSeq]
      rw [sum_Icc_split (fun k ↦ (cSeq (φ r) k : 𝕜) • e k) (Nat.zero_le N) hrN,
        Nat.Ico_zero_eq_range]
    have htail_j : ‖∑ k ∈ Finset.Icc N (φ j), (cSeq (φ j) k : 𝕜) • e k‖ ≤ d N :=
      (hcSeq_prop (φ j) N hjN).2
    have htail_l : ‖∑ k ∈ Finset.Icc N (φ l), (cSeq (φ l) k : 𝕜) • e k‖ ≤ d N :=
      (hcSeq_prop (φ l) N hlN).2
    have hp_dist : ‖pSeq j - pSeq l‖ < ε / 3 := by
      simpa [dist_eq_norm] using hJ₁ j hjJ₁ l hlJ₁
    rw [dist_eq_norm, hsplit_fn j hjN, hsplit_fn l hlN]
    let t_j : X := ∑ k ∈ Finset.Icc N (φ j), (cSeq (φ j) k : 𝕜) • e k
    let t_l : X := ∑ k ∈ Finset.Icc N (φ l), (cSeq (φ l) k : 𝕜) • e k
    have hrew : (pSeq j + t_j) - (pSeq l + t_l) = (pSeq j - pSeq l) + (t_j - t_l) := by abel
    have h1 : ‖(pSeq j - pSeq l) + (t_j - t_l)‖ ≤ ‖pSeq j - pSeq l‖ + ‖t_j - t_l‖ :=
      norm_add_le _ _
    have h2 : ‖t_j - t_l‖ ≤ ‖t_j‖ + ‖t_l‖ := norm_sub_le _ _
    change ‖(pSeq j + t_j) - (pSeq l + t_l)‖ < ε
    rw [hrew]
    linarith
  rcases cauchySeq_tendsto_of_complete hxSeq_cauchy with ⟨x, hx_tendsto⟩
  have hx_mem : x ∈ (Submodule.span 𝕜 (Set.range q)).topologicalClosure := by
    have hcl : x ∈ closure ((Submodule.span 𝕜 (Set.range q) : Submodule 𝕜 X) : Set X) := by
      refine mem_closure_of_tendsto hx_tendsto (Filter.Eventually.of_forall fun j ↦ ?_)
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hcl
  refine ⟨x, hx_mem, fun n ↦ ?_⟩
  have hdist_tendsto :
      Filter.Tendsto (fun j ↦ Metric.infDist (xSeq j) (Y n : Set X))
        Filter.atTop (nhds (Metric.infDist x (Y n : Set X))) :=
    (continuous_infDist_submodule (Y n)).continuousAt.tendsto.comp hx_tendsto
  have hev : ∀ᶠ j in Filter.atTop,
      Metric.infDist (xSeq j) (Y n : Set X) = d (n + 1) := by
    filter_upwards [Filter.eventually_ge_atTop n] with j hj
    have hnM : n ≤ φ j := le_trans hj (hφ_strict.id_le j)
    dsimp [xSeq]
    rw [sum_Icc_split (fun k ↦ (cSeq (φ j) k : 𝕜) • e k) (Nat.zero_le n) hnM,
      Nat.Ico_zero_eq_range, add_comm]
    have hpref : ∑ k ∈ Finset.range n, (cSeq (φ j) k : 𝕜) • e k ∈ Y n := by
      refine Submodule.sum_mem (Y n) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact (Y n).smul_mem _ (hY_mono (Nat.succ_le_of_lt hk) (he_mem k))
    rw [infDist_submodule_add_mem _ hpref]
    exact (hcSeq_prop (φ j) n hnM).1
  have hconst :
      Filter.Tendsto (fun j ↦ Metric.infDist (xSeq j) (Y n : Set X))
        Filter.atTop (nhds (d (n + 1))) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hdist_tendsto hconst

end BorodinTheoremTwo

end Papers.arxiv_2509_16344
