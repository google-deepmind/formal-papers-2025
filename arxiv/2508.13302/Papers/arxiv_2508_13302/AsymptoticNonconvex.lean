module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chee-Khian Sim, "A First Order Algorithm on
   an Optimization Problem with Improved Convergence when Problem is Convex", arXiv:2508.13302,
   https://arxiv.org/abs/2508.13302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13302.Convergence

import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Convergence Rates of Algorithm mFISTA for Convergent Nonconvex Trajectories

Formalizes Subsection 4.1 Theorem 4.5 (line 855: asymptotic `o(n^{-1/2})` and `o(\epsilon^{-2})`
rates when `\{y_k\}` converges in the general nonconvex setting) from Chee-Khian Sim, *A First Order
Algorithm on an Optimization Problem with Improved Convergence when Problem is Convex*
(`arXiv:2508.13302`, Section 4).

## Main declarations

* `Papers.arxiv_2508_13302.tendsto_x_of_tendsto_y`: convergence `x k → yStarStar` of the
  extrapolated iterates whenever `y k → yStarStar`.
* `Papers.arxiv_2508_13302.tendsto_compositeObj_of_tendsto_y`: continuity of the composite
  objective `F(y k) → F(yStarStar)` along a convergent trajectory `y k → yStarStar`.
* `Papers.arxiv_2508_13302.nonconvex_convergent_asymptotic_grad_norm_rate`: Theorem 4.5
  asymptotic `o(n^{-1/2})` gradient-norm rate `n^{1/2} * min_{1 ≤ k ≤ n} ‖v k‖ → 0`.
* `Papers.arxiv_2508_13302.nonconvex_convergent_asymptotic_iteration_complexity`: Theorem 4.5
  finite attainment and asymptotic `o(\epsilon^{-2})` iteration complexity
  `\epsilon^2 * firstApproxIter f h \epsilon y v → 0` as `\epsilon → 0^+`.

## Source correspondence

Read against `NonconvexFISTA_Ver6.tex`:

* Theorem 4.5 (line 855), Eq. (34) (line 866): `tendsto_x_of_tendsto_y`,
  `tendsto_compositeObj_of_tendsto_y`, `nonconvex_convergent_asymptotic_grad_norm_rate`,
  `nonconvex_convergent_asymptotic_iteration_complexity`.

## Formalization notes

In `NonconvexFISTA_Ver6.tex` (proof of Theorem 4.5, Equation (34) at line 869), the momentum
weights are printed as `a_{n-1}^2` and `a_{2n-1}^2` instead of the linear weights `a_{n-1}` and
`a_{2n-1}` from Lemma 4.1 (line 640). The proof here telescopes Lemma 4.1 with the linear weights;
see `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_13302

section ComplexityHelpers

private lemma firstApproxIter_le_of_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hvk : ‖v k‖ ≤ ε) :
    firstApproxIter f h ε y v ≤ k := by
  refine Nat.sInf_le ⟨hk, ?_⟩
  rw [isApproxSolution_iff]
  exact ⟨hs.y_mem_dom hy₀ k, hs.v_sub_grad_mem_subdifferential hp hy₀ hk, hvk⟩

private lemma exists_min_norm_v_Icc {H : Type*} [NormedAddCommGroup H]
    (v : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k0 ∈ Finset.Icc 1 n,
      ‖v k0‖ = sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) := by
  have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)).Nonempty :=
    ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩, rfl⟩
  have hbdd : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
    ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image (Finset.Icc 1 n)
    (fun k ↦ ‖v k‖) (Finset.nonempty_Icc.2 hn)
  refine ⟨k0, hk0_mem, le_antisymm ?_ (csInf_le hbdd ⟨k0, hk0_mem, rfl⟩)⟩
  refine le_csInf hset_ne ?_
  rintro _ ⟨k, hk, rfl⟩
  exact hk0_min k hk

private lemma sum_Icc_sub_succ_eq (g : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc (m + 1) (2 * m), (g (k - 1) - g k) = g m - g (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self 2, Finset.sum_singleton]
  | succ r hr ih =>
    have h2r2 : Finset.Icc (r + 1) (2 * r + 2) =
        insert (2 * r + 2) (insert (2 * r + 1) (Finset.Icc (r + 1) (2 * r))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2r2' : Finset.Icc (r + 1) (2 * r + 2) =
        insert (r + 1) (Finset.Icc (r + 1 + 1) (2 * r + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs1 := Finset.sum_insert (f := fun k ↦ g (k - 1) - g k)
      (by simp : (2 * r + 2) ∉ insert (2 * r + 1) (Finset.Icc (r + 1) (2 * r)))
    have hs2 := Finset.sum_insert (f := fun k ↦ g (k - 1) - g k)
      (by simp : (2 * r + 1) ∉ Finset.Icc (r + 1) (2 * r))
    have hs3 := Finset.sum_insert (f := fun k ↦ g (k - 1) - g k)
      (by simp : (r + 1) ∉ Finset.Icc (r + 1 + 1) (2 * r + 2))
    rw [← h2r2] at hs1; rw [hs2] at hs1; rw [← h2r2'] at hs3
    have h2eq : 2 * (r + 1) = 2 * r + 2 := by omega
    have hn1 : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have hn3 : 2 * r + 1 - 1 = 2 * r := by omega
    have hn4 : r + 1 - 1 = r := by omega
    rw [hn1, hn3] at hs1; rw [hn4] at hs3; rw [h2eq]; linarith [ih]

private lemma nesterovWeight_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.nesterovWeight (k - 1) ≤ (k : ℝ) := by
  have h1 := nesterovWeight_le_one_add (k - 1)
  have hcast : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
  linarith

private lemma quarter_le_nesterovWeight_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / 4 ≤ TauCeti.nesterovWeight (k - 1) := by
  have h := nesterovWeight_ge_quarter_add_one (k - 1)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
  linarith

private lemma tendsto_y_sub_one {α : Type*} [TopologicalSpace α] {y : ℕ → α} {yStarStar : α}
    (hy_lim : Tendsto y atTop (𝓝 yStarStar)) :
    Tendsto (fun k : ℕ ↦ y (k - 1)) atTop (𝓝 yStarStar) := by
  rw [← tendsto_add_atTop_iff_nat 1]; simpa using hy_lim

private lemma little_o_rpow_complexity_of_min_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {p q : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q) (hpq : p * q = 1)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p *
      sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ))) atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ε ^ q * (firstApproxIter f h ε y v : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  have hη2p : 0 < (η / 2) ^ p := Real.rpow_pos_of_pos hη2 p
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hrate) ((η / 2) ^ p) hη2p
  set N := max 2 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  set δ := min ((η / 2) ^ p) (((η / 2) / (N : ℝ)) ^ p)
  refine ⟨δ, lt_min hη2p (Real.rpow_pos_of_pos (by positivity) p), fun ε hε_mem hε_dist ↦ ?_⟩
  have hε : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_dist
  have hε_lt1 : ε < (η / 2) ^ p := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hε_lt2 : ε < ((η / 2) / (N : ℝ)) ^ p := lt_of_lt_of_le hε_dist (min_le_right _ _)
  set M_real := (η / 2) * ε ^ (-q)
  have hM_pos : 0 < M_real := mul_pos hη2 (Real.rpow_pos_of_pos hε (-q))
  have hN_lt_M : (N : ℝ) < M_real := by
    have h1 : ε ^ q < (((η / 2) / (N : ℝ)) ^ p) ^ q := Real.rpow_lt_rpow hε.le hε_lt2 hq_pos
    rw [← Real.rpow_mul (by positivity), hpq, Real.rpow_one] at h1
    have h2 : (N : ℝ) < (η / 2) / ε ^ q := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hε q)]
      have h1' := (lt_div_iff₀ hN_pos).1 h1; linarith
    simpa [M_real, div_eq_mul_inv, Real.rpow_neg hε.le] using h2
  set n := ⌈M_real⌉₊
  have hM_le_n : M_real ≤ (n : ℝ) := Nat.le_ceil M_real
  have hn_lt_M1 : (n : ℝ) < M_real + 1 := Nat.ceil_lt_add_one hM_pos.le
  have hN_le_n : N ≤ n := by rw [← @Nat.cast_le ℝ]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hspec := hN₀ n ((le_max_right 2 N₀).trans hN_le_n)
  rw [Real.dist_eq, sub_zero] at hspec
  obtain ⟨k0, hk0_mem, hvk0_eq⟩ := exists_min_norm_v_Icc v (by omega : 1 ≤ n)
  rw [← hvk0_eq, abs_of_nonneg (by positivity)] at hspec
  have hvk0_le_eps : ‖v k0‖ ≤ ε := by
    have h1 : ‖v k0‖ ≤ ((η / 2) / (n : ℝ)) ^ p := by
      rw [Real.div_rpow hη2.le hn_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos p)]
      nlinarith [hspec.le]
    have h2 : (η / 2) / (n : ℝ) ≤ ε ^ q := by
      rw [div_le_iff₀ hn_pos]
      have hM_eq : M_real * ε ^ q = η / 2 := by
        dsimp [M_real]; rw [mul_assoc, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one]
      nlinarith [Real.rpow_pos_of_pos hε q]
    have h3 : ((η / 2) / (n : ℝ)) ^ p ≤ (ε ^ q) ^ p :=
      Real.rpow_le_rpow (by positivity) h2 hp_pos.le
    rw [← Real.rpow_mul hε.le, mul_comm q p, hpq, Real.rpow_one] at h3
    exact h1.trans h3
  have hfirst : (firstApproxIter f h ε y v : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.2
      ((firstApproxIter_le_of_exists hs hp hy₀ (Finset.mem_Icc.1 hk0_mem).1 hvk0_le_eps).trans
        (Finset.mem_Icc.1 hk0_mem).2)
  have heps_q_lt : ε ^ q < η / 2 := by
    have h1 : ε ^ q < ((η / 2) ^ p) ^ q := Real.rpow_lt_rpow hε.le hε_lt1 hq_pos
    rwa [← Real.rpow_mul hη2.le, hpq, Real.rpow_one] at h1
  have hprod_lt : ε ^ q * (firstApproxIter f h ε y v : ℝ) < η := by
    have h1 : ε ^ q * (firstApproxIter f h ε y v : ℝ) ≤ ε ^ q * (M_real + 1) :=
      mul_le_mul_of_nonneg_left (hfirst.trans hn_lt_M1.le) (Real.rpow_pos_of_pos hε q).le
    have h2 : ε ^ q * M_real = η / 2 := by
      dsimp [M_real]; rw [mul_left_comm, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero,
        mul_one]
    rw [mul_add, mul_one, h2] at h1; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hprod_lt

end ComplexityHelpers

section AsymptoticNonconvexRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mem_dom_of_tendsto_y {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStarStar : H} (hy_lim : Tendsto y atTop (𝓝 yStarStar)) :
    h yStarStar ≠ ⊤ := by
  refine hp.isClosed_dom.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ ?_)
  cases k with
  | zero => simpa [hs.1] using hy₀
  | succ j => exact hs.y_mem_dom hy₀ (j + 1)

private lemma tendsto_block_avg_zero {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc (m + 1) (2 * m), g k) / (m : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hg (ε / 2) (by positivity)
  refine ⟨max 1 M₀, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 ((le_max_left _ _).trans hm)
  have hsum_le : ∑ k ∈ Finset.Icc (m + 1) (2 * m), g k ≤ (m : ℝ) * (ε / 2) := by
    have hle : ∑ k ∈ Finset.Icc (m + 1) (2 * m), g k ≤
        ∑ _k ∈ Finset.Icc (m + 1) (2 * m), (ε / 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkM : M₀ ≤ k := by
        have := (Finset.mem_Icc.1 hk).1; have := (le_max_right _ _).trans hm; omega
      have hsp := hM₀ k hkM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 k)] at hsp; exact hsp.le
    rwa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show 2 * m + 1 - (m + 1) = m by omega] at hle
  have hdiv_nonneg : 0 ≤ (∑ k ∈ Finset.Icc (m + 1) (2 * m), g k) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hg0 k) hm_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg, div_lt_iff₀ hm_pos]
  nlinarith

/-- Convergence of the extrapolated sequence `x k → yStarStar` whenever `y k → yStarStar`. -/
theorem tendsto_x_of_tendsto_y {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStarStar : H} (hy_lim : Tendsto y atTop (𝓝 yStarStar)) :
    Tendsto x atTop (𝓝 yStarStar) := by
  have hyStarStar_dom := mem_dom_of_tendsto_y hs hp hy₀ hy_lim
  have hdiff_zero : Tendsto (fun k : ℕ ↦ y k - y (k - 1)) atTop (𝓝 0) := by
    simpa using hy_lim.sub (tendsto_y_sub_one hy_lim)
  have hscaled_zero : Tendsto (fun k : ℕ ↦
      ((TauCeti.nesterovWeight (k - 1) - 1) / TauCeti.nesterovWeight k) •
        (y k - y (k - 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.1 hdiff_zero) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hcoeff_nonneg : 0 ≤ (TauCeti.nesterovWeight (k - 1) - 1) / TauCeti.nesterovWeight k :=
      div_nonneg (sub_nonneg.2 (TauCeti.one_le_nesterovWeight (k - 1)))
        (TauCeti.nesterovWeight_pos k).le
    have hcoeff_le_one : (TauCeti.nesterovWeight (k - 1) - 1) / TauCeti.nesterovWeight k ≤ 1 := by
      rw [div_le_one (TauCeti.nesterovWeight_pos k)]
      linarith [(TauCeti.nesterovWeight_strictMono.monotone (by omega : k - 1 ≤ k))]
    rw [norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) hcoeff_le_one
  have harg_lim : Tendsto (fun k : ℕ ↦
      y k + ((TauCeti.nesterovWeight (k - 1) - 1) / TauCeti.nesterovWeight k) •
        (y k - y (k - 1))) atTop (𝓝 yStarStar) := by
    simpa using hy_lim.add hscaled_zero
  have hproj_lim : Tendsto (fun k : ℕ ↦
      Optimization.metricProj Ω (y k +
        ((TauCeti.nesterovWeight (k - 1) - 1) / TauCeti.nesterovWeight k) •
          (y k - y (k - 1)))) atTop (𝓝 (Optimization.metricProj Ω yStarStar)) :=
    ((Optimization.lipschitzWith_one_metricProj (Ω := Ω)).continuous.tendsto yStarStar).comp
      harg_lim
  rw [Optimization.metricProj_eq_self (hp.dom_subset hyStarStar_dom)] at hproj_lim
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hproj_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (hs.2.2.2.2.2.1 k hk).symm

/-- Objective value continuity along a convergent trajectory `y k → yStarStar`. -/
theorem tendsto_compositeObj_of_tendsto_y {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStarStar : H} (hy_lim : Tendsto y atTop (𝓝 yStarStar)) :
    Tendsto (fun k : ℕ ↦ TauCeti.compositeObj f h (y k)) atTop
      (𝓝 (TauCeti.compositeObj f h yStarStar)) := by
  have hyStarStar_dom := mem_dom_of_tendsto_y hs hp hy₀ hy_lim
  have hx_lim := tendsto_x_of_tendsto_y hs hp hy₀ hy_lim
  have hy_prev := tendsto_y_sub_one hy_lim
  have hh_lim : Tendsto (fun k : ℕ ↦ (h (y k)).toReal) atTop (𝓝 (h yStarStar).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlow_ev : ∀ᶠ k : ℕ in atTop, (h yStarStar).toReal - ε < (h (y k)).toReal := by
      have hlt : (((h yStarStar).toReal - ε : ℝ) : EReal) < h yStarStar := by
        conv_rhs => rw [← EReal.coe_toReal hyStarStar_dom (hp.isProper.ne_bot yStarStar)]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have hopen := hp.lowerSemicontinuous yStarStar (((h yStarStar).toReal - ε : ℝ) : EReal) hlt
      filter_upwards [hy_lim.eventually hopen] with k hk
      have hyk_dom : h (y k) ≠ ⊤ := by
        cases k with | zero => simpa [hs.1] using hy₀ | succ j => exact hs.y_mem_dom hy₀ (j + 1)
      change (((h yStarStar).toReal - ε : ℝ) : EReal) < h (y k) at hk
      conv_rhs at hk => rw [← EReal.coe_toReal hyk_dom (hp.isProper.ne_bot (y k))]
      exact EReal.coe_lt_coe_iff.1 hk
    have hup_bound : ∀ k : ℕ, 1 ≤ k →
        (h (y k)).toReal - (h yStarStar).toReal ≤
          (‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖ + L * ‖x k - y (k - 1)‖) *
            ‖yStarStar - y k‖ +
          2 * L * ‖yStarStar - x k‖ ^ 2 := by
      intro k hk
      have hstep := (hs.2.2.2.1 k hk).2 yStarStar hyStarStar_dom
      simp only [perturbedQuadLinearization_def, perturbedQuadGrad_def] at hstep
      have hdiff_inner : ⟪gradient f (x k) + Lseq k • (x k - y (k - 1)), yStarStar - x k⟫ -
          ⟪gradient f (x k) + Lseq k • (x k - y (k - 1)), y k - x k⟫ =
          ⟪gradient f (x k) + Lseq k • (x k - y (k - 1)), yStarStar - y k⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      have hgrad_norm : ‖gradient f (x k) + Lseq k • (x k - y (k - 1))‖ ≤
          ‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖ + L * ‖x k - y (k - 1)‖ := by
        calc ‖gradient f (x k) + Lseq k • (x k - y (k - 1))‖
            ≤ ‖gradient f (x k)‖ + ‖Lseq k • (x k - y (k - 1))‖ := norm_add_le _ _
          _ ≤ (‖gradient f yStarStar‖ + ‖gradient f (x k) - gradient f yStarStar‖) +
                Lseq k * ‖x k - y (k - 1)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hs.Lseq_nonneg hk)]
              gcongr; exact norm_le_insert' _ _
          _ ≤ (‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖) + L * ‖x k - y (k - 1)‖ := by
              have hL := hp.lip_nonneg
              have h1 : ‖gradient f (x k) - gradient f yStarStar‖ ≤ L * ‖x k - yStarStar‖ :=
                hp.norm_gradient_sub_le (hs.x_mem hp hy₀ hk) (hp.dom_subset hyStarStar_dom)
              have h2 : Lseq k * ‖x k - y (k - 1)‖ ≤ L * ‖x k - y (k - 1)‖ :=
                mul_le_mul_of_nonneg_right (hs.Lseq_le hp hy₀ hk) (norm_nonneg _)
              linarith
          _ = ‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖ + L * ‖x k - y (k - 1)‖ := by ring
      have hcs : ⟪gradient f (x k) + Lseq k • (x k - y (k - 1)), yStarStar - y k⟫ ≤
          (‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖ + L * ‖x k - y (k - 1)‖) *
            ‖yStarStar - y k‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_norm (norm_nonneg _))
      have hL := hp.lip_nonneg
      have hnonneg : 0 ≤ 2 * L * ‖y k - x k‖ ^ 2 := by positivity
      linarith
    have hupper_tendsto : Tendsto (fun k : ℕ ↦
        (‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖ + L * ‖x k - y (k - 1)‖) *
          ‖yStarStar - y k‖ + 2 * L * ‖yStarStar - x k‖ ^ 2) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ yStarStar) atTop (𝓝 yStarStar) := tendsto_const_nhds
      have hx_norm : Tendsto (fun k : ℕ ↦ ‖x k - yStarStar‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hx_lim.sub hc)
      have hy_norm : Tendsto (fun k : ℕ ↦ ‖yStarStar - y k‖) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ ‖y k - yStarStar‖) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hy_lim.sub hc)
        simpa [norm_sub_rev] using h0
      have hx_prev : Tendsto (fun k : ℕ ↦ ‖x k - y (k - 1)‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hx_lim.sub hy_prev)
      have hys_x : Tendsto (fun k : ℕ ↦ ‖yStarStar - x k‖) atTop (𝓝 0) := by
        simpa [norm_sub_rev] using hx_norm
      have h1 : Tendsto (fun k : ℕ ↦
          ‖gradient f yStarStar‖ + L * ‖x k - yStarStar‖ + L * ‖x k - y (k - 1)‖)
          atTop (𝓝 ‖gradient f yStarStar‖) := by
        simpa using ((tendsto_const_nhds (x := ‖gradient f yStarStar‖)).add
          (hx_norm.const_mul L)).add (hx_prev.const_mul L)
      have h2 := h1.mul hy_norm
      rw [mul_zero] at h2
      simpa using h2.add ((hys_x.pow 2).const_mul (2 * L))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hlow_ev
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.1 hupper_tendsto) ε hε
    refine ⟨max 1 (max K₁ K₂), fun k hk ↦ ?_⟩
    have hlow := hK₁ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
    have hup := hup_bound k ((le_max_left _ _).trans hk)
    have hsp := hK₂ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hL := hp.lip_nonneg; positivity)] at hsp
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hf_lim : Tendsto (fun k : ℕ ↦ f (y k)) atTop (𝓝 (f yStarStar)) :=
    (hp.differentiableAt (hp.dom_subset hyStarStar_dom)).continuousAt.tendsto.comp hy_lim
  simpa [TauCeti.compositeObj_def] using hf_lim.add hh_lim

private lemma nonconvex_convergent_block_bound {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStarStar : H} (hyStarStar_dom : h yStarStar ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ_eq : δ =
      |TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar| +
      |TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar| +
      ‖y m - y (m - 1)‖ ^ 2 +
      ‖y (m - 1) - yStarStar‖ ^ 2 +
      (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖yStarStar - x k‖ ^ 2) / (m : ℝ) +
      (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖y (k - 1) - yStarStar‖ ^ 2) / (m : ℝ)) :
    ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) ≤
      68 * Real.sqrt (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) := by
  have hL := hp.lip_nonneg
  have hm_curv := lowerCurvatureModulus_nonneg f Ω
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hsum : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
      (TauCeti.nesterovWeight (k - 1) ^ 2 *
        (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStarStar) -
      TauCeti.nesterovWeight (k - 2) ^ 2 *
        (TauCeti.compositeObj f h (y (k - 1)) - TauCeti.compositeObj f h yStarStar) +
      (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2) ≤
      ∑ k ∈ Finset.Icc (m + 1) (2 * m),
      (2 * L * (‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) +
          y (k - 2) - yStarStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStarStar‖ ^ 2) +
      ((lowerCurvatureModulus f Ω - Lseq k) / 2) * TauCeti.nesterovWeight (k - 1) *
        ‖yStarStar - x k‖ ^ 2 +
      (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStarStar‖ ^ 2) :=
    Finset.sum_le_sum fun k hk ↦
      key_inequality hs hp hy₀ (by have := (Finset.mem_Icc.1 hk).1; omega) hyStarStar_dom
  have htel_general : ∀ g : ℕ → ℝ,
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), (g (k - 1) - g (k - 2)) =
        g (2 * m - 1) - g (m - 1) := by
    intro g
    have h := sum_Icc_sub_succ_eq (fun j ↦ g (j - 1)) hm
    have hcongr : ∀ k ∈ Finset.Icc (m + 1) (2 * m),
        g (k - 1) - g (k - 2) = -(g (k - 1 - 1) - g (k - 1)) := by
      intro k hk; have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      rw [show k - 1 - 1 = k - 2 by omega]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib, h]; ring
  simp only [Finset.sum_add_distrib] at hsum
  have hrew1 : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
      (TauCeti.nesterovWeight (k - 1) ^ 2 *
        (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStarStar) -
      TauCeti.nesterovWeight (k - 2) ^ 2 *
        (TauCeti.compositeObj f h (y (k - 1)) - TauCeti.compositeObj f h yStarStar)) =
      TauCeti.nesterovWeight (2 * m - 1) ^ 2 *
        (TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar) -
      TauCeti.nesterovWeight (m - 1) ^ 2 *
        (TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar) := by
    let g : ℕ → ℝ := fun j ↦ TauCeti.nesterovWeight j ^ 2 *
      (TauCeti.compositeObj f h (y (j + 1)) - TauCeti.compositeObj f h yStarStar)
    have hcongr : ∀ k ∈ Finset.Icc (m + 1) (2 * m),
        TauCeti.nesterovWeight (k - 1) ^ 2 *
          (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStarStar) -
        TauCeti.nesterovWeight (k - 2) ^ 2 *
          (TauCeti.compositeObj f h (y (k - 1)) - TauCeti.compositeObj f h yStarStar) =
        g (k - 1) - g (k - 2) := by
      intro k hk; have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      dsimp [g]; rw [show k - 1 + 1 = k by omega, show k - 2 + 1 = k - 1 by omega]
    rw [Finset.sum_congr rfl hcongr, htel_general g]
    dsimp [g]; rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega]
  have hrew2 : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
      2 * L * (‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) +
          y (k - 2) - yStarStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) +
          y (k - 1) - yStarStar‖ ^ 2) =
      2 * L * (‖TauCeti.nesterovWeight (m - 1) • (y m - y (m - 1)) +
          y (m - 1) - yStarStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (2 * m - 1) • (y (2 * m) - y (2 * m - 1)) +
          y (2 * m - 1) - yStarStar‖ ^ 2) := by
    let g : ℕ → ℝ := fun j ↦ -‖TauCeti.nesterovWeight j • (y (j + 1) - y j) + y j - yStarStar‖ ^ 2
    rw [← Finset.mul_sum]; congr 1
    have hcongr : ∀ k ∈ Finset.Icc (m + 1) (2 * m),
        ‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) + y (k - 2) - yStarStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStarStar‖ ^ 2 =
        g (k - 1) - g (k - 2) := by
      intro k hk; have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      dsimp [g]; rw [show k - 1 + 1 = k by omega, show k - 2 + 1 = k - 1 by omega]; ring
    rw [Finset.sum_congr rfl hcongr, htel_general g]
    dsimp [g]; rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega]; ring
  rw [hrew1, hrew2] at hsum
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image (Finset.Icc (m + 1) (2 * m))
    (fun k ↦ 36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2)
    ⟨m + 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hk0_ge : m + 1 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
  have hk0_le : k0 ≤ 2 * m := (Finset.mem_Icc.1 hk0_mem).2
  obtain ⟨m0, hm0_eq⟩ : ∃ m0,
      36 * L * ‖x k0 - y k0‖ ^ 2 + Lseq k0 * ‖y k0 - y (k0 - 1)‖ ^ 2 = m0 := ⟨_, rfl⟩
  rw [hm0_eq] at hk0_min
  have hv_sq : ‖v k0‖ ^ 2 ≤ 2 * L * m0 := by
    have hv1 := hs.norm_v_sq_le hp hy₀ (by omega : 1 ≤ k0); rwa [hm0_eq] at hv1
  have hm0_nonneg : 0 ≤ m0 := by
    rw [← hm0_eq]; have := hs.Lseq_nonneg (by omega : 1 ≤ k0); positivity
  have ha_m : TauCeti.nesterovWeight (m - 1) ≤ (m : ℝ) := nesterovWeight_sub_one_le hm
  have ha_2m : TauCeti.nesterovWeight (2 * m - 1) ≤ 2 * (m : ℝ) := by
    simpa [Nat.cast_mul] using nesterovWeight_sub_one_le (by omega : 1 ≤ 2 * m)
  have ha_le_2m : ∀ k ∈ Finset.Icc (m + 1) (2 * m), TauCeti.nesterovWeight (k - 1) ≤ 2 * (m : ℝ) :=
    fun k hk ↦ (nesterovWeight_sub_one_le (by have := (Finset.mem_Icc.1 hk).1; omega)).trans
      (by exact_mod_cast (Finset.mem_Icc.1 hk).2)
  have hlhs_low : (1 / 1152 : ℝ) * ((m : ℝ) ^ 3 * m0) ≤
      ∑ k ∈ Finset.Icc (m + 1) (2 * m),
        (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      ∑ k ∈ Finset.Icc (m + 1) (2 * m),
        L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.Icc (m + 1) (2 * m),
        (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * m0) ≤
          (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
          L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      have ha_ge : (m : ℝ) / 4 ≤ TauCeti.nesterovWeight (k - 1) := by
        have hm_le_k : (m : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.2 (by have := (Finset.mem_Icc.1 hk).1; omega)
        linarith [quarter_le_nesterovWeight_sub_one hk1]
      have ha_sq : (m : ℝ) ^ 2 / 16 ≤ TauCeti.nesterovWeight (k - 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) ha_ge 2
        linarith [show ((m : ℝ) / 4) ^ 2 = (m : ℝ) ^ 2 / 16 by ring]
      have hLk0 := hs.Lseq_nonneg hk1
      have h1 : (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * m0) ≤
          (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 *
            (36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hk0_min k hk) (sq_nonneg _)) (by positivity)
      have h2a : (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * (36 * L * ‖x k - y k‖ ^ 2)) ≤
          L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by
        rw [norm_sub_rev (x k) (y k)]
        have hmul : L * ((m : ℝ) ^ 2 / 16) * ‖y k - x k‖ ^ 2 ≤
            L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by gcongr
        have hnn : 0 ≤ L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by positivity
        linarith [show (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * (36 * L * ‖y k - x k‖ ^ 2)) =
          (1 / 2 : ℝ) * (L * ((m : ℝ) ^ 2 / 16) * ‖y k - x k‖ ^ 2) by ring]
      have h2b : (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * (Lseq k * ‖y k - y (k - 1)‖ ^ 2)) ≤
          (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 := by
        have hmul : (Lseq k / 2) * ((m : ℝ) ^ 2 / 16) * ‖y k - y (k - 1)‖ ^ 2 ≤
            (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 := by
          gcongr
        have hnn : 0 ≤ (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 *
            ‖y k - y (k - 1)‖ ^ 2 := by positivity
        linarith [show (1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * (Lseq k * ‖y k - y (k - 1)‖ ^ 2)) =
          (1 / 36 : ℝ) * ((Lseq k / 2) * ((m : ℝ) ^ 2 / 16) * ‖y k - y (k - 1)‖ ^ 2) by ring]
      linarith
    have hsum_low := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show 2 * m + 1 - (m + 1) = m by omega] at hsum_low
    linarith [show (m : ℝ) * ((1 / 1152 : ℝ) * ((m : ℝ) ^ 2 * m0)) =
      (1 / 1152 : ℝ) * ((m : ℝ) ^ 3 * m0) by ring]
  have hterm_obj : TauCeti.nesterovWeight (m - 1) ^ 2 *
        (TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar) -
      TauCeti.nesterovWeight (2 * m - 1) ^ 2 *
        (TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar) ≤
      4 * (m : ℝ) ^ 2 *
        (|TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar| +
         |TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar|) := by
    have ha1 : TauCeti.nesterovWeight (m - 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (TauCeti.nesterovWeight_pos (m - 1)).le ha_m 2
      linarith [sq_nonneg (m : ℝ)]
    have ha2 : TauCeti.nesterovWeight (2 * m - 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (TauCeti.nesterovWeight_pos (2 * m - 1)).le ha_2m 2
      linarith [show (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 by ring]
    have h1 := (mul_le_mul_of_nonneg_left
      (le_abs_self (TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar))
      (sq_nonneg (TauCeti.nesterovWeight (m - 1)))).trans (mul_le_mul_of_nonneg_right ha1
      (abs_nonneg _))
    have hneg := mul_le_mul_of_nonneg_left
      (neg_le_abs (TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar))
      (sq_nonneg (TauCeti.nesterovWeight (2 * m - 1)))
    have hmul := mul_le_mul_of_nonneg_right ha2
      (abs_nonneg (TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar))
    linarith [show 4 * (m : ℝ) ^ 2 *
        (|TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar| +
         |TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar|) =
      4 * (m : ℝ) ^ 2 * |TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar| +
      4 * (m : ℝ) ^ 2 * |TauCeti.compositeObj f h (y (2 * m)) -
        TauCeti.compositeObj f h yStarStar| by ring]
  have hterm_mom : 2 * L * (‖TauCeti.nesterovWeight (m - 1) • (y m - y (m - 1)) +
          y (m - 1) - yStarStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (2 * m - 1) • (y (2 * m) - y (2 * m - 1)) +
          y (2 * m - 1) - yStarStar‖ ^ 2) ≤
      4 * L * (m : ℝ) ^ 2 * (‖y m - y (m - 1)‖ ^ 2 + ‖y (m - 1) - yStarStar‖ ^ 2) := by
    have htri : ‖TauCeti.nesterovWeight (m - 1) • (y m - y (m - 1)) +
          y (m - 1) - yStarStar‖ ≤
        TauCeti.nesterovWeight (m - 1) * ‖y m - y (m - 1)‖ + ‖y (m - 1) - yStarStar‖ := by
      rw [add_sub_assoc]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg (TauCeti.nesterovWeight_pos (m - 1)).le])
    have ha_sq : TauCeti.nesterovWeight (m - 1) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (TauCeti.nesterovWeight_pos (m - 1)).le ha_m 2
    have hm1_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (Nat.one_le_cast.2 hm) 2
    have hsq : ‖TauCeti.nesterovWeight (m - 1) • (y m - y (m - 1)) +
          y (m - 1) - yStarStar‖ ^ 2 ≤
        2 * (m : ℝ) ^ 2 * (‖y m - y (m - 1)‖ ^ 2 + ‖y (m - 1) - yStarStar‖ ^ 2) := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq_nn : 0 ≤ (TauCeti.nesterovWeight (m - 1) * ‖y m - y (m - 1)‖ -
          ‖y (m - 1) - yStarStar‖) ^ 2 := sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_right ha_sq (sq_nonneg ‖y m - y (m - 1)‖)
      have h3 := le_mul_of_one_le_left (sq_nonneg ‖y (m - 1) - yStarStar‖) hm1_ge
      linarith [show (TauCeti.nesterovWeight (m - 1) * ‖y m - y (m - 1)‖) ^ 2 =
          TauCeti.nesterovWeight (m - 1) ^ 2 * ‖y m - y (m - 1)‖ ^ 2 by ring,
        show (TauCeti.nesterovWeight (m - 1) * ‖y m - y (m - 1)‖ +
            ‖y (m - 1) - yStarStar‖) ^ 2 +
          (TauCeti.nesterovWeight (m - 1) * ‖y m - y (m - 1)‖ -
            ‖y (m - 1) - yStarStar‖) ^ 2 =
          2 * ((TauCeti.nesterovWeight (m - 1) * ‖y m - y (m - 1)‖) ^ 2 +
            ‖y (m - 1) - yStarStar‖ ^ 2) by ring]
    have hdrop : 0 ≤ ‖TauCeti.nesterovWeight (2 * m - 1) • (y (2 * m) - y (2 * m - 1)) +
        y (2 * m - 1) - yStarStar‖ ^ 2 := sq_nonneg _
    have hprod := mul_le_mul_of_nonneg_left (show ‖TauCeti.nesterovWeight (m - 1) •
        (y m - y (m - 1)) + y (m - 1) - yStarStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (2 * m - 1) • (y (2 * m) - y (2 * m - 1)) +
          y (2 * m - 1) - yStarStar‖ ^ 2 ≤
        2 * (m : ℝ) ^ 2 * (‖y m - y (m - 1)‖ ^ 2 + ‖y (m - 1) - yStarStar‖ ^ 2) by linarith)
      (show 0 ≤ 2 * L by positivity)
    linarith [show 2 * L * (2 * (m : ℝ) ^ 2 *
      (‖y m - y (m - 1)‖ ^ 2 + ‖y (m - 1) - yStarStar‖ ^ 2)) =
      4 * L * (m : ℝ) ^ 2 * (‖y m - y (m - 1)‖ ^ 2 + ‖y (m - 1) - yStarStar‖ ^ 2) by ring]
  have hterm_curv : ∀ (c : ℝ) (w : ℕ → ℝ) (z : ℕ → H),
      0 ≤ c → (∀ k ∈ Finset.Icc (m + 1) (2 * m), w k ≤ c) →
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), w k * TauCeti.nesterovWeight (k - 1) * ‖z k‖ ^ 2 ≤
        (2 * c) * (m : ℝ) ^ 2 *
          ((∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖z k‖ ^ 2) / (m : ℝ)) := by
    intro c w z hc_nn hw
    rw [mul_assoc (2 * c),
      show (m : ℝ) ^ 2 * ((∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖z k‖ ^ 2) / (m : ℝ)) =
        (m : ℝ) * ∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖z k‖ ^ 2 by field_simp,
      ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hw k hk) (TauCeti.nesterovWeight_pos (k - 1)).le
    have h2 := mul_le_mul_of_nonneg_left (ha_le_2m k hk) hc_nn
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hterm_curv1 := hterm_curv (lowerCurvatureModulus f Ω / 2)
    (fun k ↦ (lowerCurvatureModulus f Ω - Lseq k) / 2) (fun k ↦ yStarStar - x k) (by positivity)
    fun k hk ↦ by
      have := hs.Lseq_nonneg (by have := (Finset.mem_Icc.1 hk).1; omega : 1 ≤ k); linarith
  have hterm_curv2 := hterm_curv (L / 2) (fun k ↦ Lseq k / 2) (fun k ↦ y (k - 1) - yStarStar)
    (by positivity) fun k hk ↦ by
      have := hs.Lseq_le hp hy₀ (by have := (Finset.mem_Icc.1 hk).1; omega : 1 ≤ k); linarith
  have htot_rhs : (1 / 1152 : ℝ) * ((m : ℝ) ^ 3 * m0) ≤
      (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * (m : ℝ) ^ 2 * δ := by
    obtain ⟨a1, ha1_eq⟩ : ∃ a1, |TauCeti.compositeObj f h (y m) -
      TauCeti.compositeObj f h yStarStar| +
      |TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar| = a1 := ⟨_, rfl⟩
    obtain ⟨a2, ha2_eq⟩ : ∃ a2, ‖y m - y (m - 1)‖ ^ 2 + ‖y (m - 1) - yStarStar‖ ^ 2 = a2 :=
      ⟨_, rfl⟩
    obtain ⟨a3, ha3_eq⟩ : ∃ a3,
        (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖yStarStar - x k‖ ^ 2) / (m : ℝ) = a3 := ⟨_, rfl⟩
    obtain ⟨a4, ha4_eq⟩ : ∃ a4,
        (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖y (k - 1) - yStarStar‖ ^ 2) / (m : ℝ) = a4 := ⟨_, rfl⟩
    have ha1_nn : 0 ≤ a1 := by rw [← ha1_eq]; positivity
    have ha2_nn : 0 ≤ a2 := by rw [← ha2_eq]; positivity
    have ha3_nn : 0 ≤ a3 := by
      rw [← ha3_eq]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm_pos.le
    have ha4_nn : 0 ≤ a4 := by
      rw [← ha4_eq]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm_pos.le
    have hδ_split : δ = a1 + a2 + a3 + a4 := by
      rw [hδ_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq, ← ha4_eq]; ring
    obtain ⟨K, hK_eq⟩ : ∃ K, 4 + 8 * L + 2 * lowerCurvatureModulus f Ω = K := ⟨_, rfl⟩
    have hb1 : 4 * (m : ℝ) ^ 2 * a1 ≤ K * (m : ℝ) ^ 2 * a1 := by gcongr; rw [← hK_eq]; linarith
    have hb2 : 4 * L * (m : ℝ) ^ 2 * a2 ≤ K * (m : ℝ) ^ 2 * a2 := by gcongr; rw [← hK_eq]; linarith
    have hb3 : 2 * (lowerCurvatureModulus f Ω / 2) * (m : ℝ) ^ 2 * a3 ≤ K * (m : ℝ) ^ 2 * a3 := by
      gcongr; rw [← hK_eq]; linarith
    have hb4 : 2 * (L / 2) * (m : ℝ) ^ 2 * a4 ≤ K * (m : ℝ) ^ 2 * a4 := by
      gcongr; rw [← hK_eq]; linarith
    rw [ha1_eq] at hterm_obj
    rw [ha2_eq] at hterm_mom
    rw [ha3_eq] at hterm_curv1
    rw [ha4_eq] at hterm_curv2
    rw [hK_eq, hδ_split]
    linarith [show K * (m : ℝ) ^ 2 * (a1 + a2 + a3 + a4) =
      K * (m : ℝ) ^ 2 * a1 + K * (m : ℝ) ^ 2 * a2 +
      K * (m : ℝ) ^ 2 * a3 + K * (m : ℝ) ^ 2 * a4 by ring]
  have hbdd : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
    ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
  have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)).Nonempty :=
    ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
  have hsInf_le : sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) ≤ ‖v k0‖ :=
    csInf_le hbdd ⟨k0, Finset.mem_Icc.2 ⟨by omega, hk0_le⟩, rfl⟩
  have hsInf_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
    le_csInf hset_ne fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
  have hδ_nonneg : 0 ≤ δ := by
    have hsum1_nn : 0 ≤ (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖yStarStar - x k‖ ^ 2) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm_pos.le
    have hsum2_nn : 0 ≤ (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖y (k - 1) - yStarStar‖ ^ 2) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm_pos.le
    rw [hδ_eq]
    positivity
  have hsq_bound : (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
      sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) ^ 2 ≤
      (68 * Real.sqrt (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ)) ^ 2 := by
    have hrpow2 : (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 * (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hsqrt2 : Real.sqrt (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) ^ 2 =
        L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ :=
      Real.sq_sqrt (by positivity)
    have hv2 : (sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) ^ 2 ≤ 2 * L * m0 :=
      (pow_le_pow_left₀ hsInf_nonneg hsInf_le 2).trans hv_sq
    have hm_m0 : (m : ℝ) * m0 ≤ 1152 * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ := by
      have h1 : ((m : ℝ) * m0) * (m : ℝ) ^ 2 ≤
          (1152 * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) * (m : ℝ) ^ 2 := by
        linarith [show ((m : ℝ) * m0) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 * m0 by ring,
          show (1152 * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) * (m : ℝ) ^ 2 =
            1152 * ((4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * (m : ℝ) ^ 2 * δ) by ring]
      exact le_of_mul_le_mul_right h1 (by positivity)
    rw [mul_pow, mul_pow, hrpow2, hsqrt2]
    have hprod_nonneg : 0 ≤ L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ := by positivity
    calc 2 * (m : ℝ) * (sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) ^ 2
        ≤ 2 * (m : ℝ) * (2 * L * m0) := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = 4 * L * ((m : ℝ) * m0) := by ring
      _ ≤ 4 * L * (1152 * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) :=
          mul_le_mul_of_nonneg_left hm_m0 (by positivity)
      _ = 4608 * (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) := by ring
      _ ≤ 68 ^ 2 * (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hprod_nonneg
  exact (sq_le_sq₀ (mul_nonneg (by positivity) hsInf_nonneg) (by positivity)).1 hsq_bound

/-- **Subsection 4.1, Theorem 4.5 (Asymptotic `o(n^{-1/2})` rate when `y k → yStarStar`)**:
When `y k → yStarStar` in the general nonconvex setting, `n^{1/2} * min_{1 ≤ k ≤ n} ‖v k‖ → 0`
as `n → ∞`. -/
theorem nonconvex_convergent_asymptotic_grad_norm_rate {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStarStar : H} (hy_lim : Tendsto y atTop (𝓝 yStarStar)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2) *
      sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ))) atTop (𝓝 0) := by
  have hyStarStar_dom := mem_dom_of_tendsto_y hs hp hy₀ hy_lim
  have hx_lim := tendsto_x_of_tendsto_y hs hp hy₀ hy_lim
  have hobj_lim := tendsto_compositeObj_of_tendsto_y hs hp hy₀ hy_lim
  have hy_prev := tendsto_y_sub_one hy_lim
  have hL := hp.lip_nonneg
  have hm := lowerCurvatureModulus_nonneg f Ω
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℕ → ℝ, ∀ m : ℕ, δ m =
      |TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar| +
      |TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar| +
      ‖y m - y (m - 1)‖ ^ 2 +
      ‖y (m - 1) - yStarStar‖ ^ 2 +
      (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖yStarStar - x k‖ ^ 2) / (m : ℝ) +
      (∑ k ∈ Finset.Icc (m + 1) (2 * m), ‖y (k - 1) - yStarStar‖ ^ 2) / (m : ℝ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ ↦ yStarStar) atTop (𝓝 yStarStar) := tendsto_const_nhds
    have h1 : Tendsto (fun m : ℕ ↦
        |TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStarStar|) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.1 hobj_lim
    have h2 : Tendsto (fun m : ℕ ↦
        |TauCeti.compositeObj f h (y (2 * m)) - TauCeti.compositeObj f h yStarStar|) atTop (𝓝 0) :=
      h1.comp (tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m) tendsto_id)
    have h3 : Tendsto (fun m : ℕ ↦ ‖y m - y (m - 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hy_lim.sub hy_prev)).pow 2
    have h4 : Tendsto (fun m : ℕ ↦ ‖y (m - 1) - yStarStar‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hy_prev.sub hc)).pow 2
    have hx_sq : Tendsto (fun k : ℕ ↦ ‖yStarStar - x k‖ ^ 2) atTop (𝓝 0) := by
      have hx0 : Tendsto (fun k : ℕ ↦ ‖x k - yStarStar‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hx_lim.sub hc)
      have hx0' : Tendsto (fun k : ℕ ↦ ‖yStarStar - x k‖) atTop (𝓝 0) := by
        simpa [norm_sub_rev] using hx0
      simpa using hx0'.pow 2
    have hy_prev_sq : Tendsto (fun k : ℕ ↦ ‖y (k - 1) - yStarStar‖ ^ 2) atTop (𝓝 0) := by
      have hy0 : Tendsto (fun k : ℕ ↦ ‖y (k - 1) - yStarStar‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hy_prev.sub hc)
      simpa using hy0.pow 2
    have h5 := tendsto_block_avg_zero (fun _ ↦ sq_nonneg _) hx_sq
    have h6 := tendsto_block_avg_zero (fun _ ↦ sq_nonneg _) hy_prev_sq
    simpa [← hδ_eq] using ((((h1.add h2).add h3).add h4).add h5).add h6
  have h2m_lim : Tendsto (fun m : ℕ ↦
      ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      (h := fun m : ℕ ↦ 68 * Real.sqrt (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω) * δ m))
      ?_ ?_ ?_
    · have hmul := hδ_lim.const_mul (L * (4 + 8 * L + 2 * lowerCurvatureModulus f Ω))
      simpa using (hmul.sqrt).const_mul 68
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)).Nonempty :=
        ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
      have hs_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
        le_csInf hset_ne fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
      exact mul_nonneg (by positivity) hs_nonneg
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact nonconvex_convergent_block_bound hs hp hy₀ hyStarStar_dom hm (hδ_eq m)
  rw [Metric.tendsto_atTop] at h2m_lim ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := h2m_lim (ε / 2) (by positivity)
  refine ⟨max 2 (2 * M₀), fun n hn ↦ ?_⟩
  set m := n / 2
  have hm_ge : M₀ ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_le : (n : ℝ) ≤ 2 * ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (2 * m) by omega)
  have hset_n : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)).Nonempty :=
    ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
  have hbdd_n : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
    ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
  have hset_2m : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)).Nonempty :=
    ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
  have hsub : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) ⊆
      ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by
      have := (Finset.mem_Icc.1 hk).2; omega⟩, rfl⟩
  have hsInf_mono := csInf_le_csInf hbdd_n hset_2m hsub
  have hsInf_n_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
    le_csInf hset_n fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
  have hsInf_2m_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
    le_csInf hset_2m fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
  have hspec := hM₀ m hm_ge
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (by positivity) hsInf_2m_nonneg)] at hspec
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).1 hsq
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
    nlinarith [show (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) by positivity]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hsInf_n_nonneg)]
  calc (n : ℝ) ^ ((1 : ℝ) / 2) * sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ))
      ≤ (2 * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
        mul_le_mul hrpow_le hsInf_mono hsInf_n_nonneg (by positivity)
    _ = 2 * (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) := by ring
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- **Subsection 4.1, Theorem 4.5 (Finite attainment and asymptotic `o(ε^{-2})` complexity when
`y k → yStarStar`)**: When `y k → yStarStar` in the general nonconvex setting, for every `ε > 0`
the first hitting index `firstApproxIter f h ε y v ≥ 1` attains an `ε`-approximate solution and
satisfies `ε^2 * firstApproxIter f h ε y v → 0` as `ε → 0^+`. -/
theorem nonconvex_convergent_asymptotic_iteration_complexity {f : H → ℝ} {h : H → EReal}
    {Ω : Set H} {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStarStar : H} (hy_lim : Tendsto y atTop (𝓝 yStarStar)) :
    (∀ ε > 0, 1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v))) ∧
    Tendsto (fun ε : ℝ ↦ ε ^ (2 : ℝ) * (firstApproxIter f h ε y v : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hrate := nonconvex_convergent_asymptotic_grad_norm_rate hs hp hy₀ hy_lim
  refine ⟨fun ε hε ↦ ?_,
    little_o_rpow_complexity_of_min_rate hs hp hy₀ (by norm_num) (by norm_num) (by norm_num) hrate⟩
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hrate) ε hε
  set n := max 1 N₀
  have hn1 : 1 ≤ n := le_max_left 1 N₀
  have hspec := hN₀ n (le_max_right 1 N₀)
  rw [Real.dist_eq, sub_zero] at hspec
  obtain ⟨k0, hk0_mem, hvk0_eq⟩ := exists_min_norm_v_Icc v hn1
  rw [← hvk0_eq, abs_of_nonneg (by positivity)] at hspec
  have hn_rpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow (zero_le_one : (0 : ℝ) ≤ 1) (Nat.one_le_cast.2 hn1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hvk0_le : ‖v k0‖ ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_right hn_rpow_ge (norm_nonneg (v k0))
    linarith
  have hk0_1 : 1 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
  have hk0_sol : k0 ∈ {k : ℕ | 1 ≤ k ∧ IsApproxSolution f h ε (y k) (v k)} := by
    refine ⟨hk0_1, ?_⟩
    rw [isApproxSolution_iff]
    exact ⟨hs.y_mem_dom hy₀ k0, hs.v_sub_grad_mem_subdifferential hp hy₀ hk0_1, hvk0_le⟩
  rw [firstApproxIter_def]
  exact Nat.sInf_mem ⟨k0, hk0_sol⟩

end AsymptoticNonconvexRates

end Papers.arxiv_2508_13302

end
