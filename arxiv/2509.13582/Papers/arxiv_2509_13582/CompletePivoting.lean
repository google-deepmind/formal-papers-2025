module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_13582.FillDistanceBound

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Convergence of Pivoted Cholesky with Complete Pivoting

Formalization of Section 3 of Jeong, Townsend, and Wang
(`arXiv:2509.13582v3`):

1. **Minimum pivot separation residual bound
   (`residualSupNorm_le_four_mul_dist_of_completePivoting`)**:
   under complete pivoting on a diagonal-$L$-Lipschitz SPD kernel,
   $\|R_n\|_\infty \le 4L\,\mathrm{dist}(z_i, z_j)$ for all distinct $i, j < n$.
2. **Euclidean ball volume packing bound (`exists_distinct_pivots_dist_le`)**: any $n \ge 2$
   points in a closed ball $\overline{B}(c, R) \subset \mathbb{R}^d$ ($R > 0$, $d \ge 1$) have
   two distinct points within Euclidean distance $2R / (n^{1/d} - 1)$.
3. **Convergence rate for complete pivoting (`residualSupNorm_one_le_eight_mul_of_completePivoting`,
   `residualSupNorm_le_of_completePivoting`, `residualSupNorm_isBigO_completePivoting`)**:
   $\|R_1\|_\infty \le 8LR$ and for $n \ge 2$,
   $\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1} = \mathcal{O}(n^{-1/d})$.

## Main declarations

* `Papers.arxiv_2509_13582.residualSupNorm_le_four_mul_dist_of_completePivoting`
* `Papers.arxiv_2509_13582.exists_distinct_pivots_dist_le`
* `Papers.arxiv_2509_13582.residualSupNorm_one_le_eight_mul_of_completePivoting`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_of_completePivoting`,
  `Papers.arxiv_2509_13582.residualSupNorm_isBigO_completePivoting`

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`), Section 3:
* Lemma 3.1:
  `residualSupNorm_le_four_mul_dist_of_completePivoting`.
* Theorem 3.2:
  `residualSupNorm_one_le_eight_mul_of_completePivoting`,
  `residualSupNorm_le_of_completePivoting`, `residualSupNorm_isBigO_completePivoting`.

## Formalization notes

* In `\label{prop:pivotdistance}` (`main.tex:280`), $\min_{1 \le i,j \le n} \|z_i - z_j\|$ is
  written without $i \ne j$, whereas distinct indices $i < j$ are intended (and used in the
  proof at `main.tex:285`).
* On `main.tex:312-315` (and `main.tex:544`), it is stated that complete pivoting implicitly
  satisfies $h_{Z_n} \le 2R / (n^{1/d} - 1)$ on general domains $\Omega$; as witnessed by
  `completePivoting_fillDistance_counterexample` (`Examples.lean`), this intermediate fill-distance
  claim can fail when $K(x, x)$ varies spatially, while the theorem bound
  $\|R_n\|_\infty \le 8LR / (n^{1/d} - 1)$ holds unconditionally via minimum pairwise pivot
  separation (`exists_distinct_pivots_dist_le`).
-/

public section

open Set Function Filter

namespace Papers.arxiv_2509_13582

/-! ### 1. Residual Bound by Minimum Pairwise Pivot Distance -/

section PivotDistance

variable {E : Type*} [PseudoMetricSpace E]

private lemma diag_bddAbove_of_isBounded {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L) :
    BddAbove ((fun x ↦ K x x) '' Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall x₀
  refine ⟨K x₀ x₀ + 2 * L * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := (abs_le.mp (hLip.2 x hx x₀ hx₀)).2
  have h2 : |K x₀ x₀ - K x x₀| ≤ L * dist x x₀ := by
    rw [hK.symm ⟨x, hx⟩ ⟨x₀, hx₀⟩, dist_comm]
    exact hLip.2 x₀ hx₀ x hx
  have h2' := (abs_le.mp h2).1
  have hdist : dist x x₀ ≤ max R 0 :=
    (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
  have hmul : L * dist x x₀ ≤ L * max R 0 := mul_le_mul_of_nonneg_left hdist hLip.1.le
  linarith

/-- **Lemma 3.1**:
for a kernel $K$ strictly positive definite on $\Omega$ satisfying `IsDiagonalLipschitz Ω K L` on
a nonempty bounded set $\Omega \subseteq E$, the $n$th Cholesky residual under complete pivoting
satisfies
$$\|R_n\|_\infty \le 4L\,\mathrm{dist}(z_i, z_j)$$
for all distinct pivot indices $i, j < n$. -/
theorem residualSupNorm_le_four_mul_dist_of_completePivoting {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) (n : ℕ) (hcp : IsCompletePivoting Ω K z n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    residualSupNorm Ω (choleskyResidual K z n) ≤ 4 * L * dist (z i) (z j) := by
  classical
  by_cases hpos : ∀ k < n, 0 < choleskyResidual K z k (z k) (z k)
  · have hinj_n : Set.InjOn z (Finset.range n) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hcp.1 hpos
    have hdiag_bdd := diag_bddAbove_of_isBounded hΩ_ne hΩ_bdd hK hLip
    have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z n hinj_n hcp.1 hdiag_bdd
    suffices hlt : ∀ {a b : ℕ}, a < b → b < n →
        residualSupNorm Ω (choleskyResidual K z n) ≤ 4 * L * dist (z a) (z b) by
      rcases lt_trichotomy i j with h1 | rfl | h2
      · exact hlt h1 hj
      · exact (hij rfl).elim
      · rw [dist_comm]
        exact hlt h2 hi
    intro a b hab hb
    have hinj_b : Set.InjOn z (Finset.range b) :=
      hinj_n.mono (Finset.range_mono hb.le)
    have hzb_mem : z b ∈ Ω := hcp.1 b hb
    have hzb_bound : choleskyResidual K z b (z b) (z b) ≤ 4 * L * dist (z a) (z b) := by
      rw [dist_comm]
      exact (choleskyResidual_diag_le_four_mul_dist hK hLip z b hinj_b
        (fun k hk ↦ hcp.1 k (hk.trans hb)) hzb_mem hab).2
    rw [residualSupNorm_le_iff hΩ_ne hbdd]
    intro x hx y hy
    have hx_le : choleskyResidual K z n x x ≤ 4 * L * dist (z a) (z b) :=
      calc
        choleskyResidual K z n x x
          ≤ choleskyResidual K z b x x :=
            choleskyResidual_diag_anti_on hK z hb.le hinj_n hcp.1 hx
        _ ≤ choleskyResidual K z b (z b) (z b) := hcp.2 b hb x hx
        _ ≤ 4 * L * dist (z a) (z b) := hzb_bound
    have hy_le : choleskyResidual K z n y y ≤ 4 * L * dist (z a) (z b) :=
      calc
        choleskyResidual K z n y y
          ≤ choleskyResidual K z b y y :=
            choleskyResidual_diag_anti_on hK z hb.le hinj_n hcp.1 hy
        _ ≤ choleskyResidual K z b (z b) (z b) := hcp.2 b hb y hy
        _ ≤ 4 * L * dist (z a) (z b) := hzb_bound
    have hx_nonneg : 0 ≤ choleskyResidual K z n x x :=
      choleskyResidual_diag_nonneg_on hK z n hinj_n hcp.1 hx
    have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
      choleskyResidual_diag_nonneg_on hK z n hinj_n hcp.1 hy
    have hM_nonneg : 0 ≤ 4 * L * dist (z a) (z b) :=
      mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) dist_nonneg
    calc
      |choleskyResidual K z n x y|
        ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
          abs_choleskyResidual_le_sqrt_mul_on hK z n hinj_n hcp.1 hx hy
      _ ≤ Real.sqrt ((4 * L * dist (z a) (z b)) * (4 * L * dist (z a) (z b))) :=
          Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg hM_nonneg)
      _ = 4 * L * dist (z a) (z b) := Real.sqrt_mul_self hM_nonneg
  · push Not at hpos
    let m : ℕ := Nat.find hpos
    have hm_spec : m < n ∧ choleskyResidual K z m (z m) (z m) ≤ 0 := Nat.find_spec hpos
    have hpos_lt : ∀ k < m, 0 < choleskyResidual K z k (z k) (z k) := by
      intro k hk
      by_contra hle
      push Not at hle
      exact Nat.find_min hpos hk ⟨hk.trans hm_spec.1, hle⟩
    have hz_m : ∀ k < m, z k ∈ Ω := fun k hk ↦ hcp.1 k (hk.trans hm_spec.1)
    have hinj_m : Set.InjOn z (Finset.range m) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hz_m hpos_lt
    have hm_nonneg : 0 ≤ choleskyResidual K z m (z m) (z m) :=
      choleskyResidual_diag_nonneg_on hK z m hinj_m hz_m (hcp.1 m hm_spec.1)
    have hm_zero : choleskyResidual K z m (z m) (z m) = 0 :=
      le_antisymm hm_spec.2 hm_nonneg
    have hzero_n : ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z n x y = 0 :=
      choleskyResidual_eq_zero_of_step_eq_zero hm_spec.1.le hcp.1
        (fun x hx y hy ↦ hcp.eq_zero_of_pivot_diag_eq_zero hK hm_spec.1 hm_zero hx hy)
    have hsup_zero : residualSupNorm Ω (choleskyResidual K z n) = 0 := by
      apply le_antisymm _ (residualSupNorm_nonneg _ _)
      rw [residualSupNorm_def]
      refine csSup_le ((hΩ_ne.prod hΩ_ne).image _) ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simp [hzero_n x hx y hy]
    rw [hsup_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) dist_nonneg

end PivotDistance

/-! ### 2. Euclidean Ball Volume Packing Lemma -/

section BallPacking

private lemma rpow_one_div_pow_nat {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    (x ^ ((1 : ℝ) / (d : ℝ))) ^ d = x := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hmul : ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
  rw [hmul, Real.rpow_one]

/-- **Euclidean ball volume packing lemma**:
for $d \ge 1$, $n \ge 2$, and $R > 0$, any $n$ points $z_0, \dots, z_{n-1}$ inside a closed
Euclidean ball $\overline{B}(c, R) \subset \mathbb{R}^d$ contain two distinct points at
distance at most $2R / (n^{1/d} - 1)$. -/
theorem exists_distinct_pivots_dist_le {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hz : ∀ k < n, z k ∈ Metric.closedBall c R) :
    ∃ i < n, ∃ j < n, i ≠ j ∧
      dist (z i) (z j) ≤ 2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hpow_gt_one : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_lt_rpow hn_gt_one (div_pos zero_lt_one hd_pos)
  have hden_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1 := sub_pos.mpr hpow_gt_one
  let r : ℝ := 2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)
  have hr_pos : 0 < r := div_pos (by linarith) hden_pos
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  by_contra hno
  push Not at hno
  let B : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ Metric.closedBall (z k) (r / 2)
  have hdisj : Pairwise (Disjoint on B) := by
    intro a b hab
    change Disjoint (B a) (B b)
    rw [Set.disjoint_left]
    intro y hya hyb
    have hda : dist (z a) y ≤ r / 2 := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hya
    have hdb : dist y (z b) ≤ r / 2 := Metric.mem_closedBall.mp hyb
    have hlt : r < dist (z a) (z b) :=
      hno a a.isLt b b.isLt (fun h ↦ hab (Fin.ext h))
    linarith [dist_triangle (z a) y (z b)]
  have hsub : ∀ k : Fin n, B k ⊆ Metric.closedBall c (R + r / 2) := by
    intro k y hy
    rw [Metric.mem_closedBall] at hy ⊢
    have hzk : dist (z k) c ≤ R := Metric.mem_closedBall.mp (hz k k.isLt)
    linarith [dist_triangle y (z k) c]
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ k : Fin n, B k
  have hU_sub : U ⊆ Metric.closedBall c (R + r / 2) := iUnion_subset hsub
  have hU_closed : IsClosed U := isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
  have hU_ne : U ≠ Metric.closedBall c (R + r / 2) := by
    intro hU_eq
    let k₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
    let k₁ : Fin n := ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩
    have hk₀₁ : k₀ ≠ k₁ := by simp [k₀, k₁]
    let S₁ : Finset (Fin n) := Finset.univ.erase k₀
    let U₁ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ k ∈ S₁, B k
    have hU₁_closed : IsClosed U₁ := isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • z k₀ + t • z k₁
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_mem_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall c (R + r / 2) := by
      intro t ht
      exact (convex_closedBall c (R + r / 2))
        (hsub k₀ (Metric.mem_closedBall_self hr2_pos.le))
        (hsub k₁ (Metric.mem_closedBall_self hr2_pos.le))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let S₀ : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' B k₀
    have hS₀_closed : IsClosed S₀ :=
      isClosed_Icc.inter (Metric.isClosed_closedBall.preimage hγ_cont)
    have hS₀_compact : IsCompact S₀ :=
      isCompact_Icc.of_isClosed_subset hS₀_closed Set.inter_subset_left
    have h0_mem : (0 : ℝ) ∈ S₀ := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [mem_preimage, γ, sub_zero, one_smul, zero_smul, add_zero]
      exact Metric.mem_closedBall_self hr2_pos.le
    let t₀ : ℝ := sSup S₀
    have ht₀_mem : t₀ ∈ S₀ := hS₀_compact.sSup_mem ⟨0, h0_mem⟩
    have ht₀_ne_one : t₀ ≠ 1 := by
      intro h1
      have hy1 : z k₁ ∈ B k₀ := by
        have := ht₀_mem.2
        simp only [mem_preimage, γ, h1, sub_self, zero_smul, one_smul, zero_add] at this
        exact this
      exact Set.disjoint_left.mp (hdisj hk₀₁) hy1 (Metric.mem_closedBall_self hr2_pos.le)
    have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne_one
    have hlim_U₁ :
        Tendsto (fun m : ℕ ↦ γ (t₀ + (1 - t₀) / ((m : ℝ) + 2))) atTop (nhds (γ t₀)) := by
      refine hγ_cont.continuousAt.tendsto.comp ?_
      have hdiv : Tendsto (fun m : ℕ ↦ (1 - t₀) / ((m : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add hdiv
    have hev_U₁ : ∀ m : ℕ, γ (t₀ + (1 - t₀) / ((m : ℝ) + 2)) ∈ U₁ := by
      intro m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep_pos : 0 < (1 - t₀) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr ht₀_lt_one) hm_pos
      have hstep_lt : (1 - t₀) / ((m : ℝ) + 2) < 1 - t₀ := by
        rw [div_lt_iff₀ hm_pos]
        nlinarith [sub_pos.mpr ht₀_lt_one]
      let tm : ℝ := t₀ + (1 - t₀) / ((m : ℝ) + 2)
      have htm_icc : tm ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_mem.1.1], by linarith⟩
      have htm_not_S₀ : tm ∉ S₀ := by
        intro hmem
        have hle := le_csSup hS₀_compact.bddAbove hmem
        linarith
      have htm_not_Bk₀ : γ tm ∉ B k₀ := fun h ↦ htm_not_S₀ ⟨htm_icc, h⟩
      have htm_U : γ tm ∈ U := hU_eq ▸ hγ_mem_ball tm htm_icc
      simp only [U, U₁, S₁, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at htm_U ⊢
      obtain ⟨k, hk⟩ := htm_U
      refine ⟨k, fun hkk₀ ↦ htm_not_Bk₀ (hkk₀ ▸ hk), hk⟩
    have hγt₀_U₁ : γ t₀ ∈ U₁ := hU₁_closed.mem_of_tendsto hlim_U₁ (Eventually.of_forall hev_U₁)
    simp only [U₁, S₁, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hγt₀_U₁
    obtain ⟨k, hkk₀, hγt₀_Bk⟩ := hγt₀_U₁
    exact Set.disjoint_left.mp (hdisj hkk₀.symm) ht₀_mem.2 hγt₀_Bk
  have hdiff_ne : (Metric.closedBall c (R + r / 2) \ U).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hU_ne (Set.Subset.antisymm hU_sub hemp)
  obtain ⟨y, hy_closed, hy_not_U⟩ := hdiff_ne
  have hR_half_pos : 0 < R + r / 2 := by linarith
  rw [← closure_ball c hR_half_pos.ne'] at hy_closed
  have hopen_nonempty : (Metric.ball c (R + r / 2) ∩ Uᶜ).Nonempty := by
    obtain ⟨w, hwU, hwb⟩ :=
      mem_closure_iff_nhds.mp hy_closed Uᶜ (hU_closed.isOpen_compl.mem_nhds hy_not_U)
    exact ⟨w, hwb, hwU⟩
  have hdiff_pos : 0 < MeasureTheory.volume (Metric.closedBall c (R + r / 2) \ U) := by
    refine lt_of_lt_of_le
      ((Metric.isOpen_ball.inter hU_closed.isOpen_compl).measure_pos
        MeasureTheory.volume hopen_nonempty) ?_
    refine MeasureTheory.measure_mono ?_
    intro w hw
    exact ⟨Metric.ball_subset_closedBall hw.1, hw.2⟩
  have hvol_eq : MeasureTheory.volume U +
      MeasureTheory.volume (Metric.closedBall c (R + r / 2) \ U) =
      MeasureTheory.volume (Metric.closedBall c (R + r / 2)) := by
    have h1 := MeasureTheory.measure_add_sdiff (μ := MeasureTheory.volume)
      hU_closed.nullMeasurableSet (Metric.closedBall c (R + r / 2))
    rwa [Set.union_eq_right.mpr hU_sub] at h1
  have hvol_lt : MeasureTheory.volume U <
      MeasureTheory.volume (Metric.closedBall c (R + r / 2)) := by
    rw [← hvol_eq]
    exact ENNReal.lt_add_right
      (ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hU_sub)
        MeasureTheory.measure_closedBall_lt_top))
      hdiff_pos.ne'
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol_U : MeasureTheory.volume U =
      (n : ENNReal) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
    rw [MeasureTheory.measure_iUnion hdisj (fun _ ↦ measurableSet_closedBall), tsum_fintype]
    simp only [B, EuclideanSpace.volume_closedBall, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hvol_U, EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall,
    Fintype.card_fin] at hvol_lt
  set C : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hC_pos : 0 < C := by
    dsimp only [C]
    refine div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) ?_
    exact Real.Gamma_pos_of_pos (by linarith)
  have hvol_lt_real :
      ((n : ENNReal) * (ENNReal.ofReal (r / 2) ^ d * ENNReal.ofReal C)).toReal <
        (ENNReal.ofReal (R + r / 2) ^ d * ENNReal.ofReal C).toReal :=
    ENNReal.toReal_strict_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      hvol_lt
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr2_pos.le, ENNReal.toReal_ofReal hR_half_pos.le,
    ENNReal.toReal_ofReal hC_pos.le] at hvol_lt_real
  rw [← mul_assoc] at hvol_lt_real
  have hpow_lt : (n : ℝ) * (r / 2) ^ d < (R + r / 2) ^ d :=
    lt_of_mul_lt_mul_right hvol_lt_real hC_pos.le
  have hR_eq : R + r / 2 = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (r / 2) := by
    have h2r : r * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) = 2 * R :=
      div_mul_cancel₀ (2 * R) hden_pos.ne'
    linarith
  have hpow_eq : (R + r / 2) ^ d = (n : ℝ) * (r / 2) ^ d := by
    rw [hR_eq, mul_pow, rpow_one_div_pow_nat (by linarith) hd]
  linarith

end BallPacking

/-! ### 3. Convergence Rate of Complete Pivoting -/

section CompletePivotingRate

/-- **Theorem 3.2 (`\label{thm:convergencegeneral}`, $n = 1$ base case)**:
if $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ is nonempty and $K$ is a kernel
strictly positive definite on $\Omega$ satisfying `IsDiagonalLipschitz Ω K L`, then after $1$
complete pivoting step, $\|R_1\|_\infty \le 8LR$. -/
theorem residualSupNorm_one_le_eight_mul_of_completePivoting {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hcp : IsCompletePivoting Ω K z 1) :
    residualSupNorm Ω (choleskyResidual K z 1) ≤ 8 * L * R := by
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ_sub
  have hinj₁ : Set.InjOn z (Finset.range 1) := by
    intro a ha b hb _
    simp only [Finset.coe_range, mem_Iio, Nat.lt_one_iff] at ha hb
    omega
  have hfill : Metric.fillDistance (z '' (Finset.range 1 : Set ℕ)) Ω ≤ 2 * R := by
    rw [Metric.fillDistance_le_iff hΩ_ne hΩ_bdd]
    intro x hx
    have hz₀_mem : z 0 ∈ z '' (Finset.range 1 : Set ℕ) :=
      ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr Nat.zero_lt_one), rfl⟩
    refine (Metric.infDist_le_dist_of_mem hz₀_mem).trans ?_
    have hxc : dist x c ≤ R := Metric.mem_closedBall.mp (hΩ_sub hx)
    have hcz : dist c (z 0) ≤ R := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (hΩ_sub (hcp.1 0 Nat.zero_lt_one))
    linarith [dist_triangle x c (z 0)]
  calc
    residualSupNorm Ω (choleskyResidual K z 1)
      ≤ 4 * L * Metric.fillDistance (z '' (Finset.range 1 : Set ℕ)) Ω :=
        residualSupNorm_le_four_mul_fillDistance hΩ_ne hΩ_bdd hK hLip z le_rfl hinj₁ hcp.1
    _ ≤ 4 * L * (2 * R) :=
        mul_le_mul_of_nonneg_left hfill (mul_nonneg (by norm_num) hLip.1.le)
    _ = 8 * L * R := by ring

/-- **Theorem 3.2 (`\label{thm:convergencegeneral}`, $n > 1$)**:
let $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) be nonempty and
let $K$ be a kernel strictly positive definite on $\Omega$ satisfying
`IsDiagonalLipschitz Ω K L`. Then for every $n \ge 2$, the $n$th Cholesky residual under complete
pivoting satisfies
$$\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1}.$$ -/
theorem residualSupNorm_le_of_completePivoting {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hcp : IsCompletePivoting Ω K z n) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ_sub
  obtain ⟨i, hi, j, hj, hij, hdist⟩ :=
    exists_distinct_pivots_dist_le hd hn hR z (fun k hk ↦ hΩ_sub (hcp.1 k hk))
  calc
    residualSupNorm Ω (choleskyResidual K z n)
      ≤ 4 * L * dist (z i) (z j) :=
        residualSupNorm_le_four_mul_dist_of_completePivoting hΩ_ne hΩ_bdd hK hLip z n hcp hi hj hij
    _ ≤ 4 * L * (2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) :=
        mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) hLip.1.le)
    _ = 8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by ring

/-- **Theorem 3.2 (`\label{thm:convergencegeneral}`, asymptotic $\mathcal{O}(n^{-1/d})$ rate)**:
under the hypotheses of `residualSupNorm_le_of_completePivoting`, if `z` is a complete pivoting
sequence for all steps $n$, then $\|R_n\|_\infty = \mathcal{O}(n^{-1/d})$ as $n \to \infty$. -/
theorem residualSupNorm_isBigO_completePivoting {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hcp : ∀ n : ℕ, IsCompletePivoting Ω K z n) :
    (fun n : ℕ ↦ residualSupNorm Ω (choleskyResidual K z n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
  rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h8LR_nonneg : 0 ≤ 8 * L * R := mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) hR.le
  let N₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ d))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  refine ⟨16 * L * R, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 _).trans (hn.trans hm)
  have hm_ge_pow : (2 : ℝ) ^ d ≤ (m : ℝ) :=
    Nat.ceil_le.mp ((le_max_right 2 _).trans (hn.trans hm))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm2)
  have hpow_ge_two : (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
        have hmul : (d : ℝ) * ((1 : ℝ) / (d : ℝ)) = 1 := by field_simp
        rw [hmul, Real.rpow_one]
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hm_ge_pow (div_nonneg zero_le_one hd_pos.le)
  have hden_ge : (1 / 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1 := by linarith
  have hden_pos : 0 < (1 / 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
  have hbound := residualSupNorm_le_of_completePivoting hd hm2 hΩ_ne hR hΩ_sub hK hLip z (hcp m)
  rw [Real.norm_of_nonneg (residualSupNorm_nonneg _ _),
    Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
  have hinv : ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ = (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_neg hm_pos.le]
    congr 1
    ring
  calc
    residualSupNorm Ω (choleskyResidual K z m)
      ≤ 8 * L * R / ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := hbound
    _ ≤ 8 * L * R / ((1 / 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
        div_le_div_of_nonneg_left h8LR_nonneg hden_pos hden_ge
    _ = 16 * L * R * ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by ring
    _ = 16 * L * R * (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by rw [hinv]

end CompletePivotingRate

end Papers.arxiv_2509_13582
