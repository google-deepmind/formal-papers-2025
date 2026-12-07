module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Daniela Lupu, Ion
   Necoara, "Coordinate projected gradient descent minimization and its application to
   orthogonal nonnegative matrix factorization", arXiv:2504.00770 (v1),
   https://arxiv.org/abs/2504.00770, DOI: https://doi.org/10.1109/CDC51059.2022.9992996.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00770.Defs
public import Papers.arxiv_2504_00770.Descent
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Cluster Point Analysis and Kurdyka--Łojasiewicz Convergence Rates for CPGD

Formalizes Section III and the Appendix convergence theory of Chorobura, Lupu, and Necoara
(`arXiv:2504.00770v1`):

1. **Cluster point set `Ω(x_0)` and Lemma 3 (`RCD_matrix_fact_cdc22_vers2.tex:335`)**: nonemptiness
   and compactness of `clusterSet x`, constancy of `F` on `clusterSet x`, stationarity
   `0 ∈ ∂ F(x^*)` for every `x^* ∈ clusterSet x`, and `dist(x_k, Ω(x_0)) → 0`.
2. **Lemma 4, Eqs. (13)-(16) (`RCD_matrix_fact_cdc22_vers2.tex:346-370`)**: explicit sublinear
   (`c = 1, α ∈ (0, 1)`), linear (`c > 0, α = 0`), and superlinear (`c > 0, α < 0`) convergence
   rates for nonnegative sequences satisfying `c Δ_{k+1}^{α+1} ≤ Δ_k - Δ_{k+1}`.
3. **Theorem 3 (`RCD_matrix_fact_cdc22_vers2.tex:380-398`)**: Kurdyka--Łojasiewicz descent
   recurrence and sublinear (`q ∈ (1, 2)`), linear (`q = 2`), and superlinear (`q > 2`)
   objective-value convergence rates for cyclic CPGD.

## Main declarations

- `Papers.arxiv_2504_00770.clusterSet`, `Papers.arxiv_2504_00770.clusterSet_def`,
  `Papers.arxiv_2504_00770.mem_clusterSet_iff`,
  `Papers.arxiv_2504_00770.clusterSet_cpgdSeq_properties`,
  `Papers.arxiv_2504_00770.tendsto_infDist_clusterSet_zero`.
- `Papers.arxiv_2504_00770.recurrence_sublinear_rate`,
  `Papers.arxiv_2504_00770.recurrence_linear_rate`,
  `Papers.arxiv_2504_00770.recurrence_superlinear_rate`.
- `Papers.arxiv_2504_00770.cpgdSeq_kl_recurrence`,
  `Papers.arxiv_2504_00770.cpgdSeq_kl_convergence_rates`,
  `Papers.arxiv_2504_00770.cpgdSeq_kl_convergence_rates_from_zero`.

## Source correspondence (`RCD_matrix_fact_cdc22_vers2.tex`)

- Lemma 3 (`RCD_matrix_fact_cdc22_vers2.tex:335`): `clusterSet`, `clusterSet_cpgdSeq_properties`,
  `tendsto_infDist_clusterSet_zero`.
- Lemma 4, Eqs. (13)-(16) (`RCD_matrix_fact_cdc22_vers2.tex:346-370`):
  `recurrence_sublinear_rate`, `recurrence_linear_rate`, `recurrence_superlinear_rate`.
- Theorem 3 (`RCD_matrix_fact_cdc22_vers2.tex:380-398`): `cpgdSeq_kl_recurrence`,
  `cpgdSeq_kl_convergence_rates`, `cpgdSeq_kl_convergence_rates_from_zero`.

## Formalization Notes

- Uses the corrected `2 H_{F,\max}^2` constant from Lemma 2 (`RCD_matrix_fact_cdc22_vers2.tex:377`).
- `cpgdSeq_kl_convergence_rates` introduces the KL neighborhood entry index `K₀` because
  Definition 1 (`RCD_matrix_fact_cdc22_vers2.tex:189-200`) applies only within `(δ, ε)` of
  `Ω(x₀)`; `cpgdSeq_kl_convergence_rates_from_zero` recovers `K₀ = 0` from `k = 0` when iterates
  stay in that neighborhood.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2504_00770

/-! ### Cluster Point Set `Ω(x₀)` and Lemma 3 -/

section ClusterSetAndLemma3

/-- The set `Ω(x₀)` of cluster (limit) points of a sequence `u : ℕ → H`. -/
def clusterSet {H : Type*} [TopologicalSpace H] (u : ℕ → H) : Set H :=
  {x | MapClusterPt x atTop u}

/-- Definitional unfolding of `clusterSet`. -/
theorem clusterSet_def {H : Type*} [TopologicalSpace H] (u : ℕ → H) :
    clusterSet u = {x | MapClusterPt x atTop u} := by rfl

/-- Membership characterization for `clusterSet`. -/
@[simp, grind =]
theorem mem_clusterSet_iff {H : Type*} [TopologicalSpace H] {u : ℕ → H} {x : H} :
    x ∈ clusterSet u ↔ MapClusterPt x atTop u := by rfl

end ClusterSetAndLemma3

end Papers.arxiv_2504_00770

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2504_00770

section ClusterSetHelpers

private theorem isClosed_clusterSet {H : Type*} [TopologicalSpace H] (u : ℕ → H) :
    IsClosed (clusterSet u) := by
  have heq : clusterSet u = ⋂ i : ℕ, closure (u '' Ici i) := by
    ext x
    simp only [mem_clusterSet_iff, mapClusterPt_atTop_iff_forall_mem_closure, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_closure

private theorem clusterSet_subset_of_eventually_mem {H : Type*} [TopologicalSpace H]
    {u : ℕ → H} {s : Set H} (hs : IsClosed s) (hu : ∀ᶠ k in atTop, u k ∈ s) :
    clusterSet u ⊆ s :=
  fun _ hx ↦ hs.mem_of_mapClusterPt hx hu

private theorem isCompact_clusterSet_of_isCompact {H : Type*} [TopologicalSpace H]
    {u : ℕ → H} {s : Set H} (hs_comp : IsCompact s) (hs_closed : IsClosed s)
    (hu : ∀ᶠ k in atTop, u k ∈ s) :
    IsCompact (clusterSet u) :=
  hs_comp.of_isClosed_subset (isClosed_clusterSet u)
    (clusterSet_subset_of_eventually_mem hs_closed hu)

private theorem nonempty_clusterSet_of_isCompact {H : Type*} [TopologicalSpace H]
    {u : ℕ → H} {s : Set H} (hs_comp : IsCompact s) (hu : ∀ k : ℕ, u k ∈ s) :
    (clusterSet u).Nonempty := by
  obtain ⟨x, _, hx⟩ := hs_comp.exists_mapClusterPt (f := atTop)
    (Filter.tendsto_principal.2 (Eventually.of_forall hu))
  exact ⟨x, hx⟩

private theorem exists_strictMono_tendsto_of_mem_clusterSet {H : Type*} [PseudoMetricSpace H]
    {u : ℕ → H} {xStar : H} (hx : xStar ∈ clusterSet u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ u (φ m)) atTop (𝓝 xStar) := by
  have hstep : ∀ n : ℕ, ∃ k ≥ n, dist (u k) xStar < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hkn, hk⟩ := Filter.frequently_atTop.1
      ((mapClusterPt_iff_frequently.1 hx) _ (Metric.ball_mem_nhds xStar hpos)) n
    exact ⟨k, hkn, Metric.mem_ball.1 hk⟩
  choose next hnext_ge hnext_dist using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun m prev ↦ next (max (prev + 1) (m + 1)))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hge := hnext_ge (max (φ m + 1) (m + 1))
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (le_max_left _ _)) hge
  have hφ_dist : ∀ m : ℕ, dist (u (φ m)) xStar < 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero => simpa [φ] using hnext_dist 0
    | succ m =>
        have h1 := hnext_dist (max (φ m + 1) (m + 1))
        have hle : (m : ℝ) + 1 + 1 ≤ (max (φ m + 1) (m + 1) : ℕ) + 1 := by
          have : m + 1 ≤ max (φ m + 1) (m + 1) := le_max_right _ _
          exact_mod_cast Nat.succ_le_succ this
        have hdiv : 1 / ((max (φ m + 1) (m + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((m + 1 : ℕ) + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast at hle ⊢; exact hle)
        exact h1.trans_le hdiv
  refine ⟨φ, hφ_strict, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, fun m hm ↦ ?_⟩
  have h1 : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hm_real : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
    have hmul : 1 < ε * (M : ℝ) := by linarith [(div_lt_iff₀ hε).1 hM]
    nlinarith
  exact (hφ_dist m).trans h1

private theorem tendsto_infDist_clusterSet_zero_of_isCompact {H : Type*} [PseudoMetricSpace H]
    {u : ℕ → H} {s : Set H} (hs_comp : IsCompact s) (hu : ∀ k : ℕ, u k ∈ s) :
    Tendsto (fun k ↦ Metric.infDist (u k) (clusterSet u)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hstep : ∀ n : ℕ, ∃ k ≥ n, ε ≤ dist (Metric.infDist (u k) (clusterSet u)) 0 :=
    fun n ↦ hfreq n
  choose next hnext_ge hnext_dist using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    exact Nat.lt_of_succ_le (hnext_ge (φ m + 1))
  have hφ_dist : ∀ m : ℕ, ε ≤ Metric.infDist (u (φ m)) (clusterSet u) := by
    intro m
    cases m with
    | zero =>
        have h0 := hnext_dist 0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h0
        exact h0
    | succ m =>
        have hm := hnext_dist (φ m + 1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hm
        exact hm
  obtain ⟨xStar, _, ψ, hψ_strict, hψ_tend⟩ := hs_comp.tendsto_subseq fun m ↦ hu (φ m)
  have hxStar_mem : xStar ∈ clusterSet u := by
    have hcomp_strict : StrictMono (φ ∘ ψ) := hφ_strict.comp hψ_strict
    have hcl : MapClusterPt xStar atTop (u ∘ (φ ∘ ψ)) := hψ_tend.mapClusterPt
    rw [mem_clusterSet_iff]
    rw [mapClusterPt_def] at hcl ⊢
    exact hcl.mono (Filter.map_mono hcomp_strict.tendsto_atTop)
  have hdist_tend : Tendsto (fun m ↦ dist (u (φ (ψ m))) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hψ_tend
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hdist_tend ε hε
  have hlt := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  have hle : Metric.infDist (u (φ (ψ M))) (clusterSet u) ≤ dist (u (φ (ψ M))) xStar :=
    Metric.infDist_le_dist_of_mem hxStar_mem
  linarith [hφ_dist (ψ M)]

section CPGDLemma3

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
private theorem isClosed_productSet_of_isClosed {Q : ∀ i : Fin N, Set (E i)}
    (hQ : ∀ i, IsClosed (Q i)) : IsClosed (Optimization.productSet Q) := by
  have heq : Optimization.productSet Q =
      ⋂ i : Fin N, (fun y : BlockVec E ↦ y.ofLp i) ⁻¹' Q i := by
    ext y
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ (hQ i).preimage (PiLp.continuous_apply 2 E i)

private theorem exists_subdiff_constants_of_assumption2 {f ψ : BlockVec E → ℝ}
    {Q : ∀ i : Fin N, Set (E i)} (A1 : Assumption1 f ψ Q)
    {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E} (A2 : Assumption2 A1 H_f_seq x₀)
    {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i) :
    ∃ (L : ℝ≥0) (L_psi_max H_F_max : ℝ),
      LipschitzOnWith L (gradient f) (Metric.closedBall 0 (2 * A2.R)) ∧
      0 ≤ L_psi_max ∧
      (∀ (i : Fin N) (y : BlockVec E), y ∈ Metric.closedBall 0 (2 * A2.R) →
        ∀ v : BlockVec E, ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤ L_psi_max * ‖v‖) ∧
      (∀ (k : ℕ) (i : Fin N),
        let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
          (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
        adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
          ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ H_F_max) := by
  let B₂ : Set (BlockVec E) := Metric.closedBall 0 (2 * A2.R)
  have hB₂_comp : IsCompact B₂ := isCompact_closedBall 0 (2 * A2.R)
  have hB₂_ne : B₂.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith [A2.R_pos])⟩
  obtain ⟨L, hL⟩ := A2.grad_f_lipschitzOn_bounded B₂ Metric.isBounded_closedBall
  have hgrad_psi_cd : ContDiff ℝ 1 (gradient ψ) := by
    have hgrad_eq : gradient ψ =
        fun y ↦ (InnerProductSpace.toDual ℝ (BlockVec E)).symm (fderiv ℝ ψ y) := rfl
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ (BlockVec E)).symm.contDiff).comp
      (A1.psi_contDiff.fderiv_right (by norm_num))
  have hfderiv_psi_cont : Continuous (fderiv ℝ (gradient ψ)) :=
    hgrad_psi_cd.continuous_fderiv one_ne_zero
  obtain ⟨M_psi, hM_psi⟩ := hB₂_comp.exists_bound_of_continuousOn
    (hfderiv_psi_cont.norm.continuousOn)
  let L_psi_max : ℝ := max M_psi 0
  have hLpsi_nn : 0 ≤ L_psi_max := le_max_right M_psi 0
  have hLpsi : ∀ (i : Fin N) (y : BlockVec E), y ∈ B₂ →
      ∀ v : BlockVec E, ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤ L_psi_max * ‖v‖ := by
    intro i y hy v
    have hproj : ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤
        ‖fderiv ℝ (gradient ψ) y v‖ := by
      rw [blockProj_apply]
      exact PiLp.norm_apply_le _ i
    have hop : ‖fderiv ℝ (gradient ψ) y v‖ ≤ ‖fderiv ℝ (gradient ψ) y‖ * ‖v‖ :=
      (fderiv ℝ (gradient ψ) y).le_opNorm v
    have hM_y : ‖fderiv ℝ (gradient ψ) y‖ ≤ M_psi := by
      simpa using hM_psi y hy
    have hnorm_y : ‖fderiv ℝ (gradient ψ) y‖ ≤ L_psi_max :=
      hM_y.trans (le_max_left M_psi 0)
    exact hproj.trans (hop.trans (mul_le_mul_of_nonneg_right hnorm_y (norm_nonneg v)))
  have hgrad_sum_cont : Continuous (gradient (fun z ↦ f z + ψ z)) := by
    have hpsi_diff : Differentiable ℝ ψ := A1.psi_contDiff.differentiable (by decide)
    have hgrad_f_cont : Continuous (gradient f) := by
      rw [continuous_iff_continuousAt]
      intro y
      obtain ⟨L_b, hL_b⟩ :=
        A2.grad_f_lipschitzOn_bounded (Metric.ball y 1) Metric.isBounded_ball
      exact hL_b.continuousOn.continuousAt (Metric.ball_mem_nhds y zero_lt_one)
    have heq : gradient (fun z ↦ f z + ψ z) = fun z ↦ gradient f z + gradient ψ z := by
      funext z
      have hsum : HasFDerivAt (fun w ↦ f w + ψ w)
          (InnerProductSpace.toDual ℝ (BlockVec E) (gradient f z) +
            InnerProductSpace.toDual ℝ (BlockVec E) (gradient ψ z)) z :=
        (A1.f_diff z).hasGradientAt.add (hpsi_diff z).hasGradientAt
      rw [← map_add] at hsum
      exact HasGradientAt.gradient hsum
    rw [heq]
    exact hgrad_f_cont.add hgrad_psi_cd.continuous
  obtain ⟨M_G, hM_G⟩ := hB₂_comp.exists_bound_of_continuousOn hgrad_sum_cont.norm.continuousOn
  let G_max : ℝ := max M_G 0
  have hG_nn : 0 ≤ G_max := le_max_right M_G 0
  have hG : ∀ (k : ℕ) (i : Fin N),
      ‖blockProj E i (gradient (fun z ↦ f z + ψ z)
        (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
          (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)))‖ ≤ G_max := by
    intro k i
    let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
      (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
    have hxki_mem : x_ki ∈ B₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_cpgdInnerState_le_two_mul_R A2 k i
    have hproj : ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤
        ‖gradient (fun z ↦ f z + ψ z) x_ki‖ := by
      rw [blockProj_apply]
      exact PiLp.norm_apply_le _ i
    have hM_x : ‖gradient (fun z ↦ f z + ψ z) x_ki‖ ≤ M_G := by
      simpa using hM_G x_ki hxki_mem
    exact hproj.trans (hM_x.trans (le_max_left M_G 0))
  obtain ⟨H_F_max, _, hHF_max⟩ := exists_HF_max_of_assumption2 A2 heta hHf hG_nn hG
  exact ⟨L, L_psi_max, H_F_max, hL, hLpsi_nn, hLpsi, hHF_max⟩

/-- **Lemma 3**: under `Assumption1` and `Assumption2` in finite-dimensional
block spaces, the cluster-point set `Ω(x₀) = clusterSet x` of the cyclic CPGD sequence is
nonempty and compact, `F` is constant on `Ω(x₀)` with value `F_lim = lim_{k → ∞} (f(x_k) + ψ(x_k))`,
and `0 ∈ ∂ F(x^*)` for every `x^* ∈ Ω(x₀)`. -/
theorem clusterSet_cpgdSeq_properties {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) (A2 : Assumption2 A1 H_f_seq x₀)
    {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    (clusterSet x).Nonempty ∧
      IsCompact (clusterSet x) ∧
      (∃ F_lim : ℝ,
        Tendsto (fun k ↦ f (x k) + ψ (x k)) atTop (𝓝 F_lim) ∧
        (∀ k : ℕ, F_lim ≤ f (x k) + ψ (x k)) ∧
        (∀ xStar ∈ clusterSet x,
          xStar ∈ Optimization.productSet Q ∧
          compositeObj f ψ Q xStar = (F_lim : EReal) ∧
          f xStar + ψ xStar = F_lim)) ∧
      (∀ xStar ∈ clusterSet x,
        (0 : BlockVec E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) xStar) := by
  intro x
  have hx_ball : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : BlockVec E) A2.R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact A2.seq_norm_le k
  have hcomp_ball : IsCompact (Metric.closedBall (0 : BlockVec E) A2.R) :=
    isCompact_closedBall 0 A2.R
  have hΩ_ne : (clusterSet x).Nonempty := nonempty_clusterSet_of_isCompact hcomp_ball hx_ball
  have hΩ_comp : IsCompact (clusterSet x) :=
    isCompact_clusterSet_of_isCompact hcomp_ball Metric.isClosed_closedBall
      (Eventually.of_forall hx_ball)
  have hx_mem_Q : ∀ k : ℕ, x k ∈ Optimization.productSet Q :=
    cpgdSeq_mem_productSet A1.Q_nonempty A1.Q_closed A1.Q_convex A1.p A1.HPsi H_f_seq hx₀
  -- Monotone convergence of `v k = f (x k) + ψ (x k)`
  let v : ℕ → ℝ := fun k ↦ f (x k) + ψ (x k)
  have hv_anti : Antitone v := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hdesc := cpgdSeq_descent A1 hx₀ heta hHf k
    have hnonneg : 0 ≤ (eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
    dsimp only [v, x] at hdesc ⊢
    linarith
  have hv_bdd : BddBelow (range v) := by
    obtain ⟨_, _, _, hmin⟩ := A1.exists_minimizer
    refine ⟨A1.FStar, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hmin (x k) (hx_mem_Q k)
  let F_lim : ℝ := ⨅ k : ℕ, v k
  have hv_tend : Tendsto v atTop (𝓝 F_lim) := tendsto_atTop_ciInf hv_anti hv_bdd
  have hv_ge : ∀ k : ℕ, F_lim ≤ v k := fun k ↦ ciInf_le hv_bdd k
  -- Step norms `‖x (k + 1) - x k‖ → 0`
  have hstep_sq_tend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
    have hdiff_tend : Tendsto (fun k ↦ v k - v (k + 1)) atTop (𝓝 0) := by
      simpa using hv_tend.sub (hv_tend.comp (tendsto_add_atTop_nat 1))
    have hscale_tend : Tendsto (fun k ↦ (2 / eta_min) * (v k - v (k + 1))) atTop (𝓝 0) := by
      simpa using hdiff_tend.const_mul (2 / eta_min)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale_tend
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    have hdesc := cpgdSeq_descent A1 hx₀ heta hHf k
    dsimp only [v, x] at hdesc ⊢
    have h1 : (eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ v k - v (k + 1) := by linarith
    calc ‖x (k + 1) - x k‖ ^ 2
        = (2 / eta_min) * ((eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2) := by field_simp [heta.ne']
      _ ≤ (2 / eta_min) * (v k - v (k + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_tend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hstep_sq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  -- Constancy of `F` on `clusterSet x`
  have hpsi_diff : Differentiable ℝ ψ := A1.psi_contDiff.differentiable (by decide)
  have hobj_cont : Continuous (fun y : BlockVec E ↦ f y + ψ y) :=
    A1.f_diff.continuous.add hpsi_diff.continuous
  have hconst : ∀ xStar ∈ clusterSet x,
      xStar ∈ Optimization.productSet Q ∧
      compositeObj f ψ Q xStar = (F_lim : EReal) ∧
      f xStar + ψ xStar = F_lim := by
    intro xStar hxStar
    obtain ⟨φ, hφ_strict, hφ_tend⟩ := exists_strictMono_tendsto_of_mem_clusterSet hxStar
    have hxStar_Q : xStar ∈ Optimization.productSet Q :=
      (isClosed_productSet_of_isClosed A1.Q_closed).mem_of_tendsto hφ_tend
        (Eventually.of_forall fun m ↦ hx_mem_Q (φ m))
    have hval1 : Tendsto (fun m ↦ v (φ m)) atTop (𝓝 (f xStar + ψ xStar)) :=
      (hobj_cont.tendsto xStar).comp hφ_tend
    have hval2 : Tendsto (fun m ↦ v (φ m)) atTop (𝓝 F_lim) :=
      hv_tend.comp hφ_strict.tendsto_atTop
    have heq_val : f xStar + ψ xStar = F_lim := tendsto_nhds_unique hval1 hval2
    exact ⟨hxStar_Q, by rw [compositeObj_of_mem hxStar_Q, heq_val], heq_val⟩
  -- Stationarity `0 ∈ ∂ F(x^*)` for every `x^* ∈ clusterSet x`
  have hstat : ∀ xStar ∈ clusterSet x,
      (0 : BlockVec E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) xStar := by
    obtain ⟨L, L_psi_max, H_F_max, hL, hLpsi_nn, hLpsi, hHF_max⟩ :=
      exists_subdiff_constants_of_assumption2 A1 A2 heta hHf
    have hHf_pos : ∀ (k : ℕ) (i : Fin N), 0 < H_f_seq k i := by
      intro k i
      have hLnn := A1.L_nonneg i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1 (x k))
      linarith [hHf k i]
    let C : ℝ := 4 * (N : ℝ) * (L : ℝ) ^ 2 + 4 * (N : ℝ) * L_psi_max ^ 2 + 2 * H_F_max ^ 2
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hcont_fderiv : ∀ y : BlockVec E,
        ContinuousAt (fderiv ℝ (fun z ↦ f z + ψ z)) y := by
      intro y
      obtain ⟨L_b, hL_b⟩ :=
        A2.grad_f_lipschitzOn_bounded (Metric.ball y 1) Metric.isBounded_ball
      have hgf : ContinuousAt (gradient f) y :=
        hL_b.continuousOn.continuousAt (Metric.ball_mem_nhds y zero_lt_one)
      have hgrad_psi_cd : ContDiff ℝ 1 (gradient ψ) := by
        have hgrad_eq : gradient ψ =
            fun z ↦ (InnerProductSpace.toDual ℝ (BlockVec E)).symm (fderiv ℝ ψ z) := rfl
        rw [hgrad_eq]
        exact ((InnerProductSpace.toDual ℝ (BlockVec E)).symm.contDiff).comp
          (A1.psi_contDiff.fderiv_right (by norm_num))
      have hsum_eq : fderiv ℝ (fun z ↦ f z + ψ z) =
          fun z ↦ InnerProductSpace.toDual ℝ (BlockVec E) (gradient f z + gradient ψ z) := by
        funext z
        have hfg : HasFDerivAt (fun w ↦ f w + ψ w)
            (InnerProductSpace.toDual ℝ (BlockVec E) (gradient f z) +
              InnerProductSpace.toDual ℝ (BlockVec E) (gradient ψ z)) z :=
          (A1.f_diff z).hasGradientAt.add (hpsi_diff z).hasGradientAt
        rw [← map_add] at hfg
        rw [HasFDerivAt.fderiv hfg]
      rw [hsum_eq]
      exact ((InnerProductSpace.toDual ℝ (BlockVec E)).continuous.continuousAt).comp
        (hgf.add hgrad_psi_cd.continuous.continuousAt)
    have hsub_ne : ∀ k : ℕ,
        (VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) (x (k + 1))).Nonempty := by
      intro k
      refine ⟨InnerProductSpace.toDual ℝ (BlockVec E)
        (gradient (fun z ↦ f z + ψ z) (x (k + 1))), ?_⟩
      have hnc := mem_limitingSubdiff_compositeObj_of_normalCone A1.f_diff hpsi_diff A1.Q_convex
        (hx_mem_Q (k + 1)) (hcont_fderiv (x (k + 1))) (g_i := fun _ ↦ 0) (fun _ _ _ ↦ by simp)
      have hzero : (∑ i : Fin N, blockInject E i (0 : E i)) = 0 := by
        simp only [map_zero, Finset.sum_const_zero]
      rw [hzero, add_zero] at hnc
      exact hnc
    have hex_ξ : ∀ k : ℕ,
        ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (compositeObj f ψ Q) (x (k + 1)),
          subdiffDist (compositeObj f ψ Q) (x (k + 1)) = dist 0 ξ :=
      fun k ↦ by
        rw [subdiffDist_def]
        exact (VariationalAnalysis.isClosed_limitingSubdiff
          (compositeObj f ψ Q) (x (k + 1))).exists_infDist_eq_dist (hsub_ne k) 0
    choose ξ hξ_mem hξ_dist using hex_ξ
    have hξ_tend : Tendsto ξ atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tend : Tendsto (fun k ↦ ‖ξ k - 0‖ ^ 2) atTop (𝓝 0) := by
        have hupper : Tendsto (fun k ↦ C * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
          simpa using hstep_sq_tend.const_mul C
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          hupper (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        rw [sub_zero, ← dist_zero_left, ← hξ_dist k]
        exact subdiffDist_sq_le_of_assumption2 A1 hx₀ A2 hHf_pos hL hLpsi_nn hLpsi hHF_max k
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    intro xStar hxStar
    obtain ⟨φ, hφ_strict, hφ_tend⟩ := exists_strictMono_tendsto_of_mem_clusterSet hxStar
    obtain ⟨hxStar_Q, hcomp_xStar, _⟩ := hconst xStar hxStar
    have hu_tend : Tendsto (fun m ↦ x (φ m + 1)) atTop (𝓝 xStar) := by
      have hdiff_tend : Tendsto (fun m ↦ x (φ m + 1) - x (φ m)) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.2
          ((hstep_tend.comp hφ_strict.tendsto_atTop).congr fun m ↦ by simp)
      simpa using hdiff_tend.add hφ_tend
    have hval_tend : Tendsto (fun m ↦ (compositeObj f ψ Q (x (φ m + 1))).toReal)
        atTop (𝓝 (compositeObj f ψ Q xStar).toReal) := by
      rw [hcomp_xStar, EReal.toReal_coe]
      exact (hv_tend.comp ((tendsto_add_atTop_nat 1).comp hφ_strict.tendsto_atTop)).congr
        fun m ↦ (compositeObj_toReal_of_mem (hx_mem_Q (φ m + 1))).symm
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto
      (compositeObj_ne_bot f ψ Q xStar)
      (by rw [hcomp_xStar]; exact EReal.coe_ne_top F_lim)
      (fun m ↦ hξ_mem (φ m))
      hu_tend
      hval_tend
      (hξ_tend.comp hφ_strict.tendsto_atTop)
  exact ⟨hΩ_ne, hΩ_comp, ⟨F_lim, hv_tend, hv_ge, hconst⟩, hstat⟩

/-- Distance from `x_k` to the cluster-point set `Ω(x₀) = clusterSet x` tends to `0`. -/
theorem tendsto_infDist_clusterSet_zero {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (A2 : Assumption2 A1 H_f_seq x₀) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    Tendsto (fun k ↦ Metric.infDist (x k) (clusterSet x)) atTop (𝓝 0) := by
  intro x
  refine tendsto_infDist_clusterSet_zero_of_isCompact
    (isCompact_closedBall (0 : BlockVec E) A2.R) fun k ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact A2.seq_norm_le k

end CPGDLemma3

end ClusterSetHelpers

/-! ### Lemma 4: Convergence Rates of Scalar Recurrences -/

section ScalarRecurrenceLemma4

private lemma sublinear_step_kernel {α a β u : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hβ_def : β = (α / (1 + α)) * Real.log (1 + a)) (hu_pos : 0 < u) (hu_le : u ≤ β) :
    (1 + u) ^ (1 + 1 / α) ≤ 1 + u + (a / β) * u := by
  have h1α : 0 < 1 + α := by linarith
  have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have hβ_pos : 0 < β := by rw [hβ_def]; positivity
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (1 + 1 / α) - (1 + t)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.add continuousOn_id)
    exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hg_deriv1 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g ((1 + 1 / α) * (1 + t) ^ (1 / α) - 1) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hpow := hlin.rpow_const (p := 1 + 1 / α) (Or.inl ht1.ne')
    have hexp : (1 + 1 / α) - 1 = 1 / α := by ring
    rw [hexp, one_mul] at hpow
    exact hpow.sub hlin
  have hg_deriv2 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (deriv g) ((1 + 1 / α) * (1 / α) * (1 + t) ^ (1 / α - 1)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hpow := (hlin.rpow_const (p := 1 / α) (Or.inl ht1.ne')).const_mul (1 + 1 / α)
    have hsub := hpow.sub_const (1 : ℝ)
    have heq_on : Set.EqOn (deriv g) (fun s : ℝ ↦ (1 + 1 / α) * (1 + s) ^ (1 / α) - 1) (Ioi 0) :=
      fun s hs ↦ (hg_deriv1 s hs).deriv
    have hcongr := hsub.congr_of_eventuallyEq (heq_on.eventuallyEq_of_mem (Ioi_mem_nhds ht))
    convert hcongr using 1
    ring
  have hg_conv : ConvexOn ℝ (Ici (0 : ℝ)) g := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) hg_cont ?_ ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (hg_deriv1 t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun t ht ↦ (hg_deriv2 t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have ht1 : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (hg_deriv2 t ht).deriv]
      positivity
  have hgu_le_gβ : g u ≤ (g β / β) * u := by
    have h1 : 0 ≤ 1 - u / β := sub_nonneg.2 ((div_le_one hβ_pos).2 hu_le)
    have h2 : 0 ≤ u / β := div_nonneg hu_pos.le hβ_pos.le
    have hsum : (1 - u / β) + u / β = 1 := sub_add_cancel 1 (u / β)
    have hcomb : (1 - u / β) * (0 : ℝ) + (u / β) * β = u := by
      rw [mul_zero, zero_add, div_mul_cancel₀ u hβ_pos.ne']
    have hc := hg_conv.2 (by simp : (0 : ℝ) ∈ Ici 0) hβ_pos.le h1 h2 hsum
    simp only [smul_eq_mul, hg0, mul_zero, zero_add] at hc
    rw [div_mul_cancel₀ u hβ_pos.ne'] at hc
    calc g u ≤ (u / β) * g β := hc
      _ = (g β / β) * u := by ring
  have hgβ_le_a : g β ≤ a := by
    have h1β : 0 < 1 + β := by linarith
    have h1βa : 0 < 1 + β + a := by linarith
    have hlog1 : Real.log (1 + β) ≤ β := by
      have := Real.log_le_sub_one_of_pos h1β
      linarith
    have hcoeff : 0 < (1 + α) / α := by positivity
    have hlog_pow : Real.log ((1 + β) ^ (1 + 1 / α)) ≤ Real.log (1 + β + a) := by
      rw [Real.log_rpow h1β]
      have hexp_eq : 1 + 1 / α = (1 + α) / α := by field_simp [hα.ne']; ring
      rw [hexp_eq]
      calc ((1 + α) / α) * Real.log (1 + β)
          ≤ ((1 + α) / α) * β := mul_le_mul_of_nonneg_left hlog1 hcoeff.le
        _ = Real.log (1 + a) := by
            rw [hβ_def]
            field_simp [hα.ne', h1α.ne']
        _ ≤ Real.log (1 + β + a) := Real.log_le_log (by linarith) (by linarith)
    have hpow_le : (1 + β) ^ (1 + 1 / α) ≤ 1 + β + a := by
      have hexp := Real.exp_le_exp.2 hlog_pow
      rwa [Real.exp_log (Real.rpow_pos_of_pos h1β _), Real.exp_log h1βa] at hexp
    dsimp [g]
    linarith
  have hslope : g β / β ≤ a / β := div_le_div_of_nonneg_right hgβ_le_a hβ_pos.le
  have hgu_le : g u ≤ (a / β) * u :=
    hgu_le_gβ.trans (mul_le_mul_of_nonneg_right hslope hu_pos.le)
  dsimp [g] at hgu_le
  linarith

/-- **Lemma 4(i)** (Eq. (14), `RCD_matrix_fact_cdc22_vers2.tex:346-358`): sublinear convergence
rate for `Δ_{k+1}^{α+1} ≤ Δ_k - Δ_{k+1}` with `c = 1` and `α ∈ (0, 1)`. -/
theorem recurrence_sublinear_rate {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hrec : ∀ k : ℕ, Δ (k + 1) ^ (α + 1) ≤ Δ k - Δ (k + 1)) (k : ℕ) :
    Δ k ≤ Δ 0 / (1 + (α * (k : ℝ) / (1 + α)) * Real.log (1 + Δ 0 ^ α)) ^ (1 / α) := by
  have hΔ_anti : ∀ m : ℕ, Δ (m + 1) ≤ Δ m := by
    intro m
    have hpow : 0 ≤ Δ (m + 1) ^ (α + 1) := Real.rpow_nonneg (hΔ_nonneg (m + 1)) (α + 1)
    linarith [hrec m]
  rcases (hΔ_nonneg 0).eq_or_lt with hΔ0_zero | hΔ0_pos
  · have hΔ_zero : ∀ m : ℕ, Δ m = 0 := by
      intro m
      induction m with
      | zero => exact hΔ0_zero.symm
      | succ m ih => exact le_antisymm ((hΔ_anti m).trans_eq ih) (hΔ_nonneg (m + 1))
    rw [hΔ_zero k, ← hΔ0_zero, zero_div]
  · let a : ℝ := Δ 0 ^ α
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hΔ0_pos α
    have h1α : 0 < 1 + α := by linarith [hα.1]
    have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
    let β : ℝ := (α / (1 + α)) * Real.log (1 + a)
    have hβ_pos : 0 < β := mul_pos (div_pos hα.1 h1α) hlog_pos
    let R : ℕ → ℝ := fun m ↦ Δ 0 / (1 + β * (m : ℝ)) ^ (1 / α)
    have hR_pos : ∀ m : ℕ, 0 < R m := fun m ↦
      div_pos hΔ0_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hmain : ∀ m : ℕ, Δ m ≤ R m := by
      intro m
      induction m with
      | zero =>
          simp [R]
      | succ m ih =>
          rcases (hΔ_nonneg (m + 1)).eq_or_lt with h0 | hpos
          · rw [← h0]; exact (hR_pos (m + 1)).le
          · -- Show `R m ≤ R (m + 1) + R (m + 1) ^ (α + 1)`
            let Bm : ℝ := 1 + β * (m : ℝ)
            let Bm1 : ℝ := 1 + β * ((m + 1 : ℕ) : ℝ)
            have hBm_ge1 : 1 ≤ Bm := by dsimp [Bm]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have hBm_pos : 0 < Bm := by linarith
            have hBm1_eq : Bm1 = Bm + β := by dsimp [Bm1, Bm]; push_cast; ring
            have hBm1_pos : 0 < Bm1 := by linarith
            let u : ℝ := β / Bm
            have hu_pos : 0 < u := div_pos hβ_pos hBm_pos
            have hu_le : u ≤ β := div_le_self hβ_pos.le hBm_ge1
            have h1u_eq : 1 + u = Bm1 / Bm := by
              dsimp [u]
              rw [hBm1_eq]
              field_simp [hBm_pos.ne']
            have h1u_pos : 0 < 1 + u := by linarith
            have hkernel := sublinear_step_kernel hα.1 ha_pos rfl hu_pos hu_le
            have hRm_eq : R m = Δ 0 * (1 + u) ^ (1 / α) / Bm1 ^ (1 / α) := by
              dsimp [R]
              have hBm_eq : Bm = Bm1 / (1 + u) := by
                rw [h1u_eq]; field_simp [hBm_pos.ne', hBm1_pos.ne']
              change Δ 0 / Bm ^ (1 / α) = _
              rw [hBm_eq, Real.div_rpow hBm1_pos.le h1u_pos.le, div_div_eq_mul_div]
            have hRm1_pow : R (m + 1) ^ (α + 1) = (a * Δ 0 / Bm1) / Bm1 ^ (1 / α) := by
              dsimp [R]
              change (Δ 0 / Bm1 ^ (1 / α)) ^ (α + 1) = _
              rw [Real.div_rpow hΔ0_pos.le (Real.rpow_nonneg hBm1_pos.le _),
                ← Real.rpow_mul hBm1_pos.le]
              have hexp1 : (1 / α) * (α + 1) = 1 / α + 1 := by field_simp [hα.1.ne']; ring
              rw [hexp1, Real.rpow_add hBm1_pos, Real.rpow_one,
                Real.rpow_add hΔ0_pos, Real.rpow_one]
              dsimp [a]
              field_simp [hBm1_pos.ne']
            have hR_step : R m ≤ R (m + 1) + R (m + 1) ^ (α + 1) := by
              rw [hRm_eq, hRm1_pow]
              change Δ 0 * (1 + u) ^ (1 / α) / Bm1 ^ (1 / α) ≤
                Δ 0 / Bm1 ^ (1 / α) + (a * Δ 0 / Bm1) / Bm1 ^ (1 / α)
              rw [← add_div]
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hBm1_pos.le _)
              have hscale : Δ 0 * (1 + u) ^ (1 / α) * (1 + u) ≤
                  Δ 0 * (1 + u + (a / β) * u) := by
                have hpow_mul : (1 + u) ^ (1 / α) * (1 + u) = (1 + u) ^ (1 + 1 / α) := by
                  rw [add_comm (1 : ℝ) (1 / α), Real.rpow_add h1u_pos, Real.rpow_one]
                rw [mul_assoc, hpow_mul]
                exact mul_le_mul_of_nonneg_left hkernel hΔ0_pos.le
              have hrhs_id : Δ 0 * (1 + u + (a / β) * u) = (Δ 0 + a * Δ 0 / Bm1) * (1 + u) := by
                have hu_bm1 : u / β = (1 + u) / Bm1 := by
                  dsimp [u]
                  rw [h1u_eq]
                  field_simp [hβ_pos.ne', hBm_pos.ne', hBm1_pos.ne']
                calc Δ 0 * (1 + u + (a / β) * u)
                    = Δ 0 * (1 + u) + a * Δ 0 * (u / β) := by ring
                  _ = Δ 0 * (1 + u) + a * Δ 0 * ((1 + u) / Bm1) := by rw [hu_bm1]
                  _ = (Δ 0 + a * Δ 0 / Bm1) * (1 + u) := by ring
              rw [hrhs_id] at hscale
              exact le_of_mul_le_mul_right hscale h1u_pos
            have hΔ_step : Δ (m + 1) + Δ (m + 1) ^ (α + 1) ≤ R (m + 1) + R (m + 1) ^ (α + 1) :=
              (by linarith [hrec m, ih] : Δ (m + 1) + Δ (m + 1) ^ (α + 1) ≤ R m).trans hR_step
            by_contra hlt
            push Not at hlt
            have hpow_lt : R (m + 1) ^ (α + 1) ≤ Δ (m + 1) ^ (α + 1) :=
              Real.rpow_le_rpow (hR_pos (m + 1)).le hlt.le (by linarith [hα.1])
            linarith
    have hk := hmain k
    dsimp [R, β, a] at hk
    have hrew : (α / (1 + α)) * Real.log (1 + Δ 0 ^ α) * (k : ℝ) =
        (α * (k : ℝ) / (1 + α)) * Real.log (1 + Δ 0 ^ α) := by ring
    rwa [hrew] at hk

/-- **Lemma 4(ii)** (Eq. (15), `RCD_matrix_fact_cdc22_vers2.tex:359-364`): linear convergence
rate and convergence to `0` for `c Δ_{k+1} ≤ Δ_k - Δ_{k+1}` (`c > 0`, `α = 0`). -/
theorem recurrence_linear_rate {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k)
    {c : ℝ} (hc : 0 < c)
    (hrec : ∀ k : ℕ, c * Δ (k + 1) ^ ((0 : ℝ) + 1) ≤ Δ k - Δ (k + 1)) :
    (∀ k : ℕ, Δ k ≤ (1 / (1 + c)) ^ k * Δ 0) ∧ Tendsto Δ atTop (𝓝 0) := by
  have h1c_pos : 0 < 1 + c := by linarith
  have hstep : ∀ k : ℕ, Δ (k + 1) ≤ (1 / (1 + c)) * Δ k := by
    intro k
    have hk := hrec k
    rw [zero_add, Real.rpow_one] at hk
    have hmul : (1 + c) * Δ (k + 1) ≤ Δ k := by linarith
    calc Δ (k + 1) = (1 / (1 + c)) * ((1 + c) * Δ (k + 1)) := by field_simp [h1c_pos.ne']
      _ ≤ (1 / (1 + c)) * Δ k := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hrate : ∀ k : ℕ, Δ k ≤ (1 / (1 + c)) ^ k * Δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc Δ (k + 1) ≤ (1 / (1 + c)) * Δ k := hstep k
          _ ≤ (1 / (1 + c)) * ((1 / (1 + c)) ^ k * Δ 0) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (1 / (1 + c)) ^ (k + 1) * Δ 0 := by rw [pow_succ']; ring
  have hq_lt : 1 / (1 + c) < 1 := (div_lt_one h1c_pos).2 (by linarith)
  have hpow_tend : Tendsto (fun k : ℕ ↦ (1 / (1 + c)) ^ k * Δ 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).mul_const (Δ 0)
  exact ⟨hrate, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend
    hΔ_nonneg hrate⟩

/-- **Lemma 4(iii)** (Eq. (16), `RCD_matrix_fact_cdc22_vers2.tex:365-370`): superlinear convergence
bound and convergence to `0` for `c Δ_{k+1}^{α+1} ≤ Δ_k - Δ_{k+1}` (`c > 0`, `α < 0`). -/
theorem recurrence_superlinear_rate {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k)
    {c α : ℝ} (hc : 0 < c) (_hα : α < 0)
    (hrec : ∀ k : ℕ, c * Δ (k + 1) ^ (α + 1) ≤ Δ k - Δ (k + 1)) :
    (∀ k : ℕ, 0 < Δ (k + 1) → Δ (k + 1) ≤ (1 / (1 + c * Δ (k + 1) ^ α)) * Δ k) ∧
      Tendsto Δ atTop (𝓝 0) := by
  have hrate : ∀ k : ℕ, 0 < Δ (k + 1) → Δ (k + 1) ≤ (1 / (1 + c * Δ (k + 1) ^ α)) * Δ k := by
    intro k hpos
    have hpow : Δ (k + 1) ^ (α + 1) = Δ (k + 1) ^ α * Δ (k + 1) := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hk := hrec k
    rw [hpow] at hk
    have hden_pos : 0 < 1 + c * Δ (k + 1) ^ α := by
      have := Real.rpow_pos_of_pos hpos α
      positivity
    have hmul : (1 + c * Δ (k + 1) ^ α) * Δ (k + 1) ≤ Δ k := by linarith
    calc Δ (k + 1) = (1 / (1 + c * Δ (k + 1) ^ α)) * ((1 + c * Δ (k + 1) ^ α) * Δ (k + 1)) := by
          field_simp [hden_pos.ne']
      _ ≤ (1 / (1 + c * Δ (k + 1) ^ α)) * Δ k :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have hΔ_anti : Antitone Δ := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hpow : 0 ≤ c * Δ (k + 1) ^ (α + 1) :=
      mul_nonneg hc.le (Real.rpow_nonneg (hΔ_nonneg (k + 1)) (α + 1))
    linarith [hrec k]
  have hΔ_bdd : BddBelow (range Δ) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hΔ_nonneg k⟩
  let L : ℝ := ⨅ k : ℕ, Δ k
  have hΔ_tend : Tendsto Δ atTop (𝓝 L) := tendsto_atTop_ciInf hΔ_anti hΔ_bdd
  have hL_nn : 0 ≤ L := le_ciInf hΔ_nonneg
  have hL_zero : L = 0 := by
    rcases hL_nn.eq_or_lt with h0 | hL_pos
    · exact h0.symm
    · exfalso
      have hpow_cont : ContinuousAt (fun t : ℝ ↦ c * t ^ (α + 1)) L :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hL_pos.ne'))
      have hlhs_tend : Tendsto (fun k ↦ c * Δ (k + 1) ^ (α + 1)) atTop
          (𝓝 (c * L ^ (α + 1))) :=
        (hpow_cont.tendsto).comp (hΔ_tend.comp (tendsto_add_atTop_nat 1))
      have hrhs_tend : Tendsto (fun k ↦ Δ k - Δ (k + 1)) atTop (𝓝 0) := by
        simpa using hΔ_tend.sub (hΔ_tend.comp (tendsto_add_atTop_nat 1))
      have hle := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hrec)
      have hpos : 0 < c * L ^ (α + 1) := mul_pos hc (Real.rpow_pos_of_pos hL_pos (α + 1))
      linarith
  rw [hL_zero] at hΔ_tend
  exact ⟨hrate, hΔ_tend⟩

end ScalarRecurrenceLemma4

/-! ### Theorem 3: Kurdyka--Łojasiewicz Convergence Rates for CPGD -/

section KLConvergenceTheorem1

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- **Fundamental KL-descent recurrence** combining Lemma 1 (`cpgdSeq_descent`), Lemma 2
(`subdiffDist_sq_le_of_assumption2`), and Definition 1 (`SatisfiesPaperKL`): for all `k ≥ K₀`
(with `K₀ = 0` whenever the trajectory enters the KL neighborhood at `k = 0`),
`D σ_q^{-2/q} (f(x_{k+1}) + ψ(x_{k+1}) - F_lim)^{2/q}` is bounded above by
`(f(x_k) + ψ(x_k)) - (f(x_{k+1}) + ψ(x_{k+1}))`.
-/
theorem cpgdSeq_kl_recurrence {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) (A2 : Assumption2 A1 H_f_seq x₀)
    {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i)
    {L : ℝ≥0} (hL : LipschitzOnWith L (gradient f) (Metric.closedBall 0 (2 * A2.R)))
    {L_psi_max : ℝ} (hLpsi_nn : 0 ≤ L_psi_max)
    (hLpsi : ∀ (i : Fin N) (y : BlockVec E), y ∈ Metric.closedBall 0 (2 * A2.R) →
      ∀ v : BlockVec E, ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤ L_psi_max * ‖v‖)
    {H_F_max : ℝ}
    (hHF_max : ∀ (k : ℕ) (i : Fin N),
      let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
      adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ H_F_max)
    {F_lim q σ_q δ ε : ℝ}
    (hF_lim : Tendsto (fun k ↦ f (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k) +
      ψ (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) atTop (𝓝 F_lim))
    (hKL : SatisfiesPaperKL (compositeObj f ψ Q)
      (clusterSet (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀)) F_lim q σ_q δ ε) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    let C := 4 * (N : ℝ) * (L : ℝ) ^ 2 + 4 * (N : ℝ) * L_psi_max ^ 2 + 2 * H_F_max ^ 2
    let D := eta_min / (2 * C)
    ∃ K₀ : ℕ,
      ((∀ k : ℕ, Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ ∧
        f (x (k + 1)) + ψ (x (k + 1)) < F_lim + ε) → K₀ = 0) ∧
      ∀ k : ℕ, K₀ ≤ k →
        D * σ_q ^ (- (2 / q)) * (f (x (k + 1)) + ψ (x (k + 1)) - F_lim) ^ (2 / q) ≤
          (f (x k) + ψ (x k) - F_lim) - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim) := by
  intro x C D
  obtain ⟨_, _, ⟨F_lim', hv_tend', hv_ge', _⟩, _⟩ :=
    clusterSet_cpgdSeq_properties A1 hx₀ A2 heta hHf
  have hF_eq : F_lim' = F_lim := tendsto_nhds_unique hv_tend' hF_lim
  subst hF_eq
  rw [satisfiesPaperKL_def] at hKL
  rcases hKL with ⟨_, _, hq, hσ, hδ, hε, hkl_ineq⟩
  have hHf_pos : ∀ (k : ℕ) (i : Fin N), 0 < H_f_seq k i := by
    intro k i
    have hLnn := A1.L_nonneg i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1 (x k))
    linarith [hHf k i]
  have hx_mem_Q : ∀ k : ℕ, x k ∈ Optimization.productSet Q :=
    cpgdSeq_mem_productSet A1.Q_nonempty A1.Q_closed A1.Q_convex A1.p A1.HPsi H_f_seq hx₀
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hstep_rec : ∀ k : ℕ,
      Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ →
      f (x (k + 1)) + ψ (x (k + 1)) < F_lim' + ε →
      D * σ_q ^ (- (2 / q)) * (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') ^ (2 / q) ≤
        (f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') := by
    intro k hdist_k hval_lt
    have hdesc := cpgdSeq_descent A1 hx₀ heta hHf k
    have hsub2 := subdiffDist_sq_le_of_assumption2 A1 hx₀ A2 hHf_pos hL hLpsi_nn hLpsi hHF_max k
    dsimp only [x] at hdesc hsub2 ⊢
    rcases hC_nn.eq_or_lt with hC0 | hC_pos
    · have hD0 : D = 0 := by dsimp [D]; rw [← hC0, mul_zero, div_zero]
      rw [hD0, zero_mul, zero_mul]
      have hnonneg : 0 ≤ (eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
      linarith
    · have hD_sub : D * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2 ≤
          (f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') := by
        have h1 : (eta_min / 2) * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2 ≤
            C * ((f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim')) := by
          calc (eta_min / 2) * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2
              ≤ (eta_min / 2) * (C * ‖x (k + 1) - x k‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsub2 (by positivity)
            _ = C * ((eta_min / 2) * ‖x (k + 1) - x k‖ ^ 2) := by ring
            _ ≤ C * ((f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim')) :=
                mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
        calc D * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2
            = ((eta_min / 2) * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2) / C := by
              dsimp [D]; field_simp [hC_pos.ne']
          _ ≤ (C * ((f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim'))) / C :=
              div_le_div_of_nonneg_right h1 hC_pos.le
          _ = (f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') :=
              mul_div_cancel_left₀ _ hC_pos.ne'
      have hδ_nn : 0 ≤ f (x (k + 1)) + ψ (x (k + 1)) - F_lim' := sub_nonneg.2 (hv_ge' (k + 1))
      rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
      · conv_lhs => rw [← hδ0]
        rw [Real.zero_rpow (by positivity), mul_zero]
        dsimp only [x] at hD_sub ⊢
        exact le_trans
          (mul_nonneg hD_nn (sq_nonneg (subdiffDist (compositeObj f ψ Q)
            (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ (k + 1))))) hD_sub
      · have hcomp_eq : compositeObj f ψ Q (x (k + 1)) =
            ((f (x (k + 1)) + ψ (x (k + 1)) : ℝ) : EReal) :=
          compositeObj_of_mem (hx_mem_Q (k + 1))
        have hkl_k := hkl_ineq (x (k + 1)) hdist_k
          (by rw [hcomp_eq]; exact EReal.coe_ne_bot _)
          (by rw [hcomp_eq]; exact EReal.coe_ne_top _)
          (by rw [hcomp_eq, EReal.toReal_coe]; linarith)
          (by rw [hcomp_eq, EReal.toReal_coe]; exact hval_lt)
        rw [hcomp_eq, EReal.toReal_coe] at hkl_k
        have hS_nn : 0 ≤ subdiffDist (compositeObj f ψ Q) (x (k + 1)) := subdiffDist_nonneg _ _
        have hdiv_le : σ_q⁻¹ * (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') ≤
            subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ q := by
          calc σ_q⁻¹ * (f (x (k + 1)) + ψ (x (k + 1)) - F_lim')
              ≤ σ_q⁻¹ * (σ_q * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ q) :=
                mul_le_mul_of_nonneg_left hkl_k (by positivity)
            _ = subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ q := by
                rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
        have hrpow_le := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ 2 / q)
        rw [Real.mul_rpow (by positivity) hδ_nn, Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le,
          ← Real.rpow_mul hS_nn, mul_div_cancel₀ 2 hq.ne', Real.rpow_two] at hrpow_le
        calc D * σ_q ^ (- (2 / q)) * (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') ^ (2 / q)
            = D * (σ_q ^ (- (2 / q)) * (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') ^ (2 / q)) := by
              ring
          _ ≤ D * subdiffDist (compositeObj f ψ Q) (x (k + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left hrpow_le hD_nn
          _ ≤ (f (x k) + ψ (x k) - F_lim') - (f (x (k + 1)) + ψ (x (k + 1)) - F_lim') := hD_sub
  by_cases hinit : ∀ k : ℕ, Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ ∧
      f (x (k + 1)) + ψ (x (k + 1)) < F_lim' + ε
  · exact ⟨0, fun _ ↦ rfl, fun k _ ↦ hstep_rec k (hinit k).1 (hinit k).2⟩
  · have hdist_tend := tendsto_infDist_clusterSet_zero A1 A2
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hdist_tend δ hδ
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1
      (hv_tend'.comp (tendsto_add_atTop_nat 1)) ε hε
    refine ⟨max K₁ K₂, fun h ↦ False.elim (hinit h), fun k hk ↦ ?_⟩
    have hd1 : Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ := by
      have h1 := hK₁ (k + 1) (Nat.le_succ_of_le ((le_max_left K₁ K₂).trans hk))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
      exact h1.le
    have hv1 : f (x (k + 1)) + ψ (x (k + 1)) < F_lim' + ε := by
      have h2 := hK₂ k ((le_max_right K₁ K₂).trans hk)
      dsimp only [Function.comp_apply] at h2
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hv_ge' (k + 1)))] at h2
      linarith
    exact hstep_rec k hd1 hv1

/-- **Theorem 3** (`RCD_matrix_fact_cdc22_vers2.tex:380-398`): under `Assumption1`,
`Assumption2`, and the Kurdyka--Łojasiewicz property (`SatisfiesPaperKL`) on
`Ω(x₀) = clusterSet x` with exponent `q > 0`, there exists `K₀ : ℕ` (with `K₀ = 0` when the
iterates stay in the KL neighborhood from `k = 0`) such that for all `k ≥ K₀`:
- **(i)** if `1 < q < 2`, `f(x_k) + ψ(x_k) - F_lim` decays sublinearly;
- **(ii)** if `q = 2`,
  `f(x_k) + ψ(x_k) - F_lim ≤ (σ_q / (σ_q + D))^{k - K₀} (f(x_{K₀}) + ψ(x_{K₀}) - F_lim)`;
- **(iii)** if `q > 2`, for `K₀ < k` with `F_lim < f(x_k) + ψ(x_k)`,
  `f(x_k) + ψ(x_k) - F_lim ≤ (f(x_{k-1}) + ψ(x_{k-1}) - F_lim) /`
  `(1 + D σ_q^{-2/q} (f(x_k) + ψ(x_k) - F_lim)^{(2-q)/q})`.
-/
theorem cpgdSeq_kl_convergence_rates {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (A1 : Assumption1 f ψ Q) {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) (A2 : Assumption2 A1 H_f_seq x₀)
    {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i)
    {L : ℝ≥0} (hL : LipschitzOnWith L (gradient f) (Metric.closedBall 0 (2 * A2.R)))
    {L_psi_max : ℝ} (hLpsi_nn : 0 ≤ L_psi_max)
    (hLpsi : ∀ (i : Fin N) (y : BlockVec E), y ∈ Metric.closedBall 0 (2 * A2.R) →
      ∀ v : BlockVec E, ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤ L_psi_max * ‖v‖)
    {H_F_max : ℝ}
    (hHF_max : ∀ (k : ℕ) (i : Fin N),
      let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
      adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ H_F_max)
    {F_lim q σ_q δ ε : ℝ}
    (hF_lim : Tendsto (fun k ↦ f (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k) +
      ψ (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) atTop (𝓝 F_lim))
    (hKL : SatisfiesPaperKL (compositeObj f ψ Q)
      (clusterSet (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀)) F_lim q σ_q δ ε) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    let C := 4 * (N : ℝ) * (L : ℝ) ^ 2 + 4 * (N : ℝ) * L_psi_max ^ 2 + 2 * H_F_max ^ 2
    let D := eta_min / (2 * C)
    ∃ K₀ : ℕ,
      ((∀ k : ℕ, Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ ∧
        f (x (k + 1)) + ψ (x (k + 1)) < F_lim + ε) → K₀ = 0) ∧
      (1 < q ∧ q < 2 → ∀ k : ℕ, K₀ ≤ k →
        f (x k) + ψ (x k) - F_lim ≤
          (f (x K₀) + ψ (x K₀) - F_lim) /
            (1 + ((2 - q) / 2) * ((k - K₀ : ℕ) : ℝ) *
              Real.log (1 + D * σ_q ^ (- (2 / q)) *
                (f (x K₀) + ψ (x K₀) - F_lim) ^ ((2 - q) / q))) ^ (q / (2 - q))) ∧
      (q = 2 → ∀ k : ℕ, K₀ ≤ k →
        f (x k) + ψ (x k) - F_lim ≤
          (σ_q / (σ_q + D)) ^ (k - K₀) * (f (x K₀) + ψ (x K₀) - F_lim)) ∧
      (2 < q → ∀ k : ℕ, K₀ < k → F_lim < f (x k) + ψ (x k) →
        f (x k) + ψ (x k) - F_lim ≤
          (f (x (k - 1)) + ψ (x (k - 1)) - F_lim) /
            (1 + D * σ_q ^ (- (2 / q)) *
              (f (x k) + ψ (x k) - F_lim) ^ ((2 - q) / q))) := by
  intro x C D
  obtain ⟨_, _, ⟨F_lim', hv_tend', hv_ge', _⟩, _⟩ :=
    clusterSet_cpgdSeq_properties A1 hx₀ A2 heta hHf
  have hF_eq : F_lim' = F_lim := tendsto_nhds_unique hv_tend' hF_lim
  subst hF_eq
  obtain ⟨K₀, hK₀_zero, hrec_K₀⟩ :=
    cpgdSeq_kl_recurrence A1 hx₀ A2 heta hHf hL hLpsi_nn hLpsi hHF_max hF_lim hKL
  rw [satisfiesPaperKL_def] at hKL
  rcases hKL with ⟨_, _, hq, hσ, _, _, _⟩
  let Δ : ℕ → ℝ := fun m ↦ f (x (K₀ + m)) + ψ (x (K₀ + m)) - F_lim'
  have hΔ_nonneg : ∀ m : ℕ, 0 ≤ Δ m := fun m ↦ sub_nonneg.2 (hv_ge' (K₀ + m))
  have hΔ_rec : ∀ m : ℕ, D * σ_q ^ (- (2 / q)) * Δ (m + 1) ^ (2 / q) ≤ Δ m - Δ (m + 1) := by
    intro m
    have h1 := hrec_K₀ (K₀ + m) (Nat.le_add_right K₀ m)
    have hadd : K₀ + m + 1 = K₀ + (m + 1) := by omega
    dsimp only [Δ]
    rwa [← hadd]
  have hD_nn : 0 ≤ D := by dsimp [D, C]; positivity
  let γ : ℝ := D * σ_q ^ (- (2 / q))
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  refine ⟨K₀, hK₀_zero, ?_, ?_, ?_⟩
  · -- Case (i): `1 < q ∧ q < 2`
    rintro ⟨hq1, hq2⟩ k hk
    let α : ℝ := (2 - q) / q
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_lt1 : α < 1 := by
      dsimp [α]
      rw [div_lt_one hq]
      linarith
    have hα1_eq : α + 1 = 2 / q := by dsimp [α]; field_simp [hq.ne']; ring
    have h1α_eq : 1 / α = q / (2 - q) := by dsimp [α]; field_simp [hq.ne', (sub_pos.2 hq2).ne']
    have hcoeff_k : α * ((k - K₀ : ℕ) : ℝ) / (1 + α) = ((2 - q) / 2) * ((k - K₀ : ℕ) : ℝ) := by
      dsimp [α]; field_simp [hq.ne', (sub_pos.2 hq2).ne']; ring
    rcases hγ_nn.eq_or_lt with hγ0 | hγ_pos
    · -- When `γ = 0`, `D = 0`, which forces `N = 0` and hence `Δ m = 0` for all `m`
      have hD0 : D = 0 := by
        rcases mul_eq_zero.1 hγ0.symm with hD | hσ0
        · exact hD
        · exact False.elim ((Real.rpow_pos_of_pos hσ (- (2 / q))).ne' hσ0)
      have hΔm_zero : ∀ m : ℕ, Δ m = 0 := by
        intro m
        have hN0 : N = 0 := by
          by_contra hN_ne
          have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
          let i₀ : Fin N := ⟨0, hN_pos⟩
          let x_0i := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq 0 i₀.1 (x 0)
          have hHf0_pos : 0 < H_f_seq 0 i₀ := by
            have := A1.L_nonneg i₀ x_0i
            linarith [hHf 0 i₀]
          have hHF_pos := adaptiveStepHF_pos A1.p (A1.H_psi_nonneg i₀) (norm_nonneg x_0i) hHf0_pos
            (norm_nonneg (blockProj E i₀ (gradient (fun z ↦ f z + ψ z) x_0i)))
          have hHF_le := hHF_max 0 i₀
          dsimp only [x] at hHF_le
          have hHF_max_pos : 0 < H_F_max := lt_of_lt_of_le hHF_pos hHF_le
          have hC_pos : 0 < C := by dsimp [C]; positivity
          have hD_pos : 0 < D := div_pos heta (by positivity)
          linarith
        have hconst_x : ∀ r : ℕ, x r = x₀ := by
          intro r
          induction r with
          | zero => exact cpgdSeq_zero f ψ Q A1.p A1.HPsi H_f_seq x₀
          | succ r ih =>
              ext j
              exact Fin.elim0 (hN0 ▸ j)
        have hv_const : ∀ r : ℕ, f (x r) + ψ (x r) = f x₀ + ψ x₀ :=
          fun r ↦ by rw [hconst_x r]
        have hlim_eq : f x₀ + ψ x₀ = F_lim' :=
          tendsto_nhds_unique (tendsto_const_nhds.congr fun r ↦ (hv_const r).symm) hv_tend'
        dsimp [Δ]
        rw [hv_const (K₀ + m), hlim_eq, sub_self]
      have hk_eq : K₀ + (k - K₀) = k := Nat.add_sub_of_le hk
      have hlhs : f (x k) + ψ (x k) - F_lim' = 0 := by
        rw [← hk_eq]; exact hΔm_zero (k - K₀)
      have hrhs0 : f (x K₀) + ψ (x K₀) - F_lim' = 0 := by
        simpa [Δ] using hΔm_zero 0
      rw [hlhs, hrhs0, zero_div]
    · -- Main case `0 < γ`: rescale `Δ' m = γ ^ (1 / α) * Δ m`
      let scale : ℝ := γ ^ (1 / α)
      have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hγ_pos (1 / α)
      let Δ' : ℕ → ℝ := fun m ↦ scale * Δ m
      have hΔ'_nn : ∀ m : ℕ, 0 ≤ Δ' m := fun m ↦ mul_nonneg hscale_pos.le (hΔ_nonneg m)
      have hΔ'_rec : ∀ m : ℕ, Δ' (m + 1) ^ (α + 1) ≤ Δ' m - Δ' (m + 1) := by
        intro m
        dsimp [Δ', scale]
        rw [Real.mul_rpow (Real.rpow_nonneg hγ_pos.le _) (hΔ_nonneg (m + 1)),
          ← Real.rpow_mul hγ_pos.le]
        have hexp : (1 / α) * (α + 1) = 1 + 1 / α := by field_simp [hα_pos.ne']
        rw [hexp, Real.rpow_add hγ_pos, Real.rpow_one, hα1_eq]
        calc γ * γ ^ (1 / α) * Δ (m + 1) ^ (2 / q)
            = γ ^ (1 / α) * (γ * Δ (m + 1) ^ (2 / q)) := by ring
          _ ≤ γ ^ (1 / α) * (Δ m - Δ (m + 1)) :=
              mul_le_mul_of_nonneg_left (hΔ_rec m) (Real.rpow_nonneg hγ_pos.le _)
          _ = γ ^ (1 / α) * Δ m - γ ^ (1 / α) * Δ (m + 1) := by ring
      have hsub := recurrence_sublinear_rate hΔ'_nn ⟨hα_pos, hα_lt1⟩ hΔ'_rec (k - K₀)
      have hk_eq : K₀ + (k - K₀) = k := Nat.add_sub_of_le hk
      have hΔ_at_k : Δ (k - K₀) = f (x k) + ψ (x k) - F_lim' := by
        dsimp [Δ]; rw [hk_eq]
      have hΔ_at_0 : Δ 0 = f (x K₀) + ψ (x K₀) - F_lim' := by simp [Δ]
      have hpow_simplify : Δ' 0 ^ α = γ * Δ 0 ^ α := by
        dsimp [Δ', scale]
        rw [Real.mul_rpow (Real.rpow_nonneg hγ_pos.le _) (hΔ_nonneg 0),
          ← Real.rpow_mul hγ_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      dsimp [Δ'] at hsub
      rw [hpow_simplify, hΔ_at_k, hΔ_at_0, hcoeff_k, h1α_eq] at hsub
      have hmul_div : scale * (f (x K₀) + ψ (x K₀) - F_lim') /
          (1 + ((2 - q) / 2) * ((k - K₀ : ℕ) : ℝ) *
            Real.log (1 + γ * (f (x K₀) + ψ (x K₀) - F_lim') ^ α)) ^ (q / (2 - q)) =
          scale * ((f (x K₀) + ψ (x K₀) - F_lim') /
            (1 + ((2 - q) / 2) * ((k - K₀ : ℕ) : ℝ) *
              Real.log (1 + γ * (f (x K₀) + ψ (x K₀) - F_lim') ^ α)) ^ (q / (2 - q))) := by ring
      rw [hmul_div] at hsub
      exact le_of_mul_le_mul_left hsub hscale_pos
  · -- Case (ii): `q = 2`
    rintro rfl k hk
    have h2q : (2 : ℝ) / 2 = (0 : ℝ) + 1 := by norm_num
    have hσ_pow : σ_q ^ (- ((2 : ℝ) / 2)) = σ_q⁻¹ := by
      have : - ((2 : ℝ) / 2) = (-1 : ℝ) := by norm_num
      rw [this, Real.rpow_neg_one]
    have hrec2 : ∀ m : ℕ, (D * σ_q⁻¹) * Δ (m + 1) ^ ((0 : ℝ) + 1) ≤ Δ m - Δ (m + 1) := by
      intro m
      have hm := hΔ_rec m
      conv_lhs at hm => rw [hσ_pow]
      rw [h2q] at hm
      exact hm
    have hk_eq : K₀ + (k - K₀) = k := Nat.add_sub_of_le hk
    have hΔ_at_k : Δ (k - K₀) = f (x k) + ψ (x k) - F_lim' := by
      dsimp [Δ]; rw [hk_eq]
    have hΔ_at_0 : Δ 0 = f (x K₀) + ψ (x K₀) - F_lim' := by simp [Δ]
    rcases (mul_nonneg hD_nn (inv_nonneg.2 hσ.le)).eq_or_lt with hc0 | hc_pos
    · have hD0 : D = 0 := by
        rcases mul_eq_zero.1 hc0.symm with hD | hinv
        · exact hD
        · exact False.elim ((inv_pos.2 hσ).ne' hinv)
      have hΔ_le0 : Δ (k - K₀) ≤ Δ 0 := by
        have hanti : ∀ m : ℕ, Δ (m + 1) ≤ Δ m := by
          intro m
          have hpow : 0 ≤ D * σ_q⁻¹ * Δ (m + 1) ^ ((0 : ℝ) + 1) :=
            mul_nonneg (mul_nonneg hD_nn (inv_nonneg.2 hσ.le)) (Real.rpow_nonneg (hΔ_nonneg _) _)
          linarith [hrec2 m]
        induction (k - K₀) with
        | zero => exact le_rfl
        | succ m ih => exact (hanti m).trans ih
      rw [← hΔ_at_k, ← hΔ_at_0, hD0, add_zero, div_self hσ.ne', one_pow, one_mul]
      exact hΔ_le0
    · obtain ⟨hrate, _⟩ := recurrence_linear_rate hΔ_nonneg hc_pos hrec2
      have hlin := hrate (k - K₀)
      have hratio : 1 / (1 + D * σ_q⁻¹) = σ_q / (σ_q + D) := by
        have hsum_pos : 0 < σ_q + D := by linarith
        field_simp [hσ.ne', hsum_pos.ne']
      rw [hratio, hΔ_at_k, hΔ_at_0] at hlin
      exact hlin
  · -- Case (iii): `2 < q`
    intro hq2 k hk_gt hval_gt
    let α : ℝ := (2 - q) / q
    have hα_neg : α < 0 := by
      dsimp [α]
      exact div_neg_of_neg_of_pos (by linarith) hq
    have hα1_eq : α + 1 = 2 / q := by dsimp [α]; field_simp [hq.ne']; ring
    let m : ℕ := k - 1 - K₀
    have hm_prev : K₀ + m = k - 1 := by omega
    have hm_curr : K₀ + (m + 1) = k := by omega
    have hΔ_curr_pos : 0 < Δ (m + 1) := by
      dsimp [Δ]; rw [hm_curr]; linarith
    have hrec3 : ∀ r : ℕ, (D * σ_q ^ (- (2 / q))) * Δ (r + 1) ^ (α + 1) ≤ Δ r - Δ (r + 1) := by
      intro r
      rw [hα1_eq]
      exact hΔ_rec r
    rcases hγ_nn.eq_or_lt with hγ0 | hγ_pos
    · have hm := hΔ_rec m
      have hzero : D * σ_q ^ (- (2 / q)) = 0 := hγ0.symm
      rw [hzero, zero_mul] at hm
      have hle_prev : Δ (m + 1) ≤ Δ m := by linarith
      dsimp [Δ] at hle_prev
      rw [hm_curr, hm_prev] at hle_prev
      have hden1 : 1 + D * σ_q ^ (- (2 / q)) *
          (f (x k) + ψ (x k) - F_lim') ^ ((2 - q) / q) = 1 := by
        rw [hzero, zero_mul, add_zero]
      rw [hden1, div_one]
      exact hle_prev
    · obtain ⟨hrate, _⟩ := recurrence_superlinear_rate hΔ_nonneg hγ_pos hα_neg hrec3
      have hsup := hrate m hΔ_curr_pos
      dsimp [Δ] at hsup
      rw [hm_curr, hm_prev, one_div_mul_eq_div] at hsup
      exact hsup

/-- **Corollary of Theorem 3** (`RCD_matrix_fact_cdc22_vers2.tex:380-398` from `k = 0`): when the
iterates remain within the Kurdyka--Łojasiewicz neighborhood `dist(x_{k+1}, Ω(x₀)) ≤ δ` and
`f(x_{k+1}) + ψ(x_{k+1}) < F_lim + ε` for all `k ≥ 0`, Theorem 3 holds with `K₀ = 0` directly from
the initial point `x₀`. -/
theorem cpgdSeq_kl_convergence_rates_from_zero {f ψ : BlockVec E → ℝ}
    {Q : ∀ i : Fin N, Set (E i)} (A1 : Assumption1 f ψ Q)
    {H_f_seq : ℕ → Fin N → ℝ} {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) (A2 : Assumption2 A1 H_f_seq x₀)
    {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin N),
      (A1.L i (cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) + eta_min) / 2 ≤ H_f_seq k i)
    {L : ℝ≥0} (hL : LipschitzOnWith L (gradient f) (Metric.closedBall 0 (2 * A2.R)))
    {L_psi_max : ℝ} (hLpsi_nn : 0 ≤ L_psi_max)
    (hLpsi : ∀ (i : Fin N) (y : BlockVec E), y ∈ Metric.closedBall 0 (2 * A2.R) →
      ∀ v : BlockVec E, ‖blockProj E i (fderiv ℝ (gradient ψ) y v)‖ ≤ L_psi_max * ‖v‖)
    {H_F_max : ℝ}
    (hHF_max : ∀ (k : ℕ) (i : Fin N),
      let x_ki := cpgdInnerState f ψ Q A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)
      adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj E i (gradient (fun z ↦ f z + ψ z) x_ki)‖ ≤ H_F_max)
    {F_lim q σ_q δ ε : ℝ}
    (hF_lim : Tendsto (fun k ↦ f (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k) +
      ψ (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀ k)) atTop (𝓝 F_lim))
    (hKL : SatisfiesPaperKL (compositeObj f ψ Q)
      (clusterSet (cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀)) F_lim q σ_q δ ε)
    (hinit : ∀ k : ℕ,
      let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
      Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ ∧
        f (x (k + 1)) + ψ (x (k + 1)) < F_lim + ε) :
    let x := cpgdSeq f ψ Q A1.p A1.HPsi H_f_seq x₀
    let C := 4 * (N : ℝ) * (L : ℝ) ^ 2 + 4 * (N : ℝ) * L_psi_max ^ 2 + 2 * H_F_max ^ 2
    let D := eta_min / (2 * C)
    (1 < q ∧ q < 2 → ∀ k : ℕ,
      f (x k) + ψ (x k) - F_lim ≤
        (f (x 0) + ψ (x 0) - F_lim) /
          (1 + ((2 - q) / 2) * (k : ℝ) *
            Real.log (1 + D * σ_q ^ (- (2 / q)) *
              (f (x 0) + ψ (x 0) - F_lim) ^ ((2 - q) / q))) ^ (q / (2 - q))) ∧
    (q = 2 → ∀ k : ℕ,
      f (x k) + ψ (x k) - F_lim ≤
        (σ_q / (σ_q + D)) ^ k * (f (x 0) + ψ (x 0) - F_lim)) ∧
    (2 < q → ∀ k : ℕ, 0 < k → F_lim < f (x k) + ψ (x k) →
      f (x k) + ψ (x k) - F_lim ≤
        (f (x (k - 1)) + ψ (x (k - 1)) - F_lim) /
          (1 + D * σ_q ^ (- (2 / q)) *
            (f (x k) + ψ (x k) - F_lim) ^ ((2 - q) / q))) := by
  intro x C D
  obtain ⟨K₀, hK₀, h1, h2, h3⟩ :=
    cpgdSeq_kl_convergence_rates A1 hx₀ A2 heta hHf hL hLpsi_nn hLpsi hHF_max hF_lim hKL
  have hK0_eq : K₀ = 0 := hK₀ hinit
  subst hK0_eq
  refine ⟨fun hq k ↦ ?_, fun hq k ↦ ?_, fun hq k hk hval ↦ h3 hq k hk hval⟩
  · have h1' := h1 hq k (Nat.zero_le k)
    dsimp only [x, C, D]
    simp only [Nat.sub_zero, cpgdSeq_zero] at h1' ⊢
    exact h1'
  · have h2' := h2 hq k (Nat.zero_le k)
    dsimp only [x, C, D]
    simp only [Nat.sub_zero, cpgdSeq_zero] at h2' ⊢
    exact h2'

end KLConvergenceTheorem1

end Papers.arxiv_2504_00770
