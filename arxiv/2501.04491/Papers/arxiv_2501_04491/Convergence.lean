module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2501_04491.AbstractInertialKL
public import Papers.arxiv_2501_04491.ConvergenceLemmas
public import Papers.arxiv_2501_04491.LyapunovKL

/-!
# Relative Error, Stationarity, and Global Convergence of FITS³

This module completes the convergence analysis of the `FITS³` algorithm (Section 4 of
`FITS3-group.tex`):

1. **Lemma 5**: explicit relative-error subgradient
   bounds on `∂ℰ(x^{k+1})` and `∂ℋ(x^{k+1}, x^k)` with the paper's exact constants
   `Γ₁`, `Γ₂`, `Γ₃`, covering both `p > 1` and `p = 1` (including the coordinatewise clamping
   construction for inactive coordinates inside active groups when `p = 1`).
2. **Lemma 6**: every accumulation point of a `FITS³`
   sequence is a limiting-subdifferential stationary point of `ℰ`.
3. **Theorem 2**: global convergence of the entire `FITS³`
   sequence `{x^k}` to a stationary point `x⋆` of `ℰ` with finite trajectory length
   `∑_{k=0}^∞ ‖x^{k+1} - x^k‖₂ < ∞` under the Kurdyka–Łojasiewicz property of `ℋ`.
4. **Remark 4 unconditional convergence corollaries and joint non-vacuity**: unconditional global
   convergence for semialgebraic objectives and rational `ℓ₂`–`ℓ_{p,q}` models (in particular the
   exact closed-form `p = 1` and `p = 2` `FITS³` sequences), plus an explicit non-degenerate
   intended-domain witness instantiating all hypotheses jointly.

## Main declarations

* Relative error constants and Lemma 5:
  `Papers.arxiv_2501_04491.relErrGamma1`,
  `Papers.arxiv_2501_04491.relErrGamma2`,
  `Papers.arxiv_2501_04491.relErrGamma3`,
  `Papers.arxiv_2501_04491.lemma_relative_error_condition`.
* Lemma 6:
  `Papers.arxiv_2501_04491.lemma_stationary_point`,
  `Papers.arxiv_2501_04491.exists_stationary_cluster_point`.
* Theorem 2:
  `Papers.arxiv_2501_04491.thm_global_convergence`,
  `Papers.arxiv_2501_04491.thm_global_convergence_withLp`.
* Remark 4 unconditional corollaries and joint non-vacuity:
  `Papers.arxiv_2501_04491.thm_global_convergence_of_isSemialgebraicEReal`,
  `Papers.arxiv_2501_04491.thm_global_convergence_rat_rpow`,
  `Papers.arxiv_2501_04491.thm_global_convergence_exactSeqL1_rat_rpow`,
  `Papers.arxiv_2501_04491.thm_global_convergence_exactSeqL2_rat_rpow`,
  `Papers.arxiv_2501_04491.exists_nontrivial_fits3_global_convergence_witness`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Eq. (36) and Lemma 5 (`FITS3-group.tex`, lines 1366–1651): `relErrGamma1`, `relErrGamma2`,
  `relErrGamma3`, `lemma_relative_error_condition`.
* Lemma 6 (`FITS3-group.tex`, lines 1653–1662): `lemma_stationary_point`,
  `exists_stationary_cluster_point`.
* Theorem 2 (`FITS3-group.tex`, lines 1668–1674): `thm_global_convergence`,
  `thm_global_convergence_withLp`.
* Remark 4 (`FITS3-group.tex`, lines 1775–1781): `thm_global_convergence_of_isSemialgebraicEReal`,
  `thm_global_convergence_rat_rpow`, `thm_global_convergence_exactSeqL1_rat_rpow`,
  `thm_global_convergence_exactSeqL2_rat_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology VariationalAnalysis
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### 1. Relative Error Constants and Lemma 5 -/

section Lemma4_3

/-- Relative-error constant `Γ₁` of Lemma 5 (`FITS3-group.tex`, line 1385). -/
def relErrGamma1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (α p β ε Lc : ℝ) : ℝ :=
  max
    ((gramOpNorm A + β + α * normSuccConst n (p - 1) ^ (p - 1) * Lc + β * ε / 2) *
      Real.sqrt (n : ℝ))
    ((gramOpNorm A + β + β * ε / 2 + (n : ℝ) * α * Lc) * Real.sqrt (n : ℝ))

/-- Relative-error constant `Γ₂ = (‖Aᵀ A‖₂ + β) √n` of Lemma 5
(`FITS3-group.tex`, line 1386). -/
def relErrGamma2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) : ℝ :=
  (gramOpNorm A + β) * Real.sqrt (n : ℝ)

/-- Relative-error constant `Γ₃ = Γ₁ + √2 β (1 - ε)` of Lemma 5
(`FITS3-group.tex`, line 1386). -/
def relErrGamma3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (α p β ε Lc : ℝ) : ℝ :=
  relErrGamma1 A α p β ε Lc + Real.sqrt 2 * β * (1 - ε)

/-- Definitional unfolding of `relErrGamma1`. -/
theorem relErrGamma1_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (α p β ε Lc : ℝ) :
    relErrGamma1 A α p β ε Lc =
      max
        ((gramOpNorm A + β + α * normSuccConst n (p - 1) ^ (p - 1) * Lc + β * ε / 2) *
          Real.sqrt (n : ℝ))
        ((gramOpNorm A + β + β * ε / 2 + (n : ℝ) * α * Lc) * Real.sqrt (n : ℝ)) := by rfl

/-- Definitional unfolding of `relErrGamma2`. -/
theorem relErrGamma2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    relErrGamma2 A β = (gramOpNorm A + β) * Real.sqrt (n : ℝ) := by rfl

/-- Definitional unfolding of `relErrGamma3`. -/
theorem relErrGamma3_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (α p β ε Lc : ℝ) :
    relErrGamma3 A α p β ε Lc = relErrGamma1 A α p β ε Lc + Real.sqrt 2 * β * (1 - ε) := by rfl

/-- Comparison `relErrGamma2 ≤ relErrGamma1` under nonnegative parameters. -/
theorem relErrGamma2_le_relErrGamma1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {α p β ε Lc : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hLc : 0 ≤ Lc) :
    relErrGamma2 A β ≤ relErrGamma1 A α p β ε Lc := by
  rw [relErrGamma2_def, relErrGamma1_def]
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 0 ≤ β * ε / 2 := by positivity
  have h2 : 0 ≤ (n : ℝ) * α * Lc := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hα) hLc
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Comparison `relErrGamma2 ≤ relErrGamma3` under nonnegative parameters and `ε ≤ 1`. -/
theorem relErrGamma2_le_relErrGamma3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {α p β ε Lc : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hLc : 0 ≤ Lc) :
    relErrGamma2 A β ≤ relErrGamma3 A α p β ε Lc := by
  rw [relErrGamma3_def]
  have h1 := relErrGamma2_le_relErrGamma1 A (p := p) hα hβ hε0 hLc
  have h2 : 0 ≤ Real.sqrt 2 * β * (1 - ε) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hβ) (sub_nonneg.mpr hε1)
  linarith

private lemma abs_clamp_sub_le {a b η : ℝ} (hb : 0 ≤ b) (hη : |η| ≤ a) :
    ∃ ξ : ℝ, |ξ| ≤ b ∧ |ξ - η| ≤ |b - a| := by
  rcases le_or_gt a b with hab | hba
  · exact ⟨η, hη.trans hab, by simp⟩
  · refine ⟨max (-b) (min b η), ?_, ?_⟩
    · rw [abs_le]
      constructor
      · exact le_max_left (-b) _
      · exact max_le (by linarith) (min_le_left b η)
    · rw [abs_of_neg (sub_neg.mpr hba), neg_sub]
      rw [abs_le] at hη ⊢
      rcases le_total η (-b) with hlo | hge
      · have hmin : min b η = η := min_eq_right (by linarith)
        have hmax : max (-b) (min b η) = -b := by rw [hmin]; exact max_eq_left hlo
        rw [hmax]; constructor <;> linarith
      · rcases le_total η b with hmid | hhi
        · have hmin : min b η = η := min_eq_right hmid
          have hmax : max (-b) (min b η) = η := by rw [hmin]; exact max_eq_right hge
          rw [hmax]; constructor <;> linarith
        · have hmin : min b η = b := min_eq_left hhi
          have hmax : max (-b) (min b η) = b := by rw [hmin]; exact max_eq_right (by linarith)
          rw [hmax]; constructor <;> linarith

private lemma blockEquiv_symm_coord {n r : ℕ} (G : GroupPartition n r)
    (u : ∀ i : Fin r, EuclideanSpace ℝ (G.group i)) (i : Fin r) (j : G.group i) :
    G.blockEquiv.symm u j.1 = u i j := by
  have hres : G.restrictGroup i (G.blockEquiv.symm u) = u i := by
    rw [← G.blockEquiv_apply, G.blockEquiv.apply_symm_apply]
  have hj := congr_arg (fun v : EuclideanSpace ℝ (G.group i) ↦ v j) hres
  simpa only [G.restrictGroup_apply] using hj

private lemma lpNorm_sub_one_mul_le_normSuccConst {n r : ℕ} (G : GroupPartition n r)
    {p : ℝ} (hp : 1 < p) (i : Fin r) (v : EuclideanSpace ℝ (G.group i)) (hv : v ≠ 0) :
    lpNorm p (fun j ↦ v j) ^ (1 - p) * ∑ j : G.group i, |v j| ^ (p - 1) ≤
      normSuccConst n (p - 1) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hnorm_pos : 0 < lpNorm p (fun j ↦ v j) := (lpNorm_pos_iff hp0).mpr fun h0 ↦
    hv (by ext j; exact congr_fun h0 j)
  have hcard : Fintype.card (G.group i) ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ (G.group i)).trans_eq (Fintype.card_fin n)
  have hcmp : lpNorm (p - 1) (fun j ↦ v j) ≤
      normSuccConst n (p - 1) * lpNorm p (fun j ↦ v j) := by
    simpa only [sub_add_cancel] using lpNorm_le_normSuccConst_mul hcard hp1 (fun j ↦ v j)
  have hpow : ∑ j : G.group i, |v j| ^ (p - 1) ≤
      normSuccConst n (p - 1) ^ (p - 1) * lpNorm p (fun j ↦ v j) ^ (p - 1) := by
    rw [← lpNorm_rpow hp1, ← Real.mul_rpow (normSuccConst_pos n (p - 1)).le (lpNorm_nonneg p _)]
    exact Real.rpow_le_rpow (lpNorm_nonneg (p - 1) _) hcmp hp1.le
  have hprod : lpNorm p (fun j ↦ v j) ^ (1 - p) * lpNorm p (fun j ↦ v j) ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hnorm_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
  calc lpNorm p (fun j ↦ v j) ^ (1 - p) * ∑ j : G.group i, |v j| ^ (p - 1)
      ≤ lpNorm p (fun j ↦ v j) ^ (1 - p) *
          (normSuccConst n (p - 1) ^ (p - 1) * lpNorm p (fun j ↦ v j) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hnorm_pos.le _)
    _ = normSuccConst n (p - 1) ^ (p - 1) *
          (lpNorm p (fun j ↦ v j) ^ (1 - p) * lpNorm p (fun j ↦ v j) ^ (p - 1)) := by ring
    _ = normSuccConst n (p - 1) ^ (p - 1) := by rw [hprod, mul_one]

private lemma sum_group_l1_eq {n r : ℕ} (G : GroupPartition n r)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin r, ∑ j : G.group i, |v j.1| = ∑ j : Fin n, |v j| := by
  rw [← G.sum_group_eq_univ]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort (G.group i) (fun j ↦ |v j|)

private lemma sum_subset_group_l1_le {n r : ℕ} (G : GroupPartition n r) (S : Finset (Fin r))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ S, ∑ j : G.group i, |v j.1| ≤ ∑ j : Fin n, |v j| := by
  rw [← sum_group_l1_eq G v]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma norm_sub_z_le {n r : ℕ} {G : GroupPartition n r} {p τ : ℝ} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {K k : ℕ} (hstab : IsSupportStabilized G p τ x K)
    (hk : K + 1 ≤ k) (ht0 : 0 ≤ t k) (ht1 : t k ≤ 1) :
    ‖x (k + 1) - fits3Z G p τ t x k‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ := by
  have hz := (fits3Z_eq_of_isSupportStabilized (t := t) hstab hk).2
  have hsplit : x (k + 1) - fits3Z G p τ t x k =
      (x (k + 1) - x k) - t k • (x k - x (k - 1)) := by rw [hz]; abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht0]
  exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) ht1) _

private lemma sum_group_lam_l1_le {n r : ℕ} (G : GroupPartition n r) (S : Finset (Fin r))
    (lam : ∀ i : Fin r, EuclideanSpace ℝ (G.group i)) {c : ℝ} (hc : 0 ≤ c)
    (x y : EuclideanSpace ℝ (Fin n))
    (hlam : ∀ i ∈ S, ‖lam i‖ ≤ c * ‖G.restrictGroup i x - G.restrictGroup i y‖) :
    ∑ i ∈ S, ∑ j : G.group i, |lam i j| ≤ Real.sqrt (n : ℝ) * (c * ‖x - y‖) := by
  let u : ∀ i : Fin r, EuclideanSpace ℝ (G.group i) := fun i ↦ if i ∈ S then lam i else 0
  let w : EuclideanSpace ℝ (Fin n) := G.blockEquiv.symm u
  have hw_l1 : ∑ i ∈ S, ∑ j : G.group i, |lam i j| = ∑ j : Fin n, |w j| := by
    rw [← sum_group_l1_eq G w]
    symm
    have hzero : ∀ i ∈ Finset.univ, i ∉ S → ∑ j : G.group i, |w j.1| = 0 := fun i _ hiS ↦
      Finset.sum_eq_zero fun j _ ↦ by
        rw [blockEquiv_symm_coord G u i j]
        simp [u, hiS]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockEquiv_symm_coord G u i j]
    simp [u, hi]
  have hw_norm : ‖w‖ ≤ c * ‖x - y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg w) (mul_nonneg hc (norm_nonneg _)), G.norm_sq_eq_sum_group,
      mul_pow, G.norm_sq_eq_sum_group, Finset.mul_sum]
    have hterm : ∀ i : Fin r,
        ‖G.restrictGroup i w‖ ^ 2 ≤ c ^ 2 * ‖G.restrictGroup i (x - y)‖ ^ 2 := by
      intro i
      have hres : G.restrictGroup i w = u i := by
        rw [← G.blockEquiv_apply]; exact congr_fun (G.blockEquiv.apply_symm_apply u) i
      rw [hres]
      dsimp only [u]
      split_ifs with hi
      · rw [← mul_pow, G.restrictGroup_sub]
        exact pow_le_pow_left₀ (norm_nonneg _) (hlam i hi) 2
      · rw [norm_zero, zero_pow (by norm_num)]; positivity
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  rw [hw_l1]
  exact (norm_l1_le_sqrt_mul_norm w).trans (mul_le_mul_of_nonneg_left hw_norm (Real.sqrt_nonneg _))

/-- Lemma 5 (`FITS3-group.tex`, lines 1373–1651):
there exists `L_{\underline{c}} > 0` such that for every `k ≥ K + 1`, there exist subgradients
`ν^{k+1} ∈ ∂ℰ(x^{k+1})` and `γ^{k+1} ∈ ∂ℋ(x^{k+1}, x^k)` satisfying the explicit relative-error
bounds with constants `relErrGamma1`, `relErrGamma2`, `relErrGamma3`. -/
theorem lemma_relative_error_condition {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < tBar A β ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x) {K : ℕ}
    (hstab : IsSupportStabilized G p τ x K) :
    ∃ Lc > (0 : ℝ),
      (∀ k ≥ K + 1, ∀ i ∈ groupSupport G (x k),
        |deriv ψ (groupLpNorm G p (x (k + 1)) i) - deriv ψ (groupLpNorm G p (x k) i)| ≤
          Lc * groupLpNorm G p (x (k + 1) - x k) i) ∧
      ∀ k ≥ K + 1,
        ∃ ν : EuclideanSpace ℝ (Fin n),
          innerSL ℝ ν ∈ limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) (x (k + 1)) ∧
          ‖ν‖ ≤ relErrGamma1 A α p β ε Lc * ‖x (k + 1) - x k‖ +
              relErrGamma2 A β * ‖x k - x (k - 1)‖ ∧
          let γ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
            WithLp.toLp 2 (ν + (β * (1 - ε)) • (x (k + 1) - x k),
              -((β * (1 - ε)) • (x (k + 1) - x k)))
          innerSL ℝ γ ∈ limitingSubdiff
            (fun q ↦ (lyapunovHWithLp G A b α p ψ β ε q : EReal))
            (WithLp.toLp 2 (x (k + 1), x k)) ∧
          ‖γ‖ ≤ relErrGamma3 A α p β ε Lc * ‖x (k + 1) - x k‖ +
              relErrGamma2 A β * ‖x k - x (k - 1)‖ := by
  have hstab' := isSupportStabilized_def G p τ x K ▸ hstab
  have hp0 : 0 < p := by linarith
  have hβ_pos : 0 < β := lt_of_le_of_lt (gramOpNorm_nonneg A) hβ
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have ht1 : ∀ k, t k ≤ 1 := fun k ↦ (ht_lt k).le.trans (tBar_le_one hβ hε0 hε1)
  obtain ⟨Lc, hLc_pos, hLip⟩ : ∃ Lc > (0 : ℝ),
      ∀ k ≥ K + 1, ∀ i ∈ groupSupport G (x k),
        |deriv ψ (groupLpNorm G p (x (k + 1)) i) - deriv ψ (groupLpNorm G p (x k) i)| ≤
          Lc * groupLpNorm G p (x (k + 1) - x k) i := by
    by_cases hemp : (groupSupport G (x K)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hemp
      have hc_pos : 0 < lowerBoundC G A b α p ψ β τ ε x K :=
        lowerBoundC_pos_of_mem_groupSupport G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt hseq
          hstab hi₀
      obtain ⟨Lc, hLc_pos, hLc⟩ := hψ.lipschitzOn_deriv hc_pos
      refine ⟨Lc, hLc_pos, fun k hk i hi ↦ ?_⟩
      have hi1 : i ∈ groupSupport G (x (k + 1)) := by
        rw [(hstab'.2 (k + 1) (by omega)).2.1, ← (hstab'.2 k (by omega)).2.1]; exact hi
      have hlo_k := lowerBoundC_le_groupLpNorm G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt hseq
        hstab hk hi
      have hlo_k1 := lowerBoundC_le_groupLpNorm G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt hseq
        hstab (hk.trans (Nat.le_succ k)) hi1
      exact (hLc _ hlo_k1 _ hlo_k).trans
        (mul_le_mul_of_nonneg_left (abs_groupLpNorm_sub_le G hp (x (k + 1)) (x k) i) hLc_pos.le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨1, zero_lt_one, fun k hk i hi ↦ ?_⟩
      rw [(hstab'.2 k (by omega)).2.1, hemp] at hi
      exact absurd hi (Finset.notMem_empty i)
  refine ⟨Lc, hLc_pos, hLip, fun k hk ↦ ?_⟩
  have hkK : K ≤ k := by omega
  have hthresh_eq : thresholdSupport G p τ (x k) = groupSupport G (x k) := (hstab'.2 k hkK).1
  have hsupp_succ : groupSupport G (x (k + 1)) = groupSupport G (x k) :=
    (hstab'.2 (k + 1) (by omega)).2.1.trans (hstab'.2 k hkK).2.1.symm
  have hxtilde : groupThreshold G p τ (x k) = x k := (hstab'.2 k hkK).2.2
  set S := groupSupport G (x k)
  set z := fits3Z G p τ t x k
  have hxz_bound := norm_sub_z_le hstab hk (ht0 k) (ht1 k)
  have hseq_k := (isFITS3Sequence_def .. ▸ hseq) k
  have hlam_exists : ∀ i : Fin r, ∃ lam : EuclideanSpace ℝ (G.group i),
      i ∈ S →
        innerSL ℝ lam ∈ limitingSubdiff
          (fun v ↦ (surrogateJGroup G A b α p ψ β (x k) z i v : EReal))
          (G.restrictGroup i (x (k + 1))) ∧
        ‖lam‖ ≤ (β * ε / 2) * ‖G.restrictGroup i (x (k + 1)) - G.restrictGroup i (x k)‖ := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨lam, hmem, hnorm⟩ := hseq_k.2 i (hthresh_eq.symm ▸ hi)
      rw [hxtilde] at hmem hnorm
      exact ⟨lam, fun _ ↦ ⟨hmem, hnorm⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose lam hlam_spec using hlam_exists
  have hlam_l1 : ∑ i ∈ S, ∑ j : G.group i, |lam i j| ≤
      Real.sqrt (n : ℝ) * ((β * ε / 2) * ‖x (k + 1) - x k‖) :=
    sum_group_lam_l1_le G S lam (by positivity) (x (k + 1)) (x k) fun i hi ↦ (hlam_spec i hi).2
  have hgram_l1 : ∑ i ∈ S, ∑ j : G.group i, |((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1| ≤
      Real.sqrt (n : ℝ) * (gramOpNorm A * ‖x (k + 1) - z‖) :=
    (sum_subset_group_l1_le G S _).trans ((norm_l1_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (norm_gram_toEuclideanLin_le A _) (Real.sqrt_nonneg _)))
  have hdiff_l1 : ∑ i ∈ S, ∑ j : G.group i, |(x (k + 1) - z) j.1| ≤
      Real.sqrt (n : ℝ) * ‖x (k + 1) - z‖ :=
    (sum_subset_group_l1_le G S _).trans (norm_l1_le_sqrt_mul_norm _)
  have hAtA_sub : Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b) -
      Aᵀ.toEuclideanLin (A.toEuclideanLin z - b) = (Aᵀ * A).toEuclideanLin (x (k + 1) - z) := by
    rw [gram_toEuclideanLin_eq_comp, LinearMap.comp_apply, ← map_sub]
    congr 1
    rw [map_sub]
    abel
  obtain ⟨ν, hν_mem, hν_norm⟩ : ∃ ν : EuclideanSpace ℝ (Fin n),
      innerSL ℝ ν ∈ limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) (x (k + 1)) ∧
      ‖ν‖ ≤ relErrGamma1 A α p β ε Lc * ‖x (k + 1) - x k‖ +
          relErrGamma2 A β * ‖x k - x (k - 1)‖ := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · -- Case `p = 1`: build `ν` with coordinatewise clamping on zero entries inside active groups.
      have hξ_exists : ∀ (i : Fin r) (j : G.group i), ∃ ξ : ℝ,
          i ∈ S → x (k + 1) j.1 = 0 →
            |ξ| ≤ deriv ψ (groupLpNorm G 1 (x (k + 1)) i) ∧
            |ξ - (lam i j - (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 -
              β * (x (k + 1) j.1 - z j.1)) / α| ≤
              |deriv ψ (groupLpNorm G 1 (x (k + 1)) i) - deriv ψ (groupLpNorm G 1 (x k) i)| := by
        intro i j
        by_cases hcond : i ∈ S ∧ x (k + 1) j.1 = 0
        · rcases hcond with ⟨hi, hxj0⟩
          have hxk_pos : 0 < groupLpNorm G 1 (x k) i :=
            (groupLpNorm_pos_iff G zero_lt_one).mpr ((mem_groupSupport_iff G).mp hi)
          have hxk1_pos : 0 < groupLpNorm G 1 (x (k + 1)) i :=
            (groupLpNorm_pos_iff G zero_lt_one).mpr
              ((mem_groupSupport_iff G).mp (hsupp_succ.symm ▸ hi))
          have hopt := (surrogateJGroup_optcon_one G A b hα ψ hψ β z hxk_pos
            (hlam_spec i hi).1 j).2 (by simpa [G.restrictGroup_apply] using hxj0)
          simp only [G.restrictGroup_apply] at hopt
          set η := (lam i j - (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 -
            β * (x (k + 1) j.1 - z j.1)) / α
          have hη_le : |η| ≤ deriv ψ (groupLpNorm G 1 (x k) i) := by
            dsimp only [η]
            rw [abs_div, abs_of_pos hα, div_le_iff₀' hα]
            exact hopt
          obtain ⟨ξ, hξ_le, hξ_diff⟩ := abs_clamp_sub_le (hψ.deriv_pos hxk1_pos).le hη_le
          exact ⟨ξ, fun _ _ ↦ ⟨hξ_le, hξ_diff⟩⟩
        · exact ⟨0, fun hi hxj0 ↦ absurd ⟨hi, hxj0⟩ hcond⟩
      choose ξ hξ_spec using hξ_exists
      let gBlock : ∀ i : Fin r, EuclideanSpace ℝ (G.group i) := fun i ↦
        if i ∈ S then
          WithLp.toLp 2 (fun j : G.group i ↦
            if x (k + 1) j.1 ≠ 0 then
              deriv ψ (groupLpNorm G 1 (x (k + 1)) i) * Real.sign (x (k + 1) j.1)
            else ξ i j)
        else (-α⁻¹) • G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b))
      let ν : EuclideanSpace ℝ (Fin n) :=
        Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b) + α • G.blockEquiv.symm gBlock
      have hν_mem : innerSL ℝ ν ∈
          limitingSubdiff (fun u ↦ (objective G A b α 1 ψ u : EReal)) (x (k + 1)) := by
        refine mem_limitingSubdiff_objective_of_group G A b hα le_rfl ψ hψ fun i ↦ ?_
        rw [memRegLpSubdiff_iff]
        by_cases hi : i ∈ S
        · right
          have hxk1_ne : G.restrictGroup i (x (k + 1)) ≠ 0 :=
            (mem_groupSupport_iff G).mp (hsupp_succ.symm ▸ hi)
          refine ⟨hxk1_ne, Or.inr ⟨rfl, fun j ↦ ?_⟩⟩
          have hlp_eq : lpNorm 1 (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) =
              groupLpNorm G 1 (x (k + 1)) i := by
            rw [groupLpNorm_def]; congr 1; funext l; exact G.restrictGroup_apply i (x (k + 1)) l
          rw [hlp_eq]
          dsimp only [gBlock]
          rw [ite_eq_left hi]
          refine ⟨fun hj_ne ↦ ?_, fun hj0 ↦ ?_⟩
          · have hj_ne' : x (k + 1) j.1 ≠ 0 := by simpa [G.restrictGroup_apply] using hj_ne
            simp [hj_ne']
          · have hj0' : x (k + 1) j.1 = 0 := by simpa [G.restrictGroup_apply] using hj0
            simp only [hj0', ne_eq, not_true_eq_false, ↓reduceIte]
            exact (hξ_spec i j hi hj0').1
        · left
          by_contra hne
          exact hi (hsupp_succ ▸ (mem_groupSupport_iff G).mpr hne)
      have hν_zero_out : ∀ i ∉ S, ∀ j : G.group i, ν j.1 = 0 := fun i hi j ↦ by
        simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [blockEquiv_symm_coord G gBlock i j]
        simp only [gBlock, ite_eq_right hi, PiLp.smul_apply, smul_eq_mul, G.restrictGroup_apply]
        field_simp [hα.ne']; ring
      have hν_coord_le : ∀ i ∈ S, ∀ j : G.group i,
          |ν j.1| ≤ |((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1| +
            β * |(x (k + 1) - z) j.1| + |lam i j| +
            α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := fun i hi j ↦ by
        have hxk_pos : 0 < groupLpNorm G 1 (x k) i :=
          (groupLpNorm_pos_iff G zero_lt_one).mpr ((mem_groupSupport_iff G).mp hi)
        have hAtA_j : (Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b)) j.1 -
            (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 =
            ((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 := by
          simpa only [PiLp.sub_apply] using
            congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j.1) hAtA_sub
        have hLip_i := hLip k hk i hi
        by_cases hxj : x (k + 1) j.1 ≠ 0
        · have hopt := (surrogateJGroup_optcon_one G A b hα ψ hψ β z hxk_pos
            (hlam_spec i hi).1 j).1 (by simpa [G.restrictGroup_apply] using hxj)
          have hν_eq : ν j.1 = ((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 -
              β * (x (k + 1) - z) j.1 + lam i j +
              α * Real.sign (x (k + 1) j.1) *
                (deriv ψ (groupLpNorm G 1 (x (k + 1)) i) - deriv ψ (groupLpNorm G 1 (x k) i)) := by
            simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [blockEquiv_symm_coord G gBlock i j]
            have hgb : gBlock i j =
                deriv ψ (groupLpNorm G 1 (x (k + 1)) i) * Real.sign (x (k + 1) j.1) := by
              simp [gBlock, hi, hxj]
            rw [hgb]
            simp only [PiLp.sub_apply, G.restrictGroup_apply] at hopt ⊢
            linarith
          have hsign_le : |Real.sign (x (k + 1) j.1)| ≤ 1 := by
            rcases lt_or_gt_of_ne hxj with hneg | hpos
            · rw [Real.sign_of_neg hneg]; norm_num
            · rw [Real.sign_of_pos hpos]; norm_num
          rw [hν_eq]
          have h1 := abs_add_le
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 - β * (x (k + 1) - z) j.1 + lam i j)
            (α * Real.sign (x (k + 1) j.1) *
              (deriv ψ (groupLpNorm G 1 (x (k + 1)) i) - deriv ψ (groupLpNorm G 1 (x k) i)))
          have h2 := abs_add_le
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 - β * (x (k + 1) - z) j.1) (lam i j)
          have h3 := abs_sub
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1) (β * (x (k + 1) - z) j.1)
          rw [abs_mul, abs_of_pos hβ_pos] at h3
          have h4 : |α * Real.sign (x (k + 1) j.1) *
              (deriv ψ (groupLpNorm G 1 (x (k + 1)) i) - deriv ψ (groupLpNorm G 1 (x k) i))| ≤
              α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := by
            rw [abs_mul, abs_mul, abs_of_pos hα]
            calc α * |Real.sign (x (k + 1) j.1)| *
                  |deriv ψ (groupLpNorm G 1 (x (k + 1)) i) - deriv ψ (groupLpNorm G 1 (x k) i)|
                ≤ α * 1 * (Lc * groupLpNorm G 1 (x (k + 1) - x k) i) := by
                  gcongr
              _ = α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := by ring
          linarith
        · push Not at hxj
          have hξ_diff := (hξ_spec i j hi hxj).2
          set η := (lam i j - (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 -
            β * (x (k + 1) j.1 - z j.1)) / α
          have hν_eq : ν j.1 = ((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 -
              β * (x (k + 1) - z) j.1 + lam i j + α * (ξ i j - η) := by
            simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [blockEquiv_symm_coord G gBlock i j]
            have hgb : gBlock i j = ξ i j := by simp [gBlock, hi, hxj]
            rw [hgb]
            have hαη : α * η = lam i j - (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 -
                β * (x (k + 1) j.1 - z j.1) := mul_div_cancel₀ _ hα.ne'
            simp only [PiLp.sub_apply]
            linarith
          rw [hν_eq]
          have h1 := abs_add_le
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 - β * (x (k + 1) - z) j.1 + lam i j)
            (α * (ξ i j - η))
          have h2 := abs_add_le
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 - β * (x (k + 1) - z) j.1) (lam i j)
          have h3 := abs_sub
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1) (β * (x (k + 1) - z) j.1)
          rw [abs_mul, abs_of_pos hβ_pos] at h3
          have h4 : |α * (ξ i j - η)| ≤ α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := by
            rw [abs_mul, abs_of_pos hα]
            calc α * |ξ i j - η|
                ≤ α * |deriv ψ (groupLpNorm G 1 (x (k + 1)) i) -
                    deriv ψ (groupLpNorm G 1 (x k) i)| := mul_le_mul_of_nonneg_left hξ_diff hα.le
              _ ≤ α * (Lc * groupLpNorm G 1 (x (k + 1) - x k) i) :=
                  mul_le_mul_of_nonneg_left hLip_i hα.le
              _ = α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := by ring
          linarith
      have hν_l1 : ∑ j : Fin n, |ν j| ≤
          (gramOpNorm A + β + β * ε / 2 + (n : ℝ) * α * Lc) * Real.sqrt (n : ℝ) *
            ‖x (k + 1) - x k‖ +
          (gramOpNorm A + β) * Real.sqrt (n : ℝ) * ‖x k - x (k - 1)‖ := by
        rw [← sum_group_l1_eq G ν, ← Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hν_zero_out i hi j, abs_zero])]
        have hstep1 : ∑ i ∈ S, ∑ j : G.group i, |ν j.1| ≤
            (∑ i ∈ S, ∑ j : G.group i, |((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1|) +
            β * (∑ i ∈ S, ∑ j : G.group i, |(x (k + 1) - z) j.1|) +
            (∑ i ∈ S, ∑ j : G.group i, |lam i j|) +
            (n : ℝ) * α * Lc * ∑ i ∈ S, groupLpNorm G 1 (x (k + 1) - x k) i := by
          have hgroup_le : ∀ i ∈ S, ∑ j : G.group i, |ν j.1| ≤
              (∑ j : G.group i, |((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1|) +
              β * (∑ j : G.group i, |(x (k + 1) - z) j.1|) +
              (∑ j : G.group i, |lam i j|) +
              (n : ℝ) * α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := fun i hi ↦ by
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hν_coord_le i hi j
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul] at hsum
            have hcard : (Fintype.card (G.group i) : ℝ) ≤ (n : ℝ) := by
              rw [Fintype.card_coe]
              exact_mod_cast (Finset.card_le_univ (G.group i)).trans_eq (Fintype.card_fin n)
            have hconst : (Fintype.card (G.group i) : ℝ) *
                (α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i) ≤
                (n : ℝ) * α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i := by
              rw [show (n : ℝ) * α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i =
                (n : ℝ) * (α * Lc * groupLpNorm G 1 (x (k + 1) - x k) i) by ring]
              exact mul_le_mul_of_nonneg_right hcard
                (mul_nonneg (mul_nonneg hα.le hLc_pos.le) (groupLpNorm_nonneg G 1 _ i))
            linarith
          have hsumS := Finset.sum_le_sum hgroup_le
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumS
          exact hsumS
        have hstep_dx : ∑ i ∈ S, groupLpNorm G 1 (x (k + 1) - x k) i ≤
            Real.sqrt (n : ℝ) * ‖x (k + 1) - x k‖ := by
          have heq : ∑ i ∈ S, groupLpNorm G 1 (x (k + 1) - x k) i =
              ∑ i ∈ S, ∑ j : G.group i, |(x (k + 1) - x k) j.1| :=
            Finset.sum_congr rfl fun i _ ↦ by rw [groupLpNorm_def, lpNorm_one]
          rw [heq]
          exact (sum_subset_group_l1_le G S _).trans (norm_l1_le_sqrt_mul_norm _)
        have hmul_beta := mul_le_mul_of_nonneg_left hdiff_l1 hβ_pos.le
        have hmul_lip := mul_le_mul_of_nonneg_left hstep_dx (by positivity : 0 ≤ (n : ℝ) * α * Lc)
        have hmul_xz := mul_le_mul_of_nonneg_left hxz_bound
          (mul_nonneg (add_nonneg (gramOpNorm_nonneg A) hβ_pos.le) (Real.sqrt_nonneg (n : ℝ)))
        linarith
      refine ⟨ν, hν_mem, ?_⟩
      have h1 : ‖ν‖ ≤ ∑ j : Fin n, |ν j| := norm_le_l1 ν
      have h2 : (gramOpNorm A + β + β * ε / 2 + (n : ℝ) * α * Lc) * Real.sqrt (n : ℝ) ≤
          relErrGamma1 A α 1 β ε Lc := by rw [relErrGamma1_def]; exact le_max_right _ _
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (x (k + 1) - x k))
      rw [relErrGamma2_def]
      linarith
    · -- Case `p > 1`: `lpNorm p` is `C¹` at active blocks `x^{k+1}_{g_i} ≠ 0`.
      let gBlock : ∀ i : Fin r, EuclideanSpace ℝ (G.group i) := fun i ↦
        if i ∈ S then
          deriv ψ (groupLpNorm G p (x (k + 1)) i) • lpNormGrad p (G.restrictGroup i (x (k + 1)))
        else (-α⁻¹) • G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b))
      let ν : EuclideanSpace ℝ (Fin n) :=
        Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b) + α • G.blockEquiv.symm gBlock
      have hν_mem : innerSL ℝ ν ∈
          limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) (x (k + 1)) := by
        refine mem_limitingSubdiff_objective_of_group G A b hα hp ψ hψ fun i ↦ ?_
        rw [memRegLpSubdiff_iff]
        by_cases hi : i ∈ S
        · right
          have hxk1_ne : G.restrictGroup i (x (k + 1)) ≠ 0 :=
            (mem_groupSupport_iff G).mp (hsupp_succ.symm ▸ hi)
          refine ⟨hxk1_ne, Or.inl ⟨hp_gt, ?_⟩⟩
          dsimp only [gBlock]
          rw [ite_eq_left hi, groupLpNorm_def]
          congr 3; funext j; exact (G.restrictGroup_apply i (x (k + 1)) j).symm
        · left
          by_contra hne
          exact hi (hsupp_succ ▸ (mem_groupSupport_iff G).mpr hne)
      have hν_zero_out : ∀ i ∉ S, ∀ j : G.group i, ν j.1 = 0 := fun i hi j ↦ by
        simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [blockEquiv_symm_coord G gBlock i j]
        simp only [gBlock, ite_eq_right hi, PiLp.smul_apply, smul_eq_mul, G.restrictGroup_apply]
        field_simp [hα.ne']; ring
      have hν_group_le : ∀ i ∈ S, ∑ j : G.group i, |ν j.1| ≤
          (∑ j : G.group i, |((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1|) +
          β * (∑ j : G.group i, |(x (k + 1) - z) j.1|) +
          (∑ j : G.group i, |lam i j|) +
          α * normSuccConst n (p - 1) ^ (p - 1) * Lc *
            ∑ j : G.group i, |(x (k + 1) - x k) j.1| := fun i hi ↦ by
        have hxk_pos : 0 < groupLpNorm G p (x k) i :=
          (groupLpNorm_pos_iff G hp0).mpr ((mem_groupSupport_iff G).mp hi)
        have hxk1_ne : G.restrictGroup i (x (k + 1)) ≠ 0 :=
          (mem_groupSupport_iff G).mp (hsupp_succ.symm ▸ hi)
        have hopt := surrogateJGroup_optcon_gt_one G A b hα hp_gt ψ hψ β z hxk_pos hxk1_ne
          (hlam_spec i hi).1
        have hLip_i := hLip k hk i hi
        have hcoord_le : ∀ j : G.group i,
            |ν j.1| ≤ |((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1| +
              β * |(x (k + 1) - z) j.1| + |lam i j| +
              α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
                (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                  |G.restrictGroup i (x (k + 1)) j| ^ (p - 1)) := fun j ↦ by
          have hj_opt := congr_arg (fun v : EuclideanSpace ℝ (G.group i) ↦ v j) hopt
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            G.restrictGroup_apply, lpNormGrad_apply] at hj_opt
          have hAtA_j : (Aᵀ.toEuclideanLin (A.toEuclideanLin (x (k + 1)) - b)) j.1 -
              (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 =
              ((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 := by
            simpa only [PiLp.sub_apply] using
              congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j.1) hAtA_sub
          have hν_eq : ν j.1 = ((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 -
              β * (x (k + 1) - z) j.1 + lam i j +
              α * (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) * Real.sign (x (k + 1) j.1)) *
                (deriv ψ (groupLpNorm G p (x (k + 1)) i) - deriv ψ (groupLpNorm G p (x k) i)) := by
            simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [blockEquiv_symm_coord G gBlock i j]
            have hgb : gBlock i j =
                deriv ψ (groupLpNorm G p (x (k + 1)) i) *
                  (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                    |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) * Real.sign (x (k + 1) j.1)) := by
              simp [gBlock, hi, lpNormGrad_apply]
            rw [hgb]
            simp only [PiLp.sub_apply, G.restrictGroup_apply] at hj_opt ⊢
            linarith
          rw [hν_eq]
          have h1 := abs_add_le
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 - β * (x (k + 1) - z) j.1 + lam i j)
            (α * (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
              |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) * Real.sign (x (k + 1) j.1)) *
              (deriv ψ (groupLpNorm G p (x (k + 1)) i) - deriv ψ (groupLpNorm G p (x k) i)))
          have h2 := abs_add_le
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1 - β * (x (k + 1) - z) j.1) (lam i j)
          have h3 := abs_sub
            (((Aᵀ * A).toEuclideanLin (x (k + 1) - z)) j.1) (β * (x (k + 1) - z) j.1)
          rw [abs_mul, abs_of_pos hβ_pos] at h3
          have hsign_le : |Real.sign (x (k + 1) j.1)| ≤ 1 := by
            rcases lt_trichotomy (x (k + 1) j.1) 0 with hneg | h0 | hpos
            · rw [Real.sign_of_neg hneg]; norm_num
            · rw [h0, Real.sign_zero]; norm_num
            · rw [Real.sign_of_pos hpos]; norm_num
          have hpow_nn : 0 ≤
              lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) :=
            mul_nonneg (Real.rpow_nonneg (lpNorm_nonneg p _) _) (Real.rpow_nonneg (abs_nonneg _) _)
          have h4 : |α * (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
              |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) * Real.sign (x (k + 1) j.1)) *
              (deriv ψ (groupLpNorm G p (x (k + 1)) i) - deriv ψ (groupLpNorm G p (x k) i))| ≤
              α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
                (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                  |G.restrictGroup i (x (k + 1)) j| ^ (p - 1)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hpow_nn]
            calc α * (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                    |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) * |Real.sign (x (k + 1) j.1)|) *
                  |deriv ψ (groupLpNorm G p (x (k + 1)) i) - deriv ψ (groupLpNorm G p (x k) i)|
                ≤ α * (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                    |G.restrictGroup i (x (k + 1)) j| ^ (p - 1) * 1) *
                  (Lc * groupLpNorm G p (x (k + 1) - x k) i) := by gcongr
              _ = α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
                    (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                      |G.restrictGroup i (x (k + 1)) j| ^ (p - 1)) := by ring
          linarith
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord_le j
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hnorm_cmp := lpNorm_sub_one_mul_le_normSuccConst G hp_gt i
          (G.restrictGroup i (x (k + 1))) hxk1_ne
        have hlp_le_l1 : groupLpNorm G p (x (k + 1) - x k) i ≤
            ∑ j : G.group i, |(x (k + 1) - x k) j.1| := by
          rw [groupLpNorm_def, ← lpNorm_one]
          exact lpNorm_le_of_le zero_lt_one hp _
        have htail : α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
            (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
              ∑ j : G.group i, |G.restrictGroup i (x (k + 1)) j| ^ (p - 1)) ≤
            α * normSuccConst n (p - 1) ^ (p - 1) * Lc *
              ∑ j : G.group i, |(x (k + 1) - x k) j.1| := by
          have h1 : α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
              (lpNorm p (fun l : G.group i ↦ G.restrictGroup i (x (k + 1)) l) ^ (1 - p) *
                ∑ j : G.group i, |G.restrictGroup i (x (k + 1)) j| ^ (p - 1)) ≤
              α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
                normSuccConst n (p - 1) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hnorm_cmp
              (mul_nonneg (mul_nonneg hα.le hLc_pos.le) (groupLpNorm_nonneg G p _ i))
          have h2 : α * Lc * groupLpNorm G p (x (k + 1) - x k) i *
                normSuccConst n (p - 1) ^ (p - 1) ≤
              α * Lc * (∑ j : G.group i, |(x (k + 1) - x k) j.1|) *
                normSuccConst n (p - 1) ^ (p - 1) := by
            have hC_nn : 0 ≤ normSuccConst n (p - 1) ^ (p - 1) :=
              Real.rpow_nonneg (normSuccConst_pos n (p - 1)).le _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlp_le_l1 (mul_nonneg hα.le hLc_pos.le)) hC_nn
          linarith
        linarith
      have hν_l1 : ∑ j : Fin n, |ν j| ≤
          (gramOpNorm A + β + α * normSuccConst n (p - 1) ^ (p - 1) * Lc + β * ε / 2) *
            Real.sqrt (n : ℝ) * ‖x (k + 1) - x k‖ +
          (gramOpNorm A + β) * Real.sqrt (n : ℝ) * ‖x k - x (k - 1)‖ := by
        rw [← sum_group_l1_eq G ν, ← Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hν_zero_out i hi j, abs_zero])]
        have hsumS := Finset.sum_le_sum hν_group_le
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumS
        have hstep_dx : ∑ i ∈ S, ∑ j : G.group i, |(x (k + 1) - x k) j.1| ≤
            Real.sqrt (n : ℝ) * ‖x (k + 1) - x k‖ :=
          (sum_subset_group_l1_le G S _).trans (norm_l1_le_sqrt_mul_norm _)
        have hmul_beta := mul_le_mul_of_nonneg_left hdiff_l1 hβ_pos.le
        have hC_nn : 0 ≤ normSuccConst n (p - 1) ^ (p - 1) :=
          Real.rpow_nonneg (normSuccConst_pos n (p - 1)).le _
        have hmul_lip := mul_le_mul_of_nonneg_left hstep_dx
          (mul_nonneg (mul_nonneg hα.le hC_nn) hLc_pos.le)
        have hmul_xz := mul_le_mul_of_nonneg_left hxz_bound
          (mul_nonneg (add_nonneg (gramOpNorm_nonneg A) hβ_pos.le) (Real.sqrt_nonneg (n : ℝ)))
        linarith
      refine ⟨ν, hν_mem, ?_⟩
      have h1 : ‖ν‖ ≤ ∑ j : Fin n, |ν j| := norm_le_l1 ν
      have h2 : (gramOpNorm A + β + α * normSuccConst n (p - 1) ^ (p - 1) * Lc + β * ε / 2) *
          Real.sqrt (n : ℝ) ≤ relErrGamma1 A α p β ε Lc := by
        rw [relErrGamma1_def]; exact le_max_left _ _
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (x (k + 1) - x k))
      rw [relErrGamma2_def]
      linarith
  refine ⟨ν, hν_mem, hν_norm,
    mem_limitingSubdiff_lyapunovHWithLp_of_objective G A b α p ψ β ε hν_mem, ?_⟩
  have hγ_le := norm_lyapunovSubgrad_le (mul_nonneg hβ_pos.le h1mε_pos.le) ν (x (k + 1) - x k)
  rw [relErrGamma3_def]
  linarith

end Lemma4_3

/-! ### 2. Stationarity of Accumulation Points (Lemma 6) -/

section Lemma6

/-- Lemma 6 (`FITS3-group.tex`, lines 1653–1662): every
cluster point of a `FITS³` sequence `{x^k}` is a stationary point of `ℰ`. -/
theorem lemma_stationary_point {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < tBar A β ε) (ht_sup : ⨆ j, t j < tBar A β ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x)
    {x_hat : EuclideanSpace ℝ (Fin n)} (hx_hat : x_hat ∈ PaperLib.Optimization.omegaLimitSet x) :
    IsStationaryPoint G A b α p ψ x_hat := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hstab⟩ := exists_isSupportStabilized hseq
  have hdiff := tendsto_norm_sub_zero_of_fits3 G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt ht_sup hseq
  obtain ⟨Lc, _, _, hrel⟩ := lemma_relative_error_condition G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt
    hseq hstab
  obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hx_hat
  let mIdx : ℕ → ℕ := fun j ↦ σ (j + (K + 2)) - 1
  have hm_ge : ∀ j, K + 1 ≤ mIdx j := fun j ↦ by
    have hle : j + (K + 2) ≤ σ (j + (K + 2)) := hσ_mono.id_le _
    dsimp only [mIdx]; omega
  have hm_succ : ∀ j, mIdx j + 1 = σ (j + (K + 2)) := fun j ↦ by
    have hle : j + (K + 2) ≤ σ (j + (K + 2)) := hσ_mono.id_le _
    dsimp only [mIdx]; omega
  have hm_tendsto : Tendsto mIdx atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (hσ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat (K + 2)))
  have hex : ∀ j, ∃ ν : EuclideanSpace ℝ (Fin n),
      innerSL ℝ ν ∈ limitingSubdiff (fun u ↦ (objective G A b α p ψ u : EReal)) (x (mIdx j + 1)) ∧
      ‖ν‖ ≤ relErrGamma1 A α p β ε Lc * ‖x (mIdx j + 1) - x (mIdx j)‖ +
          relErrGamma2 A β * ‖x (mIdx j) - x (mIdx j - 1)‖ := fun j ↦ by
    obtain ⟨ν, hmem, hnorm, _, _⟩ := hrel (mIdx j) (hm_ge j)
    exact ⟨ν, hmem, hnorm⟩
  choose ν hν_mem hν_norm using hex
  have hν_zero : Tendsto (fun j ↦ innerSL ℝ (ν j)) atTop
      (𝓝 (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ j, ‖innerSL ℝ (ν j)‖ ≤
        relErrGamma1 A α p β ε Lc * ‖x (mIdx j + 1) - x (mIdx j)‖ +
          relErrGamma2 A β * ‖x (mIdx j) - x (mIdx j - 1)‖ := fun j ↦
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ν j)) fun v ↦ by
        rw [innerSL_apply_apply]; exact norm_inner_le_norm (ν j) v).trans (hν_norm j)
    have h1 : Tendsto (fun j ↦ ‖x (mIdx j + 1) - x (mIdx j)‖) atTop (𝓝 0) := by
      have h := hdiff.comp ((tendsto_add_atTop_nat 1).comp hm_tendsto)
      exact h.congr fun j ↦ by simp
    have h2 : Tendsto (fun j ↦ ‖x (mIdx j) - x (mIdx j - 1)‖) atTop (𝓝 0) :=
      hdiff.comp hm_tendsto
    have hbd : Tendsto (fun j ↦ relErrGamma1 A α p β ε Lc * ‖x (mIdx j + 1) - x (mIdx j)‖ +
        relErrGamma2 A β * ‖x (mIdx j) - x (mIdx j - 1)‖) atTop (𝓝 0) := by
      simpa using (h1.const_mul (relErrGamma1 A α p β ε Lc)).add (h2.const_mul (relErrGamma2 A β))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hbd
  have hx_lim : Tendsto (fun j ↦ x (mIdx j + 1)) atTop (𝓝 x_hat) :=
    (hσ_lim.comp (tendsto_add_atTop_nat (K + 2))).congr fun j ↦ by
      simp only [Function.comp_apply, hm_succ j]
  have hval_lim : Tendsto (fun j ↦ ((objective G A b α p ψ (x (mIdx j + 1)) : EReal)).toReal)
      atTop (𝓝 ((objective G A b α p ψ x_hat : EReal)).toReal) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      ((continuous_objective G A b α hp0 ψ hψ).tendsto x_hat).comp hx_lim
  rw [isStationaryPoint_def]
  exact mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hν_mem hx_lim
    hval_lim hν_zero

/-- Existence of a stationary accumulation point of any `FITS³` sequence
(boundedness + Lemma 6). -/
theorem exists_stationary_cluster_point {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < tBar A β ε) (ht_sup : ⨆ j, t j < tBar A β ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x) :
    ∃ x_hat ∈ PaperLib.Optimization.omegaLimitSet x, IsStationaryPoint G A b α p ψ x_hat := by
  have hbdd := isBounded_range_of_fits3 G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt hseq
  obtain ⟨x_hat, hx_hat⟩ := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd
  exact ⟨x_hat, hx_hat, lemma_stationary_point G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt ht_sup
    hseq hx_hat⟩

end Lemma6

/-! ### 3. Global Convergence (Theorem 2) and Remark 4 Corollaries -/

section Theorem2

/-- Theorem 2 (`FITS3-group.tex`, lines 1668–1674), Hilbert
`L²`-product KL formulation: if `lyapunovHWithLp` is a KL function, `β > ‖Aᵀ A‖₂`, and
`sup_k t_k < tBar A β ε`, then `{x^k}` has finite length `∑_k ‖x^k - x^{k-1}‖₂ < ∞` and converges
globally to a stationary point `x⋆` of `ℰ`. -/
theorem thm_global_convergence_withLp {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < tBar A β ε) (ht_sup : ⨆ j, t j < tBar A β ε)
    (hkl : IsSubdiffKLFun (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      (lyapunovHWithLp G A b α p ψ β ε q : EReal)))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x) :
    (∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint G A b α p ψ x_star) ∧
    Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
  have hp0 : 0 < p := by linarith
  have hβ_pos : 0 < β := lt_of_le_of_lt (gramOpNorm_nonneg A) hβ
  obtain ⟨K, hstab⟩ := exists_isSupportStabilized hseq
  have hbdd := isBounded_range_of_fits3 G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt hseq
  have hH_cont := continuous_lyapunovHWithLp G A b α hp0 ψ hψ β ε
  have hbdd_t : BddAbove (Set.range t) := ⟨tBar A β ε, by rintro _ ⟨j, rfl⟩; exact (ht_lt j).le⟩
  have hsup_nn : 0 ≤ ⨆ j, t j := le_trans (ht0 0) (le_ciSup hbdd_t 0)
  have hc_pos : 0 < descentCoeff A β ε (⨆ j, t j) :=
    descentCoeff_pos_of_lt_tBar hβ hε1 hsup_nn ht_sup
  have hH1 : ∃ a > (0 : ℝ), ∀ k ≥ K,
      lyapunovHWithLp G A b α p ψ β ε (WithLp.toLp 2 (x (k + 2), x (k + 1))) +
          a * ‖x (k + 1) - x k‖ ^ 2 ≤
        lyapunovHWithLp G A b α p ψ β ε (WithLp.toLp 2 (x (k + 1), x k)) := by
    refine ⟨descentCoeff A β ε (⨆ j, t j), hc_pos, fun k hk ↦ ?_⟩
    have hd := lyapunovH_sufficient_decrease G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt hseq hstab
      (k := k + 1) (Nat.succ_le_succ hk)
    rw [lyapunovHWithLp_toLp, lyapunovHWithLp_toLp]
    simpa only [Nat.add_sub_cancel] using (by linarith :
      lyapunovH G A b α p ψ β ε (x (k + 2), x (k + 1)) +
        descentCoeff A β ε (⨆ j, t j) * ‖x (k + 1) - x (k + 1 - 1)‖ ^ 2 ≤
      lyapunovH G A b α p ψ β ε (x (k + 1), x (k + 1 - 1)))
  obtain ⟨Lc, hLc_pos, _, hrel⟩ := lemma_relative_error_condition G A b hα hp ψ hψ hβ τ hε0 hε1
    ht0 ht_lt hseq hstab
  have hH2 : ∃ b_c > (0 : ℝ), ∀ k ≥ K,
      ∃ γ ∈ limitingSubdiff
        (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          (lyapunovHWithLp G A b α p ψ β ε q : EReal))
        (WithLp.toLp 2 (x (k + 2), x (k + 1))),
        ‖γ‖ ≤ b_c * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖) := by
    let b_c : ℝ := relErrGamma3 A α p β ε Lc + 1
    have hG3_nn : 0 ≤ relErrGamma3 A α p β ε Lc := by
      have hG2_nn : 0 ≤ relErrGamma2 A β := by
        rw [relErrGamma2_def]
        exact mul_nonneg (add_nonneg (gramOpNorm_nonneg A) hβ_pos.le) (Real.sqrt_nonneg _)
      exact hG2_nn.trans (relErrGamma2_le_relErrGamma3 A hα.le hβ_pos.le hε0 hε1.le hLc_pos.le)
    have hb_pos : 0 < b_c := by dsimp only [b_c]; linarith
    have hG2_le : relErrGamma2 A β ≤ b_c :=
      (relErrGamma2_le_relErrGamma3 A hα.le hβ_pos.le hε0 hε1.le hLc_pos.le).trans
        (by dsimp [b_c]; linarith)
    have hG3_le : relErrGamma3 A α p β ε Lc ≤ b_c := by dsimp [b_c]; linarith
    refine ⟨b_c, hb_pos, fun k hk ↦ ?_⟩
    obtain ⟨ν, _, _, hγ_mem, hγ_norm⟩ := hrel (k + 1) (Nat.succ_le_succ hk)
    let γv : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      WithLp.toLp 2 (ν + (β * (1 - ε)) • (x (k + 2) - x (k + 1)),
        -((β * (1 - ε)) • (x (k + 2) - x (k + 1))))
    refine ⟨innerSL ℝ γv, hγ_mem, ?_⟩
    have hnorm_inner : ‖innerSL ℝ γv‖ ≤ ‖γv‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg γv) fun v ↦ by
        rw [innerSL_apply_apply]; exact norm_inner_le_norm γv v
    simp only [Nat.add_sub_cancel] at hγ_norm
    have h1 := mul_le_mul_of_nonneg_right hG3_le (norm_nonneg (x (k + 2) - x (k + 1)))
    have h2 := mul_le_mul_of_nonneg_right hG2_le (norm_nonneg (x (k + 1) - x k))
    linarith
  obtain ⟨_, _, _, hsumm_succ, x_star, hx_lim, _⟩ :=
    summable_norm_sub_and_tendsto_of_inertial_kl_descent_withLp hH_cont hkl hbdd hH1 hH2
  have hstat : IsStationaryPoint G A b α p ψ x_star :=
    lemma_stationary_point G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt ht_sup hseq
      (PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hx_lim)
  have hsumm : Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using hsumm_succ
  exact ⟨⟨x_star, hx_lim, hstat⟩, hsumm⟩

/-- Theorem 2 (`FITS3-group.tex`, lines 1668–1674):
if `lyapunovH` is a Kurdyka–Łojasiewicz function on `ℝⁿ × ℝⁿ`, `β > ‖Aᵀ A‖₂`, and
`sup_k t_k < tBar A β ε`, then every `FITS³` sequence `{x^k}` converges globally to a stationary
point of `ℰ` with finite length `∑_{k=0}^∞ ‖x^k - x^{k-1}‖₂ < ∞`. -/
theorem thm_global_convergence {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < tBar A β ε) (ht_sup : ⨆ j, t j < tBar A β ε)
    (hkl : IsSubdiffKLFun (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (lyapunovH G A b α p ψ β ε q : EReal)))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x) :
    (∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint G A b α p ψ x_star) ∧
    Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
  have hkl_lp : IsSubdiffKLFun
      (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α p ψ β ε q : EReal)) := by
    have heq : (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α p ψ β ε q : EReal)) =
      fun q ↦ (lyapunovH G A b α p ψ β ε (WithLp.ofLp q) : EReal) :=
      funext fun q ↦ by rw [lyapunovHWithLp_def]
    rw [heq]
    exact isSubdiffKLFun_withLp_iff.mpr hkl
  exact thm_global_convergence_withLp G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt ht_sup hkl_lp hseq

/-- Remark 4 (`FITS3-group.tex`, lines 1775–1781): whenever `ℰ` is semialgebraic, `ℋ` is
automatically a KL function, so every `FITS³` sequence converges globally to a stationary point of
`ℰ` with finite length. -/
theorem thm_global_convergence_of_isSemialgebraicEReal {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < tBar A β ε) (ht_sup : ⨆ j, t j < tBar A β ε)
    (hsa : IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (objective G A b α p ψ (euclideanCoordEquiv n v) : EReal)))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x) :
    (∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint G A b α p ψ x_star) ∧
    Summable (fun k ↦ ‖x k - x (k - 1)‖) :=
  thm_global_convergence G A b hα hp ψ hψ hβ τ hε0 hε1 ht0 ht_lt ht_sup
    (isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective hsa β ε) hseq

/-- Unconditional global convergence for rational-exponent `ℓ₂`–`ℓ_{p, q}` models
(`1 ≤ p_den ≤ p_num`, `0 < q_num < q_den`) combining Theorem 2 with Remark 4. -/
theorem thm_global_convergence_rat_rpow {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    {p_num p_den q_num q_den : ℕ} (hp_den : 1 ≤ p_den) (hp_le : p_den ≤ p_num)
    (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k) (ht_lt : ∀ k, t k < tBar A β ε)
    (ht_sup : ⨆ j, t j < tBar A β ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFITS3Sequence G A b α ((p_num : ℝ) / (p_den : ℝ))
      (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))) β τ ε t x) :
    (∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧
      IsStationaryPoint G A b α ((p_num : ℝ) / (p_den : ℝ))
        (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))) x_star) ∧
    Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
  obtain ⟨hp1, _, hreg, _, hkl, _⟩ :=
    isRegularizer_and_isSubdiffKLFun_rat_rpow G A b α hp_den hp_le hq_pos hq_lt β ε
  exact thm_global_convergence G A b hα hp1 (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))) hreg
    hβ τ hε0 hε1 ht0 ht_lt ht_sup hkl hseq

/-- Unconditional global convergence of the exact closed-form `p = 1` `FITS³` sequence
`fits3ExactSeqL1` for any rational `q = q_num / q_den ∈ (0, 1)` and extrapolation sequence
`sup_k t_k < 1` (Remark 3 + Theorem 2 + Remark 4). -/
theorem thm_global_convergence_exactSeqL1_rat_rpow {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < 1) (ht_sup : ⨆ j, t j < 1) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let ψ : ℝ → ℝ := fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))
    let x := fits3ExactSeqL1 G A b α ψ β τ t x₀
    (∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint G A b α 1 ψ x_star) ∧
    Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
  have hq_den_pos : (0 : ℝ) < q_den := by exact_mod_cast Nat.lt_trans hq_pos hq_lt
  have hq0 : 0 < (q_num : ℝ) / (q_den : ℝ) := div_pos (by exact_mod_cast hq_pos) hq_den_pos
  have hq1 : (q_num : ℝ) / (q_den : ℝ) < 1 := (div_lt_one hq_den_pos).2 (by exact_mod_cast hq_lt)
  have hreg : IsRegularizer (fun s : ℝ ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))) :=
    isRegularizer_rpow hq0 hq1
  have hβ_pos : 0 < β := lt_of_le_of_lt (gramOpNorm_nonneg A) hβ
  have hseq := isFITS3Sequence_fits3ExactSeqL1 G A b hα (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ)))
    hreg hβ_pos τ t x₀
  have htbar : tBar A β 0 = 1 := tBar_zero hβ
  exact thm_global_convergence G A b hα le_rfl (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))) hreg
    hβ τ le_rfl zero_lt_one ht0 (fun k ↦ htbar.symm ▸ ht_lt k) (htbar.symm ▸ ht_sup)
    (isSubdiffKLFun_lyapunovH_one_rat_rpow G A b α hq_pos hq_lt β 0) hseq

/-- Unconditional global convergence of the exact closed-form `p = 2` `FITS³` sequence
`fits3ExactSeqL2` for any rational `q = q_num / q_den ∈ (0, 1)` and extrapolation sequence
`sup_k t_k < 1` (Remark 3 + Theorem 2 + Remark 4). -/
theorem thm_global_convergence_exactSeqL2_rat_rpow {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    {β : ℝ} (hβ : gramOpNorm A < β) (τ : ℝ) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht_lt : ∀ k, t k < 1) (ht_sup : ⨆ j, t j < 1) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let ψ : ℝ → ℝ := fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))
    let x := fits3ExactSeqL2 G A b α ψ β τ t x₀
    (∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint G A b α 2 ψ x_star) ∧
    Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
  have hq_den_pos : (0 : ℝ) < q_den := by exact_mod_cast Nat.lt_trans hq_pos hq_lt
  have hq0 : 0 < (q_num : ℝ) / (q_den : ℝ) := div_pos (by exact_mod_cast hq_pos) hq_den_pos
  have hq1 : (q_num : ℝ) / (q_den : ℝ) < 1 := (div_lt_one hq_den_pos).2 (by exact_mod_cast hq_lt)
  have hreg : IsRegularizer (fun s : ℝ ↦ s ^ ((q_num : ℝ) / (q_den : ℝ))) :=
    isRegularizer_rpow hq0 hq1
  have hβ_pos : 0 < β := lt_of_le_of_lt (gramOpNorm_nonneg A) hβ
  have hseq := isFITS3Sequence_fits3ExactSeqL2 G A b hα (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ)))
    hreg hβ_pos τ t x₀
  have htbar : tBar A β 0 = 1 := tBar_zero hβ
  exact thm_global_convergence G A b hα (by norm_num) (fun s ↦ s ^ ((q_num : ℝ) / (q_den : ℝ)))
    hreg hβ τ le_rfl zero_lt_one ht0 (fun k ↦ htbar.symm ▸ ht_lt k) (htbar.symm ▸ ht_sup)
    (isSubdiffKLFun_lyapunovH_two_rat_rpow G A b α hq_pos hq_lt β 0) hseq

/-! ### 4. Joint Non-Vacuity Witness on a Non-Degenerate Group-Sparse Domain Instance -/

/-- Non-degenerate intended-domain witness verifying joint satisfiability of all hypotheses of
Theorem 2 (`thm_global_convergence`): `m = 2 < n = 4`, `r = 2` non-singleton groups of size `2`,
nonzero sensing matrix `A`, nonzero observation `b`, `p = 2`, `ψ(t) = √t`, `α = 1`, `β > ‖Aᵀ A‖₂`,
strictly positive extrapolation `t_k = 1/2`, and a concrete recursively generated `FITS³` sequence
`fits3ExactSeqL2` starting at a nonzero `x₀`. -/
theorem exists_nontrivial_fits3_global_convergence_witness :
    ∃ (G : GroupPartition 4 2) (A : Matrix (Fin 2) (Fin 4) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (α β τ : ℝ) (t : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 4)),
      A ≠ 0 ∧ b ≠ 0 ∧ x 0 ≠ 0 ∧ 0 < α ∧ gramOpNorm A < β ∧ 0 < τ ∧
      (∀ k, 0 < t k ∧ t k < tBar A β 0) ∧ (⨆ j, t j < tBar A β 0) ∧
      IsRegularizer (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) ∧
      IsSubdiffKLFun (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        (lyapunovH G A b α 2 (fun s ↦ s ^ (1 / 2 : ℝ)) β 0 q : EReal)) ∧
      IsFITS3Sequence G A b α 2 (fun s ↦ s ^ (1 / 2 : ℝ)) β τ 0 t x ∧
      (∃ x_star : EuclideanSpace ℝ (Fin 4),
        Tendsto x atTop (𝓝 x_star) ∧
        IsStationaryPoint G A b α 2 (fun s ↦ s ^ (1 / 2 : ℝ)) x_star) ∧
      Summable (fun k ↦ ‖x k - x (k - 1)‖) := by
  let G : GroupPartition 4 2 := GroupPartition.uniform 2 2 (by norm_num)
  let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]
  let β : ℝ := gramOpNorm A + 1
  let τ : ℝ := 1 / 4
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  let ψ : ℝ → ℝ := fun s ↦ s ^ (1 / 2 : ℝ)
  have hA_ne : A ≠ 0 := by
    intro h0
    have h := congr_fun (congr_fun h0 0) 0
    simp [A] at h
  have hb_ne : b ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [b] at h
  have hx0_ne : x₀ ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0
    simp [x₀] at h
  have hβ : gramOpNorm A < β := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_of_le_of_lt (gramOpNorm_nonneg A) hβ
  have htbar : tBar A β 0 = 1 := tBar_zero hβ
  have htsup : ⨆ j, t j < tBar A β 0 := by
    rw [htbar]
    change ⨆ _ : ℕ, (1 / 2 : ℝ) < 1
    rw [ciSup_const]
    norm_num
  have hreg : IsRegularizer ψ := isRegularizer_rpow (by norm_num) (by norm_num)
  have hkl := isSubdiffKLFun_lyapunovH_two_rpow_half G A b 1 β 0
  let x := fits3ExactSeqL2 G A b 1 ψ β τ t x₀
  have hseq : IsFITS3Sequence G A b 1 2 ψ β τ 0 t x :=
    isFITS3Sequence_fits3ExactSeqL2 G A b zero_lt_one ψ hreg hβ_pos τ t x₀
  have hconv := thm_global_convergence G A b zero_lt_one (by norm_num) ψ hreg hβ τ le_rfl
    zero_lt_one (fun _ ↦ by norm_num) (fun _ ↦ by rw [htbar]; norm_num) htsup hkl hseq
  exact ⟨G, A, b, 1, β, τ, t, x, hA_ne, hb_ne, by simpa [x] using hx0_ne, zero_lt_one, hβ,
    by norm_num, fun _ ↦ ⟨by norm_num, by rw [htbar]; norm_num⟩, htsup, hreg, hkl, hseq,
    hconv.1, hconv.2⟩

end Theorem2

end Papers.arxiv_2501_04491
