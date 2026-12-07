module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07420.ConvergenceCriteria
public import Papers.arxiv_2508_07420.Decomposition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# M-Scheme Inequalities, Counterexamples, and Convergence (`arXiv:2508.07420`, §3.3)

This module formalizes Section 3.3 of Javed, Mitra, and Pop (`arXiv:2508.07420v1`) under standard
Lean axioms: Proposition 3.7 (`M_ineq_LB`), Lemma 3.8 (`3.7`), Theorem 3.3 (`theo:MS`) across its
doubly-degenerate, single-degenerate, and non-degenerate regimes, the specialization to the
explicit canonical decomposition `(decompSmallB, decompCapB)`, and the iterated contraction bounds
of Remark 3.4 (`remark:MS`).

## Main declarations

* `Papers.arxiv_2508_07420.mSchemeWeight_sub_diffQuot_unclipped_ae`,
  `mSchemeWeight_sub_diffQuot_mem_Icc`, `prop_3_7_unclipped_counterexample`: unclipped and globally
  valid clipped bounds for $L_{\rho,n}^i - \rho[s_{\mathrm{prev}}, s_{\mathrm{exact}}]$, together
  with a counterexample to the unclipped lower bound.
* `Papers.arxiv_2508_07420.mScheme_coeffG_bounds_of_le`, `mScheme_coeffG_bounds`,
  `lemma_3_8_clipping_counterexample`, `lemma_3_8_noncanonical_counterexample`: sharp M-scheme
  bounds on $(G_1^i, G_2^i, G_3^i)$ for canonical splittings, together with counterexamples in the
  clipped regime $1 + \epsilon < 2 M \tau$ and for non-canonical `(A.1b)` splittings.
* `Papers.arxiv_2508_07420.mScheme_convergence`, `mScheme_convergence_decomp`, `mSchemeTheta`,
  `mSchemeVarpi`, `mScheme_single_degenerate_step_bound`,
  `mScheme_single_degenerate_linear_convergence`, `mScheme_nondegenerate_linear_convergence`:
  global doubly-degenerate convergence and quantitative linear convergence of the M-scheme.
* `Papers.arxiv_2508_07420.mScheme_single_degenerate_iterated_contraction`,
  `mScheme_combined_iterated_contraction`: iterated contraction rates.

## Source correspondence

* `main.tex:687-731` in `arXiv:2508.07420v1`: Theorem 3.3 and Remark 3.4 for the double-splitting
  M-scheme.
* `main.tex:969-1373` in
  `arXiv:2508.07420v1`: proofs of Proposition 3.7, Lemma 3.8, and Theorem 3.3.

## Formalization Notes

* In `arXiv:2508.07420v1`, Proposition 3.7 (`main.tex:1005`) states the lower
  bound $(M - M_0)\tau \le L_{\rho,n}^i - \rho[s_n^{i-1}, s_n]$ globally; when the upper cap
  $1 + \epsilon$ in `mSchemeWeight` is active, the sharp lower bound is
  $\min(\epsilon, (M - M_0)\tau)$ (`mSchemeWeight_sub_diffQuot_mem_Icc`,
  `prop_3_7_unclipped_counterexample`).
* In `arXiv:2508.07420v1`, Lemma 3.8 (`main.tex:1038-1042`) states
  $G_3^i \le 2 M \tau \le G_1^i$, whereas when $1 + \epsilon < 2 M \tau$ the M-scheme reduces to
  the L-scheme and the sharp separating constant is $\min(2 M \tau, 1 + \epsilon)$
  (`mScheme_coeffG_bounds`, `lemma_3_8_clipping_counterexample`).
* In `arXiv:2508.07420v1`, the proof of Lemma 3.8 (`main.tex:1049-1155`) relies on
  $b \equiv \mathrm{id}$ below $u^*$ and $B' \equiv 1$ above $u^*$ (`IsCanonicalSplitting uStar b
  B`, corresponding to the explicit `(2.7a)`–`(2.7b)` decomposition referenced at
  `main.tex:422-423`). Because the proofs of Theorem 3.3 and Remark 3.4 route through Lemma 3.8,
  every formalized Lemma 3.8, Theorem 3.3, and Remark 3.4 theorem (`mScheme_coeffG_bounds_of_le`,
  `mScheme_coeffG_bounds`, `mScheme_convergence`, `mScheme_single_degenerate_step_bound`,
  `mScheme_single_degenerate_step_bound_sInf`, `mScheme_single_degenerate_linear_convergence`,
  `mScheme_nondegenerate_linear_convergence`, `mScheme_nondegenerate_linear_convergence_sInf`,
  `mScheme_single_degenerate_iterated_contraction`, `mScheme_combined_iterated_contraction`)
  assumes `IsCanonicalSplitting uStar b B` (discharged automatically in
  `mScheme_convergence_decomp`). Note that `lemma_3_8_noncanonical_counterexample` refutes Lemma
  3.8's $G_3^0 \le \min(2 M \tau, 1 + \epsilon)$ bound for non-canonical `(A.1b)` splittings, not
  Theorem 3.3's convergence itself on that constant-$0$ witness.
* In `mScheme_convergence`, global $L^1(\Omega)$ convergence of $s_n^i \to s_n$ uses
  `(hΦ : IsDiffusionPhi ω Φ)` and nonnegativity `(hz_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z)`
  from Proposition 2.5 rather than assuming `StrictMono B` on $(-\infty, 0)$, so the theorem
  applies directly to constant-$0$ negative extensions such as Section 5.2's `(paperToySmallB,
  paperToyCapB)` (`isSplittingPair_paperToy`). `mScheme_convergence_decomp` also retains its
  unconditional $L^2(\Omega)$-data signature via `IsRegularDiffusionPhi.strictMono_decompCapB`.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

private lemma m0_bounds {Kb KB : ℝ≥0} {Λ M_0 : ℝ} (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) :
    0 ≤ M_0 ∧ (Kb : ℝ) * Λ ≤ M_0 ∧ (KB : ℝ) * Λ ≤ M_0 :=
  ⟨hM0 ▸ mul_nonneg hΛ (le_max_of_le_left Kb.coe_nonneg),
    hM0 ▸ mul_comm (Kb : ℝ) Λ ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ,
    hM0 ▸ mul_comm (KB : ℝ) Λ ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) hΛ⟩

/-! ### Section 3.3.1: Proposition 3.7 (`M_ineq_LB`) — Repaired Bounds & Counterexample -/

section Prop37

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma diffQuot_sub_deriv_mem {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {K_ρ : ℝ≥0}
    (hLip : LipschitzWith K_ρ (deriv ρ)) {Λ M_0 τ σ v : ℝ} (hM0 : (K_ρ : ℝ) * Λ ≤ M_0)
    (hτ : 0 < τ) (hdist : |σ - v| ≤ Λ * τ) :
    -M_0 * τ ≤ diffQuot ρ σ v - deriv ρ σ ∧ diffQuot ρ σ v - deriv ρ σ ≤ M_0 * τ := by
  have h0_le_Λ : 0 ≤ Λ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hdist) hτ
  have h1 := abs_diffQuot_sub_deriv_le hρ hLip σ v; rw [abs_sub_comm v σ] at h1
  have h2 : |diffQuot ρ σ v - deriv ρ σ| ≤ M_0 * τ := (h1.trans
    (mul_le_mul_of_nonneg_left hdist K_ρ.coe_nonneg)).trans (by nlinarith [K_ρ.coe_nonneg])
  rw [abs_le] at h2; exact ⟨by linarith [h2.1], h2.2⟩

private lemma mSchemeScalar_sub_diffQuot_unclipped {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (h0 : ∀ s, 0 ≤ deriv ρ s) (h1 : ∀ s, deriv ρ s ≤ 1) {K_ρ : ℝ≥0}
    (hLip : LipschitzWith K_ρ (deriv ρ)) {Λ M_0 M τ ε σ v : ℝ} (hM0 : (K_ρ : ℝ) * Λ ≤ M_0)
    (hM : M_0 < M) (hτ : 0 < τ) (hdist : |σ - v| ≤ Λ * τ)
    (hunclip : max (deriv ρ σ + M * τ) (2 * M * τ) ≤ 1 + ε) :
    mSchemeScalar ρ M τ ε σ - diffQuot ρ σ v ∈ Icc ((M - M_0) * τ) (2 * M * τ) := by
  have hdev := diffQuot_sub_deriv_mem hρ hLip hM0 hτ hdist
  have hq := diffQuot_mem_Icc_of_deriv_mem_Icc hρ h0 h1 σ v
  rw [mSchemeScalar_def, min_eq_left hunclip]
  rcases le_or_gt (2 * M * τ) (deriv ρ σ + M * τ) with hge | hlt
  · rw [max_eq_left hge]; exact ⟨by linarith [hdev.2], by nlinarith [hdev.1]⟩
  · rw [max_eq_right hlt.le]; exact ⟨by linarith [hdev.2], by linarith [hq.1]⟩

private lemma mSchemeScalar_sub_diffQuot_mem_Icc {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (h0 : ∀ s, 0 ≤ deriv ρ s) (h1 : ∀ s, deriv ρ s ≤ 1) {K_ρ : ℝ≥0}
    (hLip : LipschitzWith K_ρ (deriv ρ)) {Λ M_0 M τ ε σ v : ℝ} (hM0 : (K_ρ : ℝ) * Λ ≤ M_0)
    (hM : M_0 < M) (hτ : 0 < τ) (hdist : |σ - v| ≤ Λ * τ) :
    mSchemeScalar ρ M τ ε σ - diffQuot ρ σ v ∈ Icc (min ε ((M - M_0) * τ)) (2 * M * τ) := by
  rcases le_or_gt (max (deriv ρ σ + M * τ) (2 * M * τ)) (1 + ε) with hunclip | hclip
  · have hm := mSchemeScalar_sub_diffQuot_unclipped hρ h0 h1 hLip hM0 hM hτ hdist hunclip
    exact ⟨(min_le_right _ _).trans hm.1, hm.2⟩
  · have hdev := diffQuot_sub_deriv_mem hρ hLip hM0 hτ hdist
    have hq := diffQuot_mem_Icc_of_deriv_mem_Icc hρ h0 h1 σ v
    rw [mSchemeScalar_def, min_eq_right hclip.le]
    refine ⟨(min_le_left _ _).trans (by linarith [hq.2]), ?_⟩
    rcases lt_max_iff.mp hclip with _ | _; · nlinarith [hdev.1]
    · linarith [hq.1]

/-- Almost-everywhere two-sided bound $L_{\rho,n}^i - \rho[s_{\mathrm{prev}}, s_{\mathrm{exact}}]
\in [(M - M_0)\tau, 2 M \tau]$ at points where `mSchemeWeight ρ M τ ε sPrev x < 1 + ε`. -/
theorem mSchemeWeight_sub_diffQuot_unclipped_ae {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (h0 : ∀ s, 0 ≤ deriv ρ s) (h1 : ∀ s, deriv ρ s ≤ 1) {K_ρ : ℝ≥0}
    (hLip : LipschitzWith K_ρ (deriv ρ)) {Λ M_0 M τ ε : ℝ} (hM0 : (K_ρ : ℝ) * Λ ≤ M_0)
    (hM : M_0 < M) (hτ : 0 < τ) {sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - sExact x| ≤ Λ * τ) :
    ∀ᵐ x ∂DomainMeasure Ω, mSchemeWeight ρ M τ ε sPrev x < 1 + ε →
      mSchemeWeight ρ M τ ε sPrev x - diffQuot ρ (sPrev x) (sExact x) ∈
        Icc ((M - M_0) * τ) (2 * M * τ) := by
  filter_upwards [hbdd] with x hx hlt; rw [mSchemeWeight_apply] at hlt ⊢
  refine mSchemeScalar_sub_diffQuot_unclipped hρ h0 h1 hLip hM0 hM hτ hx ?_
  by_contra hgt; push Not at hgt
  rw [mSchemeScalar_def, min_eq_right hgt.le] at hlt; exact lt_irrefl _ hlt

/-- For any splitting pair $(b, B)$ with Lipschitz derivatives, both
$L_{B,n}^i - B[s_{\mathrm{prev}}, s_{\mathrm{exact}}]$ and
$L_{b,n}^i - b[s_{\mathrm{prev}}, s_{\mathrm{exact}}]$ lie in
$[\min(\epsilon, (M - M_0)\tau), 2 M \tau]$ almost everywhere on $\Omega$. -/
theorem mSchemeWeight_sub_diffQuot_mem_Icc {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) {Kb KB : ℝ≥0} (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) {Λ M_0 M τ ε : ℝ} (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 < M) (hτ : 0 < τ) (hε : 0 < ε)
    {sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - sExact x| ≤ Λ * τ) :
    0 < min ε ((M - M_0) * τ) ∧
      (∀ᵐ x ∂DomainMeasure Ω, mSchemeWeight B M τ ε sPrev x - diffQuot B (sPrev x) (sExact x) ∈
        Icc (min ε ((M - M_0) * τ)) (2 * M * τ)) ∧
      (∀ᵐ x ∂DomainMeasure Ω, mSchemeWeight b M τ ε sPrev x - diffQuot b (sPrev x) (sExact x) ∈
        Icc (min ε ((M - M_0) * τ)) (2 * M * τ)) := by
  obtain ⟨_, hKb_le, hKB_le⟩ := m0_bounds hΛ hM0
  refine ⟨lt_min hε (mul_pos (sub_pos.mpr hM) hτ), hbdd.mono fun x hx ↦ ?_, hbdd.mono fun x hx ↦ ?_⟩
  · rw [mSchemeWeight_apply]; exact mSchemeScalar_sub_diffQuot_mem_Icc hsplit.contDiff_B
      hsplit.deriv_B_nonneg hsplit.deriv_B_le_one hLip_B hKB_le hM hτ hx
  · rw [mSchemeWeight_apply]; exact mSchemeScalar_sub_diffQuot_mem_Icc hsplit.contDiff_b
      hsplit.deriv_b_nonneg hsplit.deriv_b_le_one hLip_b hKb_le hM hτ hx

private noncomputable def unitBall1D : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
private theorem isBounded_unitBall1D : IsBounded (unitBall1D : Set (EuclideanSpace ℝ (Fin 1))) :=
  Metric.isBounded_ball
private theorem nonempty_unitBall1D : (unitBall1D : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  ⟨0, Metric.mem_ball_self one_pos⟩
private theorem not_ae_of_ae_not {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {P : EuclideanSpace ℝ (Fin d) → Prop} (hnot : ∀ᵐ x ∂DomainMeasure Ω, ¬ P x) :
    ¬ (∀ᵐ x ∂DomainMeasure Ω, P x) := fun hP ↦
  (by rw [Measure.restrict_apply_univ]
      exact (Ω.isOpen.measure_pos volume hΩ_ne).ne' : DomainMeasure Ω Set.univ ≠ 0)
    (by simpa using ae_iff.mp ((hP.and hnot).mono fun _ h ↦ h.2 h.1))
private theorem deriv_decompCapB_pmeQuadPhi_on_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    deriv (decompCapB pmeQuadPhi (1 / 2)) t = 2 * t := by
  have hev : decompCapB pmeQuadPhi (1 / 2) =ᶠ[nhds t] pmeQuadPhi := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      using decompCapB_of_mem_Icc pmeQuadPhi ⟨hr.1.le, hr.2.le⟩
  rw [hev.deriv_eq, deriv_pmeQuadPhi, max_eq_left ht.1.le]
private theorem two_le_of_lipschitzWith_deriv_decompCapB_pmeQuadPhi {K : ℝ≥0}
    (hK : LipschitzWith K (deriv (decompCapB pmeQuadPhi (1 / 2)))) : (2 : ℝ) ≤ K := by
  have hd := hK.dist_le_mul (3 / 8 : ℝ) (1 / 8 : ℝ)
  rw [deriv_decompCapB_pmeQuadPhi_on_Ioo ⟨by norm_num, by norm_num⟩,
    deriv_decompCapB_pmeQuadPhi_on_Ioo ⟨by norm_num, by norm_num⟩, Real.dist_eq, Real.dist_eq] at hd
  norm_num at hd; linarith
private theorem deriv_decompCapB_pmeQuadPhi_zero :
    deriv (decompCapB pmeQuadPhi (1 / 2)) 0 = 0 := by
  have hL : LipschitzWith 2 (deriv (decompCapB pmeQuadPhi (1 / 2))) := by
    simpa using isRegularDiffusionPhi_pmeQuadPhi.lipschitzWith_deriv_decompCapB
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_) (abs_nonneg _))
  let t : ℝ := min (1 / 4) (η / 5); have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hd := hL.dist_le_mul 0 t
  rw [deriv_decompCapB_pmeQuadPhi_on_Ioo ⟨ht, (min_le_left _ _).trans_lt (by norm_num)⟩,
    Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht, NNReal.coe_ofNat] at hd
  rw [zero_add]; linarith [min_le_right (1 / 4 : ℝ) (η / 5), abs_of_pos (mul_pos two_pos ht),
    abs_sub_abs_le_abs_sub (deriv (decompCapB pmeQuadPhi (1 / 2)) 0) (2 * t)]
private theorem zero_weak_solutions_of_splitting
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ⊤ Φ b B) {M τ ε : ℝ} (hM : 0 < M) (hτ : 0 < τ) (hε : 0 < ε) :
    IsAdvectionFlux (d := d) ⊤ Φ b B (fun _ ↦ 0) 1 ∧
      IsValidInitialData Ω ⊤ Φ 0 ∧
      IsTimeDiscreteWeakSolution (Ω := Ω) b B (fun _ ↦ 0) 0 0 τ 0 ∧
      ∀ _ : ℕ, IsLinearizedWeakSolution (Ω := Ω) b B (fun _ ↦ 0) 0 0
        (zS (0 : ZSpace Ω)) (mSchemeWeight b M τ ε (zS (0 : ZSpace Ω)))
        (mSchemeWeight B M τ ε (zS (0 : ZSpace Ω))) τ 0 := by
  have hsc0 : ∀ {g : ℝ → ℝ}, LipschitzWith 1 g → g 0 = 0 →
      liftL2Scalar (Ω := Ω) g 0 = 0 := fun hg hg0 ↦ by
    ext1; filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hg hg0 (0 : L2Space Ω),
      Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x h1 h2; rw [h1, h2, Pi.zero_apply, hg0]
  have hb0 := hsc0 hsplit.lipschitzWith_b hsplit.b_zero
  have hB0 := hsc0 hsplit.lipschitzWith_B hsplit.B_zero
  have hF0 : liftL2Vec (Ω := Ω) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) 0 = 0 := by
    ext1; filter_upwards [coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd
      (LipschitzWith.const 0) (0 : L2Space Ω), Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (DomainMeasure Ω)] with x h1 h2; rw [h1, h2, Pi.zero_apply]
  have hLb : mulWeightL2 (mSchemeWeight b M τ ε (zS (0 : ZSpace Ω))) 0 = 0 :=
    norm_le_zero_iff.mp ((norm_mulWeightL2_le (isPosBoundedWeight_mSchemeWeight
      (Ω := Ω) hsplit.contDiff_b hM hτ hε (zS (0 : ZSpace Ω))) 0).trans (by simp))
  have hLB : mulWeightL2 (mSchemeWeight B M τ ε (zS (0 : ZSpace Ω))) 0 = 0 :=
    norm_le_zero_iff.mp ((norm_mulWeightL2_le (isPosBoundedWeight_mSchemeWeight
      (Ω := Ω) hsplit.contDiff_B hM hτ hε (zS (0 : ZSpace Ω))) 0).trans (by simp))
  refine ⟨⟨one_pos, fun _ _ _ _ ↦ by rw [sub_zero, norm_zero, zero_pow two_ne_zero]; positivity,
      fun _ _ ↦ by rw [sub_zero, norm_zero, zero_pow two_ne_zero]; positivity⟩,
    ⟨MemLp.zero, Eventually.of_forall fun _ ↦ le_rfl,
      Or.inr ⟨1, one_pos, Eventually.of_forall fun _ ↦ (EReal.coe_lt_top _).le⟩⟩, ?_, fun _ ↦ ?_⟩
  · rw [isTimeDiscreteWeakSolution_iff]
    exact ⟨fun φ ↦ by simp [hF0], fun ϕ ↦ by simp [hb0], fun ψ ↦ by simp [hB0]⟩
  · rw [isLinearizedWeakSolution_iff]
    refine ⟨fun φ ↦ by simp [hF0], fun ϕ ↦ ?_, fun ψ ↦ ?_⟩
    · rw [zU_zero, sub_self, hLb]; simp [hb0]
    · rw [zW_zero, h10Value_zero, sub_self, hLB]; simp [hB0]

/-- Existence of bounded-domain M-scheme problem data satisfying all standing, regularity,
canonical-splitting, step-size, and $L^\infty$-closeness hypotheses on which the unclipped lower
bound $(M - M_0)\tau \le L_{b,n}^0 - b[s_n^0, s_n]$ fails almost everywhere. -/
theorem prop_3_7_unclipped_counterexample :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (Φ b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 1))
      (f : HMinusOneSpace Ω) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (uPrev : L2Space Ω)
      (uStar L_F Λ M_0 M τ ε : ℝ) (Kb KB : ℝ≥0) (z : ZSpace Ω) (zSeq : ℕ → ZSpace Ω),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧ IsDiffusionPhi ⊤ Φ ∧
      HasExtraRegularity ⊤ Φ uStar ∧ IsSplittingPair ⊤ Φ b B ∧ IsCanonicalSplitting uStar b B ∧
      LipschitzWith Kb (deriv b) ∧ LipschitzWith KB (deriv B) ∧
      (∀ K' : ℝ≥0, LipschitzWith K' (deriv B) → (KB : ℝ) ≤ K') ∧
      IsAdvectionFlux ⊤ Φ b B F L_F ∧ IsValidInitialData Ω ⊤ Φ u₀ ∧ 0 < Λ ∧
      M_0 = Λ * max (Kb : ℝ) (KB : ℝ) ∧ 0 < M_0 ∧ M_0 + L_F < M ∧ 0 < τ ∧
      τ < min (1 / (M + M_0)) L_F⁻¹ ∧ 0 < ε ∧ ε < (M - M_0 - L_F) * τ ∧
      IsTimeDiscreteWeakSolution b B F f uPrev τ z ∧
      (∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
        (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i)))
        τ (zSeq (i + 1))) ∧
      (∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) ∧
      ¬ (∀ᵐ x ∂DomainMeasure Ω, (M - M_0) * τ ≤
          mSchemeWeight b M τ ε (zS (zSeq 0)) x - diffQuot b (zS (zSeq 0) x) (zS z x)) := by
  have hsplit := isRegularDiffusionPhi_pmeQuadPhi.isSplittingPair_decomp
  have hcanon := isCanonicalSplitting_decomp ⊤ pmeQuadPhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨hF, hu0, hz, hzi⟩ := zero_weak_solutions_of_splitting isBounded_unitBall1D hsplit
    (M := 5) (τ := 1 / 10) (ε := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨unitBall1D, pmeQuadPhi, decompSmallB ⊤ pmeQuadPhi (1 / 2), decompCapB pmeQuadPhi (1 / 2),
    fun _ ↦ 0, 0, 0, 0, 1 / 2, 1, 1, 2, 5, 1 / 10, 1 / 10, 2, 2, 0, fun _ ↦ 0,
    isBounded_unitBall1D, nonempty_unitBall1D, isDiffusionPhi_pmeQuadPhi,
    hasExtraRegularity_pmeQuadPhi, hsplit, hcanon,
    isRegularDiffusionPhi_pmeQuadPhi.lipschitzWith_deriv_decompSmallB,
    by simpa using isRegularDiffusionPhi_pmeQuadPhi.lipschitzWith_deriv_decompCapB,
    fun _ ↦ two_le_of_lipschitzWith_deriv_decompCapB_pmeQuadPhi, hF, hu0, one_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hz, hzi, fun _ ↦ Eventually.of_forall fun _ ↦ by rw [sub_self, abs_zero]; positivity,
    not_ae_of_ae_not nonempty_unitBall1D ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (DomainMeasure unitBall1D)] with x hx
  have hdb0 := hcanon.deriv_b_eq_one_of_le hsplit.contDiff_b (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [zS_zero, hx, Pi.zero_apply, mSchemeWeight_apply, mSchemeScalar_def,
    diffQuot_self, hdb0, not_le]; norm_num

end Prop37

/-! ### Section 3.3.2: Lemma 3.8 (`3.7`) — Counterexamples & Sharp Repaired Bounds -/

section Lemma38

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : EReal} {Φ b B : ℝ → ℝ}
  {uStar : ℝ} {Kb KB : ℝ≥0} {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F Λ M_0 M τ ε ℓ : ℝ}

/-- Existence of bounded-domain M-scheme problem data in the regime $1 + \epsilon < 2 M \tau$
satisfying all standing, regularity, canonical-splitting, step-size, and $L^\infty$-closeness
hypotheses on which the unclipped lower bound $2 M \tau \le G_1^0$ fails almost everywhere. -/
theorem lemma_3_8_clipping_counterexample :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (Φ b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 1))
      (f : HMinusOneSpace Ω) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (uPrev : L2Space Ω)
      (uStar L_F Λ M_0 M τ ε : ℝ) (Kb KB : ℝ≥0) (z : ZSpace Ω) (zSeq : ℕ → ZSpace Ω),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧ IsDiffusionPhi ⊤ Φ ∧
      HasExtraRegularity ⊤ Φ uStar ∧ IsSplittingPair ⊤ Φ b B ∧ IsCanonicalSplitting uStar b B ∧
      LipschitzWith Kb (deriv b) ∧ LipschitzWith KB (deriv B) ∧
      (∀ K' : ℝ≥0, LipschitzWith K' (deriv B) → (KB : ℝ) ≤ K') ∧
      IsAdvectionFlux ⊤ Φ b B F L_F ∧ IsValidInitialData Ω ⊤ Φ u₀ ∧ 0 < Λ ∧
      M_0 = Λ * max (Kb : ℝ) (KB : ℝ) ∧ 0 < M_0 ∧ M_0 + L_F < M ∧ 0 < τ ∧
      τ < min (1 / (M + M_0)) L_F⁻¹ ∧ 0 < ε ∧ ε < (M - M_0 - L_F) * τ ∧
      IsTimeDiscreteWeakSolution b B F f uPrev τ z ∧
      (∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
        (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i)))
        τ (zSeq (i + 1))) ∧
      (∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) ∧ 1 + ε < 2 * M * τ ∧
      ¬ (∀ᵐ x ∂DomainMeasure Ω, 2 * M * τ ≤ coeffG1 b B (mSchemeWeight b M τ ε (zS (zSeq 0)))
          (mSchemeWeight B M τ ε (zS (zSeq 0))) (zS (zSeq 0)) (zS z) x) := by
  have hsplit := isRegularDiffusionPhi_pmeQuadPhi.isSplittingPair_decomp
  have hcanon := isCanonicalSplitting_decomp ⊤ pmeQuadPhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨hF, hu0, hz, hzi⟩ := zero_weak_solutions_of_splitting isBounded_unitBall1D hsplit
    (M := 12) (τ := 1 / 15) (ε := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨unitBall1D, pmeQuadPhi, decompSmallB ⊤ pmeQuadPhi (1 / 2), decompCapB pmeQuadPhi (1 / 2),
    fun _ ↦ 0, 0, 0, 0, 1 / 2, 1, 1, 2, 12, 1 / 15, 1 / 10, 2, 2, 0, fun _ ↦ 0,
    isBounded_unitBall1D, nonempty_unitBall1D, isDiffusionPhi_pmeQuadPhi,
    hasExtraRegularity_pmeQuadPhi, hsplit, hcanon,
    isRegularDiffusionPhi_pmeQuadPhi.lipschitzWith_deriv_decompSmallB,
    by simpa using isRegularDiffusionPhi_pmeQuadPhi.lipschitzWith_deriv_decompCapB,
    fun _ ↦ two_le_of_lipschitzWith_deriv_decompCapB_pmeQuadPhi, hF, hu0, one_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hz, hzi, fun _ ↦ Eventually.of_forall fun _ ↦ by rw [sub_self, abs_zero]; positivity,
    by norm_num, not_ae_of_ae_not nonempty_unitBall1D ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (DomainMeasure unitBall1D)] with x hx
  have hdb0 := hcanon.deriv_b_eq_one_of_le hsplit.contDiff_b (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [zS_zero, coeffG1_apply, mSchemeWeight_apply, mSchemeScalar_def,
    hx, Pi.zero_apply, diffQuot_self, hdb0, deriv_decompCapB_pmeQuadPhi_zero, not_le]; norm_num

private noncomputable def noncanonRho (s : ℝ) : ℝ :=
  (19 / 20 : ℝ) * s + (1 / 100 : ℝ) * Real.sin s

private theorem hasDerivAt_noncanonRho (s : ℝ) :
    HasDerivAt noncanonRho ((19 / 20 : ℝ) + (1 / 100 : ℝ) * Real.cos s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (19 / 20 : ℝ) * x) (19 / 20) s := by
    simpa using (hasDerivAt_id s).const_mul (19 / 20 : ℝ)
  exact h1.add ((Real.hasDerivAt_sin s).const_mul (1 / 100 : ℝ))

private theorem deriv_noncanonRho (s : ℝ) :
    deriv noncanonRho s = (19 / 20 : ℝ) + (1 / 100 : ℝ) * Real.cos s :=
  (hasDerivAt_noncanonRho s).deriv

private theorem isSplittingPair_noncanonRho :
    IsDiffusionPhi ⊤ id ∧ HasExtraRegularity ⊤ id 1 ∧
      IsSplittingPair ⊤ id noncanonRho noncanonRho ∧
      LipschitzWith (1 / 100) (deriv noncanonRho) ∧
      ∀ K' : ℝ≥0, LipschitzWith K' (deriv noncanonRho) → ((1 / 100 : ℝ≥0) : ℝ) ≤ K' := by
  have hcont_d : Continuous (fun s : ℝ ↦ (19 / 20 : ℝ) + (1 / 100 : ℝ) * Real.cos s) :=
    continuous_const.add (continuous_const.mul Real.continuous_cos)
  have hC1 : ContDiff ℝ 1 noncanonRho := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_noncanonRho s).differentiableAt,
      by rwa [show deriv noncanonRho = _ from funext deriv_noncanonRho]⟩
  have hd_bounds : ∀ s, (47 / 50 : ℝ) ≤ deriv noncanonRho s ∧
      deriv noncanonRho s ≤ 24 / 25 := fun s ↦ by
    rw [deriv_noncanonRho]
    exact ⟨by linarith [(Real.cos_mem_Icc s).1], by linarith [(Real.cos_mem_Icc s).2]⟩
  have hdg : ∀ s, HasDerivAt (deriv noncanonRho) (-(1 / 100 : ℝ) * Real.sin s) s := fun s ↦ by
    rw [show deriv noncanonRho = fun x ↦ (19 / 20 : ℝ) + (1 / 100 : ℝ) * Real.cos x from
      funext deriv_noncanonRho]
    simpa [neg_mul, mul_neg] using
      ((Real.hasDerivAt_cos s).const_mul (1 / 100 : ℝ)).const_add (19 / 20 : ℝ)
  have hLip : LipschitzWith (1 / 100) (deriv noncanonRho) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hdg s).differentiableAt) fun s ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hdg s).deriv, Real.norm_eq_abs]
    push_cast; rw [abs_le]
    exact ⟨by linarith [(Real.sin_mem_Icc s).2], by linarith [(Real.sin_mem_Icc s).1]⟩
  have hopt : ∀ K' : ℝ≥0, LipschitzWith K' (deriv noncanonRho) →
      ((1 / 100 : ℝ≥0) : ℝ) ≤ K' := fun K' hK' ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hmem⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp (hdg (Real.pi / 2))).norm ε hε
    let y := Real.pi / 2 + δ / 2
    have hy_ne : y ≠ Real.pi / 2 := by dsimp [y]; linarith
    have hy_dist : dist y (Real.pi / 2) < δ := by
      dsimp [y]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have h1 := hmem (Set.mem_compl_singleton_iff.mpr hy_ne) hy_dist
    rw [Real.sin_pi_div_two, mul_one, Real.dist_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      slope_def_field, abs_div] at h1
    have h2 : |deriv noncanonRho y - deriv noncanonRho (Real.pi / 2)| / |y - Real.pi / 2| ≤ K' := by
      rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy_ne))]
      simpa [Real.dist_eq] using hK'.dist_le_mul y (Real.pi / 2)
    have h3 : |-(1 / 100 : ℝ)| = ((1 / 100 : ℝ≥0) : ℝ) := by push_cast; norm_num
    rw [h3] at h1
    linarith [(abs_lt.mp h1).1]
  refine ⟨?_, ?_, ?_, hLip, hopt⟩
  · exact
      { omega_cases := Or.inr rfl
        nonneg_on := fun _ hu ↦ (mem_admissibleHalfOpen_iff.mp hu).1
        locallyLipschitz_on := fun _ _ _ ↦ ⟨1, LipschitzWith.id.lipschitzOnWith⟩
        ae_differentiable_on := Eventually.of_forall fun _ ↦ differentiableAt_id
        strictMonoOn := fun _ _ _ _ huv ↦ huv
        map_zero := rfl
        zero_regularity := Or.inl ⟨1, one_pos, (hasDerivAt_id 0).hasDerivWithinAt⟩ }
  · exact
      { uStar_mem := mem_admissibleOpen_iff.mpr ⟨one_pos, EReal.coe_lt_top 1⟩
        differentiableOn := differentiable_id.differentiableOn
        locallyLipschitz_deriv := fun _ _ _ ↦ ⟨0, by
          rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _
          rw [(hasDerivAt_id x).deriv, (hasDerivAt_id y).deriv]; simp⟩
        deriv_le_one := fun u _ _ ↦ by rw [(hasDerivAt_id u).deriv]
        deriv_at_uStar := (hasDerivAt_id 1).deriv
        deriv_ge_one := fun u _ _ ↦ by rw [(hasDerivAt_id u).deriv] }
  · exact
      { contDiff_b := hC1
        contDiff_B := hC1
        b_zero := by simp [noncanonRho]
        B_zero := by simp [noncanonRho]
        deriv_b_nonneg := fun s ↦ by linarith [(hd_bounds s).1]
        deriv_b_le_one := fun s ↦ by linarith [(hd_bounds s).2]
        deriv_B_nonneg := fun s ↦ by linarith [(hd_bounds s).1]
        deriv_B_le_one := fun s ↦ by linarith [(hd_bounds s).2]
        deriv_sum_ge_one := fun s ↦ by linarith [(hd_bounds s).1]
        b_le_omega := fun _ _ ↦ le_top
        comp_eq_of_lt := fun _ _ _ ↦ rfl
        ge_of_eq_omega := fun _ _ hEq ↦ absurd hEq (EReal.coe_ne_top _) }

/-- Existence of bounded-domain M-scheme problem data in the unclipped regime $2 M \tau < 1 +
\epsilon$ with a non-canonical splitting pair $(b, B)$ satisfying all other standing, regularity,
step-size, and $L^\infty$-closeness hypotheses on which $G_3^0 \le \min(2 M \tau, 1 + \epsilon)$
fails almost everywhere. -/
theorem lemma_3_8_noncanonical_counterexample :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (Φ b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 1))
      (f : HMinusOneSpace Ω) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (uPrev : L2Space Ω)
      (uStar L_F Λ M_0 M τ ε : ℝ) (Kb KB : ℝ≥0) (z : ZSpace Ω) (zSeq : ℕ → ZSpace Ω),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧ IsDiffusionPhi ⊤ Φ ∧
      HasExtraRegularity ⊤ Φ uStar ∧ IsSplittingPair ⊤ Φ b B ∧
      LipschitzWith Kb (deriv b) ∧ LipschitzWith KB (deriv B) ∧
      (∀ K' : ℝ≥0, LipschitzWith K' (deriv B) → (KB : ℝ) ≤ K') ∧
      IsAdvectionFlux ⊤ Φ b B F L_F ∧ IsValidInitialData Ω ⊤ Φ u₀ ∧ 0 < Λ ∧
      M_0 = Λ * max (Kb : ℝ) (KB : ℝ) ∧ 0 < M_0 ∧ M_0 + L_F < M ∧ 0 < τ ∧
      τ < min (1 / (M + M_0)) L_F⁻¹ ∧ 0 < ε ∧ ε < (M - M_0 - L_F) * τ ∧ 2 * M * τ < 1 + ε ∧
      IsTimeDiscreteWeakSolution b B F f uPrev τ z ∧
      (∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
        (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i)))
        τ (zSeq (i + 1))) ∧
      (∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) ∧
      ¬ (∀ᵐ x ∂DomainMeasure Ω,
          coeffG3 b B (mSchemeWeight b M τ ε (zS (zSeq 0)))
            (mSchemeWeight B M τ ε (zS (zSeq 0))) τ L_F (zS (zSeq 0)) (zS z) x ≤
            min (2 * M * τ) (1 + ε)) := by
  obtain ⟨hΦ, hreg, hsplit, hLip, hopt⟩ := isSplittingPair_noncanonRho
  obtain ⟨_, hu0, hz, hzi⟩ := zero_weak_solutions_of_splitting isBounded_unitBall1D hsplit
    (M := 102 / 10) (τ := 1 / 1000) (ε := 1 / 20000) (by norm_num) (by norm_num) (by norm_num)
  have hF10 : IsAdvectionFlux (d := 1) ⊤ id noncanonRho noncanonRho (fun _ ↦ 0) 10 :=
    ⟨by norm_num, fun _ _ _ _ ↦ by rw [sub_zero, norm_zero, zero_pow two_ne_zero]; positivity,
      fun _ _ ↦ by rw [sub_zero, norm_zero, zero_pow two_ne_zero]; positivity⟩
  refine ⟨unitBall1D, id, noncanonRho, noncanonRho, fun _ ↦ 0, 0, 0, 0, 1, 10, 10, 1 / 10,
    102 / 10, 1 / 1000, 1 / 20000, 1 / 100, 1 / 100, 0, fun _ ↦ 0, isBounded_unitBall1D,
    nonempty_unitBall1D, hΦ, hreg, hsplit, hLip, hLip, hopt, hF10, hu0, by norm_num,
    by push_cast; norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hz, hzi,
    fun _ ↦ Eventually.of_forall fun _ ↦ by rw [sub_self, abs_zero]; positivity,
    not_ae_of_ae_not nonempty_unitBall1D ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (DomainMeasure unitBall1D)] with x hx
  have hdn0 : deriv noncanonRho 0 = 24 / 25 := by rw [deriv_noncanonRho, Real.cos_zero]; norm_num
  simp only [zS_zero, coeffG3_apply, mSchemeWeight_apply, mSchemeScalar_def, hx, Pi.zero_apply,
    diffQuot_self, hdn0, not_le]; norm_num

private lemma mScheme_param_consequences (hLF : 0 < L_F) (hM0 : 0 ≤ M_0) (hM : M_0 + L_F < M)
    (hτ_pos : 0 < τ) (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_lt : ε < (M - M_0 - L_F) * τ) :
    0 < M ∧ M_0 < M ∧ (M + M_0) * τ < 1 ∧ M * τ < 1 ∧
      ε + M_0 * τ + τ * L_F < M * τ ∧ ε < M * τ ∧ ε < 1 - τ * L_F := by
  have hprod_lt : (M + M_0) * τ < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by linarith)).mp (hτ_lt.trans_le (min_le_left _ _))
  exact ⟨by linarith, by linarith, hprod_lt, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma one_side_unit_bounds {ρ₁ ρ₂ : ℝ → ℝ} {K₂ : ℝ≥0} {σ v : ℝ} (hρ₂ : ContDiff ℝ 1 ρ₂)
    (h0₂ : ∀ s, 0 ≤ deriv ρ₂ s) (h1₂ : ∀ s, deriv ρ₂ s ≤ 1) (hℓ₂ : ∀ s, ℓ ≤ deriv ρ₂ s)
    (hLip₂ : LipschitzWith K₂ (deriv ρ₂)) (hK₂ : (K₂ : ℝ) * Λ ≤ M_0) (hLF : 0 < L_F)
    (hM0 : 0 ≤ M_0) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ) (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹)
    (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ) (h2Mτ : 2 * M * τ ≤ 1 + ε)
    (hdist : |σ - v| ≤ Λ * τ) (hd₁ : deriv ρ₁ σ = 1) (hq₁ : diffQuot ρ₁ σ v = 1) :
    let L₁ := mSchemeScalar ρ₁ M τ ε σ; let L₂ := mSchemeScalar ρ₂ M τ ε σ
    let q₂ := diffQuot ρ₂ σ v
    q₂ * L₁ + L₂ * diffQuot ρ₁ σ v - (2 - τ * L_F) * diffQuot ρ₁ σ v * q₂ ≤ 2 * M * τ ∧
      2 * M * τ ≤ diffQuot ρ₁ σ v * L₂ + L₁ * q₂ ∧
      2 * ε * M * τ ≤ 2 * L₂ * L₁ - (diffQuot ρ₁ σ v * L₂ + L₁ * q₂) ∧
      2 * ℓ ≤ diffQuot ρ₁ σ v * L₂ + L₁ * q₂ := by
  intro L₁ L₂ q₂; obtain ⟨hM_pos, hM0_lt_M, _, _, hε_exp, hε_lt_Mτ, hε_lt_1LF⟩ :=
    mScheme_param_consequences hLF hM0 hM hτ_pos hτ_lt hε_lt
  have hL₁ : L₁ = 1 + ε := by
    dsimp [L₁]; rw [mSchemeScalar_def, hd₁]
    exact min_eq_right ((by linarith : 1 + ε ≤ 1 + M * τ).trans (le_max_left _ _))
  have hL₂_2Mτ : 2 * M * τ ≤ L₂ := by
    dsimp [L₂]; rw [mSchemeScalar_def]; exact le_min (le_max_right _ _) h2Mτ
  have hL₂_ℓ : ℓ ≤ L₂ := by
    dsimp [L₂]; rw [mSchemeScalar_def]
    refine le_min ?_ ((hℓ₂ σ).trans ((h1₂ σ).trans (by linarith)))
    exact (hℓ₂ σ).trans ((by linarith [mul_pos hM_pos hτ_pos] :
      deriv ρ₂ σ ≤ deriv ρ₂ σ + M * τ).trans (le_max_left _ _))
  have hq₂_01 := diffQuot_mem_Icc_of_deriv_mem_Icc hρ₂ h0₂ h1₂ σ v
  have hq₂_ℓ := (diffQuot_mem_Icc_of_deriv_mem_Icc hρ₂ hℓ₂ h1₂ σ v).1
  have hL₂_sub := (mSchemeScalar_sub_diffQuot_mem_Icc (ε := ε) hρ₂ h0₂ h1₂ hLip₂ hK₂
    hM0_lt_M hτ_pos hdist).1
  have hmin_pos : 0 < min ε ((M - M_0) * τ) := lt_min hε_pos (mul_pos (by linarith) hτ_pos)
  rw [hq₁, hL₁]; refine ⟨?_, by nlinarith [hq₂_01.1], ?_, by nlinarith [hq₂_01.1]⟩
  · rw [show q₂ * (1 + ε) + L₂ * 1 - (2 - τ * L_F) * 1 * q₂ = L₂ + (τ * L_F - (1 - ε)) * q₂ by ring]
    rcases lt_or_ge (deriv ρ₂ σ) (M * τ) with hlt | hge
    · rw [show L₂ = 2 * M * τ by
        dsimp [L₂]; rw [mSchemeScalar_def, max_eq_right (by linarith), min_eq_left h2Mτ]]
      nlinarith [hq₂_01.1]
    · have hL₂_le : L₂ ≤ deriv ρ₂ σ + M * τ := by
        dsimp [L₂]; rw [mSchemeScalar_def, max_eq_left (by linarith)]; exact min_le_left _ _
      linarith [(diffQuot_sub_deriv_mem hρ₂ hLip₂ hK₂ hτ_pos hdist).1,
        mul_le_of_le_one_right (by positivity : 0 ≤ τ * L_F + ε) hq₂_01.2,
        show deriv ρ₂ σ + M * τ + (τ * L_F - (1 - ε)) * q₂ =
          (deriv ρ₂ σ - q₂) + M * τ + (τ * L_F + ε) * q₂ by ring]
  · rw [show 2 * L₂ * (1 + ε) - (1 * L₂ + (1 + ε) * q₂) = (1 + ε) * (L₂ - q₂) + ε * L₂ by ring]
    nlinarith

private lemma dist_to_mem_uIcc_le {σ v u y : ℝ} (hu : u ∈ Set.uIcc σ v) (hy : y ∈ Set.uIcc σ v) :
    |y - u| ≤ |σ - v| := by
  rw [Set.mem_uIcc] at hu hy; rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (σ - v), neg_abs_le (σ - v)]

private lemma mScheme_scalar_bounds_of_le (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hLF : 0 < L_F) (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (h2Mτ : 2 * M * τ ≤ 1 + ε) (hℓ_b : ∀ s, ℓ ≤ deriv b s) (hℓ_B : ∀ s, ℓ ≤ deriv B s)
    {σ v : ℝ} (hdist : |σ - v| ≤ Λ * τ) :
    let Lb := mSchemeScalar b M τ ε σ; let LB := mSchemeScalar B M τ ε σ
    let qb := diffQuot b σ v; let qB := diffQuot B σ v
    qb * LB + Lb * qB - (2 - τ * L_F) * qb * qB ≤ 2 * M * τ ∧
      2 * M * τ ≤ qb * LB + Lb * qB ∧ 2 * ε * M * τ ≤ 2 * LB * Lb - (qb * LB + Lb * qB) ∧
      2 * ℓ ≤ qb * LB + Lb * qB := by
  intro Lb LB qb qB; obtain ⟨hM0_nn, hKb_le, hKB_le⟩ := m0_bounds hΛ hM0
  by_cases hcase1 : σ ≤ uStar ∧ v ≤ uStar
  · obtain ⟨h1, h2, h3, h4⟩ := one_side_unit_bounds hsplit.contDiff_B hsplit.deriv_B_nonneg
      hsplit.deriv_B_le_one hℓ_B hLip_B hKB_le hLF hM0_nn hM hτ_pos hτ_lt hε_pos hε_lt h2Mτ
      hdist (hcanon.deriv_b_eq_one_of_le hsplit.contDiff_b hcase1.1)
      (hcanon.diffQuot_b_eq_one_of_le hsplit.contDiff_b hcase1.1 hcase1.2)
    exact ⟨by linarith, h2, h3, h4⟩
  · by_cases hcase2 : uStar ≤ σ ∧ uStar ≤ v
    · obtain ⟨h1, h2, h3, h4⟩ := one_side_unit_bounds hsplit.contDiff_b hsplit.deriv_b_nonneg
        hsplit.deriv_b_le_one hℓ_b hLip_b hKb_le hLF hM0_nn hM hτ_pos hτ_lt hε_pos hε_lt h2Mτ
        hdist (hcanon.deriv_B_eq_one_of_ge hsplit.contDiff_B hcase2.1)
        (hcanon.diffQuot_B_eq_one_of_ge hsplit.contDiff_B hcase2.1 hcase2.2)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hu_mem : uStar ∈ Set.uIcc σ v := by
        rw [Set.mem_uIcc]; by_cases hσu : σ ≤ uStar
        · exact Or.inl ⟨hσu, le_of_not_ge fun hvu ↦ hcase1 ⟨hσu, hvu⟩⟩
        · exact Or.inr ⟨le_of_not_ge fun huv ↦ hcase2 ⟨le_of_not_ge hσu, huv⟩, le_of_not_ge hσu⟩
      obtain ⟨_, _, hprod_lt, hMτ_lt1, hε_exp, _, _⟩ :=
        mScheme_param_consequences hLF hM0_nn hM hτ_pos hτ_lt hε_lt
      have hτLF_pos : 0 < τ * L_F := mul_pos hτ_pos hLF
      have hcross : ∀ {ρ : ℝ → ℝ} {K : ℝ≥0}, ContDiff ℝ 1 ρ → (∀ s, 0 ≤ deriv ρ s) →
          (∀ s, ℓ ≤ deriv ρ s) → (∀ s, deriv ρ s ≤ 1) → LipschitzWith K (deriv ρ) →
          (K : ℝ) * Λ ≤ M_0 → deriv ρ uStar = 1 →
          mSchemeScalar ρ M τ ε σ = 1 + ε ∧ 1 - M_0 * τ ≤ diffQuot ρ σ v ∧
            diffQuot ρ σ v ∈ Icc 0 1 ∧ ℓ ≤ diffQuot ρ σ v :=
        fun {ρ K} hρ h0 hℓ h1 hL hK hd1 ↦ by
          have hlow : ∀ y ∈ Set.uIcc σ v, 1 - M_0 * τ ≤ deriv ρ y := fun y hy ↦ by
            have hd := hL.dist_le_mul y uStar; rw [hd1, Real.dist_eq, Real.dist_eq] at hd
            have hm : |deriv ρ y - 1| ≤ M_0 * τ := (hd.trans (mul_le_mul_of_nonneg_left
              ((dist_to_mem_uIcc_le hu_mem hy).trans hdist) K.coe_nonneg)).trans
              (by nlinarith [K.coe_nonneg])
            rw [abs_le] at hm; linarith [hm.1]
          have hdσ := hlow σ Set.left_mem_uIcc
          have hge_min : 1 + ε ≤ max (deriv ρ σ + M * τ) (2 * M * τ) :=
            (by linarith : 1 + ε ≤ deriv ρ σ + M * τ).trans (le_max_left _ _)
          obtain ⟨υ, hυ, hυ_eq⟩ := exists_mem_uIcc_deriv_eq_diffQuot hρ σ v
          refine ⟨by rw [mSchemeScalar_def]; exact min_eq_right hge_min,
            hυ_eq ▸ hlow υ hυ, diffQuot_mem_Icc_of_deriv_mem_Icc hρ h0 h1 σ v,
            (diffQuot_mem_Icc_of_deriv_mem_Icc hρ hℓ h1 σ v).1⟩
      obtain ⟨hLb, hqb_ge, hqb_01, hqb_ℓ⟩ := hcross hsplit.contDiff_b hsplit.deriv_b_nonneg
        hℓ_b hsplit.deriv_b_le_one hLip_b hKb_le
        (hcanon.deriv_b_eq_one_of_le hsplit.contDiff_b le_rfl)
      obtain ⟨hLB, hqB_ge, hqB_01, hqB_ℓ⟩ := hcross hsplit.contDiff_B hsplit.deriv_B_nonneg
        hℓ_B hsplit.deriv_B_le_one hLip_B hKB_le
        (hcanon.deriv_B_eq_one_of_ge hsplit.contDiff_B le_rfl)
      dsimp only [Lb, LB, qb, qB]; rw [hLb, hLB]
      have hsum : 2 * M * τ ≤ diffQuot b σ v + diffQuot B σ v := by linarith
      refine ⟨?_, by nlinarith [hqb_01.1, hqB_01.1], by nlinarith [hqb_01.2, hqB_01.2],
        by nlinarith [hqb_01.1, hqB_01.1]⟩
      rw [show diffQuot b σ v * (1 + ε) + (1 + ε) * diffQuot B σ v -
          (2 - τ * L_F) * diffQuot b σ v * diffQuot B σ v =
          diffQuot b σ v * (1 + ε - diffQuot B σ v) + diffQuot B σ v * (1 + ε - diffQuot b σ v) +
          τ * L_F * (diffQuot b σ v * diffQuot B σ v) by ring]
      linarith [(mul_le_of_le_one_left (by linarith [hqB_01.2]) hqb_01.2).trans
          (by linarith : 1 + ε - diffQuot B σ v ≤ ε + M_0 * τ),
        (mul_le_of_le_one_left (by linarith [hqb_01.2]) hqB_01.2).trans
          (by linarith : 1 + ε - diffQuot b σ v ≤ ε + M_0 * τ),
        mul_le_of_le_one_right hτLF_pos.le
          ((mul_le_of_le_one_right hqb_01.1 hqB_01.2).trans hqb_01.2)]

/-- Almost-everywhere bounds on $(G_1^i, G_2^i, G_3^i)$ for a canonical splitting pair in the
unclipped regime $2 M \tau \le 1 + \epsilon$. -/
theorem mScheme_coeffG_bounds_of_le (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (h2Mτ : 2 * M * τ ≤ 1 + ε) (hℓ_b : ∀ s, ℓ ≤ deriv b s) (hℓ_B : ∀ s, ℓ ≤ deriv B s)
    {sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - sExact x| ≤ Λ * τ) :
    let L_b := mSchemeWeight b M τ ε sPrev; let L_B := mSchemeWeight B M τ ε sPrev
    (∀ᵐ x ∂DomainMeasure Ω, coeffG3 b B L_b L_B τ L_F sPrev sExact x ≤ 2 * M * τ) ∧
      (∀ᵐ x ∂DomainMeasure Ω, 2 * M * τ ≤ coeffG1 b B L_b L_B sPrev sExact x) ∧
      (∀ᵐ x ∂DomainMeasure Ω, 2 * ε * M * τ ≤ coeffG2 b B L_b L_B sPrev sExact x) ∧
      (∀ᵐ x ∂DomainMeasure Ω, 2 * ℓ ≤ coeffG1 b B L_b L_B sPrev sExact x) := by
  have H := fun x (hx : |sPrev x - sExact x| ≤ Λ * τ) ↦ mScheme_scalar_bounds_of_le hsplit hcanon
    hLip_b hLip_B hF.L_F_pos hΛ hM0 hM hτ_pos hτ_lt hε_pos hε_lt h2Mτ hℓ_b hℓ_B hx
  refine ⟨hbdd.mono fun x hx ↦ ?_, hbdd.mono fun x hx ↦ ?_,
    hbdd.mono fun x hx ↦ ?_, hbdd.mono fun x hx ↦ ?_⟩ <;>
    simp only [coeffG1_apply, coeffG2_apply, coeffG3_apply, mSchemeWeight_apply]
  · exact (H x hx).1
  · exact (H x hx).2.1
  · exact (H x hx).2.2.1
  · exact (H x hx).2.2.2

/-- Global almost-everywhere bounds $G_3^i \le \min(2 M \tau, 1 + \epsilon) \le G_1^i$,
$2 \epsilon M \tau \le G_2^i$, and $2 \ell \le G_1^i$ for a canonical splitting pair on $\Omega$. -/
theorem mScheme_coeffG_bounds (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hℓ_b : ∀ s, ℓ ≤ deriv b s) (hℓ_B : ∀ s, ℓ ≤ deriv B s)
    {sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - sExact x| ≤ Λ * τ) :
    let L_b := mSchemeWeight b M τ ε sPrev; let L_B := mSchemeWeight B M τ ε sPrev
    let C := min (2 * M * τ) (1 + ε)
    (∀ᵐ x ∂DomainMeasure Ω, coeffG3 b B L_b L_B τ L_F sPrev sExact x ≤ C) ∧
      (∀ᵐ x ∂DomainMeasure Ω, C ≤ coeffG1 b B L_b L_B sPrev sExact x) ∧
      (∀ᵐ x ∂DomainMeasure Ω, 2 * ε * M * τ ≤ coeffG2 b B L_b L_B sPrev sExact x) ∧
      (∀ᵐ x ∂DomainMeasure Ω, 2 * ℓ ≤ coeffG1 b B L_b L_B sPrev sExact x) := by
  intro L_b L_B C; rcases le_or_gt (2 * M * τ) (1 + ε) with hle | hgt
  · rw [show C = 2 * M * τ from min_eq_left hle]
    exact mScheme_coeffG_bounds_of_le hsplit hcanon hLip_b hLip_B hF hΛ hM0 hM hτ_pos hτ_lt
      hε_pos hε_lt hle hℓ_b hℓ_B hbdd
  · rw [show C = 1 + ε from min_eq_right hgt.le,
      show L_b = lSchemeWeight ε from mSchemeWeight_eq_lSchemeWeight_of_ge b hgt.le sPrev,
      show L_B = lSchemeWeight ε from mSchemeWeight_eq_lSchemeWeight_of_ge B hgt.le sPrev]
    obtain ⟨_, _, _, hMτ_lt1, _, _, hε_lt_1LF⟩ :=
      mScheme_param_consequences hF.L_F_pos (m0_bounds hΛ hM0).1 hM hτ_pos hτ_lt hε_lt
    refine ⟨Eventually.of_forall fun x ↦ lScheme_coeffG3_le hsplit (by linarith) hε_lt_1LF.le
        sPrev sExact x,
      Eventually.of_forall fun x ↦ lScheme_coeffG1_ge hsplit (by linarith) sPrev sExact x,
      Eventually.of_forall fun x ↦
        by nlinarith [lScheme_coeffG2_ge hsplit (by linarith : -1 ≤ ε) sPrev sExact x],
      Eventually.of_forall fun x ↦ ?_⟩
    rw [coeffG1_apply, lSchemeWeight_apply]
    nlinarith [(hsplit.diffQuot_b_mem_Icc (sPrev x) (sExact x)).1,
      (hsplit.diffQuot_B_mem_Icc (sPrev x) (sExact x)).1,
      (diffQuot_mem_Icc_of_deriv_mem_Icc hsplit.contDiff_b hℓ_b hsplit.deriv_b_le_one
        (sPrev x) (sExact x)).1,
      (diffQuot_mem_Icc_of_deriv_mem_Icc hsplit.contDiff_B hℓ_B hsplit.deriv_B_le_one
        (sPrev x) (sExact x)).1]

end Lemma38

/-! ### Section 3.3.3: Theorem 3.3 (`theo:MS`) & Remark 3.4 (`remark:MS`) — All Three Parts -/

section Theorem33

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : EReal} {Φ b B : ℝ → ℝ}
  {uStar : ℝ} {Kb KB : ℝ≥0} {F : ℝ → EuclideanSpace ℝ (Fin d)}
  {L_F Λ M_0 M τ ε ℓ ℓ_B : ℝ} {f : HMinusOneSpace Ω} {uPrev sPrev : L2Space Ω}
  {z zi : ZSpace Ω} {zSeq : ℕ → ZSpace Ω}

private lemma norm_sq_eq_integral_sq (u : L2Space Ω) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂DomainMeasure Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  exact Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
private lemma integrable_l2_sq (u : L2Space Ω) :
    Integrable (fun x ↦ (u x) ^ 2) (DomainMeasure Ω) :=
  (L2.integrable_inner (𝕜 := ℝ) u u).congr (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

private theorem mScheme_convergence_of_strictMono [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 < Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i))) τ
      (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖ +
        ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖ + ‖zW (zSeq i) - zW z‖) atTop (nhds 0) := by
  have hM_pos : 0 < M := by linarith [(m0_bounds hΛ.le hM0).1, hF.L_F_pos]
  have hb := fun i ↦ mScheme_coeffG_bounds hsplit hcanon hLip_b hLip_B hF hΛ.le hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt hsplit.deriv_b_nonneg hsplit.deriv_B_nonneg (hbdd i)
  exact tendsto_of_convergence_criteria_of_strictMono hΩ_bdd hsplit hB_mono hF hτ_pos hz
    (fun i ↦
      isPosBoundedWeight_mSchemeWeight hsplit.contDiff_b hM_pos hτ_pos hε_pos (zS (zSeq i)))
    (fun i ↦
      isPosBoundedWeight_mSchemeWeight hsplit.contDiff_B hM_pos hτ_pos hε_pos (zS (zSeq i)))
    hzi (lt_min (by positivity) (by linarith)) (by positivity : 0 < 2 * ε * M * τ)
    (fun i ↦ (hb i).1) (fun i ↦ (hb i).2.1) (fun i ↦ (hb i).2.2.1)

/-- Global doubly-degenerate convergence of the M-scheme in
$L^1(\Omega) \times L^1(\Omega) \times H_0^1(\Omega)$ for a canonical splitting pair, without
assuming global strict monotonicity of $B$ on $(-\infty, 0]$. -/
theorem mScheme_convergence [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 < Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hz_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z)
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i))) τ
      (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖ +
        ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖ + ‖zW (zSeq i) - zW z‖) atTop (nhds 0) := by
  have hM_pos : 0 < M := by linarith [(m0_bounds hΛ.le hM0).1, hF.L_F_pos]
  have hb := fun i ↦ mScheme_coeffG_bounds hsplit hcanon hLip_b hLip_B hF hΛ.le hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt hsplit.deriv_b_nonneg hsplit.deriv_B_nonneg (hbdd i)
  exact tendsto_of_convergence_criteria hΩ_bdd hΦ hsplit hF hτ_pos hz hz_nonneg
    (fun i ↦
      isPosBoundedWeight_mSchemeWeight hsplit.contDiff_b hM_pos hτ_pos hε_pos (zS (zSeq i)))
    (fun i ↦
      isPosBoundedWeight_mSchemeWeight hsplit.contDiff_B hM_pos hτ_pos hε_pos (zS (zSeq i)))
    hzi (lt_min (by positivity) (by linarith)) (by positivity : 0 < 2 * ε * M * τ)
    (fun i ↦ (hb i).1) (fun i ↦ (hb i).2.1) (fun i ↦ (hb i).2.2.1)

/-- Global doubly-degenerate convergence of the M-scheme specialized to the canonical decomposition
`(decompSmallB ω Φ uStar, decompCapB Φ uStar)`. -/
theorem mScheme_convergence_decomp [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K₁ K₂ : ℝ≥0} (hreg : IsRegularDiffusionPhi ω Φ uStar K₁ K₂)
    (hF : IsAdvectionFlux ω Φ (decompSmallB ω Φ uStar) (decompCapB Φ uStar) F L_F)
    (hΛ : 0 < Λ) (hM0 : M_0 = Λ * max (K₂ : ℝ) ((max 1 K₁ : ℝ≥0) : ℝ))
    (hM : M_0 + L_F < M) (hτ_pos : 0 < τ) (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹)
    (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hz : IsTimeDiscreteWeakSolution (decompSmallB ω Φ uStar) (decompCapB Φ uStar) F f uPrev τ z)
    (hzi : ∀ i, IsLinearizedWeakSolution (decompSmallB ω Φ uStar) (decompCapB Φ uStar)
      F f uPrev (zS (zSeq i))
      (mSchemeWeight (decompSmallB ω Φ uStar) M τ ε (zS (zSeq i)))
      (mSchemeWeight (decompCapB Φ uStar) M τ ε (zS (zSeq i))) τ (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖ +
        ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖ + ‖zW (zSeq i) - zW z‖) atTop (nhds 0) :=
  mScheme_convergence_of_strictMono hΩ_bdd hreg.isSplittingPair_decomp hreg.strictMono_decompCapB
    hreg.isCanonicalSplitting_decomp hreg.lipschitzWith_deriv_decompSmallB
    hreg.lipschitzWith_deriv_decompCapB hF hΛ hM0 hM hτ_pos hτ_lt hε_pos hε_lt hz hzi hbdd

/-- Explicit $\tau$-independent contraction constant $\Theta = (16 M h_\Omega^2 + 5)^{-1}$. -/
noncomputable def mSchemeTheta (Ω : Opens (EuclideanSpace ℝ (Fin d))) (M : ℝ) : ℝ :=
  (16 * M * domainDiam Ω ^ 2 + 5)⁻¹
theorem mSchemeTheta_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (M : ℝ) :
    mSchemeTheta Ω M = (16 * M * domainDiam Ω ^ 2 + 5)⁻¹ := by unfold mSchemeTheta; rfl
theorem mSchemeTheta_pos (hM : 0 < M) : 0 < mSchemeTheta Ω M := by rw [mSchemeTheta_def]; positivity

/-- Explicit $\tau$-independent dissipation constant $\varrho = 4 h_\Omega^2 \Theta > 0$. -/
noncomputable def mSchemeVarpi (Ω : Opens (EuclideanSpace ℝ (Fin d))) (M : ℝ) : ℝ :=
  4 * domainDiam Ω ^ 2 * mSchemeTheta Ω M
theorem mSchemeVarpi_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (M : ℝ) :
    mSchemeVarpi Ω M = 4 * domainDiam Ω ^ 2 * mSchemeTheta Ω M := by unfold mSchemeVarpi; rfl
theorem mSchemeVarpi_pos [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hM : 0 < M) :
    0 < mSchemeVarpi Ω M := by
  rw [mSchemeVarpi_def]; have hd := domainDiam_pos hΩ_bdd hΩ_ne
  have hΘ := mSchemeTheta_pos (Ω := Ω) hM; positivity

/-- Strictly positive $\tau$-independent contraction factor $1 - \ell_B^2 \Theta \in (0, 1)$. -/
theorem mScheme_contraction_factor_mem_Ioo (hM : 0 < M) (hℓ_pos : 0 < ℓ_B) (hℓ_le_one : ℓ_B ≤ 1) :
    1 - ℓ_B ^ 2 * mSchemeTheta Ω M ∈ Ioo (0 : ℝ) 1 := by
  have hΘ := mSchemeTheta_pos (Ω := Ω) hM
  refine ⟨?_, by linarith [show 0 < ℓ_B ^ 2 * mSchemeTheta Ω M by positivity]⟩
  rw [mSchemeTheta_def, ← div_eq_mul_inv]
  have hlt : ℓ_B ^ 2 / (16 * M * domainDiam Ω ^ 2 + 5) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [show ℓ_B ^ 2 ≤ 1 by nlinarith, show 0 ≤ 16 * M * domainDiam Ω ^ 2 by positivity]
  linarith

private lemma mScheme_single_deg_bridge [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hLip_B : LipschitzWith KB (deriv B))
    (hKB_le : (KB : ℝ) * Λ ≤ M_0) (hM0_lt : M_0 < M) (hM_pos : 0 < M) (hτ_pos : 0 < τ)
    (hε_pos : 0 < ε) (hℓ_pos : 0 < ℓ_B) (hℓ_le : ∀ s, ℓ_B ≤ deriv B s)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev
      (mSchemeWeight b M τ ε sPrev) (mSchemeWeight B M τ ε sPrev) τ zi)
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - zS z x| ≤ Λ * τ) :
    let C := min (2 * M * τ) (1 + ε)
    (C + ℓ_B / 2) * ‖zS zi - zS z‖ ^ 2 - C * ‖sPrev - zS z‖ ^ 2 ≤
      (2 * domainDiam Ω ^ 2 / ℓ_B) * ‖h10Grad (zW zi - zW z)‖ ^ 2 := by
  intro C; set es_i : L2Space Ω := zS zi - zS z; set es_prev : L2Space Ω := sPrev - zS z
  set ew_val : L2Space Ω := h10Value (zW zi - zW z)
  have hLB := isPosBoundedWeight_mSchemeWeight (Ω := Ω) hsplit.contDiff_B hM_pos hτ_pos hε_pos sPrev
  have hw_ae : (ew_val : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] fun x ↦
      diffQuot B (sPrev x) (zS z x) * (sPrev x - zS z x) +
      mSchemeWeight B M τ ε sPrev x * (zS zi x - sPrev x) := by
    have hw_eq : ew_val = (liftL2Scalar B sPrev - liftL2Scalar B (zS z)) +
        mulWeightL2 (mSchemeWeight B M τ ε sPrev) (zS zi - sPrev) := by
      dsimp [ew_val]
      rw [h10Value_sub, hz.zW_value_eq, ← hzi.zW_sub_eq, add_comm, sub_add_sub_cancel]
    rw [hw_eq]
    filter_upwards [Lp.coeFn_add (liftL2Scalar B sPrev - liftL2Scalar B (zS z))
      (mulWeightL2 (mSchemeWeight B M τ ε sPrev) (zS zi - sPrev)),
      Lp.coeFn_sub (liftL2Scalar B sPrev) (liftL2Scalar B (zS z)),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero sPrev,
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z),
      coeFn_mulWeightL2 hLB (zS zi - sPrev), Lp.coeFn_sub (zS zi) sPrev] with x ha hs h1 h2 hl hd
    rw [ha, Pi.add_apply, hs, Pi.sub_apply, h1, h2, hl, hd, Pi.sub_apply, diffQuot_mul_sub]
  have hi := (integrable_l2_sq es_i).const_mul (C + ℓ_B / 2)
  have hp := (integrable_l2_sq es_prev).const_mul C
  have hbridge_int : (C + ℓ_B / 2) * ‖es_i‖ ^ 2 - C * ‖es_prev‖ ^ 2 ≤ (2 / ℓ_B) * ‖ew_val‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq es_i, norm_sq_eq_integral_sq es_prev, norm_sq_eq_integral_sq ew_val,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub hi hp]
    refine integral_mono_ae (hi.sub hp) ((integrable_l2_sq ew_val).const_mul _) ?_
    filter_upwards [hw_ae, Lp.coeFn_sub (zS zi) (zS z), Lp.coeFn_sub sPrev (zS z), hbdd]
      with x hwx hsi hsp hx_bdd
    simp only [Pi.sub_apply] at hsi hsp ⊢; rw [hsi, hsp]
    set a := zS zi x - zS z x; set b0 := sPrev x - zS z x
    set q := diffQuot B (sPrev x) (zS z x); set L := mSchemeScalar B M τ ε (sPrev x)
    have hq_mem := diffQuot_mem_Icc_of_deriv_mem_Icc hsplit.contDiff_B hℓ_le
      hsplit.deriv_B_le_one (sPrev x) (zS z x)
    have hL_ge_C : C ≤ L := by
      dsimp [C, L]; rw [mSchemeScalar_def]; exact min_le_min (le_max_right _ _) le_rfl
    have hsub := mSchemeScalar_sub_diffQuot_mem_Icc (ε := ε) hsplit.contDiff_B
      hsplit.deriv_B_nonneg hsplit.deriv_B_le_one hLip_B hKB_le hM0_lt hτ_pos hx_bdd
    have hL_sub_nn : 0 ≤ L - q :=
      (lt_min hε_pos (mul_pos (sub_pos.mpr hM0_lt) hτ_pos)).le.trans hsub.1
    have hL_sub_le_C : L - q ≤ C := by
      rcases le_or_gt (2 * M * τ) (1 + ε) with hle | hgt
      · dsimp [C]; rw [min_eq_left hle]; exact hsub.2
      · dsimp [C, L]; rw [min_eq_right hgt.le, mSchemeScalar_def,
          min_eq_right (hgt.le.trans (le_max_right _ _))]; linarith [hq_mem.1]
    have hwx_eq : ew_val x = q * b0 + L * (a - b0) := by
      rw [hwx, mSchemeWeight_apply, show zS zi x - sPrev x = a - b0 by ring]
    have hyoung2 : 2 * (ew_val x * a) ≤ (2 / ℓ_B) * (ew_val x) ^ 2 + (ℓ_B / 2) * a ^ 2 := by
      linarith [mul_le_weighted_sq_half (half_pos hℓ_pos) (ew_val x) a,
        show 2 * (1 / (2 * (ℓ_B / 2)) * (ew_val x) ^ 2 + (ℓ_B / 2) / 2 * a ^ 2) =
          (2 / ℓ_B) * (ew_val x) ^ 2 + (ℓ_B / 2) * a ^ 2 by field_simp [hℓ_pos.ne']]
    have hid : 2 * ((q * b0 + L * (a - b0)) * a) =
        (L + q) * a ^ 2 - (L - q) * b0 ^ 2 + (L - q) * (a - b0) ^ 2 := by ring
    rw [hwx_eq] at hyoung2 ⊢
    linarith [mul_nonneg hL_sub_nn (sq_nonneg (a - b0)),
      mul_le_mul_of_nonneg_right (by linarith [hq_mem.1] : C + ℓ_B ≤ L + q) (sq_nonneg a),
      mul_le_mul_of_nonneg_right hL_sub_le_C (sq_nonneg b0)]
  have hpoin_sq : ‖ew_val‖ ^ 2 ≤ domainDiam Ω ^ 2 * ‖h10Grad (zW zi - zW z)‖ ^ 2 := by
    simpa [ew_val, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd (zW zi - zW z)) 2
  exact hbridge_int.trans ((mul_le_mul_of_nonneg_left hpoin_sq (by positivity)).trans_eq (by ring))

private lemma mScheme_linear_real_bound {A G S P h C : ℝ} (hG : 0 ≤ G) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hh : 0 < h) (hM_pos : 0 < M) (hτ_pos : 0 < τ) (hMτ_lt1 : M * τ < 1) (hε_pos : 0 < ε)
    (hC_pos : 0 < C) (hC_le : C ≤ 2 * M * τ) (hℓ_pos : 0 < ℓ_B) (hℓ_le_one : ℓ_B ≤ 1)
    (hbase : C * A + τ * G + 2 * ε * M * τ * S ≤ C * P)
    (hbridge : (C + ℓ_B / 2) * A - C * P ≤ (2 * h ^ 2 / ℓ_B) * G) :
    let Θ := (16 * M * h ^ 2 + 5)⁻¹; let ϱ := 4 * h ^ 2 * Θ
    A + ϱ * G + 4 * M * ε * ϱ * S ≤ (1 - ℓ_B ^ 2 * Θ) * P := by
  intro Θ ϱ; let α : ℝ := τ * ℓ_B / (4 * h ^ 2); let D : ℝ := C * (1 + α) + α * (ℓ_B / 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hscaled := mul_le_mul_of_nonneg_left hbridge hα_pos.le
  rw [← mul_assoc, show α * (2 * h ^ 2 / ℓ_B) = τ / 2 by
    dsimp [α]; field_simp [hh.ne', hℓ_pos.ne']; ring] at hscaled
  have hcomb : D * A + (τ / 2) * G + 2 * ε * M * τ * S ≤ (D - α * (ℓ_B / 2)) * P := by
    dsimp [D]; nlinarith
  have h8hD : 8 * h ^ 2 * D ≤ (16 * M * h ^ 2 + 5) * τ := by
    rw [show 8 * h ^ 2 * D = 8 * h ^ 2 * C + 2 * C * τ * ℓ_B + τ * ℓ_B ^ 2 by
      dsimp [D, α]; field_simp [hh.ne']; ring]
    have hCℓ : C * ℓ_B ≤ 2 * M * τ := (mul_le_of_le_one_right hC_pos.le hℓ_le_one).trans hC_le
    linarith [show 8 * h ^ 2 * C ≤ 16 * M * h ^ 2 * τ by nlinarith [sq_pos_of_pos hh],
      show 2 * C * τ * ℓ_B ≤ 4 * τ by nlinarith,
      mul_le_of_le_one_right hτ_pos.le (by nlinarith : ℓ_B ^ 2 ≤ 1)]
  have hϱD : ϱ * D ≤ τ / 2 := by
    rw [show ϱ * D = Θ * (8 * h ^ 2 * D) / 2 by dsimp [ϱ]; ring,
      div_le_div_iff_of_pos_right two_pos]
    exact (mul_le_mul_of_nonneg_left h8hD (by dsimp [Θ]; positivity)).trans_eq
      (by dsimp [Θ]; rw [inv_mul_cancel_left₀ (by positivity)])
  have hgap : ℓ_B ^ 2 * Θ * D ≤ α * (ℓ_B / 2) := by
    rw [show ℓ_B ^ 2 * Θ * D = (ℓ_B ^ 2 / (8 * h ^ 2)) * (2 * (ϱ * D)) by
        dsimp [ϱ]; field_simp [hh.ne']; ring,
      show α * (ℓ_B / 2) = (ℓ_B ^ 2 / (8 * h ^ 2)) * τ by dsimp [α]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hstep_S : 4 * M * ε * ϱ * D ≤ 2 * ε * M * τ :=
    (show 4 * M * ε * ϱ * D = (4 * M * ε) * (ϱ * D) by ring) ▸
      (mul_le_mul_of_nonneg_left hϱD (by positivity)).trans_eq (by ring)
  have hD_rhs : D - α * (ℓ_B / 2) ≤ D - ℓ_B ^ 2 * Θ * D := by linarith
  have hmul : D * (A + ϱ * G + 4 * M * ε * ϱ * S) ≤ D * ((1 - ℓ_B ^ 2 * Θ) * P) := by
    nlinarith [mul_le_mul_of_nonneg_right hϱD hG, mul_le_mul_of_nonneg_right hstep_S hS,
      mul_le_mul_of_nonneg_right hD_rhs hP]
  exact le_of_mul_le_mul_left hmul hD_pos

/-- Explicit single-step $\tau$-independent linear contraction of the M-scheme in the
single-degenerate regime $B' \ge \ell_B > 0$ for a canonical splitting pair. -/
theorem mScheme_single_degenerate_step_bound [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hℓ_pos : 0 < ℓ_B) (hℓ_le : ∀ s, ℓ_B ≤ deriv B s)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev
      (mSchemeWeight b M τ ε sPrev) (mSchemeWeight B M τ ε sPrev) τ zi)
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - zS z x| ≤ Λ * τ) :
    ‖zS zi - zS z‖ ^ 2 + mSchemeVarpi Ω M * ‖h10Grad (zW zi - zW z)‖ ^ 2 +
      4 * M * ε * mSchemeVarpi Ω M * ‖zS zi - sPrev‖ ^ 2 ≤
      (1 - ℓ_B ^ 2 * mSchemeTheta Ω M) * ‖sPrev - zS z‖ ^ 2 := by
  obtain ⟨hM0_nn, _, hKB_le⟩ := m0_bounds hΛ hM0
  obtain ⟨hM_pos, hM0_lt, _, hMτ_lt1, _, _, _⟩ :=
    mScheme_param_consequences hF.L_F_pos hM0_nn hM hτ_pos hτ_lt hε_lt
  have hLb := isPosBoundedWeight_mSchemeWeight (Ω := Ω) hsplit.contDiff_b hM_pos hτ_pos hε_pos sPrev
  have hLB := isPosBoundedWeight_mSchemeWeight (Ω := Ω) hsplit.contDiff_B hM_pos hτ_pos hε_pos sPrev
  obtain ⟨hG3, hG1, hG2, _⟩ := mScheme_coeffG_bounds hsplit hcanon hLip_b hLip_B hF hΛ hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt hsplit.deriv_b_nonneg hsplit.deriv_B_nonneg hbdd
  rw [mSchemeVarpi_def, mSchemeTheta_def]
  exact mScheme_linear_real_bound (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (domainDiam_pos hΩ_bdd hΩ_ne) hM_pos hτ_pos hMτ_lt1 hε_pos
    (lt_min (by positivity) (by linarith)) (min_le_left _ _) hℓ_pos
    ((hℓ_le 0).trans (hsplit.deriv_B_le_one 0))
    (energy_step_of_ae_bounds hΩ_bdd hsplit hF hLb hLB hτ_pos hz hzi hG1 hG2 hG3)
    (mScheme_single_deg_bridge hΩ_bdd hsplit hLip_B hKB_le hM0_lt hM_pos hτ_pos hε_pos hℓ_pos
      hℓ_le hz hzi hbdd)

/-- Infimum formulation $\ell_B := \inf B' > 0$ of the single-degenerate M-scheme step bound for a
canonical splitting pair. -/
theorem mScheme_single_degenerate_step_bound_sInf [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 ≤ Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hℓ_pos : 0 < sInf (Set.range (deriv B))) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev
      (mSchemeWeight b M τ ε sPrev) (mSchemeWeight B M τ ε sPrev) τ zi)
    (hbdd : ∀ᵐ x ∂DomainMeasure Ω, |sPrev x - zS z x| ≤ Λ * τ) :
    ‖zS zi - zS z‖ ^ 2 + mSchemeVarpi Ω M * ‖h10Grad (zW zi - zW z)‖ ^ 2 +
      4 * M * ε * mSchemeVarpi Ω M * ‖zS zi - sPrev‖ ^ 2 ≤
      (1 - (sInf (Set.range (deriv B))) ^ 2 * mSchemeTheta Ω M) * ‖sPrev - zS z‖ ^ 2 :=
  mScheme_single_degenerate_step_bound hΩ_bdd hΩ_ne hsplit hcanon hLip_b hLip_B hF hΛ hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt hℓ_pos
    (fun s ↦ csInf_le ⟨0, forall_mem_range.mpr hsplit.deriv_B_nonneg⟩ (mem_range_self s))
    hz hzi hbdd

/-- Single-degenerate $\tau$-independent linear convergence of the M-scheme for a canonical
splitting pair with constants $\Theta, \varrho > 0$ depending only on $(\Omega, M)$. -/
theorem mScheme_single_degenerate_linear_convergence [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hM_pos : 0 < M) :
    ∃ Θ > 0, ∃ ϱ > 0, ∀ {ω : EReal} {Φ b B : ℝ → ℝ}, IsSplittingPair ω Φ b B →
      ∀ {uStar : ℝ}, IsCanonicalSplitting uStar b B →
      ∀ {Kb KB : ℝ≥0}, LipschitzWith Kb (deriv b) → LipschitzWith KB (deriv B) →
      ∀ {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ}, IsAdvectionFlux ω Φ b B F L_F →
      ∀ {Λ M_0 : ℝ}, 0 ≤ Λ → M_0 = Λ * max (Kb : ℝ) (KB : ℝ) → M_0 + L_F < M →
      ∀ {ℓ_B : ℝ}, 0 < ℓ_B → (∀ s, ℓ_B ≤ deriv B s) →
      ∀ {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ ε : ℝ},
        0 < τ → τ < min (1 / (M + M_0)) L_F⁻¹ → 0 < ε → ε < (M - M_0 - L_F) * τ →
      ∀ {z : ZSpace Ω}, IsTimeDiscreteWeakSolution b B F f uPrev τ z → ∀ {zSeq : ℕ → ZSpace Ω},
        (∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
          (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i)))
          τ (zSeq (i + 1))) →
        (∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) → ∀ i : ℕ,
        ‖zS (zSeq (i + 1)) - zS z‖ ^ 2 + ϱ * ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2 +
          4 * M * ε * ϱ * ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2 ≤
          (1 - ℓ_B ^ 2 * Θ) * ‖zS (zSeq i) - zS z‖ ^ 2 := by
  refine ⟨mSchemeTheta Ω M, mSchemeTheta_pos hM_pos, mSchemeVarpi Ω M,
    mSchemeVarpi_pos hΩ_bdd hΩ_ne hM_pos, ?_⟩
  intro ω Φ b B hsplit uStar hcanon Kb KB hLb hLB F L_F hF Λ M_0 hΛ hM0 hM ℓ_B hℓ_pos hℓ_le
    f uPrev τ ε hτ_pos hτ_lt hε_pos hε_lt z hz zSeq hzi hbdd i
  exact mScheme_single_degenerate_step_bound hΩ_bdd hΩ_ne hsplit hcanon hLb hLB hF hΛ hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt hℓ_pos hℓ_le hz (hzi i) (hbdd i)

/-- Non-degenerate $\tau$-scaled linear convergence step bound for the M-scheme when
$b' \ge \ell$ and $B' \ge \ell$ for a canonical splitting pair. -/
theorem mScheme_nondegenerate_linear_convergence
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hcanon : IsCanonicalSplitting uStar b B)
    (hLip_b : LipschitzWith Kb (deriv b)) (hLip_B : LipschitzWith KB (deriv B))
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 < Λ) (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ))
    (hM : M_0 + L_F < M) (hτ_pos : 0 < τ) (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹)
    (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ) (hℓ_b : ∀ s, ℓ ≤ deriv b s)
    (hℓ_B : ∀ s, ℓ ≤ deriv B s) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i))) τ (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) (i : ℕ) :
    ℓ * ‖zS (zSeq (i + 1)) - zS z‖ ^ 2 + (τ / 2) * ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2 +
      ε * M * τ * ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2 ≤ M * τ * ‖zS (zSeq i) - zS z‖ ^ 2 := by
  have hM_pos : 0 < M := by linarith [(m0_bounds hΛ.le hM0).1, hF.L_F_pos]
  obtain ⟨hG3, _, hG2, hG1_ℓ⟩ := mScheme_coeffG_bounds hsplit hcanon hLip_b hLip_B hF hΛ.le hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt hℓ_b hℓ_B (hbdd i)
  have hstep := energy_step_of_ae_bounds hΩ_bdd hsplit hF
    (isPosBoundedWeight_mSchemeWeight (Ω := Ω) hsplit.contDiff_b hM_pos hτ_pos hε_pos (zS (zSeq i)))
    (isPosBoundedWeight_mSchemeWeight (Ω := Ω) hsplit.contDiff_B hM_pos hτ_pos hε_pos (zS (zSeq i)))
    hτ_pos hz (hzi i) hG1_ℓ hG2 (hG3.mono fun _ hx ↦ hx.trans (min_le_left _ _))
  linarith

/-- Infimum formulation $\ell := \min\{\inf b', \inf B'\}$ of the non-degenerate $\tau$-scaled
M-scheme linear convergence step bound for a canonical splitting pair. -/
theorem mScheme_nondegenerate_linear_convergence_sInf
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hcanon : IsCanonicalSplitting uStar b B)
    (hLip_b : LipschitzWith Kb (deriv b)) (hLip_B : LipschitzWith KB (deriv B))
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 < Λ) (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ))
    (hM : M_0 + L_F < M) (hτ_pos : 0 < τ) (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹)
    (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i))) τ (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) (i : ℕ) :
    let ℓ := min (sInf (Set.range (deriv b))) (sInf (Set.range (deriv B)))
    ℓ * ‖zS (zSeq (i + 1)) - zS z‖ ^ 2 + (τ / 2) * ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2 +
      ε * M * τ * ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2 ≤ M * τ * ‖zS (zSeq i) - zS z‖ ^ 2 :=
  mScheme_nondegenerate_linear_convergence hΩ_bdd hsplit hcanon hLip_b hLip_B hF hΛ hM0 hM
    hτ_pos hτ_lt hε_pos hε_lt
    (fun s ↦ (min_le_left _ _).trans
      (csInf_le ⟨0, forall_mem_range.mpr hsplit.deriv_b_nonneg⟩ (mem_range_self s)))
    (fun s ↦ (min_le_right _ _).trans
      (csInf_le ⟨0, forall_mem_range.mpr hsplit.deriv_B_nonneg⟩ (mem_range_self s)))
    hz hzi hbdd i

/-! #### Remark 3.4 (`remark:MS`, `main.tex:707-723`): Iterated Contraction Rates -/

private lemma drop_two_nonneg {a b c r : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ r) :
    a ≤ r := by linarith
private lemma div_drop_two_nonneg {ℓ a b c m P : ℝ} (hℓ : 0 < ℓ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ℓ * a + b + c ≤ m * P) : a ≤ (m / ℓ) * P := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]; linarith
private lemma iterated_norm_le_of_sq_step {q : ℝ} (hq_pos : 0 < q)
    (hstep : ∀ i : ℕ, ‖zS (zSeq (i + 1)) - zS z‖ ^ 2 ≤ q * ‖zS (zSeq i) - zS z‖ ^ 2) (i : ℕ) :
    ‖zS (zSeq i) - zS z‖ ≤ (Real.sqrt q) ^ i * ‖zS (zSeq 0) - zS z‖ := by
  have hsq_ind : ‖zS (zSeq i) - zS z‖ ^ 2 ≤ q ^ i * ‖zS (zSeq 0) - zS z‖ ^ 2 := by
    induction i with | zero => simp | succ k ih =>
      exact (hstep k).trans ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (by ring))
  rw [show q ^ i * ‖zS (zSeq 0) - zS z‖ ^ 2 = ((Real.sqrt q) ^ i * ‖zS (zSeq 0) - zS z‖) ^ 2 by
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt hq_pos.le]] at hsq_ind
  exact le_of_sq_le_sq hsq_ind (by positivity)

/-- Iterated single-degenerate contraction of the M-scheme for a canonical splitting pair at the
$\tau$-independent rate $\alpha = \sqrt{1 - \ell_B^2 \Theta} \in (0, 1)$. -/
theorem mScheme_single_degenerate_iterated_contraction [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 < Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hℓ_pos : 0 < ℓ_B) (hℓ_le : ∀ s, ℓ_B ≤ deriv B s)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i))) τ (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) :
    let α := Real.sqrt (1 - ℓ_B ^ 2 * mSchemeTheta Ω M)
    α ∈ Ioo (0 : ℝ) 1 ∧ ∀ i : ℕ, ‖zS (zSeq i) - zS z‖ ≤ α ^ i * ‖zS (zSeq 0) - zS z‖ := by
  have hM_pos : 0 < M := by linarith [(m0_bounds hΛ.le hM0).1, hF.L_F_pos]
  have hϱ_pos := mSchemeVarpi_pos hΩ_bdd hΩ_ne hM_pos
  have hmem := mScheme_contraction_factor_mem_Ioo (Ω := Ω) hM_pos hℓ_pos
    ((hℓ_le 0).trans (hsplit.deriv_B_le_one 0))
  refine ⟨⟨Real.sqrt_pos.mpr hmem.1, by simpa using Real.sqrt_lt_sqrt hmem.1.le hmem.2⟩,
    iterated_norm_le_of_sq_step hmem.1 fun k ↦ drop_two_nonneg (by positivity) (by positivity)
      (mScheme_single_degenerate_step_bound hΩ_bdd hΩ_ne hsplit hcanon hLip_b hLip_B hF hΛ.le hM0
        hM hτ_pos hτ_lt hε_pos hε_lt hℓ_pos hℓ_le hz (hzi k) (hbdd k))⟩

/-- Iterated combined and non-degenerate contraction bounds for the M-scheme for a canonical
splitting pair at rate $\alpha = \min(\sqrt{M \tau / \ell}, \sqrt{1 - \ell_B^2 \Theta}) \in (0,
1)$. -/
theorem mScheme_combined_iterated_contraction [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hcanon : IsCanonicalSplitting uStar b B) (hLip_b : LipschitzWith Kb (deriv b))
    (hLip_B : LipschitzWith KB (deriv B)) (hF : IsAdvectionFlux ω Φ b B F L_F) (hΛ : 0 < Λ)
    (hM0 : M_0 = Λ * max (Kb : ℝ) (KB : ℝ)) (hM : M_0 + L_F < M) (hτ_pos : 0 < τ)
    (hτ_lt : τ < min (1 / (M + M_0)) L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < (M - M_0 - L_F) * τ)
    (hℓ_pos : 0 < ℓ) (hℓ_b : ∀ s, ℓ ≤ deriv b s) (hℓ_B : ∀ s, ℓ ≤ deriv B s)
    (hℓB_pos : 0 < ℓ_B) (hℓB_le : ∀ s, ℓ_B ≤ deriv B s)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (mSchemeWeight b M τ ε (zS (zSeq i))) (mSchemeWeight B M τ ε (zS (zSeq i))) τ (zSeq (i + 1)))
    (hbdd : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, |zS (zSeq i) x - zS z x| ≤ Λ * τ) :
    let α := min (Real.sqrt (M * τ / ℓ)) (Real.sqrt (1 - ℓ_B ^ 2 * mSchemeTheta Ω M))
    α ∈ Ioo (0 : ℝ) 1 ∧ (∀ i : ℕ, ‖zS (zSeq i) - zS z‖ ≤ α ^ i * ‖zS (zSeq 0) - zS z‖) ∧
      (∀ i : ℕ, ‖zS (zSeq i) - zS z‖ ≤ (Real.sqrt (M * τ / ℓ)) ^ i * ‖zS (zSeq 0) - zS z‖) := by
  have hM_pos : 0 < M := by linarith [(m0_bounds hΛ.le hM0).1, hF.L_F_pos]
  have hϱ_pos := mSchemeVarpi_pos hΩ_bdd hΩ_ne hM_pos
  let q₁ := M * τ / ℓ; let q₂ := 1 - ℓ_B ^ 2 * mSchemeTheta Ω M
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hmem₂ := mScheme_contraction_factor_mem_Ioo (Ω := Ω) hM_pos hℓB_pos
    ((hℓB_le 0).trans (hsplit.deriv_B_le_one 0))
  have hs₁ : ∀ k, ‖zS (zSeq (k + 1)) - zS z‖ ^ 2 ≤ q₁ * ‖zS (zSeq k) - zS z‖ ^ 2 := fun k ↦
    div_drop_two_nonneg hℓ_pos (by positivity) (by positivity)
      (mScheme_nondegenerate_linear_convergence hΩ_bdd hsplit hcanon hLip_b hLip_B hF hΛ hM0 hM
        hτ_pos hτ_lt hε_pos hε_lt hℓ_b hℓ_B hz hzi hbdd k)
  have hs₂ : ∀ k, ‖zS (zSeq (k + 1)) - zS z‖ ^ 2 ≤ q₂ * ‖zS (zSeq k) - zS z‖ ^ 2 := fun k ↦
    drop_two_nonneg (by positivity) (by positivity)
      (mScheme_single_degenerate_step_bound hΩ_bdd hΩ_ne hsplit hcanon hLip_b hLip_B hF hΛ.le hM0
        hM hτ_pos hτ_lt hε_pos hε_lt hℓB_pos hℓB_le hz (hzi k) (hbdd k))
  have hmin_sqrt : min (Real.sqrt q₁) (Real.sqrt q₂) = Real.sqrt (min q₁ q₂) := by
    rcases le_total q₁ q₂ with hle | hge
    · rw [min_eq_left hle, min_eq_left (Real.sqrt_le_sqrt hle)]
    · rw [min_eq_right hge, min_eq_right (Real.sqrt_le_sqrt hge)]
  refine ⟨⟨lt_min (Real.sqrt_pos.mpr hq₁_pos) (Real.sqrt_pos.mpr hmem₂.1),
      (min_le_right _ _).trans_lt (by simpa using Real.sqrt_lt_sqrt hmem₂.1.le hmem₂.2)⟩,
    fun i ↦ ?_, iterated_norm_le_of_sq_step hq₁_pos hs₁⟩
  rw [hmin_sqrt]; refine iterated_norm_le_of_sq_step (lt_min hq₁_pos hmem₂.1) (fun k ↦ ?_) i
  rcases le_total q₁ q₂ with hle | hge
  · exact (min_eq_left hle).symm ▸ hs₁ k
  · exact (min_eq_right hge).symm ▸ hs₂ k

end Theorem33

end Papers.arxiv_2508_07420
