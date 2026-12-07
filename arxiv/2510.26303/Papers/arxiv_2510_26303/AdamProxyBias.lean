module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2510_26303.Defs
public import Papers.arxiv_2510_26303.FixedPoint
public import Papers.arxiv_2510_26303.AdamProxy

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Implicit Bias and Fixed-Point Characterization of `AdamProxy`

Continuation of `Papers.arxiv_2510_26303.AdamProxy` formalizing the directional implicit bias
and full fixed-point characterization of `AdamProxy` from `arXiv:2510.26303v3`:
`lemma:limit_point`, directional characterization for exponential and logistic losses
(`lemma:direction_proxy`), `thm:fixed_pt` part (d) and full assembly, $\ell_2$-max-margin
convergence on Scaled Rademacher data, and a joint intended-domain non-vacuity witness for
`thm_fixed_pt`. All results are proved under standard Lean axioms.

## Source correspondence
- `0_main_iclr2026.tex:336-359, 387-393`; `1_appendix.tex:620-746, 800-809`.
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Auxiliary Helpers -/

private theorem sum_finset_smul_euclidean_apply {α : Type*} (s : Finset α) (a : α → ℝ)
    {d : ℕ} (v : α → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, a i • v i) k = ∑ i ∈ s, a i * v i k := by
  change (WithLp.ofLp (∑ i ∈ s, a i • v i)) k = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
private theorem empGrad_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    empGrad ℓ x w k = (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv ⟪w, x i⟫_ℝ * x i k := by
  rw [empGrad_def, PiLp.smul_apply, smul_eq_mul]
  have h1 := sum_finset_smul_euclidean_apply Finset.univ (fun _ ↦ (1 : ℝ))
    (fun i ↦ sampleGrad ℓ x i w) k
  simp only [one_smul, one_mul, sampleGrad_apply] at h1; exact congr_arg _ h1
private theorem mahalanobisNormSq_nonneg {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 ≤ m k)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ mahalanobisNormSq m v :=
  mahalanobisNormSq_def m v ▸ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hm k) (sq_nonneg _)
private theorem sq_mahalanobisNorm {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 ≤ m k)
    (v : EuclideanSpace ℝ (Fin d)) : (mahalanobisNorm m v) ^ 2 = mahalanobisNormSq m v :=
  mahalanobisNorm_def m v ▸ Real.sq_sqrt (mahalanobisNormSq_nonneg hm v)
private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have h1 : ∀ i ∈ s, (f i) ^ 2 ≤ f i * ∑ j ∈ s, f j := fun i hi ↦
    (sq (f i)).symm ▸ mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
  exact (Finset.sum_le_sum h1).trans_eq (by rw [← Finset.sum_mul, sq])
private noncomputable def coordMinAbs {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
private noncomputable def coordMaxAbs {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
private theorem coordMinAbs_le {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : Fin d) : coordMinAbs x ≤ |x i k| :=
  Finset.inf'_le (fun p : Fin N × Fin d ↦ |x p.1 p.2|) (Finset.mem_univ (i, k))
private theorem abs_coord_le_coordMaxAbs {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : Fin d) : |x i k| ≤ coordMaxAbs x :=
  Finset.le_sup' (fun p : Fin N × Fin d ↦ |x p.1 p.2|) (Finset.mem_univ (i, k))
private theorem coordMinAbs_pos {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) : 0 < coordMinAbs x :=
  (Finset.lt_inf'_iff _).mpr fun p _ ↦ abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz p.1 p.2)
private theorem coordMaxAbs_pos {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) : 0 < coordMaxAbs x :=
  lt_of_lt_of_le (abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz 0 0))
    (abs_coord_le_coordMaxAbs x 0 0)

/-! ### 2. Normalized Combinations and Limit-Point Lemma (`lemma:limit_point`) -/

/-- Coordinatewise normalized combination
$(\sum_{i \in S} a_i x_i) / \sqrt{\sum_{i \in S} a_i^2 x_i^2}$ over $S$. -/
noncomputable def proxyComb {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) (a : Fin N → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦
    (∑ i ∈ S, a i * x i k) / Real.sqrt (∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2))

theorem proxyComb_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) (a : Fin N → ℝ) :
    proxyComb x S a = WithLp.toLp 2 (fun k ↦
      (∑ i ∈ S, a i * x i k) / Real.sqrt (∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2)) := by rfl

@[simp]
theorem proxyComb_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) (a : Fin N → ℝ) (k : Fin d) :
    proxyComb x S a k =
      (∑ i ∈ S, a i * x i k) / Real.sqrt (∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2) := by rfl

/-- Full-dataset normalized combination `proxyComb x Finset.univ c`. -/
noncomputable def proxyCombAll {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin N → ℝ) : EuclideanSpace ℝ (Fin d) :=
  proxyComb x Finset.univ c

theorem proxyCombAll_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) :
    proxyCombAll x c = proxyComb x Finset.univ c := by rfl

@[simp]
theorem proxyCombAll_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin N → ℝ) (k : Fin d) :
    proxyCombAll x c k =
      (∑ i : Fin N, c i * x i k) / Real.sqrt (∑ i : Fin N, (c i) ^ 2 * (x i k) ^ 2) := by rfl

private theorem proxyComb_pos_smul {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) {r : ℝ} (hr : 0 < r) (a : Fin N → ℝ) :
    proxyComb x S (fun i ↦ r * a i) = proxyComb x S a := by
  ext k; rw [proxyComb_apply, proxyComb_apply]
  have hnum : ∑ i ∈ S, (r * a i) * x i k = r * ∑ i ∈ S, a i * x i k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hden : Real.sqrt (∑ i ∈ S, (r * a i) ^ 2 * (x i k) ^ 2) =
      r * Real.sqrt (∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2) := by
    rw [show ∑ i ∈ S, (r * a i) ^ 2 * (x i k) ^ 2 = r ^ 2 * ∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2
        from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [hnum, hden, mul_div_mul_left _ _ hr.ne']
private theorem proxyCombAll_eq_proxyComb_of_support {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {S : Finset (Fin N)} {c : Fin N → ℝ}
    (hc : ∀ i, i ∉ S → c i = 0) : proxyCombAll x c = proxyComb x S c := by
  ext k; rw [proxyCombAll_apply, proxyComb_apply]
  have h1 : ∑ i : Fin N, c i * x i k = ∑ i ∈ S, c i * x i k :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hc i hi, zero_mul]).symm
  have h2 : ∑ i : Fin N, (c i) ^ 2 * (x i k) ^ 2 = ∑ i ∈ S, (c i) ^ 2 * (x i k) ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      rw [hc i hi, zero_pow (by norm_num), zero_mul]).symm
  rw [h1, h2]

/-- Every cluster point of the normalized vectors `‖proxyComb x S (a t)‖⁻¹ • proxyComb x S (a t)`
is positively proportional to `proxyCombAll x (fun i ↦ c i)` for some
`c ∈ Convex.probSimplex (Fin N)` supported on `S`. -/
theorem lemma_limit_point {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin N)} (hxS : ∀ i ∈ S, ∀ k : Fin d, x i k ≠ 0)
    {a : ℕ → Fin N → ℝ} (ha : ∀ t i, i ∈ S → 0 < a t i)
    {C : ℝ} (hC : 0 < C) (hnorm : ∀ t, C ≤ ‖proxyComb x S (a t)‖)
    {vHat : EuclideanSpace ℝ (Fin d)}
    (hlim : MapClusterPt vHat atTop (fun t ↦ ‖proxyComb x S (a t)‖⁻¹ • proxyComb x S (a t))) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      (∀ i, i ∉ S → c i = 0) ∧ PosProp vHat (proxyCombAll x (fun i ↦ c i)) := by
  have hS : S.Nonempty := by
    by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hz : proxyComb x S (a 0) = 0 := by ext k; simp [proxyComb_apply, hmt]
    have h0 := hnorm 0; rw [hz, norm_zero] at h0; linarith
  let K : Set (EuclideanSpace ℝ (Fin N)) := {c ∈ Convex.probSimplex (Fin N) | ∀ i, i ∉ S → c i = 0}
  have hK_closed : IsClosed K := by
    rw [show K = Convex.probSimplex (Fin N) ∩
        ⋂ (i : Fin N) (_ : i ∉ S), {c : EuclideanSpace ℝ (Fin N) | c i = 0} from by ext c; simp [K]]
    exact (Convex.isClosed_probSimplex (ι := Fin N)).inter (isClosed_iInter fun i ↦
      isClosed_iInter fun _ ↦
        isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)
  have hK_compact : IsCompact K :=
    (Convex.isCompact_probSimplex (ι := Fin N)).of_isClosed_subset hK_closed fun _ hc ↦ hc.1
  let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) := fun c ↦ proxyComb x S (fun i ↦ c i)
  have hF_den_pos : ∀ c ∈ K, ∀ k : Fin d, 0 < ∑ i ∈ S, (c i) ^ 2 * (x i k) ^ 2 := fun c hc k ↦ by
    have hc_simp := Convex.mem_probSimplex_iff.mp hc.1
    have hsumS : ∑ i ∈ S, c i = 1 := by
      linarith [Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hc.2 i hi, hc_simp.2]
    obtain ⟨i₀, hi₀S, hi₀_pos⟩ : ∃ i ∈ S, 0 < c i := by
      by_contra h; push Not at h
      linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (hc_simp.1 i)]
    exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i₀, hi₀S, mul_pos (sq_pos_of_pos hi₀_pos) (sq_pos_of_ne_zero (hxS i₀ hi₀S k))⟩
  have hF_cont : ContinuousOn F K := by
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp
      (continuousOn_pi.mpr fun k c hc ↦ ?_) (Set.mapsTo_univ _ _)
    refine ((continuous_finsetSum S fun i _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul continuous_const).continuousAt.div
      ((continuous_finsetSum S fun i _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow 2).mul
          continuous_const).sqrt).continuousAt
      (Real.sqrt_pos.mpr (hF_den_pos c hc k)).ne').continuousWithinAt
  let dVec : ℕ → EuclideanSpace ℝ (Fin N) := fun t ↦
    WithLp.toLp 2 (fun i ↦ if i ∈ S then a t i / (∑ j ∈ S, a t j) else 0)
  have hsum_pos : ∀ t, 0 < ∑ j ∈ S, a t j := fun t ↦ Finset.sum_pos (fun j hj ↦ ha t j hj) hS
  have hdVec_mem : ∀ t, dVec t ∈ K := fun t ↦ by
    refine ⟨Convex.mem_probSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩,
      fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi⟩
    · dsimp only [dVec]
      split_ifs with hi <;> [exact div_nonneg (ha t i hi).le (hsum_pos t).le; exact le_rfl]
    · rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact (Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h).trans
        (by rw [← Finset.sum_div, div_self (hsum_pos t).ne'])
  have hF_dVec : ∀ t, F (dVec t) = proxyComb x S (a t) := fun t ↦ by
    have h1 : ∀ i ∈ S, dVec t i = (∑ j ∈ S, a t j)⁻¹ * a t i := fun i hi ↦ by
      change (if i ∈ S then a t i / ∑ j ∈ S, a t j else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, div_eq_inv_mul, mul_comm]
    refine (?_ : F (dVec t) = proxyComb x S (fun i ↦ (∑ j ∈ S, a t j)⁻¹ * a t i)).trans
      (proxyComb_pos_smul x S (inv_pos.mpr (hsum_pos t)) (a t))
    ext k; simp only [F, proxyComb_apply]; congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi]
    · exact congr_arg Real.sqrt (Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi])
  obtain ⟨φ, _, hφ_lim⟩ := hlim.tendsto_subseq
  obtain ⟨c, hcK, ψ, hψ_mono, hψ_lim⟩ := hK_compact.tendsto_subseq (fun n ↦ hdVec_mem (φ n))
  have hFc_lim : Tendsto (fun n ↦ F (dVec (φ (ψ n)))) atTop (𝓝 (F c)) :=
    (hF_cont c hcK).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hψ_lim, Filter.Eventually.of_forall fun n ↦ hdVec_mem _⟩)
  have hFc_pos : 0 < ‖F c‖ := lt_of_lt_of_le hC
    (ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hFc_lim)
      (Filter.Eventually.of_forall fun n ↦ by
        dsimp [Function.comp_def]; rw [hF_dVec]; exact hnorm _))
  have hunit_lim :
      Tendsto (fun n ↦ ‖F (dVec (φ (ψ n)))‖⁻¹ • F (dVec (φ (ψ n)))) atTop (𝓝 (‖F c‖⁻¹ • F c)) :=
    ((continuous_norm.continuousAt.tendsto.comp hFc_lim).inv₀ hFc_pos.ne').smul hFc_lim
  rw [show (fun n ↦ ‖F (dVec (φ (ψ n)))‖⁻¹ • F (dVec (φ (ψ n)))) =
      (fun t ↦ ‖proxyComb x S (a t)‖⁻¹ • proxyComb x S (a t)) ∘ φ ∘ ψ from
    funext fun n ↦ by simp [hF_dVec]] at hunit_lim
  have hv_eq := tendsto_nhds_unique (hφ_lim.comp hψ_mono.tendsto_atTop) hunit_lim
  refine ⟨c, hcK.1, hcK.2, ?_⟩; rw [posProp_iff]
  exact ⟨‖F c‖⁻¹, inv_pos.mpr hFc_pos, by rw [hv_eq, proxyCombAll_eq_proxyComb_of_support x hcK.2]⟩

/-! ### 3. Directional Convergence of `AdamProxy` (`lemma:direction_proxy`) -/

private theorem l2_lower_bound_proxyComb {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) {S : Finset (Fin N)} (hS : S.Nonempty)
    {a : Fin N → ℝ} (ha : ∀ i ∈ S, 0 < a i) :
    l2MaxMargin x / coordMaxAbs x ≤ ‖proxyComb x S a‖ := by
  let b2 := coordMaxAbs x; have hb2_pos : 0 < b2 := coordMaxAbs_pos hnz
  obtain ⟨uStar, huStar, _⟩ := existsUnique_isL2MaxMarginDir hsep
  have hunorm := norm_eq_one_of_isL2MaxMarginDir hsep huStar
  have humin : minMargin x uStar = l2MaxMargin x := ((isL2MaxMarginDir_iff x uStar).mp huStar).2
  have hγ_pos : 0 < l2MaxMargin x := l2MaxMargin_pos_of_isLinearlySeparable hsep
  let A : ℝ := ∑ i ∈ S, a i; have hA_pos : 0 < A := Finset.sum_pos (fun i hi ↦ ha i hi) hS
  let M : Fin d → ℝ := fun k ↦ Real.sqrt (∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by
    obtain ⟨i₀, hi₀⟩ := hS
    exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i₀, hi₀, mul_pos (sq_pos_of_pos (ha i₀ hi₀))
        (sq_pos_of_ne_zero ((hasNonzeroCoords_iff x).mp hnz i₀ k))⟩)
  have hM_le : ∀ k, M k ≤ b2 * A := fun k ↦ by
    have hsq : ∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2 ≤ (b2 * A) ^ 2 := by
      have hterm : ∑ i ∈ S, (a i) ^ 2 * (x i k) ^ 2 ≤ b2 ^ 2 * ∑ i ∈ S, (a i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (x i k), mul_comm (b2 ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          (abs_coord_le_coordMaxAbs x i k) 2) (sq_nonneg _)
      refine hterm.trans ?_; dsimp only [A]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg S fun i hi ↦ (ha i hi).le)
        (sq_nonneg b2)
    exact (Real.sqrt_sq (mul_nonneg hb2_pos.le hA_pos.le)).symm ▸ Real.sqrt_le_sqrt hsq
  let gS : EuclideanSpace ℝ (Fin d) := ∑ i ∈ S, a i • x i
  have hinner_ge : l2MaxMargin x * A ≤ ⟪uStar, gS⟫_ℝ := by
    dsimp only [gS, A]; rw [inner_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [real_inner_smul_right, mul_comm (l2MaxMargin x)]
    exact mul_le_mul_of_nonneg_left (humin ▸ minMargin_le x uStar i) (ha i hi).le
  have hmu_sq : mahalanobisNormSq M uStar ≤ b2 * A := by
    rw [mahalanobisNormSq_def]
    exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hM_le k) (sq_nonneg _)).trans_eq
      (by rw [← Finset.mul_sum, ← norm_sq_eq_sum, hunorm, one_pow, mul_one])
  have hmg_sq : mahalanobisNormSq (fun k ↦ (M k)⁻¹) gS ≤ (b2 * A) * ‖proxyComb x S a‖ ^ 2 := by
    rw [mahalanobisNormSq_def, norm_sq_eq_sum,
      Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hgSk := sum_finset_smul_euclidean_apply S a x k; rw [proxyComb_apply]
    change (M k)⁻¹ * (gS k) ^ 2 ≤ (b2 * A) * ((∑ i ∈ S, a i * x i k) / M k) ^ 2
    rw [hgSk, div_pow, show (M k)⁻¹ * (∑ i ∈ S, a i * x i k) ^ 2 =
      M k * ((∑ i ∈ S, a i * x i k) ^ 2 / (M k) ^ 2) from by field_simp [(hM_pos k).ne']]
    exact mul_le_mul_of_nonneg_right (hM_le k) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsq_all : (l2MaxMargin x * A) ^ 2 ≤ (b2 * A * ‖proxyComb x S a‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity)
      (hinner_ge.trans ((le_abs_self _).trans (abs_inner_le_mahalanobisNorm_mul hM_pos uStar gS))) 2
    rw [mul_pow (mahalanobisNorm M uStar), sq_mahalanobisNorm (fun k ↦ (hM_pos k).le),
      sq_mahalanobisNorm (fun k ↦ inv_nonneg.mpr (hM_pos k).le)] at h1
    exact h1.trans ((mul_le_mul hmu_sq hmg_sq
      (mahalanobisNormSq_nonneg (fun k ↦ inv_nonneg.mpr (hM_pos k).le) gS)
      (by positivity)).trans_eq (by ring))
  have hprod := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_all
  rw [div_le_iff₀ hb2_pos]
  exact le_of_mul_le_mul_right (by linarith : l2MaxMargin x * A ≤ ‖proxyComb x S a‖ * b2 * A) hA_pos
private theorem deriv_abs_div_le_of_pos_margins (ℓ : SurrogateLoss) {zᵢ zⱼ Δ : ℝ}
    (hi : 0 < zᵢ) (hdiff : Δ ≤ zⱼ - zᵢ) :
    |ℓ.deriv zⱼ| ≤ 2 * Real.exp (-Δ) * |ℓ.deriv zᵢ| := by
  rw [abs_of_neg (ℓ.deriv_neg zⱼ), abs_of_neg (ℓ.deriv_neg zᵢ)]
  have hexp_diff : Real.exp (-zⱼ) = Real.exp (-(zⱼ - zᵢ)) * Real.exp (-zᵢ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-(zⱼ - zᵢ)) ≤ Real.exp (-Δ) := Real.exp_le_exp.mpr (by linarith)
  cases ℓ with
  | exp =>
    rw [SurrogateLoss.deriv_exp, SurrogateLoss.deriv_exp, neg_neg, neg_neg, hexp_diff]
    nlinarith [Real.exp_pos (-Δ), Real.exp_pos (-zᵢ),
      mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-zᵢ)).le]
  | log =>
    rw [SurrogateLoss.deriv_log, SurrogateLoss.deriv_log, neg_div, neg_div, neg_neg, neg_neg]
    have hi_le : Real.exp (-zᵢ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : Real.exp (-zⱼ) / (1 + Real.exp (-zⱼ)) ≤ Real.exp (-zⱼ) :=
      div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-zⱼ)])
    have h2 : Real.exp (-zᵢ) / 2 ≤ Real.exp (-zᵢ) / (1 + Real.exp (-zᵢ)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
    calc Real.exp (-zⱼ) / (1 + Real.exp (-zⱼ))
        ≤ Real.exp (-(zⱼ - zᵢ)) * Real.exp (-zᵢ) := h1.trans_eq hexp_diff
      _ ≤ 2 * Real.exp (-Δ) * (Real.exp (-zᵢ) / 2) := by
          nlinarith [Real.exp_pos (-Δ), Real.exp_pos (-zᵢ),
            mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-zᵢ)).le]
      _ ≤ 2 * Real.exp (-Δ) * (Real.exp (-zᵢ) / (1 + Real.exp (-zᵢ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
private theorem norm_inv_smul_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u b : ℕ → E} {C : ℝ} (hC : 0 < C) (hb : ∀ t, C ≤ ‖b t‖)
    (hdiff : Tendsto (fun t ↦ u t - b t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖b t‖⁻¹ • b t - ‖u t‖⁻¹ • u t) atTop (𝓝 0) := by
  have hnorm_diff : Tendsto (fun t ↦ ‖u t - b t‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto (0 : E)).comp hdiff
  have hbound : ∀ᶠ t in atTop,
      ‖‖b t‖⁻¹ • b t - ‖u t‖⁻¹ • u t‖ ≤ 2 * C⁻¹ * ‖u t - b t‖ := by
    filter_upwards [hnorm_diff.eventually (Iio_mem_nhds (half_pos hC))] with t ht
    have hbt_pos : 0 < ‖b t‖ := lt_of_lt_of_le hC (hb t)
    have hut_pos : 0 < ‖u t‖ := by
      have := norm_sub_norm_le (b t) (u t); rw [norm_sub_rev] at this; linarith [hb t]
    have h1 : ‖‖b t‖⁻¹ • (b t - u t)‖ ≤ C⁻¹ * ‖u t - b t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbt_pos), norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hC (hb t)) (norm_nonneg _)
    have h2 : ‖(‖b t‖⁻¹ - ‖u t‖⁻¹) • u t‖ ≤ C⁻¹ * ‖u t - b t‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show |‖b t‖⁻¹ - ‖u t‖⁻¹| * ‖u t‖ = |(‖b t‖⁻¹ - ‖u t‖⁻¹) * ‖u t‖| by
          rw [abs_mul, abs_of_pos hut_pos],
        show (‖b t‖⁻¹ - ‖u t‖⁻¹) * ‖u t‖ = (‖u t‖ - ‖b t‖) / ‖b t‖ by
          field_simp [hbt_pos.ne', hut_pos.ne'], abs_div, abs_of_pos hbt_pos]
      exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hbt_pos.le).trans
        ((div_le_div_of_nonneg_left (norm_nonneg _) hC (hb t)).trans_eq
          (by rw [div_eq_inv_mul, mul_comm]))
    rw [show ‖b t‖⁻¹ • b t - ‖u t‖⁻¹ • u t =
        ‖b t‖⁻¹ • (b t - u t) + (‖b t‖⁻¹ - ‖u t‖⁻¹) • u t from by rw [smul_sub, sub_smul]; abel]
    exact (norm_add_le _ _).trans (by linarith)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (by simpa using hnorm_diff.const_mul (2 * C⁻¹))
private theorem eq_of_step_eq_on_Ico {α : Type*} (f : ℕ → α) {m n : ℕ} (hmn : m ≤ n)
    (hf : ∀ s, m ≤ s → s < n → f (s + 1) = f s) : f n = f m := by
  induction hmn with
  | refl => rfl
  | @step r hr ih =>
    exact (hf r hr (Nat.lt_succ_self r)).trans (ih fun s hs1 hs2 ↦ hf s hs1 (Nat.lt_succ_of_lt hs2))
private theorem wHat_eq_neg_deltaHat {N d : ℕ} [NeZero N] [NeZero d] {ℓ : SurrogateLoss}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) {η : ℕ → ℝ} {w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)}
    (hassump : IsAdamProxyAssump ℓ x η w₀ wHat deltaHat)
    (hnorm_top : Tendsto (fun t ↦ ‖adamProxyW ℓ x η w₀ t‖) atTop atTop) :
    wHat = -deltaHat := by
  obtain ⟨hη_nn, _, hη_sum, hw_dir, hdelta_dir⟩ := (isAdamProxyAssump_iff _ _ _ _ _ _).mp hassump
  let w := adamProxyW ℓ x η w₀
  let delta : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ adamProxyUpdate ℓ x (w t)
  let c2 : ℝ := (N : ℝ) * coordMaxAbs x / l2MaxMargin x
  have hc2_pos : 0 < c2 :=
    div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (coordMaxAbs_pos hnz))
      (l2MaxMargin_pos_of_isLinearlySeparable hsep)
  have hdelta_lb : ∀ t, 1 / c2 ≤ ‖delta t‖ := fun t ↦ norm_adamProxyUpdate_ge ℓ hsep hnz (w t)
  have hdelta_ne : ∀ t, delta t ≠ 0 := fun t h0 ↦ by
    have := hdelta_lb t; rw [h0, norm_zero] at this; linarith [one_div_pos.mpr hc2_pos]
  have hdeltaHat_norm : ‖deltaHat‖ = 1 :=
    tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hdelta_dir)
      (tendsto_const_nhds.congr fun t ↦ by
        have hpos := norm_pos_iff.mpr (hdelta_ne t); dsimp only [Function.comp_def]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
  have hex_pos : ∀ n : ℕ, ∃ t, n ≤ t ∧ 0 < η t := fun n ↦ by
    by_contra h; push Not at h
    have hzero : ∀ t, n ≤ t → η t = 0 := fun t ht ↦ le_antisymm (h t ht) (hη_nn t)
    have hle : ∀ T : ℕ, ∑ t ∈ Finset.range T, η t ≤ ∑ t ∈ Finset.range n, η t := fun T ↦ by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left T n))
        fun t _ _ ↦ hη_nn t
      have hsplit := Finset.sum_range_add_sum_Ico η (le_max_right T n)
      have htail : ∑ t ∈ Finset.Ico n (max T n), η t = 0 :=
        Finset.sum_eq_zero fun t ht ↦ hzero t (Finset.mem_Ico.mp ht).1
      linarith
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp hη_sum) (∑ t ∈ Finset.range n, η t + 1)
    linarith [hle T, hT T le_rfl]
  classical
  let τ : ℕ → ℕ := Nat.rec (Nat.find (hex_pos 0)) fun _ prev ↦ Nat.find (hex_pos (prev + 1))
  have hτ_pos : ∀ k, 0 < η (τ k) := fun k ↦ by
    cases k with
    | zero => exact (Nat.find_spec (hex_pos 0)).2
    | succ k => exact (Nat.find_spec (hex_pos (τ k + 1))).2
  have hτ_le : ∀ k, τ k + 1 ≤ τ (k + 1) := fun k ↦ (Nat.find_spec (hex_pos (τ k + 1))).1
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ hτ_le
  have hgap_zero : ∀ k s, τ k < s → s < τ (k + 1) → η s = 0 := fun k s hs1 hs2 ↦
    le_antisymm (not_lt.mp fun hlt ↦ Nat.find_min (hex_pos (τ k + 1)) hs2 ⟨hs1, hlt⟩) (hη_nn s)
  let b : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.range t, η s * ‖delta s‖
  have hb_step : ∀ t, b (t + 1) - b t = η t * ‖delta t‖ := fun t ↦ by
    dsimp only [b]; rw [Finset.sum_range_succ]; ring
  have hb_top : Tendsto b atTop atTop := by
    have hmono : ∀ t, (1 / c2) * ∑ s ∈ Finset.range t, η s ≤ b t := fun t ↦ by
      dsimp only [b]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦
        (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hdelta_lb s) (hη_nn s))
    exact tendsto_atTop_mono hmono (hη_sum.const_mul_atTop (one_div_pos.mpr hc2_pos))
  let b' : ℕ → ℝ := fun k ↦ b (τ k); let a' : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ w (τ k) - w₀
  have hb'_step : ∀ k, b' (k + 1) - b' k = η (τ k) * ‖delta (τ k)‖ := fun k ↦ by
    have hflat : b (τ (k + 1)) = b (τ k + 1) := eq_of_step_eq_on_Ico b (hτ_le k) fun s hs1 hs2 ↦
      sub_eq_zero.mp (by rw [hb_step s, hgap_zero k s hs1 hs2, zero_mul])
    dsimp only [b']; rw [hflat, hb_step]
  have ha'_step : ∀ k, a' (k + 1) - a' k = -(η (τ k) • delta (τ k)) := fun k ↦ by
    have hflat : w (τ (k + 1)) = w (τ k + 1) := eq_of_step_eq_on_Ico w (hτ_le k) fun s hs1 hs2 ↦ by
      change adamProxyW ℓ x η w₀ (s + 1) = adamProxyW ℓ x η w₀ s
      rw [adamProxyW_succ, hgap_zero k s hs1 hs2, zero_smul, sub_zero]
    dsimp only [a']; rw [sub_sub_sub_cancel_right, hflat]; dsimp only [w, delta]
    rw [adamProxyW_succ]; abel
  have hb'_mono : StrictMono b' := strictMono_nat_of_lt_succ fun k ↦ by
    have := mul_pos (hτ_pos k) (norm_pos_iff.mpr (hdelta_ne (τ k))); linarith [hb'_step k]
  have hb'_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < b' k := fun {k} hk ↦
    lt_of_le_of_lt (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hη_nn s) (norm_nonneg _))
      (hb'_mono (Nat.pos_of_ne_zero (by omega)))
  have hb'_top : Tendsto b' atTop atTop := hb_top.comp hτ_mono.tendsto_atTop
  have hquot : Tendsto (fun k ↦ (b' (k + 1) - b' k)⁻¹ • (a' (k +
    1) - a' k)) atTop (𝓝 (-deltaHat)) := by
    rw [show (fun k ↦ (b' (k + 1) - b' k)⁻¹ • (a' (k + 1) - a' k)) =
        fun k ↦ -(‖delta (τ k)‖⁻¹ • delta (τ k)) from funext fun k ↦ by
      rw [hb'_step, ha'_step, smul_neg, smul_smul]; congr 2; field_simp [(hτ_pos k).ne']]
    exact (hdelta_dir.comp hτ_mono.tendsto_atTop).neg
  have hbw : Tendsto (fun k ↦ (b' k)⁻¹ • w (τ k)) atTop (𝓝 (-deltaHat)) := by
    have hbw0 : Tendsto (fun k ↦ (b' k)⁻¹ • w₀) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hb'_top).smul_const w₀
    rw [show (fun k ↦ (b' k)⁻¹ • w (τ k)) = fun k ↦ (b' k)⁻¹ • a' k + (b' k)⁻¹ • w₀ from
      funext fun k ↦ by dsimp only [a']; rw [← smul_add, sub_add_cancel]]
    simpa using (stolz_cesaro_vec hb'_mono hb'_top hquot).add hbw0
  have hratio : Tendsto (fun k ↦ (b' k)⁻¹ * ‖w (τ k)‖) atTop (𝓝 1) := by
    have hnorm_lim := continuous_norm.continuousAt.tendsto.comp hbw
    rw [norm_neg, hdeltaHat_norm] at hnorm_lim
    refine hnorm_lim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_def]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hb'_pos hk))]
  have hunit : Tendsto (fun k ↦ ‖w (τ k)‖⁻¹ • w (τ k)) atTop (𝓝 (-deltaHat)) := by
    have hcomb := (hratio.inv₀ one_ne_zero).smul hbw; rw [inv_one, one_smul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (hnorm_top.comp hτ_mono.tendsto_atTop).eventually_gt_atTop 0] with k hk hwpos
    rw [smul_smul]; congr 1; field_simp [(hb'_pos hk).ne', hwpos.ne']
  exact tendsto_nhds_unique (hw_dir.comp hτ_mono.tendsto_atTop) hunit

private theorem proxyComb_tail_tendsto_zero {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    {S : Finset (Fin N)} (hS_ne : S.Nonempty)
    {a : ℕ → Fin N → ℝ} (ha_pos : ∀ t i, 0 < a t i)
    {ε : ℕ → ℝ} (hε_nn : ∀ t, 0 ≤ ε t) (hε_lim : Tendsto ε atTop (𝓝 0))
    (ha_ratio : ∀ᶠ t in atTop, ∀ i ∈ S, ∀ j ∈ Finset.univ \ S, a t j ≤ ε t * a t i) :
    Tendsto (fun t ↦ proxyComb x Finset.univ (a t) - proxyComb x S (a t)) atTop (𝓝 0) := by
  let b1 := coordMinAbs x; let b2 := coordMaxAbs x
  have hb1_pos : 0 < b1 := coordMinAbs_pos hnz; have hb2_pos : 0 < b2 := coordMaxAbs_pos hnz
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let Sc : Finset (Fin N) := Finset.univ \ S
  let K₁ : ℝ := (N : ℝ) * (b2 / b1); let K₂ : ℝ := Real.sqrt N * (N : ℝ) * (b2 / b1) ^ 2
  have hScard : (Sc.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ Sc).trans_eq (Fintype.card_fin N)
  have hS_card : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hcoord : ∀ᶠ t in atTop, ∀ k : Fin d,
      |proxyComb x Finset.univ (a t) k - proxyComb x S (a t) k| ≤ K₁ * ε t + K₂ * (ε t) ^ 2 := by
    filter_upwards [ha_ratio] with t ht k
    obtain ⟨i₀, hi₀S⟩ := hS_ne
    have hsum_Sc : ∑ j ∈ Sc, a t j ≤ (N : ℝ) * ε t * a t i₀ := by
      have h1 : ∑ j ∈ Sc, a t j ≤ (Sc.card : ℝ) * (ε t * a t i₀) :=
        (Finset.sum_le_sum fun j hj ↦ ht i₀ hi₀S j hj).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      exact h1.trans ((mul_le_mul_of_nonneg_right hScard
        (mul_nonneg (hε_nn t) (ha_pos t i₀).le)).trans_eq (by ring))
    let denAll := Real.sqrt (∑ i : Fin N, (a t i) ^ 2 * (x i k) ^ 2)
    let denS := Real.sqrt (∑ i ∈ S, (a t i) ^ 2 * (x i k) ^ 2)
    have hdenS_pos : 0 < denS := Real.sqrt_pos.mpr (Finset.sum_pos'
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨i₀, hi₀S, mul_pos
        (sq_pos_of_pos (ha_pos t i₀)) (sq_pos_of_ne_zero ((hasNonzeroCoords_iff x).mp hnz i₀ k))⟩)
    have hdenAll_ge : denS ≤ denAll := Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hdenAll_pos : 0 < denAll := lt_of_lt_of_le hdenS_pos hdenAll_ge
    have hdenS_lb : b1 * a t i₀ ≤ denS := by
      have h1 : (b1 * a t i₀) ^ 2 ≤ (a t i₀) ^ 2 * (x i₀ k) ^ 2 := by
        rw [mul_pow, ← sq_abs (x i₀ k), mul_comm (b1 ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hb1_pos.le (coordMinAbs_le x i₀ k) 2) (sq_nonneg _)
      exact (Real.sqrt_sq (mul_nonneg hb1_pos.le (ha_pos t i₀).le)).symm ▸ Real.sqrt_le_sqrt
        (h1.trans (Finset.single_le_sum (f := fun i ↦ (a t i) ^ 2 * (x i k) ^ 2)
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi₀S))
    have hsplit_num : ∑ i : Fin N, a t i * x i k =
        (∑ i ∈ S, a t i * x i k) + ∑ j ∈ Sc, a t j * x j k := by
      dsimp only [Sc]; rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hsplit_den : ∑ i : Fin N, (a t i) ^ 2 * (x i k) ^ 2 =
        (∑ i ∈ S, (a t i) ^ 2 * (x i k) ^ 2) + ∑ j ∈ Sc, (a t j) ^ 2 * (x j k) ^ 2 := by
      dsimp only [Sc]; rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hdecomp : proxyComb x Finset.univ (a t) k - proxyComb x S (a t) k =
        (∑ j ∈ Sc, a t j * x j k) / denAll + proxyComb x S (a t) k * (denS / denAll - 1) := by
      rw [proxyComb_apply, proxyComb_apply, hsplit_num]
      change ((∑ i ∈ S, a t i * x i k) + ∑ j ∈ Sc, a t j * x j k) / denAll -
          (∑ i ∈ S, a t i * x i k) / denS = (∑ j ∈ Sc, a t j * x j k) / denAll +
          ((∑ i ∈ S, a t i * x i k) / denS) * (denS / denAll - 1)
      field_simp [hdenS_pos.ne', hdenAll_pos.ne']; ring
    have hr_abs : |(∑ j ∈ Sc, a t j * x j k) / denAll| ≤ K₁ * ε t := by
      rw [abs_div, abs_of_pos hdenAll_pos]
      have hnum_abs : |∑ j ∈ Sc, a t j * x j k| ≤ b2 * ∑ j ∈ Sc, a t j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (ha_pos t j), mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_coord_le_coordMaxAbs x j k) (ha_pos t j).le)
      have hnn := mul_nonneg hb2_pos.le (mul_nonneg (mul_nonneg hN_pos.le (hε_nn t))
        (ha_pos t i₀).le)
      exact (div_le_div₀ hnn (hnum_abs.trans (mul_le_mul_of_nonneg_left hsum_Sc hb2_pos.le))
        (mul_pos hb1_pos (ha_pos t i₀)) (hdenS_lb.trans hdenAll_ge)).trans_eq
        (by dsimp only [K₁]; field_simp [hb1_pos.ne', (ha_pos t i₀).ne'])
    have hb_abs : |proxyComb x S (a t) k| ≤ Real.sqrt N := by
      rw [proxyComb_apply, abs_div, abs_of_pos hdenS_pos]
      have hcs_S := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i ↦ |a t i * x i k|)
      have hsum_sq : ∑ i ∈ S, |a t i * x i k| ^ 2 = denS ^ 2 := by
        dsimp only [denS]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, mul_pow]
      rw [hsum_sq] at hcs_S
      have hnum_sq : (∑ i ∈ S, a t i * x i k) ^ 2 ≤ (N : ℝ) * denS ^ 2 := by
        rw [← sq_abs (∑ i ∈ S, a t i * x i k)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans
          (hcs_S.trans (mul_le_mul_of_nonneg_right hS_card (sq_nonneg _)))
      have hnum_le : |∑ i ∈ S, a t i * x i k| ≤ Real.sqrt N * denS := by
        have h1 := Real.sqrt_le_sqrt hnum_sq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg N),
          Real.sqrt_sq hdenS_pos.le] at h1
      exact (div_le_div_of_nonneg_right hnum_le hdenS_pos.le).trans_eq
        (mul_div_cancel_right₀ _ hdenS_pos.ne')
    let q := (N : ℝ) * (b2 / b1) ^ 2 * (ε t) ^ 2
    have hden_ratio_abs : |denS / denAll - 1| ≤ q := by
      have hden_sq_bound : ∑ j ∈ Sc, (a t j) ^ 2 * (x j k) ^ 2 ≤ q * denS ^ 2 := by
        have hterm : ∀ j ∈ Sc, (a t j) ^ 2 * (x j k) ^ 2 ≤
            (b2 / b1) ^ 2 * (ε t) ^ 2 * (b1 * a t i₀) ^ 2 := fun j hj ↦ by
          have h1 := pow_le_pow_left₀ (ha_pos t j).le (ht i₀ hi₀S j hj) 2
          have h2 : (x j k) ^ 2 ≤ b2 ^ 2 := (sq_abs (x j k)).symm ▸
            pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_coordMaxAbs x j k) 2
          exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq
            (by rw [div_pow, mul_pow, mul_pow]; field_simp [hb1_pos.ne'])
        have hsum1 : ∑ j ∈ Sc, (a t j) ^ 2 * (x j k) ^ 2 ≤
            (Sc.card : ℝ) * ((b2 / b1) ^ 2 * (ε t) ^ 2 * (b1 * a t i₀) ^ 2) :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        exact hsum1.trans ((mul_le_mul hScard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg hb1_pos.le (ha_pos t i₀).le) hdenS_lb 2) (by positivity))
          (by positivity) hN_pos.le).trans_eq (by dsimp only [q]; ring))
      have hdAll : denAll ^ 2 = ∑ i : Fin N, (a t i) ^ 2 * (x i k) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hdS : denS ^ 2 = ∑ i ∈ S, (a t i) ^ 2 * (x i k) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hdiff : denAll - denS ≤ q * denS := le_of_mul_le_mul_right
        (by nlinarith [hden_sq_bound, hsplit_den, hdAll, hdS, hdenS_pos, hdenAll_ge] :
          (denAll - denS) * denS ≤ (q * denS) * denS) hdenS_pos
      have hratio_le : denS / denAll ≤ 1 := (div_le_one hdenAll_pos).mpr hdenAll_ge
      rw [abs_of_nonpos (sub_nonpos.mpr hratio_le), neg_sub]
      calc 1 - denS / denAll = (denAll - denS) / denAll := by field_simp [hdenAll_pos.ne']
        _ ≤ q * (denS / denAll) := (div_le_div_of_nonneg_right hdiff hdenAll_pos.le).trans_eq
            (mul_div_assoc _ _ _)
        _ ≤ q := mul_le_of_le_one_right (by positivity) hratio_le
    rw [hdecomp]
    exact (((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans (add_le_add hr_abs
      (mul_le_mul hb_abs hden_ratio_abs (abs_nonneg _) (Real.sqrt_nonneg _)))).trans_eq
      (by dsimp only [K₂, q]; ring)
  have hnorm_le : ∀ᶠ t in atTop,
      ‖proxyComb x Finset.univ (a t) - proxyComb x S (a t)‖ ≤
        Real.sqrt d * (K₁ * ε t + K₂ * (ε t) ^ 2) := by
    filter_upwards [hcoord] with t ht
    refine (norm_le_sqrt_mul_lInfNorm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d))
    rw [lInfNorm_le_iff (add_nonneg (mul_nonneg (by positivity) (hε_nn t)) (by positivity))]
    exact ht
  have hbound_lim : Tendsto (fun t ↦ Real.sqrt d * (K₁ * ε t + K₂ * (ε t) ^ 2)) atTop (𝓝 0) := by
    simpa using ((hε_lim.const_mul K₁).add ((hε_lim.pow 2).const_mul K₂)).const_mul (Real.sqrt d)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hbound_lim

/-- Directional characterization of `AdamProxy`: under linear separability, nonzero coordinates,
and `IsAdamProxyAssump`, there exists `c ∈ Convex.probSimplex (Fin N)` supported on the
minimum-margin active set such that `PosProp wHat (proxyCombAll x (fun i ↦ c i))`, for both
exponential and logistic losses. -/
theorem lemma_direction_proxy {N d : ℕ} [NeZero N] [NeZero d] {ℓ : SurrogateLoss}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) {η : ℕ → ℝ} {w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)}
    (hassump : IsAdamProxyAssump ℓ x η w₀ wHat deltaHat) :
    ∃ c ∈ Convex.probSimplex (Fin N),
      PosProp wHat (proxyCombAll x (fun i ↦ c i)) ∧
      ∀ i : Fin N, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0 := by
  obtain ⟨hη_nn, hη_ub, hη_sum, hw_dir, hdelta_dir⟩ :=
    (isAdamProxyAssump_iff _ _ _ _ _ _).mp hassump
  let w := adamProxyW ℓ x η w₀
  let delta : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ adamProxyUpdate ℓ x (w t)
  have hloss_lim := prop_AdamProxyMinimizesLoss_explicit ℓ hsep hnz hη_nn hη_ub hη_sum w₀
  have hmargin_top := tendsto_minMargin_atTop_of_tendsto_empLoss_zero ℓ x hloss_lim
  have hnorm_top := tendsto_norm_atTop_of_tendsto_empLoss_zero ℓ x hloss_lim
  have hwHat_eq := wHat_eq_neg_deltaHat hsep hnz hassump hnorm_top
  let γ : ℝ := minMargin x wHat
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ⟪wHat, x i⟫_ℝ = γ
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin N ↦ ⟪wHat, x i⟫_ℝ)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      hi₀.symm.trans (minMargin_def x wHat).symm⟩⟩
  let a : ℕ → Fin N → ℝ := fun t i ↦ -ℓ.deriv ⟪w t, x i⟫_ℝ
  have ha_pos : ∀ t i, 0 < a t i := fun t i ↦ neg_pos.mpr (ℓ.deriv_neg _)
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ proxyComb x Finset.univ (a t)
  let bSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ proxyComb x S (a t)
  have hu_eq : ∀ t, -delta t = (N : ℝ)⁻¹ • u t := fun t ↦ by
    ext k; rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, adamProxyUpdate_apply, empGrad_apply]
    dsimp only [u]; rw [proxyComb_apply]
    have hnum : -((N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv ⟪w t, x i⟫_ℝ * x i k) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, a t i * x i k := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; ring)
    have hden : Real.sqrt (∑ i : Fin N, (sampleGrad ℓ x i (w t) k) ^ 2) =
        Real.sqrt (∑ i : Fin N, (a t i) ^ 2 * (x i k) ^ 2) :=
      congr_arg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by rw [sampleGrad_apply]; dsimp [a]; ring)
    rw [← neg_div, hnum, hden, mul_div_assoc]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hu_dir : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 (-deltaHat)) := by
    rw [show (fun t ↦ ‖u t‖⁻¹ • u t) = fun t ↦ -(‖delta t‖⁻¹ • delta t) from funext fun t ↦ by
      rw [← show ‖-delta t‖⁻¹ • (-delta t) = -(‖delta t‖⁻¹ • delta t) by rw [norm_neg, smul_neg],
        hu_eq t, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos), mul_inv, smul_smul]
      congr 1; field_simp [hN_pos.ne']]
    exact hdelta_dir.neg
  let C : ℝ := l2MaxMargin x / coordMaxAbs x
  have hC_pos : 0 < C := div_pos (l2MaxMargin_pos_of_isLinearlySeparable hsep) (coordMaxAbs_pos hnz)
  have hb_lb : ∀ t, C ≤ ‖bSeq t‖ :=
    fun t ↦ l2_lower_bound_proxyComb hsep hnz hS_ne fun i _ ↦ ha_pos t i
  have hb_dir : Tendsto (fun t ↦ ‖bSeq t‖⁻¹ • bSeq t) atTop (𝓝 (-deltaHat)) := by
    by_cases hSuniv : S = Finset.univ
    · exact hu_dir.congr fun t ↦ by dsimp only [bSeq, u]; rw [hSuniv]
    · have hSc_ne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hmt; apply hSuniv; ext i
        refine ⟨fun _ ↦ Finset.mem_univ i, fun hi ↦ ?_⟩
        by_contra hiS; have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨hi, hiS⟩
        rw [hmt] at this; exact Finset.notMem_empty i this
      let Sc : Finset (Fin N) := Finset.univ \ S
      let γBar : ℝ := Sc.inf' hSc_ne fun j ↦ ⟪wHat, x j⟫_ℝ
      have hΔ_pos : 0 < γBar - γ := by
        rw [sub_pos, Finset.lt_inf'_iff]; intro j hj
        have hjS := (Finset.mem_sdiff.mp hj).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
        exact lt_of_le_of_ne (minMargin_le x wHat j) (Ne.symm hjS)
      let Δ : ℝ := (γBar - γ) / 2; have hΔ : 0 < Δ := half_pos hΔ_pos
      have hgap : ∀ᶠ t in atTop, ∀ i ∈ S, ∀ j ∈ Sc, Δ * ‖w t‖ ≤ ⟪w t, x j⟫_ℝ - ⟪w t, x i⟫_ℝ := by
        have hevt_all : ∀ᶠ t in atTop,
            ∀ i j : Fin N, i ∈ S → j ∈ Sc → Δ ≤ ⟪‖w t‖⁻¹ • w t, x j - x i⟫_ℝ := by
          refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
          by_cases hmem : i ∈ S ∧ j ∈ Sc
          · have hlim_val : Δ < ⟪wHat, x j - x i⟫_ℝ := by
              have hj_ge : γBar ≤ ⟪wHat, x j⟫_ℝ := Finset.inf'_le (fun r ↦ ⟪wHat, x r⟫_ℝ) hmem.2
              rw [inner_sub_right, (Finset.mem_filter.mp hmem.1).2]; dsimp only [Δ]; linarith
            have hlim := Filter.Tendsto.inner (𝕜 := ℝ) hw_dir (tendsto_const_nhds (x := x j - x i))
            exact (hlim.eventually (Ioi_mem_nhds hlim_val)).mono fun _ h _ _ ↦ h.le
          · exact Filter.Eventually.of_forall fun _ hi hj ↦ absurd ⟨hi, hj⟩ hmem
        filter_upwards [hevt_all, hnorm_top.eventually_gt_atTop 0] with t ht hwpos i hi j hj
        have hmul := mul_le_mul_of_nonneg_right (ht i j hi hj) hwpos.le
        rwa [real_inner_smul_left, mul_right_comm, inv_mul_cancel₀ hwpos.ne', one_mul,
          inner_sub_right] at hmul
      let ε : ℕ → ℝ := fun t ↦ 2 * Real.exp (-Δ * ‖w t‖)
      have hε_lim : Tendsto ε atTop (𝓝 0) := by
        have harg : Tendsto (fun t ↦ -Δ * ‖w t‖) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (hnorm_top.const_mul_atTop hΔ)).congr fun t ↦
            (neg_mul Δ ‖w t‖).symm
        simpa [ε] using (Real.tendsto_exp_atBot.comp harg).const_mul 2
      have ha_ratio : ∀ᶠ t in atTop, ∀ i ∈ S, ∀ j ∈ Sc, a t j ≤ ε t * a t i := by
        filter_upwards [hgap, hmargin_top.eventually_gt_atTop 0] with t ht hmpos i hi j hj
        have hi_pos := lt_of_lt_of_le hmpos (minMargin_le x (w t) i); dsimp only [a, ε]
        rw [← abs_of_neg (ℓ.deriv_neg _), ← abs_of_neg (ℓ.deriv_neg _), neg_mul]
        exact deriv_abs_div_le_of_pos_margins ℓ hi_pos (ht i hi j hj)
      have hdiff_lim := proxyComb_tail_tendsto_zero hnz hS_ne ha_pos
        (fun t ↦ by dsimp [ε]; positivity) hε_lim ha_ratio
      have hadd := hu_dir.add (norm_inv_smul_sub_tendsto_zero hC_pos hb_lb hdiff_lim)
      rw [add_zero] at hadd; exact hadd.congr fun t ↦ by dsimp only [u]; abel
  obtain ⟨c, hc_simp, hc_supp, hprop⟩ := lemma_limit_point
    (fun i _ k ↦ (hasNonzeroCoords_iff x).mp hnz i k) (fun t i _ ↦ ha_pos t i) hC_pos hb_lb
    hb_dir.mapClusterPt
  exact ⟨c, hc_simp, hwHat_eq ▸ hprop,
    fun i hi ↦ hc_supp i (fun hmem ↦ hi (Finset.mem_filter.mp hmem).2)⟩

/-! ### 4. Fixed-Point Characterization Part (d), Full Theorem, and SR Convergence -/

private theorem minMargin_pos_of_posProp_proxyCombAll {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    {wHat : EuclideanSpace ℝ (Fin d)} (hw_ne : wHat ≠ 0) {c : Fin N → ℝ}
    (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : ∑ i : Fin N, c i = 1)
    (hprop : PosProp wHat (proxyCombAll x c))
    (hsupp : ∀ i, ⟪wHat, x i⟫_ℝ ≠ minMargin x wHat → c i = 0) : 0 < minMargin x wHat := by
  rw [posProp_iff] at hprop; obtain ⟨α, hα_pos, hw_eq⟩ := hprop
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, 0 < c i₀ := by
    by_contra h; push Not at h
    have hz : ∑ i : Fin N, c i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (hc_nn i)
    linarith
  have hden_pos : ∀ k : Fin d, 0 < Real.sqrt (∑ i : Fin N, (c i) ^ 2 * (x i k) ^ 2) := fun k ↦
    Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (sq_pos_of_pos hi₀)
        (sq_pos_of_ne_zero ((hasNonzeroCoords_iff x).mp hnz i₀ k))⟩)
  have hcomb_ne : proxyCombAll x c ≠ 0 := fun h0 ↦ by rw [h0, smul_zero] at hw_eq; exact hw_ne hw_eq
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, proxyCombAll x c k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hcomb_ne (by ext k; exact h k)
  have hsum_pos : 0 < ∑ k : Fin d, proxyCombAll x c k * (∑ i : Fin N, c i * x i k) := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
    · rw [proxyCombAll_apply, div_mul_eq_mul_div, ← sq]
      exact div_nonneg (sq_nonneg _) (hden_pos k).le
    · rw [proxyCombAll_apply] at hk₀ ⊢
      have hnum_ne : ∑ i : Fin N, c i * x i k₀ ≠ 0 := fun h0 ↦ by simp [h0] at hk₀
      rw [div_mul_eq_mul_div, ← sq]; exact div_pos (sq_pos_of_ne_zero hnum_ne) (hden_pos k₀)
  have hinner_eq : ⟪wHat, ∑ i : Fin N, c i • x i⟫_ℝ = minMargin x wHat := by
    rw [inner_sum]
    calc ∑ i : Fin N, ⟪wHat, c i • x i⟫_ℝ
        = ∑ i : Fin N, c i * minMargin x wHat := Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_right]
          by_cases heq : ⟪wHat, x i⟫_ℝ = minMargin x wHat
          · rw [heq]
          · rw [hsupp i heq, zero_mul, zero_mul]
      _ = minMargin x wHat := by rw [← Finset.sum_mul, hc_sum, one_mul]
  have hinner_pos : 0 < ⟪wHat, ∑ i : Fin N, c i • x i⟫_ℝ := by
    rw [hw_eq, real_inner_smul_left, inner_eq_sum]
    exact mul_pos hα_pos (hsum_pos.trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [sum_finset_smul_euclidean_apply]))
  linarith
private theorem norm_wHat_eq_one {N d : ℕ} [NeZero N] [NeZero d] {ℓ : SurrogateLoss}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) {η : ℕ → ℝ} {w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)}
    (hassump : IsAdamProxyAssump ℓ x η w₀ wHat deltaHat) : ‖wHat‖ = 1 := by
  obtain ⟨hη_nn, hη_ub, hη_sum, hw_dir, _⟩ := (isAdamProxyAssump_iff _ _ _ _ _ _).mp hassump
  have hnorm := tendsto_norm_atTop_of_tendsto_empLoss_zero ℓ x
    (prop_AdamProxyMinimizesLoss_explicit ℓ hsep hnz hη_nn hη_ub hη_sum w₀)
  refine tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hw_dir) ?_
  refine tendsto_const_nhds.congr' ((hnorm.eventually_gt_atTop 0).mono fun _ ht ↦ ?_)
  dsimp only [Function.comp_def]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne', eq_comm]

/-- Fixed-point characterization of the `AdamProxy` limit direction: there exists a fixed point
$\mathbf{c}^* \in \Delta^{N-1}$ of `adamFixedPointMap x` such that
$\hat{w} \propto \mathbf{p}(\mathbf{c}^*)$. -/
theorem thm_fixed_pt_part_d {N d : ℕ} [NeZero N] [NeZero d] {ℓ : SurrogateLoss}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {η : ℕ → ℝ} {w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)}
    (hassump : IsAdamProxyAssump ℓ x η w₀ wHat deltaHat) :
    ∃ cStar ∈ Convex.probSimplex (Fin N),
      adamFixedPointMap x cStar = cStar ∧ PosProp wHat (adamPrimal x cStar) := by
  obtain ⟨c, hc_simp, hprop, hsupp⟩ := lemma_direction_proxy hsep hnz hassump
  have hwHat_norm := norm_wHat_eq_one hsep hnz hassump
  have hwHat_ne : wHat ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwHat_norm; norm_num at hwHat_norm
  have hc_prop := Convex.mem_probSimplex_iff.mp hc_simp
  have hγ_pos := minMargin_pos_of_posProp_proxyCombAll hnz hwHat_ne hc_prop.1 hc_prop.2 hprop hsupp
  rw [posProp_iff] at hprop; obtain ⟨k, hk_pos, hw_eq⟩ := hprop
  let γ : ℝ := minMargin x wHat; let wStar : EuclideanSpace ℝ (Fin d) := γ⁻¹ • wHat
  let lamStar : Fin N → ℝ := fun i ↦ (k * γ⁻¹) * c i
  have hkkt : (adamProgram x c).IsKKTPoint wStar Empty.elim lamStar := by
    rw [adamProgram_isKKTPoint_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ mul_nonneg (mul_pos hk_pos (inv_pos.mpr hγ_pos)).le (hc_prop.1 i),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [wStar]; rw [real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left (minMargin_le x wHat i) (inv_pos.mpr hγ_pos).le
      rwa [inv_mul_cancel₀ hγ_pos.ne'] at hmul
    · by_cases heq : ⟪wHat, x i⟫_ℝ = γ
      · dsimp only [wStar]
        rw [real_inner_smul_left, heq, inv_mul_cancel₀ hγ_pos.ne', sub_self, mul_zero]
      · dsimp only [lamStar]; rw [hsupp i heq, mul_zero, zero_mul]
    · have hM_pos := mahalanobisDiag_pos hnz hc_simp j
      have hw_j : wStar j = γ⁻¹ * (k * ((∑ i : Fin N, c i * x i j) / mahalanobisDiag x c j)) := by
        dsimp only [wStar]
        rw [PiLp.smul_apply, smul_eq_mul, hw_eq, PiLp.smul_apply, smul_eq_mul, proxyCombAll_apply,
          mahalanobisDiag_def]
      rw [hw_j]; dsimp only [lamStar]; simp_rw [mul_assoc,
        ← Finset.mul_sum]; field_simp [hM_pos.ne']
  have hmem := mem_adamPrimalSet_of_isKKTPoint hkkt
  have hwStar_eq := eq_adamPrimal_of_mem hsep hnz hc_simp hmem.1
  have hlamStar_eq := eq_adamDual_of_mem hsep hnz hlicq hc_simp hmem.2
  have hdual_apply : ∀ i : Fin N, adamDual x c i = (k * γ⁻¹) * c i := fun i ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hlamStar_eq.symm
  have hdual_sum : ∑ i : Fin N, adamDual x c i = k * γ⁻¹ := by
    simp_rw [hdual_apply]; rw [← Finset.mul_sum, hc_prop.2, mul_one]
  refine ⟨c, hc_simp, ?_, ?_⟩
  · ext i; rw [adamFixedPointMap_apply, hdual_sum, hdual_apply]
    exact inv_mul_cancel_left₀ (mul_pos hk_pos (inv_pos.mpr hγ_pos)).ne' (c i)
  · rw [posProp_iff]; refine ⟨γ, hγ_pos, ?_⟩
    rw [← hwStar_eq]; dsimp [wStar]; rw [smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]

/-- Full fixed-point characterization of `AdamProxy`: primal-dual uniqueness for
$P_{\mathrm{Adam}}(\mathbf{c})$, continuity of the primal, dual, and normalized dual maps,
existence of a fixed point, and proportionality of $\hat{w}$ to $\mathbf{p}(\mathbf{c}^*)$. -/
theorem thm_fixed_pt {N d : ℕ} [NeZero N] [NeZero d] {ℓ : SurrogateLoss}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (hlicq : HasAdamLICQ x)
    {η : ℕ → ℝ} {w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)}
    (hassump : IsAdamProxyAssump ℓ x η w₀ wHat deltaHat) :
    (∀ c ∈ Convex.probSimplex (Fin N),
      (∃! w, w ∈ adamPrimalSet x c) ∧ (∃! lam, lam ∈ adamDualSet x c)) ∧
    ContinuousOn (adamPrimal x) (Convex.probSimplex (Fin N)) ∧
    (ContinuousOn (adamDual x) (Convex.probSimplex (Fin N)) ∧
      (∀ c ∈ Convex.probSimplex (Fin N), (∀ i, 0 ≤ adamDual x c i) ∧ adamDual x c ≠ 0) ∧
      ContinuousOn (adamFixedPointMap x) (Convex.probSimplex (Fin N))) ∧
    (∃ c ∈ Convex.probSimplex (Fin N), adamFixedPointMap x c = c) ∧
    (∃ cStar ∈ Convex.probSimplex (Fin N),
      adamFixedPointMap x cStar = cStar ∧ PosProp wHat (adamPrimal x cStar)) := by
  have hb := thm_fixed_pt_part_b hsep hnz hlicq
  exact ⟨fun c hc ↦ ⟨existsUnique_mem_adamPrimalSet hsep hnz hc,
      existsUnique_mem_adamDualSet hsep hnz hlicq hc⟩, thm_fixed_pt_part_a hsep hnz,
    ⟨hb.1, fun c hc ↦ ⟨adamDual_nonneg hsep hnz hlicq hc, adamDual_ne_zero hsep hnz hlicq hc⟩,
      hb.2⟩, thm_fixed_pt_part_c hsep hnz hlicq, thm_fixed_pt_part_d hsep hnz hlicq hassump⟩

/-- On Scaled Rademacher data, `AdamProxy` converges in direction to the unique
$\ell_2$-max-margin classifier direction. -/
theorem example_sr_adamProxy_converges_l2 {N d : ℕ} [NeZero N] [NeZero d]
    {ℓ : SurrogateLoss} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsr : IsScaledRademacher x) {η : ℕ → ℝ} {w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)}
    (hassump : IsAdamProxyAssump ℓ x η w₀ wHat deltaHat) :
    IsL2MaxMarginDir x wHat := by
  obtain ⟨_, hnz, hsep⟩ := (isScaledRademacher_iff x).mp hsr
  obtain ⟨c, hc_simp, hprop, hsupp⟩ := lemma_direction_proxy hsep hnz hassump
  have hwHat_norm := norm_wHat_eq_one hsep hnz hassump
  have hwHat_ne : wHat ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwHat_norm; norm_num at hwHat_norm
  have hc_prop := Convex.mem_probSimplex_iff.mp hc_simp
  have hγ_pos :=
    minMargin_pos_of_posProp_proxyCombAll hnz hwHat_ne hc_prop.1 hc_prop.2 hprop hsupp
  rw [posProp_iff] at hprop; obtain ⟨k, hk_pos, hwHat_eq⟩ := hprop
  let α : ℝ := mahalanobisDiag x c 0
  have hα_pos : 0 < α := mahalanobisDiag_pos hnz hc_simp 0
  let μ : Fin N → ℝ := fun i ↦ (k * α⁻¹) * c i
  have hμ_nn : ∀ i, 0 ≤ μ i :=
    fun i ↦ mul_nonneg (mul_pos hk_pos (inv_pos.mpr hα_pos)).le (hc_prop.1 i)
  have hwHat_sum : wHat = ∑ i : Fin N, μ i • x i := by
    ext j
    rw [hwHat_eq, PiLp.smul_apply, smul_eq_mul, proxyCombAll_apply, sum_finset_smul_euclidean_apply]
    have hdiag : Real.sqrt (∑ i : Fin N, (c i) ^ 2 * (x i j) ^ 2) = α := by
      rw [← mahalanobisDiag_def]; exact example_sr_mahalanobisDiag_const hsr c j 0
    rw [hdiag, div_eq_inv_mul, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; ring
  have hμ_sum : (∑ i : Fin N, μ i) * minMargin x wHat = 1 := by
    have h1 : ⟪wHat, wHat⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hwHat_norm, one_pow]
    have h2 : ⟪wHat, wHat⟫_ℝ = (∑ i : Fin N, μ i) * minMargin x wHat := by
      nth_rw 1 [hwHat_sum]; rw [sum_inner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm]
      by_cases heq : ⟪wHat, x i⟫_ℝ = minMargin x wHat
      · rw [heq]
      · have hci : μ i = 0 := by dsimp only [μ]; rw [hsupp i heq, mul_zero]
        rw [hci, zero_mul, zero_mul]
    linarith
  have hμ_sum_pos : 0 < ∑ i : Fin N, μ i := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hγ_pos.le]
  have hmin_le : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 → minMargin x v ≤ minMargin x wHat := by
    intro v hv
    have hmul : (∑ i : Fin N, μ i) * minMargin x v ≤ (∑ i : Fin N, μ i) * minMargin x wHat := by
      rw [hμ_sum, Finset.sum_mul]
      calc ∑ i : Fin N, μ i * minMargin x v
          ≤ ∑ i : Fin N, μ i * ⟪x i, v⟫_ℝ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (real_inner_comm v (x i) ▸ minMargin_le x v i) (hμ_nn i)
        _ = ⟪wHat, v⟫_ℝ := by
            rw [hwHat_sum, sum_inner]
            exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        _ ≤ ‖wHat‖ * ‖v‖ := real_inner_le_norm wHat v
        _ ≤ 1 := by rw [hwHat_norm, one_mul]; exact hv
    exact le_of_mul_le_mul_left hmul hμ_sum_pos
  have hu_ball : wHat ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hwHat_norm.le
  have hl2_eq : l2MaxMargin x = minMargin x wHat := by
    rw [l2MaxMargin_def]
    refine le_antisymm (csSup_le ⟨minMargin x wHat, ⟨wHat, hu_ball, rfl⟩⟩ fun _ ⟨v, hv, he⟩ ↦
      he ▸ hmin_le v (by rwa [Metric.mem_closedBall, dist_zero_right] at hv)) ?_
    exact le_csSup ⟨minMargin x wHat, fun _ ⟨v, hv, he⟩ ↦
      he ▸ hmin_le v (by rwa [Metric.mem_closedBall, dist_zero_right] at hv)⟩ ⟨wHat, hu_ball, rfl⟩
  exact (isL2MaxMarginDir_iff x wHat).mpr ⟨hwHat_norm.le, hl2_eq.symm⟩

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness for `thm_fixed_pt` -/

/-- Joint intended-domain non-vacuity witness for `thm_fixed_pt`: on the 2D Scaled Rademacher
dataset $x_0 = (1, 1), x_1 = (1, -1)$ with exponential loss, constant step size
$\eta_t = 1/16 < (4 e)^{-1} = \mathrm{adamProxyStepBound}(x)$, and $w_0 = 0$, the trajectory stays
along the first coordinate axis with $w_t = \frac{t}{16\sqrt{2}} \hat{w}$, all standing hypotheses
(`IsScaledRademacher`, `IsLinearlySeparable`, `HasNonzeroCoords`, `HasAdamLICQ`, `¬ Summable η`,
and `IsAdamProxyAssump`) hold jointly with $\hat{w} = (1, 0)$ and $\hat{\Delta} = (-1, 0)$, and
$\mathbf{c}^* = (1/2, 1/2) \in \Delta^1$ is an explicit interior fixed point satisfying
`adamFixedPointMap x cStar = cStar` and `PosProp wHat (adamPrimal x cStar)`. -/
theorem nonvacuity_adamProxy_thm_fixed_pt :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]
    let η : ℕ → ℝ := fun _ ↦ (1 / 16 : ℝ)
    let wHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let deltaHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let cStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    IsScaledRademacher x ∧ IsLinearlySeparable x ∧ HasNonzeroCoords x ∧ HasAdamLICQ x ∧
      ¬ Summable η ∧ IsAdamProxyAssump .exp x η 0 wHat deltaHat ∧
      cStar ∈ Convex.probSimplex (Fin 2) ∧
      adamFixedPointMap x cStar = cStar ∧ PosProp wHat (adamPrimal x cStar) := by
  intro x η wHat deltaHat cStar
  have hx00 : x 0 0 = 1 := rfl; have hx01 : x 0 1 = 1 := rfl; have hx10 : x 1 0 = 1 := rfl
  have hx11 : x 1 1 = -1 := rfl; have hw0 : wHat 0 = 1 := rfl; have hw1 : wHat 1 = 0 := rfl
  have hd0 : deltaHat 0 = -1 := rfl; have hd1 : deltaHat 1 = 0 := rfl
  have hc0 : cStar 0 = 1 / 2 := rfl; have hc1 : cStar 1 = 1 / 2 := rfl
  have hx_abs : ∀ i k : Fin 2, |x i k| = 1 := by
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, hx00, hx01, hx10, hx11]
    norm_num
  have hnz : HasNonzeroCoords x := (hasNonzeroCoords_iff _).mpr <| by
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, hx00, hx01, hx10, hx11]
    norm_num
  have hwHat_inner : ∀ i : Fin 2, ⟪wHat, x i⟫_ℝ = 1 := by
    rw [Fin.forall_fin_two, inner_eq_sum, Fin.sum_univ_two, inner_eq_sum, Fin.sum_univ_two,
      hw0, hw1, hx00, hx01, hx10, hx11]
    norm_num
  have hsep : IsLinearlySeparable x :=
    (isLinearlySeparable_iff _).mpr ⟨wHat, fun i ↦ by rw [hwHat_inner i]; exact zero_lt_one⟩
  have hsr : IsScaledRademacher x :=
    (isScaledRademacher_iff _).mpr ⟨fun i k l ↦ by rw [hx_abs i k, hx_abs i l], hnz, hsep⟩
  have hx_norm : ∀ i : Fin 2, ‖x i‖ = Real.sqrt 2 := fun i ↦ by
    have hsq : ∀ j : Fin 2, ‖x j‖ ^ 2 = 2 := by
      rw [Fin.forall_fin_two, norm_sq_eq_sum, Fin.sum_univ_two, norm_sq_eq_sum, Fin.sum_univ_two,
        hx00, hx01, hx10, hx11]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (x i)), hsq i]
  have hwHat_norm : ‖wHat‖ = 1 := by
    have hsq : ‖wHat‖ ^ 2 = 1 := by rw [norm_sq_eq_sum, Fin.sum_univ_two, hw0, hw1]; norm_num
    nlinarith [norm_nonneg wHat]
  have hlicq : HasAdamLICQ x := by
    rw [hasAdamLICQ_def]; intro _ _ _ _
    have hli : LinearIndependent ℝ x := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
      rw [sum_finset_smul_euclidean_apply, Fin.sum_univ_two, hx00, hx10] at h0
      rw [sum_finset_smul_euclidean_apply, Fin.sum_univ_two, hx01, hx11] at h1
      change g 0 * 1 + g 1 * 1 = 0 at h0; change g 0 * 1 + g 1 * -1 = 0 at h1
      rw [Fin.forall_fin_two]; constructor <;> linarith
    exact hli.comp Subtype.val Subtype.val_injective
  have hl2 : l2MaxMargin x = 1 := by
    have hmin_w : minMargin x wHat = 1 := le_antisymm
      ((minMargin_le x wHat 0).trans_eq (hwHat_inner 0))
      ((le_minMargin_iff x wHat 1).mpr fun i ↦ (hwHat_inner i).ge)
    have hub : ∀ v ∈ minMargin x '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≤ 1 := by
      rintro _ ⟨v, hv, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hv
      have hm0 := minMargin_le x v 0; have hm1 := minMargin_le x v 1
      rw [inner_eq_sum, Fin.sum_univ_two, hx00, hx01] at hm0
      rw [inner_eq_sum, Fin.sum_univ_two, hx10, hx11] at hm1
      exact (by linarith : minMargin x v ≤ v 0).trans ((le_abs_self (v 0)).trans
        ((abs_coord_le_lInfNorm v 0).trans ((lInfNorm_le_norm v).trans hv)))
    have hw_mem : (1 : ℝ) ∈ minMargin x '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨wHat, by rw [Metric.mem_closedBall, dist_zero_right, hwHat_norm], hmin_w⟩
    exact l2MaxMargin_def x ▸ le_antisymm (csSup_le ⟨1, hw_mem⟩ hub) (le_csSup ⟨1, hub⟩ hw_mem)
  have hbound : (1 / 16 : ℝ) ≤ adamProxyStepBound x := by
    have hb1 : (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ |x p.1 p.2|) = 1 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans_eq (hx_abs 0 0))
        (Finset.le_inf' Finset.univ_nonempty _ fun p _ ↦ (hx_abs p.1 p.2).ge)
    have hb2 : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ |x p.1 p.2|) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun p _ ↦ (hx_abs p.1 p.2).le)
        ((hx_abs 0 0).symm.trans_le
          (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ |x p.1 p.2|) (Finset.mem_univ (0, 0))))
    have hrMax : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ ‖x i‖) = Real.sqrt 2 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hx_norm i).le)
        ((hx_norm 0).symm.trans_le (Finset.le_sup' (fun i : Fin 2 ↦ ‖x i‖) (Finset.mem_univ 0)))
    have hexp_le : Real.exp 1 ≤ 3 := by
      have hb := Real.exp_bound (x := 1) (by norm_num) (by norm_num : 0 < 1)
      norm_num at hb; linarith [(abs_le.mp hb).2]
    have hsq2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h1_lt_exp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    rw [adamProxyStepBound_def]; dsimp only; rw [hb1, hb2, hrMax, hl2]; norm_num
    refine ⟨?_, ?_⟩
    · rw [← one_div]; exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
    · rw [show (1 / 2 : ℝ) / (2 * Real.exp 1) = 1 / (4 * Real.exp 1) by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hupd_axis : ∀ r : ℝ, adamProxyUpdate .exp x (r • wHat) = -(1 / Real.sqrt 2) • wHat := by
    intro r
    have hi0 : ⟪r • wHat, x 0⟫_ℝ = r := by rw [real_inner_smul_left, hwHat_inner 0, mul_one]
    have hi1 : ⟪r • wHat, x 1⟫_ℝ = r := by rw [real_inner_smul_left, hwHat_inner 1, mul_one]
    have hexp : Real.exp (-r) ≠ 0 := (Real.exp_pos (-r)).ne'
    ext k; revert k; rw [Fin.forall_fin_two]
    simp only [adamProxyUpdate_apply, empGrad_apply, Fin.sum_univ_two, sampleGrad_apply,
      SurrogateLoss.deriv_exp, hi0, hi1, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · change (2 : ℝ)⁻¹ * (-Real.exp (-r) * x 0 0 + -Real.exp (-r) * x 1 0) /
          Real.sqrt ((-Real.exp (-r) * x 0 0) ^ 2 + (-Real.exp (-r) * x 1 0) ^ 2) =
        -(1 / Real.sqrt 2) * wHat 0
      rw [hx00, hx10, hw0, show (-Real.exp (-r) * 1) ^ 2 + (-Real.exp (-r) * 1) ^ 2 =
          2 * Real.exp (-r) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos (-r)).le]
      field_simp [hexp, hsq2_pos.ne']; ring
    · change (2 : ℝ)⁻¹ * (-Real.exp (-r) * x 0 1 + -Real.exp (-r) * x 1 1) /
          Real.sqrt ((-Real.exp (-r) * x 0 1) ^ 2 + (-Real.exp (-r) * x 1 1) ^ 2) =
        -(1 / Real.sqrt 2) * wHat 1
      rw [hx01, hx11, hw1,
        show (2 : ℝ)⁻¹ * (-Real.exp (-r) * 1 + -Real.exp (-r) * -1) = 0 by ring, zero_div,
        mul_zero]
  have hw_closed : ∀ t : ℕ, adamProxyW .exp x η 0 t = ((t : ℝ) / (16 * Real.sqrt 2)) • wHat :=
    fun t ↦ Nat.rec (by simp [adamProxyW_zero]) (fun t ih ↦ by
      rw [adamProxyW_succ, ih, hupd_axis]; dsimp only [η]; rw [smul_smul, ← sub_smul]
      congr 1; push_cast; ring) t
  have hw_dir : Tendsto (fun t ↦ ‖adamProxyW .exp x η 0 t‖⁻¹ • adamProxyW .exp x η 0 t)
      atTop (𝓝 wHat) := tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 1).mono fun t ht ↦ by
      have ht_pos : (0 : ℝ) < (t : ℝ) / (16 * Real.sqrt 2) := by positivity
      dsimp only
      rw [hw_closed t, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hwHat_norm, mul_one,
        smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  have hdelta_dir : Tendsto (fun t ↦ ‖adamProxyUpdate .exp x (adamProxyW .exp x η 0 t)‖⁻¹ •
      adamProxyUpdate .exp x (adamProxyW .exp x η 0 t)) atTop (𝓝 deltaHat) := by
    have hunit : ‖-(1 / Real.sqrt 2 : ℝ) • wHat‖⁻¹ • (-(1 / Real.sqrt 2 : ℝ) • wHat) =
        deltaHat := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hwHat_norm, mul_one,
        smul_smul]
      ext k; revert k; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · change (1 / Real.sqrt 2)⁻¹ * -(1 / Real.sqrt 2) * wHat 0 = deltaHat 0
        rw [hw0, hd0]; field_simp [hsq2_pos.ne']
      · change (1 / Real.sqrt 2)⁻¹ * -(1 / Real.sqrt 2) * wHat 1 = deltaHat 1
        rw [hw1, hd1]; ring
    exact tendsto_const_nhds.congr fun t ↦ by rw [hw_closed t, hupd_axis, hunit]
  have hsum : Tendsto (fun T ↦ ∑ t ∈ Finset.range T, η t) atTop atTop := by
    simpa [η, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 16)
  have hnot_sum : ¬ Summable η := by
    rw [show η = fun _ : ℕ ↦ (1 / 16 : ℝ) from rfl, summable_const_iff]; norm_num
  have hassump : IsAdamProxyAssump .exp x η 0 wHat deltaHat :=
    (isAdamProxyAssump_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ by norm_num, fun _ ↦ hbound, hsum, hw_dir,
      hdelta_dir⟩
  have hcStar_mem : cStar ∈ Convex.probSimplex (Fin 2) :=
    (Convex.mem_probSimplex_iff).mpr ⟨by rw [Fin.forall_fin_two, hc0, hc1]; norm_num,
      by rw [Fin.sum_univ_two, hc0, hc1]; norm_num⟩
  have hmah : ∀ k : Fin 2, mahalanobisDiag x cStar k = 1 / Real.sqrt 2 := fun k ↦ by
    rw [mahalanobisDiag_def, Fin.sum_univ_two]
    have hsum_k : ∀ j : Fin 2, (cStar 0) ^ 2 * (x 0 j) ^ 2 + (cStar 1) ^ 2 * (x 1 j) ^ 2 =
        1 / 2 := by rw [Fin.forall_fin_two, hc0, hc1, hx00, hx01, hx10, hx11]; norm_num
    rw [hsum_k k, Real.sqrt_div (by norm_num), Real.sqrt_one]
  let lamStar : Fin 2 → ℝ := fun _ ↦ 1 / (2 * Real.sqrt 2)
  have hkkt : (adamProgram x cStar).IsKKTPoint wHat Empty.elim lamStar := by
    rw [adamProgram_isKKTPoint_iff]
    refine ⟨fun i ↦ (hwHat_inner i).ge, fun _ ↦ by positivity,
      fun i ↦ by rw [hwHat_inner i, sub_self, mul_zero], ?_⟩
    rw [Fin.forall_fin_two, hmah 0, hmah 1, Fin.sum_univ_two, Fin.sum_univ_two]; refine ⟨?_, ?_⟩
    · change (1 / Real.sqrt 2) * wHat 0 = lamStar 0 * x 0 0 + lamStar 1 * x 1 0
      rw [hw0, hx00, hx10]; dsimp only [lamStar]; field_simp [hsq2_pos.ne']; norm_num
    · change (1 / Real.sqrt 2) * wHat 1 = lamStar 0 * x 0 1 + lamStar 1 * x 1 1
      rw [hw1, hx01, hx11]; dsimp only [lamStar]; ring
  have hmem := mem_adamPrimalSet_of_isKKTPoint hkkt
  have hw_eq : adamPrimal x cStar = wHat := (eq_adamPrimal_of_mem hsep hnz hcStar_mem hmem.1).symm
  have hdual_eq : adamDual x cStar = WithLp.toLp 2 lamStar :=
    (eq_adamDual_of_mem hsep hnz hlicq hcStar_mem hmem.2).symm
  have hfix : adamFixedPointMap x cStar = cStar := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [adamFixedPointMap_apply, hdual_eq, Fin.sum_univ_two]; refine ⟨?_, ?_⟩
    · change (lamStar 0 + lamStar 1)⁻¹ * lamStar 0 = cStar 0
      rw [hc0]; dsimp only [lamStar]; field_simp [hsq2_pos.ne']; norm_num
    · change (lamStar 0 + lamStar 1)⁻¹ * lamStar 1 = cStar 1
      rw [hc1]; dsimp only [lamStar]; field_simp [hsq2_pos.ne']; norm_num
  exact ⟨hsr, hsep, hnz, hlicq, hnot_sum, hassump, hcStar_mem, hfix,
    by rw [hw_eq, posProp_iff]; exact ⟨1, zero_lt_one, (one_smul ℝ wHat).symm⟩⟩

end Papers.arxiv_2510_26303
