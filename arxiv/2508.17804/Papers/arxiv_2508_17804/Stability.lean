module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Sipione, Giacomo Como, "On the
   Stability of Dynamical Multi-Commodity Flow Networks", arXiv:2508.17804,
   https://arxiv.org/abs/2508.17804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17804.AllocationRules
public import Papers.arxiv_2508_17804.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Free-Flow Equilibria and `ℓ₁`-Nonexpansiveness

Formalization of Proposition 1, Definition 4, Lemma 2, and
Lemma 3 from Section III and Appendices B–C of Sipione and Como
(`arXiv:2508.17804v1`).

## Main declarations

* `Papers.arxiv_2508_17804.TransportationNetwork.freeFlowEquilibrium`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.eq_freeFlowEquilibrium`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.existsUnique_freeFlowEquilibrium_iff`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.IsL1NonexpansiveOn`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.l1Norm_sub_le_of_metzler_difference`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.isL1NonexpansiveOn_of_subset_freeFlowRegion`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.maxNonexpansiveRadius`,
  `Papers.arxiv_2508_17804.TransportationNetwork.l1BallENNReal`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.l1Ball_maxNonexpansiveRadius_subset_attr`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section III, Proposition 1:
  `TransportationNetwork.freeFlowEquilibrium`,
  `DynamicalFlowNetwork.eq_freeFlowEquilibrium`,
  `DynamicalFlowNetwork.existsUnique_freeFlowEquilibrium_iff`.
* Section III, Definition 4 & Lemma 2:
  `DynamicalFlowNetwork.IsL1NonexpansiveOn`,
  `DynamicalFlowNetwork.isL1NonexpansiveOn_of_subset_freeFlowRegion`.
* Section III, Lemma 3:
  `DynamicalFlowNetwork.maxNonexpansiveRadius`,
  `DynamicalFlowNetwork.l1Ball_maxNonexpansiveRadius_subset_attr`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

section PropositionOne

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K] [DecidableEq E]

/-- Canonical free-flow equilibrium array
`x^*_{i, k} = (d_i^{(k)})⁻¹ (((1 - (R^{(k)})ᵀ)⁻¹ λ^{(k)})_i)`. -/
noncomputable def TransportationNetwork.freeFlowEquilibrium
    (M : TransportationNetwork V E K) (lam : E × K → ℝ) (p : E × K) : ℝ :=
  invDemand (M.demand p.1 p.2) (M.transportedFlow lam p.2 p.1)
theorem TransportationNetwork.freeFlowEquilibrium_def
    (M : TransportationNetwork V E K) (lam : E × K → ℝ) (p : E × K) :
    M.freeFlowEquilibrium lam p =
      invDemand (M.demand p.1 p.2) (M.transportedFlow lam p.2 p.1) := by rfl

namespace DynamicalFlowNetwork

private lemma transportedFlow_eq_inflow_add_routing
    (M : TransportationNetwork V E K) (lam : E × K → ℝ) (k : K) (i : E) :
    M.transportedFlow lam k i =
      lam (i, k) + ∑ j : E, M.routing k j i * M.transportedFlow lam k j := by
  have hmul : (1 - (M.routing k)ᵀ) *ᵥ M.transportedFlow lam k = fun j ↦ lam (j, k) := by
    rw [TransportationNetwork.transportedFlow_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (M.isRoutingMatrix k).isUnit_one_sub_transpose),
      Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
  have hi := congr_fun hmul i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi
  linarith

variable {M : TransportationNetwork V E K}

theorem vectorField_eq_one_sub_transpose_of_mem_freeFlowRegion [DecidableEq V]
    (N : DynamicalFlowNetwork M) {x : E × K → ℝ} (hx : x ∈ M.freeFlowRegion)
    (i : E) (k : K) :
    N.vectorField x (i, k) = N.inflow (i, k) -
      ((1 - (M.routing k)ᵀ) *ᵥ (fun j ↦ M.demand j k (x (j, k)))) i := by
  rw [N.vectorField_eq_of_mem_freeFlowRegion hx i k, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  ring

/-- **Proposition 1 (uniqueness formula)**: every free-flow equilibrium equals
`M.freeFlowEquilibrium N.inflow`. -/
theorem eq_freeFlowEquilibrium [DecidableEq V] (N : DynamicalFlowNetwork M) {xStar : E × K → ℝ}
    (hx_ff : xStar ∈ M.freeFlowRegion) (hx_eq : N.IsEquilibrium xStar) :
    xStar = M.freeFlowEquilibrium N.inflow := by
  have hv0 : N.vectorField xStar = 0 := (N.isEquilibrium_iff_vectorField_eq_zero.mp hx_eq).2
  have hz : ∀ k : K, (fun j ↦ M.demand j k (xStar (j, k))) = M.transportedFlow N.inflow k := by
    intro k
    have h1 : (1 - (M.routing k)ᵀ) *ᵥ (fun j ↦ M.demand j k (xStar (j, k))) =
        fun j ↦ N.inflow (j, k) := by
      ext i
      have hfi := congr_fun hv0 (i, k)
      rw [N.vectorField_eq_one_sub_transpose_of_mem_freeFlowRegion hx_ff i k, Pi.zero_apply] at hfi
      linarith
    have hmul := congr_arg ((1 - (M.routing k)ᵀ)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (M.isRoutingMatrix k).isUnit_one_sub_transpose),
      Matrix.one_mulVec] at hmul
    rw [TransportationNetwork.transportedFlow_def]; exact hmul
  ext ⟨i, k⟩
  rw [TransportationNetwork.freeFlowEquilibrium_def]
  have hd_eq : M.demand i k (xStar (i, k)) = M.transportedFlow N.inflow k i :=
    congr_fun (hz k) i
  have hx_ss := (M.mem_freeFlowRegion_iff.mp hx_ff).1
  rw [← hd_eq, invDemand_apply_of_nonneg (M.isDemandFunction i k) (hx_ss (i, k))]

/-- **Proposition 1**: an MDFN admits a free-flow equilibrium `xStar ∈ M.freeFlowRegion` if and
only if `N.inflow ∈ M.stabilityRegion`, in which case `xStar = M.freeFlowEquilibrium N.inflow` is
unique. -/
theorem existsUnique_freeFlowEquilibrium_iff [DecidableEq V] (N : DynamicalFlowNetwork M) :
    (∃ xStar ∈ M.freeFlowRegion, N.IsEquilibrium xStar) ↔ N.inflow ∈ M.stabilityRegion := by
  constructor
  · rintro ⟨xStar, hx_ff, hx_eq⟩
    have hx_eq_canon := N.eq_freeFlowEquilibrium hx_ff hx_eq
    subst hx_eq_canon
    have hd_eq : ∀ i k, M.demand i k (M.freeFlowEquilibrium N.inflow (i, k)) =
        M.transportedFlow N.inflow k i := by
      intro i k
      have hv0 : N.vectorField (M.freeFlowEquilibrium N.inflow) = 0 :=
        (N.isEquilibrium_iff_vectorField_eq_zero.mp hx_eq).2
      have h1 : (1 - (M.routing k)ᵀ) *ᵥ
          (fun j ↦ M.demand j k (M.freeFlowEquilibrium N.inflow (j, k))) =
          fun j ↦ N.inflow (j, k) := by
        ext j
        have hfj := congr_fun hv0 (j, k)
        rw [N.vectorField_eq_one_sub_transpose_of_mem_freeFlowRegion hx_ff j k,
          Pi.zero_apply] at hfj
        linarith
      have hmul := congr_arg ((1 - (M.routing k)ᵀ)⁻¹ *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (M.isRoutingMatrix k).isUnit_one_sub_transpose),
        Matrix.one_mulVec] at hmul
      rw [TransportationNetwork.transportedFlow_def]; exact congr_fun hmul i
    have hx_ss := (M.mem_freeFlowRegion_iff.mp hx_ff).1
    refine M.mem_stabilityRegion_iff.mpr ⟨N.isExogenousInflow, fun i k ↦
        ⟨M.freeFlowEquilibrium N.inflow (i, k), hx_ss (i, k), hd_eq i k⟩,
      fun i hi ↦ ?_⟩
    refine M.mem_capacityRegion_iff.mpr
      ⟨fun k ↦ ⟨M.freeFlowEquilibrium N.inflow (i, k), hx_ss (i, k), hd_eq i k⟩, ?_⟩
    have hlam0 : ∀ k : K, N.inflow (i, k) = 0 :=
      fun k ↦ N.isExogenousInflow.eq_zero_of_notMem_onRamps hi k
    have hlt := (M.mem_freeFlowRegion_iff.mp hx_ff).2 i hi
    have hsum_trans : ∑ k : K, M.transportedFlow N.inflow k i =
        ∑ k : K, ∑ j : E,
          M.routing k j i * M.demand j k (M.freeFlowEquilibrium N.inflow (j, k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [transportedFlow_eq_inflow_add_routing M N.inflow k i, hlam0 k, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hd_eq j k]
    have hinv_eq : ∀ k : K,
        invDemand (M.demand i k) (M.transportedFlow N.inflow k i) =
          M.freeFlowEquilibrium N.inflow (i, k) := by
      intro k
      rw [← hd_eq i k, invDemand_apply_of_nonneg (M.isDemandFunction i k) (hx_ss (i, k))]
    simpa only [hsum_trans, hinv_eq] using hlt
  · intro hin
    rw [M.mem_stabilityRegion_iff] at hin
    let xStar := M.freeFlowEquilibrium N.inflow
    have hx_ss : xStar ∈ M.stateSpace := fun ⟨i, k⟩ ↦ invDemand_nonneg (hin.2.1 i k)
    have hd_eq : ∀ i k, M.demand i k (xStar (i, k)) = M.transportedFlow N.inflow k i :=
      fun i k ↦ apply_invDemand (hin.2.1 i k)
    have hx_ff : xStar ∈ M.freeFlowRegion := by
      refine M.mem_freeFlowRegion_iff.mpr ⟨hx_ss, fun i hi ↦ ?_⟩
      have hcap := (M.mem_capacityRegion_iff.mp (hin.2.2 i hi)).2
      have hlam0 : ∀ k : K, N.inflow (i, k) = 0 :=
        fun k ↦ N.isExogenousInflow.eq_zero_of_notMem_onRamps hi k
      have hsum_trans : ∑ k : K, M.transportedFlow N.inflow k i =
          ∑ k : K, ∑ j : E, M.routing k j i * M.demand j k (xStar (j, k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [transportedFlow_eq_inflow_add_routing M N.inflow k i, hlam0 k, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hd_eq j k]
      have hinv_eq : ∀ k : K,
          invDemand (M.demand i k) (M.transportedFlow N.inflow k i) = xStar (i, k) := fun _ ↦ rfl
      simpa only [hsum_trans, hinv_eq] using hcap
    refine ⟨xStar, hx_ff, N.isEquilibrium_iff_vectorField_eq_zero.mpr ⟨hx_ss, ?_⟩⟩
    ext ⟨i, k⟩
    rw [Pi.zero_apply, N.vectorField_eq_one_sub_transpose_of_mem_freeFlowRegion hx_ff i k]
    have hrow : (1 - (M.routing k)ᵀ) *ᵥ (fun j ↦ M.demand j k (xStar (j, k))) =
        fun j ↦ N.inflow (j, k) := by
      have hfun : (fun j ↦ M.demand j k (xStar (j, k))) = M.transportedFlow N.inflow k := by
        ext j; exact hd_eq j k
      rw [hfun, TransportationNetwork.transportedFlow_def, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (M.isRoutingMatrix k).isUnit_one_sub_transpose),
        Matrix.one_mulVec]
    rw [congr_fun hrow i, sub_self]

/-- Bundled `∃!` statement of Proposition 1 (Eq. (10)).
-/
theorem existsUnique_freeFlowEquilibrium [DecidableEq V]
    (N : DynamicalFlowNetwork M) (hin : N.inflow ∈ M.stabilityRegion) :
    ∃! xStar : E × K → ℝ, xStar ∈ M.freeFlowRegion ∧ N.IsEquilibrium xStar := by
  obtain ⟨xStar, hx_ff, hx_eq⟩ := N.existsUnique_freeFlowEquilibrium_iff.mpr hin
  refine ⟨xStar, ⟨hx_ff, hx_eq⟩, fun y ⟨hy_ff, hy_eq⟩ ↦ ?_⟩
  rw [N.eq_freeFlowEquilibrium hy_ff hy_eq, N.eq_freeFlowEquilibrium hx_ff hx_eq]

end DynamicalFlowNetwork

end PropositionOne

section NonexpansiveAndLemmaThree

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]
variable {M : TransportationNetwork V E K}

namespace DynamicalFlowNetwork

/-! ### 2. Definition 4 & Lemma 2: `ℓ₁`-nonexpansiveness -/

/-- `N` is `ℓ₁`-nonexpansive on a subset `R ⊆ M.stateSpace` if every pair of trajectories starting
in `R` and remaining in `R` throughout `[0, T]` satisfies `‖φ(t, y) - φ(t, x)‖₁ ≤ ‖y - x‖₁` for
all `t ∈ [0, T]`. -/
def IsL1NonexpansiveOn [DecidableEq V] (N : DynamicalFlowNetwork M)
    (R : Set (E × K → ℝ)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ T ≥ 0,
    (∀ s ∈ Icc 0 T, N.semiflow s x ∈ R ∧ N.semiflow s y ∈ R) →
    ∀ t ∈ Icc 0 T, l1Norm (N.semiflow t y - N.semiflow t x) ≤ l1Norm (y - x)
theorem isL1NonexpansiveOn_def [DecidableEq V] (N : DynamicalFlowNetwork M)
    (R : Set (E × K → ℝ)) :
    N.IsL1NonexpansiveOn R ↔
      ∀ x ∈ R, ∀ y ∈ R, ∀ T ≥ 0,
        (∀ s ∈ Icc 0 T, N.semiflow s x ∈ R ∧ N.semiflow s y ∈ R) →
        ∀ t ∈ Icc 0 T, l1Norm (N.semiflow t y - N.semiflow t x) ≤ l1Norm (y - x) := by rfl

private lemma one_sub_div_sqrt_mul_le {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    (1 - r / Real.sqrt (r ^ 2 + ε ^ 2)) * r ≤ ε := by
  have hsq_pos : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hle_s : r ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr).symm
      _ ≤ Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hadd : Real.sqrt (r ^ 2 + ε ^ 2) ≤ r + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have heq : (1 - r / Real.sqrt (r ^ 2 + ε ^ 2)) * r =
      r * (Real.sqrt (r ^ 2 + ε ^ 2) - r) / Real.sqrt (r ^ 2 + ε ^ 2) := by
    field_simp
  have hdiff : Real.sqrt (r ^ 2 + ε ^ 2) - r ≤ ε := by linarith
  rw [heq, div_le_iff₀ hs_pos]
  calc r * (Real.sqrt (r ^ 2 + ε ^ 2) - r)
      ≤ Real.sqrt (r ^ 2 + ε ^ 2) * ε := mul_le_mul hle_s hdiff (sub_nonneg.mpr hle_s) hs_pos.le
    _ = ε * Real.sqrt (r ^ 2 + ε ^ 2) := by ring

/-- **Uniform-modulus smooth-norm `ℓ₁`-contraction criterion**: for two continuous,
interior-differentiable curves `u, v : ℝ → ι → ℝ` on `[0, T]` whose derivative difference
paired with the smoothed sign weights `w_i = (v_i - u_i) / √((v_i - u_i)² + ε²)` is bounded by
`card ι * η` for every `η > 0` and sufficiently small `ε > 0`, we have
`‖v t - u t‖₁ ≤ ‖v 0 - u 0‖₁`. -/
theorem l1Norm_sub_le_of_metzler_difference_uniform {ι : Type*} [Fintype ι]
    {u v : ℝ → ι → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (u' v' : ℝ → ι → ℝ)
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t)
    (hdiag_unif : ∀ η : ℝ, 0 < η → ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ s ∈ Ioo 0 T,
      ∑ i : ι,
        ((v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2)) * (v' s i - u' s i) ≤
        (Fintype.card ι : ℝ) * η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    l1Norm (v t - u t) ≤ l1Norm (v 0 - u 0) := by
  have heps : ∀ η : ℝ, 0 < η → ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      l1Norm (v t - u t) ≤ l1Norm (v 0 - u 0) +
        (Fintype.card ι : ℝ) * (ε + η * t) := by
    intro η hη
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hdiag_unif η hη
    refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
    have hε_pos : 0 < ε := hε.1
    let Φ : ℝ → ℝ := fun z ↦ Real.sqrt (z ^ 2 + ε ^ 2) - ε
    have hΦ_deriv (z : ℝ) : HasDerivAt Φ (z / Real.sqrt (z ^ 2 + ε ^ 2)) z := by
      have hz2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z).add_const (ε ^ 2)
      have hpos : z ^ 2 + ε ^ 2 ≠ 0 := by positivity
      have hsqrt := hz2.sqrt hpos
      have hdiv : 2 * z / (2 * Real.sqrt (z ^ 2 + ε ^ 2)) = z / Real.sqrt (z ^ 2 + ε ^ 2) := by
        field_simp
      rw [hdiv] at hsqrt
      exact hsqrt.sub_const ε
    have hΦ_ge_sub (z : ℝ) : |z| - ε ≤ Φ z := by
      have h1 : |z| ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      dsimp only [Φ]; linarith
    have hΦ_le (z : ℝ) : Φ z ≤ |z| := by
      have h1 : Real.sqrt (z ^ 2 + ε ^ 2) ≤ |z| + ε := by
        rw [Real.sqrt_le_left (by positivity)]
        calc z ^ 2 + ε ^ 2 = |z| ^ 2 + ε ^ 2 := by rw [sq_abs]
          _ ≤ (|z| + ε) ^ 2 := by nlinarith [abs_nonneg z, hε_pos.le]
      dsimp only [Φ]; linarith
    let E : ℝ → ℝ := fun s ↦ ∑ i : ι, Φ (v s i - u s i)
    let E' : ℝ → ℝ := fun s ↦
      ∑ i : ι, (v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2) * (v' s i - u' s i)
    have hE_cont : ContinuousOn E (Icc 0 t) := by
      have hcoord (i : ι) : ContinuousOn (fun s ↦ v s i - u s i) (Icc 0 t) :=
        ((continuous_apply i).comp_continuousOn (hv_cont.mono (Icc_subset_Icc_right ht.2))).sub
          ((continuous_apply i).comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2)))
      have hPhi_cont : Continuous Φ :=
        ((continuous_pow 2).add continuous_const).sqrt.sub continuous_const
      have hcont_i (i : ι) : ContinuousOn (fun s ↦ Φ (v s i - u s i)) (Icc 0 t) :=
        hPhi_cont.comp_continuousOn (hcoord i)
      change ContinuousOn (fun s ↦ ∑ i : ι, Φ (v s i - u s i)) (Icc 0 t); fun_prop
    have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt E (E' s) (Ioo 0 t) s := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      refine (HasDerivAt.fun_sum fun i _ ↦ ?_).hasDerivWithinAt
      have hvi : HasDerivAt (fun r ↦ v r i) (v' s i) s := (hasDerivAt_pi.mp (hv_deriv s hsT)) i
      have hui : HasDerivAt (fun r ↦ u r i) (u' s i) s := (hasDerivAt_pi.mp (hu_deriv s hsT)) i
      exact (hΦ_deriv (v s i - u s i)).comp s (hvi.sub hui)
    have hE_bound : ∀ s ∈ Ioo 0 t, E' s ≤ (Fintype.card ι : ℝ) * η := fun s hs ↦
      hε₀ ε hε s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
      (f := fun s ↦ E s - (Fintype.card ι : ℝ) * η * s)
      (f' := fun s ↦ E' s - (Fintype.card ι : ℝ) * η)
      (convex_Icc 0 t)
      (hE_cont.sub (continuous_const.mul continuous_id).continuousOn)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hlin : HasDerivWithinAt (fun r ↦ (Fintype.card ι : ℝ) * η * r)
            ((Fintype.card ι : ℝ) * η) (interior (Icc 0 t)) s := by
          have hd := (hasDerivAt_id s).const_mul ((Fintype.card ι : ℝ) * η)
          rw [mul_one] at hd
          exact hd.hasDerivWithinAt
        have hEd : HasDerivWithinAt E (E' s) (interior (Icc 0 t)) s := by
          rw [interior_Icc]; exact hE_deriv s hs
        exact hEd.sub hlin)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact sub_nonpos.mpr (hE_bound s hs))
    have hdec := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp only at hdec
    have hEt_ge : l1Norm (v t - u t) - (Fintype.card ι : ℝ) * ε ≤ E t := by
      rw [l1Norm_def]
      calc (∑ i : ι, |v t i - u t i|) - (Fintype.card ι : ℝ) * ε
          = ∑ i : ι, (|v t i - u t i| - ε) := by
            simp [Finset.sum_sub_distrib]
        _ ≤ E t := Finset.sum_le_sum fun i _ ↦ hΦ_ge_sub (v t i - u t i)
    have hE0_le : E 0 ≤ l1Norm (v 0 - u 0) := by
      rw [l1Norm_def]
      exact Finset.sum_le_sum fun i _ ↦ hΦ_le (v 0 i - u 0 i)
    linarith
  by_contra! hgt
  set gap : ℝ := l1Norm (v t - u t) - l1Norm (v 0 - u 0)
  have hgap : 0 < gap := sub_pos.mpr hgt
  have ht0 : 0 ≤ t := ht.1
  set η : ℝ := gap / (3 * ((Fintype.card ι : ℝ) * t + 1))
  have hη : 0 < η := by positivity
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := heps η hη
  set ε : ℝ := min (ε₀ / 2) (gap / (3 * ((Fintype.card ι : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by positivity)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  have hcontra := hε₀ ε ⟨hε_pos, hε_lt⟩
  have h1 : (Fintype.card ι : ℝ) * ε ≤ gap / 3 := by
    have hε_le : ε ≤ gap / (3 * ((Fintype.card ι : ℝ) + 1)) := min_le_right _ _
    have hden : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    calc (Fintype.card ι : ℝ) * ε
        ≤ (Fintype.card ι : ℝ) * (gap / (3 * ((Fintype.card ι : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg _)
      _ = (gap / 3) * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
          field_simp
      _ ≤ (gap / 3) * 1 := by
          gcongr; rw [div_le_one hden]; linarith
      _ = gap / 3 := mul_one _
  have h2 : (Fintype.card ι : ℝ) * (η * t) ≤ gap / 3 := by
    have hden : (0 : ℝ) < (Fintype.card ι : ℝ) * t + 1 := by positivity
    calc (Fintype.card ι : ℝ) * (η * t)
        = (gap / 3) * (((Fintype.card ι : ℝ) * t) / ((Fintype.card ι : ℝ) * t + 1)) := by
          dsimp only [η]; field_simp
      _ ≤ (gap / 3) * 1 := by
          gcongr; rw [div_le_one hden]; linarith
      _ = gap / 3 := mul_one _
  have h3 : (Fintype.card ι : ℝ) * (ε + η * t) =
      (Fintype.card ι : ℝ) * ε + (Fintype.card ι : ℝ) * (η * t) := mul_add _ _ _
  linarith

/-- **Smooth-norm `ℓ₁`-contraction criterion**: for two continuous, interior-differentiable curves
`u, v : ℝ → ι → ℝ` on `[0, T]` whose derivative difference obeys a Metzler-dissipative pairing
bound up to diagonal Lipschitz slack `L * ∑_i (1 - |w i|) * |v t i - u t i|` for every bounded
signed weight `|w i| ≤ 1`, `0 ≤ w i * (v t i - u t i)`, we have `‖v t - u t‖₁ ≤ ‖v 0 - u 0‖₁`. -/
theorem l1Norm_sub_le_of_metzler_difference {ι : Type*} [Fintype ι]
    {u v : ℝ → ι → ℝ} {T L : ℝ} (_hT : 0 ≤ T) (hL : 0 ≤ L)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (u' v' : ℝ → ι → ℝ)
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t)
    (hdiag_lip : ∀ t ∈ Ioo 0 T, ∀ w : ι → ℝ,
      (∀ i, |w i| ≤ 1 ∧ 0 ≤ w i * (v t i - u t i)) →
      ∑ i : ι, w i * (v' t i - u' t i) ≤
        L * ∑ i : ι, (1 - |w i|) * |v t i - u t i|)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    l1Norm (v t - u t) ≤ l1Norm (v 0 - u 0) := by
  refine l1Norm_sub_le_of_metzler_difference_uniform _hT hu_cont hv_cont u' v' hu_deriv hv_deriv
    (fun η hη ↦ ⟨η / (L + 1), by positivity, fun ε hε s hs ↦ ?_⟩) ht
  have hε_pos : 0 < ε := hε.1
  have hw : ∀ i, |((v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2))| ≤ 1 ∧
      0 ≤ ((v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2)) * (v s i - u s i) := by
    intro i
    have hs_pos : 0 < Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hle : |v s i - u s i| ≤ Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_of_pos hs_pos]; exact (div_le_one hs_pos).mpr hle
    · rw [div_mul_eq_mul_div, ← sq]; positivity
  calc ∑ i : ι, (v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2) * (v' s i - u' s i)
      ≤ L * ∑ i : ι,
          (1 - |(v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2)|) *
            |v s i - u s i| := hdiag_lip s hs _ hw
    _ ≤ L * ∑ _i : ι, ε := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hL
        have hwi_eq : |(v s i - u s i) / Real.sqrt ((v s i - u s i) ^ 2 + ε ^ 2)| =
            |v s i - u s i| / Real.sqrt (|v s i - u s i| ^ 2 + ε ^ 2) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), sq_abs]
        rw [hwi_eq]
        exact one_sub_div_sqrt_mul_le (abs_nonneg _) hε_pos
    _ ≤ (Fintype.card ι : ℝ) * η := by
        have hLε : L * ε ≤ η := by
          have hε_le : ε ≤ η / (L + 1) := hε.2.le
          have hden : 0 < L + 1 := by linarith
          calc L * ε ≤ L * (η / (L + 1)) := mul_le_mul_of_nonneg_left hε_le hL
            _ = η * (L / (L + 1)) := by ring
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one hden]; linarith) hη.le
            _ = η := mul_one η
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc L * ((Fintype.card ι : ℝ) * ε) = (Fintype.card ι : ℝ) * (L * ε) := by ring
          _ ≤ (Fintype.card ι : ℝ) * η := mul_le_mul_of_nonneg_left hLε (Nat.cast_nonneg _)

/-- **Lemma 2**: every MDFN is `ℓ₁`-nonexpansive on every convex
subset `D ⊆ M.freeFlowRegion` (in fact on any subset `D ⊆ M.freeFlowRegion`). -/
theorem isL1NonexpansiveOn_of_subset_freeFlowRegion [DecidableEq V]
    (N : DynamicalFlowNetwork M) {D : Set (E × K → ℝ)} (hD : D ⊆ M.freeFlowRegion) :
    N.IsL1NonexpansiveOn D := by
  intro x hxD y hyD T hT hmem t ht
  have hx_ss : x ∈ M.stateSpace := (M.mem_freeFlowRegion_iff.mp (hD hxD)).1
  have hy_ss : y ∈ M.stateSpace := (M.mem_freeFlowRegion_iff.mp (hD hyD)).1
  let lamTot : ℝ := ∑ p : E × K, N.inflow p
  have hlam_nn : 0 ≤ lamTot := Finset.sum_nonneg fun p _ ↦ N.isExogenousInflow.nonneg p
  have hR_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc 0 T, ∀ p,
      N.semiflow s x p ≤ R ∧ N.semiflow s y p ≤ R := by
    let R : ℝ := l1Norm x + l1Norm y + lamTot * T + 1
    refine ⟨R, by have := l1Norm_nonneg x; have := l1Norm_nonneg y; positivity, ?_⟩
    intro s hs p
    have hmass : ∀ z ∈ M.stateSpace, ∑ q, N.semiflow s z q ≤ l1Norm z + lamTot * s := by
      intro z hz
      let S : ℝ → ℝ := fun r ↦ ∑ q, N.semiflow r z q
      have hS_cont : ContinuousOn S (Icc 0 s) := by
        have hq (q : E × K) : ContinuousOn (fun r ↦ N.semiflow r z q) (Icc 0 s) :=
          (continuous_apply q).comp_continuousOn
            ((N.continuousOn_semiflow_time hz).mono Icc_subset_Ici_self)
        change ContinuousOn (fun r ↦ ∑ q, N.semiflow r z q) (Icc 0 s); fun_prop
      have hS_deriv : ∀ r ∈ interior (Icc 0 s),
          HasDerivWithinAt (fun r ↦ S r - lamTot * r)
            ((∑ q, N.vectorField (N.semiflow r z) q) - lamTot) (interior (Icc 0 s)) r := by
        intro r hr
        rw [interior_Icc] at hr
        have hdS : HasDerivAt S (∑ q, N.vectorField (N.semiflow r z) q) r :=
          HasDerivAt.fun_sum fun q _ ↦ (hasDerivAt_pi.mp (N.hasDerivAt_semiflow hz hr.1)) q
        have hlin : HasDerivAt (fun u : ℝ ↦ lamTot * u) lamTot r := by
          have hd := (hasDerivAt_id r).const_mul lamTot
          rwa [mul_one] at hd
        exact (hdS.sub hlin).hasDerivWithinAt
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
        (f := fun r ↦ S r - lamTot * r)
        (f' := fun r ↦ (∑ q, N.vectorField (N.semiflow r z) q) - lamTot)
        (convex_Icc 0 s) (hS_cont.sub (continuous_const.mul continuous_id).continuousOn)
        hS_deriv
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          refine sub_nonpos.mpr ?_
          dsimp only [lamTot]
          rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
          exact Finset.sum_le_sum fun k _ ↦
            N.sum_vectorField_le_sum_inflow (N.semiflow_mem_stateSpace hz hr.1.le) k)
      have h1 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      have hS0 : S 0 = l1Norm z := by
        simp only [S, semiflow_zero, l1Norm_def]
        exact Finset.sum_congr rfl fun q _ ↦ (abs_of_nonneg (hz q)).symm
      dsimp only at h1; rw [hS0, mul_zero, sub_zero] at h1; linarith
    have hx_le := (Finset.single_le_sum (fun q _ ↦ N.semiflow_mem_stateSpace hx_ss hs.1 q)
      (Finset.mem_univ p)).trans (hmass x hx_ss)
    have hy_le := (Finset.single_le_sum (fun q _ ↦ N.semiflow_mem_stateSpace hy_ss hs.1 q)
      (Finset.mem_univ p)).trans (hmass y hy_ss)
    have hlam_s : lamTot * s ≤ lamTot * T := mul_le_mul_of_nonneg_left hs.2 hlam_nn
    refine ⟨?_, ?_⟩ <;> linarith [l1Norm_nonneg x, l1Norm_nonneg y]
  obtain ⟨R, hR_nn, hR_le⟩ := hR_bound
  have hres := l1Norm_sub_le_of_metzler_difference_uniform (ι := E × K)
    (u := fun s ↦ N.semiflow s x) (v := fun s ↦ N.semiflow s y) hT
    ((N.continuousOn_semiflow_time hx_ss).mono Icc_subset_Ici_self)
    ((N.continuousOn_semiflow_time hy_ss).mono Icc_subset_Ici_self)
    (fun s ↦ N.vectorField (N.semiflow s x))
    (fun s ↦ N.vectorField (N.semiflow s y))
    (fun s hs ↦ N.hasDerivAt_semiflow hx_ss hs.1)
    (fun s hs ↦ N.hasDerivAt_semiflow hy_ss hs.1)
    (fun η hη ↦ ?_) ht
  · simpa only [semiflow_zero] using hres
  · classical
    obtain ⟨i₀⟩ := M.nonempty_cells
    obtain ⟨k₀⟩ := M.nonempty_commodities
    have hunif (p : E × K) : UniformContinuousOn (M.demand p.1 p.2) (Icc 0 R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        ((M.isDemandFunction p.1 p.2).continuousOn.mono Icc_subset_Ici_self)
    choose δp hδp using fun p : E × K ↦ Metric.uniformContinuousOn_iff.mp (hunif p) η hη
    let δ : ℝ := (Finset.univ : Finset (E × K)).inf' ⟨(i₀, k₀), Finset.mem_univ _⟩ δp
    have hδ_pos : 0 < δ := by
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_inf' ⟨(i₀, k₀), Finset.mem_univ _⟩ δp
      dsimp only [δ]; rw [hp₀]; exact (hδp p₀).1
    have hδ_le (p : E × K) : δ ≤ δp p := Finset.inf'_le _ (Finset.mem_univ p)
    let B : ℝ := (Finset.univ : Finset (E × K)).sup' ⟨(i₀, k₀), Finset.mem_univ _⟩
      (fun p ↦ M.demand p.1 p.2 R) + 1
    have hB_pos : 0 < B := by
      have h0 : 0 ≤ M.demand i₀ k₀ R := (M.isDemandFunction i₀ k₀).nonneg hR_nn
      have hle : M.demand i₀ k₀ R ≤
          (Finset.univ : Finset (E × K)).sup' ⟨(i₀, k₀), Finset.mem_univ _⟩
            (fun p ↦ M.demand p.1 p.2 R) :=
        Finset.le_sup' (fun p : E × K ↦ M.demand p.1 p.2 R) (Finset.mem_univ (i₀, k₀))
      linarith
    refine ⟨η * δ / B, by positivity, fun ε hε s hs ↦ ?_⟩
    have hε_pos : 0 < ε := hε.1
    let w : E × K → ℝ := fun p ↦
      (N.semiflow s y p - N.semiflow s x p) /
        Real.sqrt ((N.semiflow s y p - N.semiflow s x p) ^ 2 + ε ^ 2)
    have hw : ∀ p, |w p| ≤ 1 ∧ 0 ≤ w p * (N.semiflow s y p - N.semiflow s x p) := fun p ↦ by
      have hs_pos : 0 < Real.sqrt ((N.semiflow s y p - N.semiflow s x p) ^ 2 + ε ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hle : |N.semiflow s y p - N.semiflow s x p| ≤
          Real.sqrt ((N.semiflow s y p - N.semiflow s x p) ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_of_pos hs_pos]; exact (div_le_one hs_pos).mpr hle
      · dsimp only [w]; rw [div_mul_eq_mul_div, ← sq]; positivity
    have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hxs_ff : N.semiflow s x ∈ M.freeFlowRegion := hD (hmem s hs_cc).1
    have hys_ff : N.semiflow s y ∈ M.freeFlowRegion := hD (hmem s hs_cc).2
    have hxs_ss : N.semiflow s x ∈ M.stateSpace := (M.mem_freeFlowRegion_iff.mp hxs_ff).1
    have hys_ss : N.semiflow s y ∈ M.stateSpace := (M.mem_freeFlowRegion_iff.mp hys_ff).1
    have hdiff_eq (i : E) (k : K) :
        N.vectorField (N.semiflow s y) (i, k) - N.vectorField (N.semiflow s x) (i, k) =
          (∑ j : E, M.routing k j i *
            (M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k)))) -
            (M.demand i k (N.semiflow s y (i, k)) - M.demand i k (N.semiflow s x (i, k))) := by
      rw [N.vectorField_eq_of_mem_freeFlowRegion hys_ff i k,
        N.vectorField_eq_of_mem_freeFlowRegion hxs_ff i k]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hsign_d (p : E × K) :
        0 ≤ w p * (M.demand p.1 p.2 (N.semiflow s y p) - M.demand p.1 p.2 (N.semiflow s x p)) := by
      rcases le_total (N.semiflow s x p) (N.semiflow s y p) with hxy | hyx
      · have hd_nn : 0 ≤ M.demand p.1 p.2 (N.semiflow s y p) -
            M.demand p.1 p.2 (N.semiflow s x p) :=
          sub_nonneg.mpr ((M.isDemandFunction p.1 p.2).monotoneOn (hxs_ss p) (hys_ss p) hxy)
        rcases hxy.eq_or_lt with heq | hlt
        · rw [heq, sub_self, mul_zero]
        · have hw_nn : 0 ≤ w p := nonneg_of_mul_nonneg_left (hw p).2 (sub_pos.mpr hlt)
          exact mul_nonneg hw_nn hd_nn
      · have hd_np : M.demand p.1 p.2 (N.semiflow s y p) -
            M.demand p.1 p.2 (N.semiflow s x p) ≤ 0 :=
          sub_nonpos.mpr ((M.isDemandFunction p.1 p.2).monotoneOn (hys_ss p) (hxs_ss p) hyx)
        rcases hyx.eq_or_lt with heq | hlt
        · rw [heq, sub_self, mul_zero]
        · have hw_np : w p ≤ 0 := by have h0 := (hw p).2; nlinarith
          exact mul_nonneg_of_nonpos_of_nonpos hw_np hd_np
    have hw_mul_d (p : E × K) :
        w p * (M.demand p.1 p.2 (N.semiflow s y p) - M.demand p.1 p.2 (N.semiflow s x p)) =
          |w p| * |M.demand p.1 p.2 (N.semiflow s y p) - M.demand p.1 p.2 (N.semiflow s x p)| := by
      rw [← abs_mul, abs_of_nonneg (hsign_d p)]
    have hoff (i j : E) (k : K) :
        w (i, k) * (M.routing k j i *
            (M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k)))) ≤
          M.routing k j i *
            |M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))| := by
      have h1 : |w (i, k)| *
          |M.routing k j i * (M.demand j k (N.semiflow s y (j, k)) -
            M.demand j k (N.semiflow s x (j, k)))| ≤
          1 * (M.routing k j i * |M.demand j k (N.semiflow s y (j, k)) -
            M.demand j k (N.semiflow s x (j, k))|) := by
        rw [abs_mul, abs_of_nonneg ((M.isRoutingMatrix k).nonneg j i)]
        exact mul_le_mul_of_nonneg_right (hw (i, k)).1
          (mul_nonneg ((M.isRoutingMatrix k).nonneg j i) (abs_nonneg _))
      have h2 : |w (i, k) * (M.routing k j i *
          (M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))))| ≤
          M.routing k j i *
            |M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))| := by
        rw [abs_mul]
        exact h1.trans_eq (one_mul _)
      exact (le_abs_self _).trans h2
    calc ∑ p : E × K, w p * (N.vectorField (N.semiflow s y) p - N.vectorField (N.semiflow s x) p)
        = ∑ k : K, ∑ i : E,
            w (i, k) * (N.vectorField (N.semiflow s y) (i, k) -
              N.vectorField (N.semiflow s x) (i, k)) := Fintype.sum_prod_type_right _
      _ = ∑ k : K, ∑ i : E, w (i, k) *
            ((∑ j : E, M.routing k j i *
                (M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k)))) -
              (M.demand i k (N.semiflow s y (i, k)) - M.demand i k (N.semiflow s x (i, k)))) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hdiff_eq i k]
      _ = ∑ k : K, ((∑ i : E, ∑ j : E, w (i, k) * (M.routing k j i *
              (M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))))) -
            ∑ i : E, |w (i, k)| *
              |M.demand i k (N.semiflow s y (i, k)) - M.demand i k (N.semiflow s x (i, k))|) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinner (i : E) :
              w (i, k) * ((∑ j : E, M.routing k j i *
                  (M.demand j k (N.semiflow s y (j, k)) -
                    M.demand j k (N.semiflow s x (j, k)))) -
                (M.demand i k (N.semiflow s y (i, k)) -
                  M.demand i k (N.semiflow s x (i, k)))) =
                (∑ j : E, w (i, k) * (M.routing k j i *
                  (M.demand j k (N.semiflow s y (j, k)) -
                    M.demand j k (N.semiflow s x (j, k))))) -
                |w (i, k)| * |M.demand i k (N.semiflow s y (i, k)) -
                  M.demand i k (N.semiflow s x (i, k))| := by
            rw [mul_sub, Finset.mul_sum, hw_mul_d (i, k)]
          simp_rw [hinner, Finset.sum_sub_distrib]
      _ ≤ ∑ k : K, ((∑ j : E, (∑ i : E, M.routing k j i) *
              |M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))|) -
            ∑ i : E, |w (i, k)| *
              |M.demand i k (N.semiflow s y (i, k)) - M.demand i k (N.semiflow s x (i, k))|) := by
          refine Finset.sum_le_sum fun k _ ↦ sub_le_sub_right ?_ _
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hoff i j k
      _ ≤ ∑ k : K, ∑ i : E, (1 - |w (i, k)|) *
            |M.demand i k (N.semiflow s y (i, k)) - M.demand i k (N.semiflow s x (i, k))| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 : ∑ j : E, (∑ i : E, M.routing k j i) *
                |M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))| ≤
              ∑ j : E, 1 *
                |M.demand j k (N.semiflow s y (j, k)) - M.demand j k (N.semiflow s x (j, k))| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right ((M.isRoutingMatrix k).rowSum_le_one j) (abs_nonneg _)
          have hsub : ∑ j : E, (1 * |M.demand j k (N.semiflow s y (j, k)) -
                M.demand j k (N.semiflow s x (j, k))| -
              |w (j, k)| * |M.demand j k (N.semiflow s y (j, k)) -
                M.demand j k (N.semiflow s x (j, k))|) =
              ∑ i : E, (1 - |w (i, k)|) *
                |M.demand i k (N.semiflow s y (i, k)) - M.demand i k (N.semiflow s x (i, k))| :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          calc (∑ j : E, (∑ i : E, M.routing k j i) * |M.demand j k (N.semiflow s y (j, k)) -
                  M.demand j k (N.semiflow s x (j, k))|) -
                ∑ i : E, |w (i, k)| * |M.demand i k (N.semiflow s y (i, k)) -
                  M.demand i k (N.semiflow s x (i, k))|
              ≤ (∑ j : E, 1 * |M.demand j k (N.semiflow s y (j, k)) -
                    M.demand j k (N.semiflow s x (j, k))|) -
                  ∑ i : E, |w (i, k)| * |M.demand i k (N.semiflow s y (i, k)) -
                    M.demand i k (N.semiflow s x (i, k))| := sub_le_sub_right h1 _
            _ = ∑ j : E, (1 * |M.demand j k (N.semiflow s y (j, k)) -
                    M.demand j k (N.semiflow s x (j, k))| -
                  |w (j, k)| * |M.demand j k (N.semiflow s y (j, k)) -
                    M.demand j k (N.semiflow s x (j, k))|) := (Finset.sum_sub_distrib _ _).symm
            _ = ∑ i : E, (1 - |w (i, k)|) * |M.demand i k (N.semiflow s y (i, k)) -
                  M.demand i k (N.semiflow s x (i, k))| := hsub
      _ = ∑ p : E × K, (1 - |w p|) *
            |M.demand p.1 p.2 (N.semiflow s y p) - M.demand p.1 p.2 (N.semiflow s x p)| := by
          exact (Fintype.sum_prod_type_right (fun p : E × K ↦ (1 - |w p|) *
            |M.demand p.1 p.2 (N.semiflow s y p) - M.demand p.1 p.2 (N.semiflow s x p)|)).symm
      _ ≤ ∑ _p : E × K, η := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h1mw_nn : 0 ≤ 1 - |w p| := sub_nonneg.mpr (hw p).1
          have h1mw_le : 1 - |w p| ≤ 1 := sub_le_self 1 (abs_nonneg _)
          by_cases hr : |N.semiflow s y p - N.semiflow s x p| < δ
          · have hdist : dist (N.semiflow s y p) (N.semiflow s x p) < δp p := by
              rw [Real.dist_eq]; exact hr.trans_le (hδ_le p)
            have hd_lt : |M.demand p.1 p.2 (N.semiflow s y p) -
                M.demand p.1 p.2 (N.semiflow s x p)| < η := by
              simpa only [Real.dist_eq] using (hδp p).2
                (N.semiflow s y p) ⟨hys_ss p, (hR_le s hs_cc p).2⟩
                (N.semiflow s x p) ⟨hxs_ss p, (hR_le s hs_cc p).1⟩ hdist
            calc (1 - |w p|) * |M.demand p.1 p.2 (N.semiflow s y p) -
                  M.demand p.1 p.2 (N.semiflow s x p)|
                ≤ 1 * η := mul_le_mul h1mw_le hd_lt.le (abs_nonneg _) zero_le_one
              _ = η := one_mul η
          · have hr' : δ ≤ |N.semiflow s y p - N.semiflow s x p| := le_of_not_gt hr
            have hr_pos : 0 < |N.semiflow s y p - N.semiflow s x p| := lt_of_lt_of_le hδ_pos hr'
            have hwi_eq : |w p| = |N.semiflow s y p - N.semiflow s x p| /
                Real.sqrt (|N.semiflow s y p - N.semiflow s x p| ^ 2 + ε ^ 2) := by
              dsimp only [w]
              rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), sq_abs]
            have hmul_le : (1 - |w p|) * |N.semiflow s y p - N.semiflow s x p| ≤ ε := by
              rw [hwi_eq]
              exact one_sub_div_sqrt_mul_le (abs_nonneg _) hε_pos
            have h1mw_bound : 1 - |w p| ≤ η / B := by
              calc 1 - |w p| ≤ ε / |N.semiflow s y p - N.semiflow s x p| :=
                    (le_div_iff₀ hr_pos).mpr hmul_le
                _ ≤ ε / δ := div_le_div_of_nonneg_left hε_pos.le hδ_pos hr'
                _ ≤ (η * δ / B) / δ := div_le_div_of_nonneg_right hε.2.le hδ_pos.le
                _ = η / B := by field_simp [hδ_pos.ne']
            have hd_y_nn : 0 ≤ M.demand p.1 p.2 (N.semiflow s y p) :=
              (M.isDemandFunction p.1 p.2).nonneg (hys_ss p)
            have hd_x_nn : 0 ≤ M.demand p.1 p.2 (N.semiflow s x p) :=
              (M.isDemandFunction p.1 p.2).nonneg (hxs_ss p)
            have hd_y_le : M.demand p.1 p.2 (N.semiflow s y p) ≤ M.demand p.1 p.2 R :=
              (M.isDemandFunction p.1 p.2).monotoneOn (hys_ss p) hR_nn (hR_le s hs_cc p).2
            have hd_x_le : M.demand p.1 p.2 (N.semiflow s x p) ≤ M.demand p.1 p.2 R :=
              (M.isDemandFunction p.1 p.2).monotoneOn (hxs_ss p) hR_nn (hR_le s hs_cc p).1
            have hd_abs_le : |M.demand p.1 p.2 (N.semiflow s y p) -
                M.demand p.1 p.2 (N.semiflow s x p)| ≤ B := by
              have hle_R : |M.demand p.1 p.2 (N.semiflow s y p) -
                  M.demand p.1 p.2 (N.semiflow s x p)| ≤ M.demand p.1 p.2 R :=
                abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
              have hR_B : M.demand p.1 p.2 R ≤ B :=
                (Finset.le_sup' (fun q : E × K ↦ M.demand q.1 q.2 R) (Finset.mem_univ p)).trans
                  (le_add_of_nonneg_right zero_le_one)
              exact hle_R.trans hR_B
            calc (1 - |w p|) * |M.demand p.1 p.2 (N.semiflow s y p) -
                  M.demand p.1 p.2 (N.semiflow s x p)|
                ≤ (η / B) * B := mul_le_mul h1mw_bound hd_abs_le (abs_nonneg _) (by positivity)
              _ = η := div_mul_cancel₀ η hB_pos.ne'
      _ = (Fintype.card (E × K) : ℝ) * η := by simp

/-! ### 3. Lemma 3:
Maximal nonexpansive ball lies in the region of attraction -/

/-- Maximal radius `δ^* ∈ ℝ≥0∞` such that `N` is `ℓ₁`-nonexpansive on `M.l1Ball xStar δ`. -/
noncomputable def maxNonexpansiveRadius [DecidableEq V] (N : DynamicalFlowNetwork M)
    (xStar : E × K → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ |
    ∃ δ : ℝ, 0 < δ ∧ r = ENNReal.ofReal δ ∧ N.IsL1NonexpansiveOn (M.l1Ball xStar δ)}
theorem maxNonexpansiveRadius_def [DecidableEq V] (N : DynamicalFlowNetwork M)
    (xStar : E × K → ℝ) :
    N.maxNonexpansiveRadius xStar =
      sSup {r : ℝ≥0∞ |
        ∃ δ : ℝ, 0 < δ ∧ r = ENNReal.ofReal δ ∧
          N.IsL1NonexpansiveOn (M.l1Ball xStar δ)} := by rfl

end DynamicalFlowNetwork

/-- Open `ℓ₁`-ball of possibly infinite radius `r ∈ ℝ≥0∞`. -/
def TransportationNetwork.l1BallENNReal (M : TransportationNetwork V E K) (xStar : E × K → ℝ)
    (r : ℝ≥0∞) : Set (E × K → ℝ) :=
  {x ∈ M.stateSpace | ENNReal.ofReal (l1Norm (x - xStar)) < r}
theorem TransportationNetwork.mem_l1BallENNReal_iff {M : TransportationNetwork V E K}
    {xStar x : E × K → ℝ} {r : ℝ≥0∞} :
    x ∈ M.l1BallENNReal xStar r ↔ x ∈ M.stateSpace ∧ ENNReal.ofReal (l1Norm (x - xStar)) < r :=
  Iff.rfl

namespace DynamicalFlowNetwork

private theorem l1Ball_invariant_and_contractive_of_isEquilibrium [DecidableEq V]
    (N : DynamicalFlowNetwork M) {xStar : E × K → ℝ} (hx_eq : N.IsEquilibrium xStar)
    {δ : ℝ} (hδ : 0 < δ) (hnonexp : N.IsL1NonexpansiveOn (M.l1Ball xStar δ))
    {x y : E × K → ℝ} (hx : x ∈ M.l1Ball xStar δ) (hy : y ∈ M.l1Ball xStar δ) :
    (∀ t ≥ 0, N.semiflow t x ∈ M.l1Ball xStar δ ∧ N.semiflow t y ∈ M.l1Ball xStar δ) ∧
      ∀ t ≥ 0, l1Norm (N.semiflow t y - N.semiflow t x) ≤ l1Norm (y - x) := by
  rw [N.isEquilibrium_def] at hx_eq
  have hxStar_mem : xStar ∈ M.l1Ball xStar δ :=
    M.mem_l1Ball_iff.mpr ⟨hx_eq.1, by simp only [sub_self, l1Norm_zero, hδ]⟩
  have hinv : ∀ z ∈ M.l1Ball xStar δ, ∀ t ≥ 0, N.semiflow t z ∈ M.l1Ball xStar δ := by
    intro z hz t ht
    rw [M.mem_l1Ball_iff] at hz
    by_contra hnot
    let S : Set ℝ := Icc 0 t ∩ {s : ℝ | δ ≤ l1Norm (N.semiflow s z - xStar)}
    have hcont : ContinuousOn (fun s ↦ l1Norm (N.semiflow s z - xStar)) (Icc 0 t) :=
      continuous_l1Norm.comp_continuousOn
        (((N.continuousOn_semiflow_time hz.1).mono Icc_subset_Ici_self).sub continuousOn_const)
    have hS_closed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by
      by_contra hlt
      exact hnot (M.mem_l1Ball_iff.mpr ⟨N.semiflow_mem_stateSpace hz.1 ht, lt_of_not_ge hlt⟩)⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := by
      rcases hs₀_mem.1.1.eq_or_lt with h0 | hpos
      · have h0_le : δ ≤ l1Norm (N.semiflow 0 z - xStar) := h0 ▸ hs₀_mem.2
        rw [N.semiflow_zero] at h0_le
        exact absurd hz.2 h0_le.not_gt
      · exact hpos
    have hsub_in : ∀ s ∈ Ico 0 s₀, l1Norm (N.semiflow s z - xStar) < δ := fun s hs ↦ by
      by_contra! hge
      have hss0 : s₀ ≤ s := csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, hge⟩
      exact hs.2.not_ge hss0
    have hnonexp_prefix : ∀ s ∈ Ico 0 s₀,
        l1Norm (N.semiflow s z - xStar) ≤ l1Norm (z - xStar) := fun s hs ↦ by
      have hstay : ∀ r ∈ Icc 0 s, N.semiflow r xStar ∈ M.l1Ball xStar δ ∧
          N.semiflow r z ∈ M.l1Ball xStar δ := fun r hr ↦
        ⟨by rw [hx_eq.2 r hr.1]; exact hxStar_mem,
          M.mem_l1Ball_iff.mpr
            ⟨N.semiflow_mem_stateSpace hz.1 hr.1, hsub_in r ⟨hr.1, hr.2.trans_lt hs.2⟩⟩⟩
      simpa only [hx_eq.2 s hs.1] using
        hnonexp xStar hxStar_mem z (M.mem_l1Ball_iff.mpr hz) s hs.1 hstay s ⟨hs.1, le_rfl⟩
    have hlim : Tendsto (fun s ↦ l1Norm (N.semiflow s z - xStar)) (𝓝[<] s₀)
        (𝓝 (l1Norm (N.semiflow s₀ z - xStar))) := by
      have hcont_at : ContinuousWithinAt (fun s ↦ l1Norm (N.semiflow s z - xStar)) (Icc 0 t) s₀ :=
        hcont s₀ hs₀_mem.1
      have hIio_sub : Icc 0 s₀ ⊆ Icc 0 t := Icc_subset_Icc_right hs₀_mem.1.2
      exact (hcont_at.mono hIio_sub).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs₀_pos) fun _ hy ↦
          ⟨hy.1.le, hy.2.le⟩))
    have h_ev_le : ∀ᶠ s in 𝓝[<] s₀, l1Norm (N.semiflow s z - xStar) ≤ l1Norm (z - xStar) := by
      filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
      exact hnonexp_prefix s ⟨hs.1.le, hs.2⟩
    have h_s0_le : l1Norm (N.semiflow s₀ z - xStar) ≤ l1Norm (z - xStar) :=
      le_of_tendsto hlim h_ev_le
    have hδ_le : δ ≤ l1Norm (N.semiflow s₀ z - xStar) := hs₀_mem.2
    linarith [hz.2]
  refine ⟨fun t ht ↦ ⟨hinv x hx t ht, hinv y hy t ht⟩, fun t ht ↦ ?_⟩
  exact hnonexp x hx y hy t ht (fun s hs ↦ ⟨hinv x hx s hs.1, hinv y hy s hs.1⟩) t ⟨ht, le_rfl⟩

/-- **Lemma 3**: if `xStar` is an asymptotically stable equilibrium, then every
point in `M.l1BallENNReal xStar (N.maxNonexpansiveRadius xStar)` lies in
`N.regionOfAttraction xStar`. -/
theorem l1Ball_maxNonexpansiveRadius_subset_attr [DecidableEq V] (N : DynamicalFlowNetwork M)
    {xStar : E × K → ℝ} (hx_as : N.IsAsymptoticallyStable xStar) :
    M.l1BallENNReal xStar (N.maxNonexpansiveRadius xStar) ⊆ N.regionOfAttraction xStar := by
  intro x hx
  obtain ⟨hx_ss, hx_lt⟩ := M.mem_l1BallENNReal_iff.mp hx
  rw [maxNonexpansiveRadius_def] at hx_lt
  obtain ⟨r, ⟨δ, hδ, rfl, hnonexp⟩, hxr⟩ := lt_sSup_iff.mp hx_lt
  have hx_ball : x ∈ M.l1Ball xStar δ :=
    M.mem_l1Ball_iff.mpr ⟨hx_ss, (ENNReal.ofReal_lt_ofReal_iff hδ).mp hxr⟩
  obtain ⟨hx_stab, ε₀, hε₀, hε₀_sub⟩ := N.isAsymptoticallyStable_def xStar |>.mp hx_as
  obtain ⟨hx_eq, _⟩ := N.isStable_def xStar |>.mp hx_stab
  have hx_eq_ss : xStar ∈ M.stateSpace := (N.isEquilibrium_def xStar |>.mp hx_eq).1
  let ε : ℝ := min (ε₀ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hδ)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_lt_δ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hexists_entry : ∃ T₀ ≥ (0 : ℝ), l1Norm (N.semiflow T₀ x - xStar) ≤ ε := by
    by_contra! hfar
    have hstep : ∀ n : ℕ, ∃ T ≥ (0 : ℝ),
        l1Norm (N.semiflow T x - xStar) ≤ l1Norm (x - xStar) - (n : ℝ) * (ε / 2) := by
      intro n
      induction n with
      | zero => exact ⟨0, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨Tₙ, hTₙ_nn, hboundₙ⟩ := ih
        let y := N.semiflow Tₙ x
        have hy_ball : y ∈ M.l1Ball xStar δ :=
          (l1Ball_invariant_and_contractive_of_isEquilibrium N hx_eq hδ hnonexp hx_ball hx_ball).1
            Tₙ hTₙ_nn |>.1
        have hy_ss : y ∈ M.stateSpace := (M.mem_l1Ball_iff.mp hy_ball).1
        have hy_gt : ε < l1Norm (y - xStar) := hfar Tₙ hTₙ_nn
        have hy_pos : 0 < l1Norm (y - xStar) := hε_pos.trans hy_gt
        let theta : ℝ := ε / l1Norm (y - xStar)
        have htheta_pos : 0 < theta := div_pos hε_pos hy_pos
        have htheta_lt : theta < 1 := (div_lt_one hy_pos).mpr hy_gt
        let xTilde : E × K → ℝ := xStar + theta • (y - xStar)
        have hxTilde_eq : xTilde = (1 - theta) • xStar + theta • y := by
          ext p; simp only [xTilde, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        have hxTilde_ss : xTilde ∈ M.stateSpace := by
          rw [hxTilde_eq]
          exact M.convex_stateSpace hx_eq_ss hy_ss (sub_nonneg.mpr htheta_lt.le)
            htheta_pos.le (by ring)
        have hxTilde_norm : l1Norm (xTilde - xStar) = ε := by
          have hsub : xTilde - xStar = theta • (y - xStar) := by
            ext p; simp [xTilde]
          rw [hsub, l1Norm_smul, abs_of_pos htheta_pos]
          dsimp only [theta]
          field_simp [hy_pos.ne']
        have hy_sub_norm : l1Norm (y - xTilde) = l1Norm (y - xStar) - ε := by
          have hsub : y - xTilde = (1 - theta) • (y - xStar) := by
            ext p; simp [xTilde]; ring
          rw [hsub, l1Norm_smul, abs_of_nonneg (sub_nonneg.mpr htheta_lt.le), sub_mul, one_mul]
          congr 1
          dsimp only [theta]
          field_simp [hy_pos.ne']
        have hxTilde_att : xTilde ∈ N.regionOfAttraction xStar :=
          hε₀_sub (M.mem_l1Ball_iff.mpr ⟨hxTilde_ss, hxTilde_norm ▸ hε_lt_ε₀⟩)
        have hxTilde_δ : xTilde ∈ M.l1Ball xStar δ :=
          M.mem_l1Ball_iff.mpr ⟨hxTilde_ss, hxTilde_norm ▸ hε_lt_δ⟩
        obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp (N.mem_regionOfAttraction_iff.mp hxTilde_att).2)
          ((ε / 2) / max 1 (Fintype.card (E × K) : ℝ)) (by positivity)
        let T : ℝ := max 0 S
        have hT_nn : 0 ≤ T := le_max_left 0 S
        have hS_le : S ≤ T := le_max_right 0 S
        have hxT_l1 : l1Norm (N.semiflow T xTilde - xStar) < ε / 2 := by
          have hd := hS T hS_le
          rw [dist_eq_norm] at hd
          have h1 := l1Norm_le_card_mul_norm (N.semiflow T xTilde - xStar)
          have hc1 : (Fintype.card (E × K) : ℝ) ≤ max 1 (Fintype.card (E × K) : ℝ) :=
            le_max_right _ _
          have hc_pos : 0 < max 1 (Fintype.card (E × K) : ℝ) :=
            lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          calc l1Norm (N.semiflow T xTilde - xStar)
              ≤ (Fintype.card (E × K) : ℝ) * ‖N.semiflow T xTilde - xStar‖ := h1
            _ ≤ max 1 (Fintype.card (E × K) : ℝ) * ‖N.semiflow T xTilde - xStar‖ :=
                mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
            _ < max 1 (Fintype.card (E × K) : ℝ) *
                  ((ε / 2) / max 1 (Fintype.card (E × K) : ℝ)) :=
                mul_lt_mul_of_pos_left hd hc_pos
            _ = ε / 2 := by field_simp [hc_pos.ne']
        have hcontr := (l1Ball_invariant_and_contractive_of_isEquilibrium N hx_eq hδ hnonexp
          hxTilde_δ hy_ball).2 T hT_nn
        have htri : l1Norm (N.semiflow T y - xStar) ≤
            l1Norm (N.semiflow T y - N.semiflow T xTilde) +
              l1Norm (N.semiflow T xTilde - xStar) :=
          l1Norm_sub_le_l1Norm_sub_add _ _ _
        refine ⟨Tₙ + T, add_nonneg hTₙ_nn hT_nn, ?_⟩
        rw [N.semiflow_add hx_ss hTₙ_nn hT_nn]
        push_cast
        linarith [htri, hcontr, hy_sub_norm, hxT_l1]
    obtain ⟨n, hn⟩ := exists_nat_gt (l1Norm (x - xStar) / (ε / 2))
    obtain ⟨T, hT_nn, hbound⟩ := hstep n
    have hmul : l1Norm (x - xStar) < (n : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε_pos)).mp hn
    have hnn : 0 ≤ l1Norm (N.semiflow T x - xStar) := l1Norm_nonneg _
    linarith
  obtain ⟨T₀, hT₀_nn, hT₀_le⟩ := hexists_entry
  have hy₀_mem : N.semiflow T₀ x ∈ M.l1Ball xStar ε₀ :=
    M.mem_l1Ball_iff.mpr ⟨N.semiflow_mem_stateSpace hx_ss hT₀_nn, hT₀_le.trans_lt hε_lt_ε₀⟩
  have hy₀_tend : Tendsto (fun s ↦ N.semiflow s (N.semiflow T₀ x)) atTop (𝓝 xStar) :=
    (N.mem_regionOfAttraction_iff.mp (hε₀_sub hy₀_mem)).2
  refine N.mem_regionOfAttraction_iff.mpr ⟨hx_ss, ?_⟩
  rw [Filter.tendsto_atTop'] at hy₀_tend ⊢
  intro s hs
  obtain ⟨S, hS⟩ := hy₀_tend s hs
  refine ⟨max T₀ (T₀ + S), fun t ht ↦ ?_⟩
  have ht_ge_T₀ : T₀ ≤ t := (le_max_left T₀ (T₀ + S)).trans ht
  have ht_ge_S : S ≤ t - T₀ := by linarith [(le_max_right T₀ (T₀ + S)).trans ht]
  have heq : N.semiflow t x = N.semiflow (t - T₀) (N.semiflow T₀ x) := by
    calc N.semiflow t x = N.semiflow (T₀ + (t - T₀)) x := by ring_nf
      _ = N.semiflow (t - T₀) (N.semiflow T₀ x) :=
          N.semiflow_add hx_ss hT₀_nn (sub_nonneg.mpr ht_ge_T₀)
  rw [heq]
  exact hS (t - T₀) ht_ge_S

end DynamicalFlowNetwork

end NonexpansiveAndLemmaThree

end Papers.arxiv_2508_17804
