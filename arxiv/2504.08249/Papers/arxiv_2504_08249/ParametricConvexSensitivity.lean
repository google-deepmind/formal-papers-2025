module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Real.DiniDeriv
import PaperLib.Optimization.GameTheory.VariationalInequality
import PaperLib.Optimization.NonlinearProgramming.CRCQ
import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Local Lipschitz Stability of Parametric Euclidean Projections onto Convex Constraint Sets

Generalization of the Janin–Liu local Lipschitz stability theorem (Janin 1984; Liu 1995,
Theorem 3.6) from polyhedral constraints to general convex $C^{1,1}$ inequality constraints
$c_k(\xi, x) \le 0$ ($k \in \kappa_{\mathrm{Ineq}}$) under Mangasarian–Fromovitz constraint
qualification (MFCQ) and Constant-Rank constraint qualification (CRCQ).

## Main declarations

- `Papers.arxiv_2504_08249.exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank`:
  Local existence and Lipschitz continuity of the Euclidean projection $P(x)$ of $v(x)$ onto
  $K(x) = \{\xi \mid \forall k, c_k(\xi, x) \le 0\}$ near $x_0$ when each $c_k(\cdot, x)$ is
  convex and differentiable, $c_k$ and $\nabla_\xi c_k$ are locally Lipschitz in $(\xi, x)$, and
  MFCQ and CRCQ hold at $(\xi_0, x_0)$.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2504_08249

private lemma continuousAt_matrix_inv_pcs {X κ : Type*} [TopologicalSpace X] [Fintype κ]
    [DecidableEq κ] {M : X → Matrix κ κ ℝ} {x : X} (hM : ContinuousAt M x)
    (hdet : (M x).det ≠ 0) : ContinuousAt (fun y ↦ (M y)⁻¹) x := by
  have hdet_ne : ∀ᶠ y in 𝓝 x, IsUnit (M y).det :=
    (((continuous_id.matrix_det).continuousAt.comp hM).eventually
      (isOpen_ne.mem_nhds hdet)).mono fun _ h ↦ isUnit_iff_ne_zero.2 h
  have hcont_inv : ContinuousAt (fun y ↦ (M y).det⁻¹ • (M y).adjugate) x :=
    (((continuous_id.matrix_det).continuousAt.comp hM).inv₀ hdet).smul
      ((continuous_id.matrix_adjugate).continuousAt.comp hM)
  exact hcont_inv.congr (hdet_ne.mono fun y _ ↦ by
    dsimp only; rw [Matrix.inv_def, Ring.inverse_eq_inv])

private lemma exists_frequently_eq_of_finite_pcs {α : Type*} [Finite α] (idx : ℕ → α) :
    ∃ a : α, ∃ᶠ n : ℕ in atTop, idx n = a := by
  by_contra hnot
  push Not at hnot
  obtain ⟨N, hN⟩ := (Filter.eventually_all.mpr hnot).exists
  exact hN (idx N) rfl

private lemma quad_bound_pcs {a b z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hq : z ^ 2 ≤ a * z * w + b * w ^ 2) : z ≤ (a + b + 1) * w := by
  have hhalf : a * z * w ≤ (1 / 2 : ℝ) * z ^ 2 + (1 / 2 : ℝ) * (a * w) ^ 2 := by
    nlinarith [sq_nonneg (z - a * w)]
  have h1 : z ^ 2 ≤ (a ^ 2 + 2 * b) * w ^ 2 := by linarith
  have h2 : a ^ 2 + 2 * b ≤ (a + b + 1) ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hsq : z ^ 2 ≤ ((a + b + 1) * w) ^ 2 := h1.trans (by
    calc (a ^ 2 + 2 * b) * w ^ 2
        ≤ (a + b + 1) ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = ((a + b + 1) * w) ^ 2 := by ring)
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

private lemma matrix_inv_locally_bounded_and_lipschitz_pcs {X κ : Type*} [PseudoMetricSpace X]
    [Fintype κ] [DecidableEq κ] {M : X → Matrix κ κ ℝ} {x₀ : X}
    (hdet₀ : (M x₀).det ≠ 0) (hcont : ContinuousAt M x₀)
    {r₀ L_M : ℝ} (hr₀ : 0 < r₀) (hL_M : 0 ≤ L_M)
    (hLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      ∀ i j, |M x i j - M y i j| ≤ L_M * dist x y) :
    ∃ r > 0, r ≤ r₀ ∧ ∃ C_inv : ℝ, 0 ≤ C_inv ∧
      (∀ x ∈ Metric.ball x₀ r, (M x).det ≠ 0 ∧ ∀ i j, |(M x)⁻¹ i j| ≤ C_inv) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        ∀ i j, |(M x)⁻¹ i j - (M y)⁻¹ i j| ≤
          ((Fintype.card κ : ℝ) ^ 2 * C_inv ^ 2 * L_M) * dist x y) := by
  have hinv_cont := continuousAt_matrix_inv_pcs hcont hdet₀
  let C₀ : ℝ := (∑ i : κ, ∑ j : κ, |(M x₀)⁻¹ i j|) + 1
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ ∑ i : κ, ∑ j : κ, |(M x₀)⁻¹ i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hev_bnd : ∀ᶠ x in 𝓝 x₀, ∀ i j, |(M x)⁻¹ i j| ≤ C₀ :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ by
      have h1 : |(M x₀)⁻¹ i j| ≤ ∑ a : κ, ∑ b : κ, |(M x₀)⁻¹ a b| :=
        (Finset.single_le_sum (f := fun k ↦ |(M x₀)⁻¹ i k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b : κ, |(M x₀)⁻¹ a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      have hij : ContinuousAt (fun x ↦ |(M x)⁻¹ i j|) x₀ := continuous_abs.continuousAt.comp
        ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hinv_cont))
      exact (hij.eventually (Iio_mem_nhds (by dsimp only [C₀]; linarith))).mono fun _ h ↦ h.le
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((((continuous_id.matrix_det).continuousAt.comp hcont).eventually
      (isOpen_ne.mem_nhds hdet₀)).and hev_bnd)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, min_le_left _ _, C₀, hC₀_pos.le,
    fun x hx ↦ hball (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _)),
    fun x hx y hy i j ↦ ?_⟩
  have ⟨hdx, hbx⟩ := hball (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _))
  have ⟨hdy, hby⟩ := hball (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _))
  have hx₀ := Metric.ball_subset_ball (min_le_left r₀ r₁) hx
  have hy₀ := Metric.ball_subset_ball (min_le_left r₀ r₁) hy
  have hres : (M x)⁻¹ - (M y)⁻¹ = (M x)⁻¹ * (M y - M x) * (M y)⁻¹ := calc
    (M x)⁻¹ - (M y)⁻¹ = (M x)⁻¹ * 1 - 1 * (M y)⁻¹ := by simp
    _ = (M x)⁻¹ * (M y * (M y)⁻¹) - ((M x)⁻¹ * M x) * (M y)⁻¹ := by
        rw [Matrix.mul_nonsing_inv (M y) (isUnit_iff_ne_zero.2 hdy),
          Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.2 hdx)]
    _ = (M x)⁻¹ * (M y - M x) * (M y)⁻¹ := by noncomm_ring
  have hentry : ((M x)⁻¹ - (M y)⁻¹) i j =
      ∑ a : κ, ∑ b : κ, (M x)⁻¹ i a * (M y a b - M x a b) * (M y)⁻¹ b j := by
    rw [hres]; simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  change |((M x)⁻¹ - (M y)⁻¹) i j| ≤ _; rw [hentry]
  calc |∑ a : κ, ∑ b : κ, (M x)⁻¹ i a * (M y a b - M x a b) * (M y)⁻¹ b j|
      ≤ ∑ a : κ, ∑ b : κ, |(M x)⁻¹ i a * (M y a b - M x a b) * (M y)⁻¹ b j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : κ, ∑ _b : κ, (C₀ ^ 2 * L_M * dist x y) := Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_mul, abs_sub_comm]
          have h12 := mul_le_mul (hbx i a) (hLip x hx₀ y hy₀ a b) (abs_nonneg _) hC₀_pos.le
          have hnn : 0 ≤ C₀ * (L_M * dist x y) :=
            mul_nonneg hC₀_pos.le (mul_nonneg hL_M dist_nonneg)
          calc |(M x)⁻¹ i a| * |M x a b - M y a b| * |(M y)⁻¹ b j|
              ≤ (C₀ * (L_M * dist x y)) * C₀ := mul_le_mul h12 (hby b j) (abs_nonneg _) hnn
            _ = C₀ ^ 2 * L_M * dist x y := by ring
    _ = ((Fintype.card κ : ℝ) ^ 2 * C₀ ^ 2 * L_M) * dist x y := by
        simp [Finset.sum_const, Finset.card_univ]; ring

private lemma norm_sub_le_of_finite_lipschitz_cover_pcs {E ι : Type*} [NormedAddCommGroup E]
    [Finite ι] {f : ℝ → E} {L : ℝ} (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (S : ι → Set ℝ) (hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k : ι, S k)
    (hLip : ∀ k, ∀ s ∈ S k, ∀ t ∈ S k, ‖f t - f s‖ ≤ L * |t - s|) :
    ‖f 1 - f 0‖ ≤ L := by
  let g : ℝ → ℝ := fun t ↦ ‖f t - f 0‖ - L * t
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    ((hcont.sub continuousOn_const).norm).sub (continuousOn_const.mul continuousOn_id)
  have hg_dini : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {(1 : ℝ)}, Real.lowerRightDini g t ≤ 0 := by
    intro t ⟨htIcc, ht1⟩; have ht_lt : t < 1 := lt_of_le_of_ne htIcc.2 ht1
    have hseq_mem : ∀ n : ℕ, t + (1 - t) / ((n : ℝ) + 2) ∈ ⋃ k : ι, S k := fun n ↦ hcov
      ⟨by linarith [htIcc.1, div_nonneg (sub_nonneg.2 htIcc.2) (by positivity : (0 : ℝ) ≤ n + 2)],
       by linarith [div_le_self (sub_nonneg.2 htIcc.2) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)]⟩
    choose idx hidx using fun n : ℕ ↦ Set.mem_iUnion.1 (hseq_mem n)
    obtain ⟨k, hfreq⟩ := exists_frequently_eq_of_finite_pcs idx
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    let u : ℕ → ℝ := fun n ↦ t + (1 - t) / ((φ n : ℝ) + 2)
    have hu_gt : ∀ n, t < u n := fun n ↦ by
      dsimp only [u]; linarith [div_pos (sub_pos.2 ht_lt) (by positivity : (0 : ℝ) < (φ n : ℝ) + 2)]
    have hu_mem : ∀ n, u n ∈ S k := fun n ↦ by have := hidx (φ n); rwa [hφ_eq n] at this
    have hu_Icc : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨by linarith [htIcc.1, hu_gt n],
       by dsimp only [u]
          linarith [div_le_self (sub_nonneg.2 htIcc.2) (by linarith : (1 : ℝ) ≤ (φ n : ℝ) + 2)]⟩
    have hu_tend : Tendsto u atTop (𝓝[>] t) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [u] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
              (tendsto_const_nhds (x := (2 : ℝ))))), Eventually.of_forall hu_gt⟩
    have hft_le : ∀ m, ‖f (u m) - f t‖ ≤ L * (u m - t) := fun m ↦ by
      have hu_nhds : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1] t) := tendsto_nhdsWithin_iff.2
        ⟨hu_tend.mono_right nhdsWithin_le_nhds, Eventually.of_forall hu_Icc⟩
      have hle := le_of_tendsto_of_tendsto
        ((continuous_norm.tendsto _).comp
          (tendsto_const_nhds.sub ((hcont t htIcc).tendsto.comp hu_nhds)))
        (tendsto_const_nhds.mul ((continuous_abs.tendsto _).comp
          (tendsto_const_nhds.sub (hu_tend.mono_right nhdsWithin_le_nhds))))
        (Eventually.of_forall fun n ↦ hLip k (u n) (hu_mem n) (u m) (hu_mem m))
      rwa [abs_of_pos (sub_pos.2 (hu_gt m))] at hle
    have hslope_le : ∀ m, slope g t (u m) ≤ 0 := fun m ↦ by
      rw [slope_def_field]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.2 (hu_gt m)).le
      have htri : ‖f (u m) - f 0‖ - ‖f t - f 0‖ ≤ ‖f (u m) - f t‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (f (u m) - f 0) (f t - f 0)
      dsimp only [g]; linarith [hft_le m]
    rw [Real.lowerRightDini_def]
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_iff.2 fun {U} hU ↦ ?_)
    obtain ⟨m, hm⟩ := (hu_tend.eventually hU).exists
    exact ⟨u m, hm, EReal.coe_nonpos.2 (hslope_le m)⟩
  have h10 := (Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc (0 : ℝ) 1)
    hg_cont (Set.countable_singleton 1) hg_dini)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  dsimp only [g] at h10; simp only [sub_self, norm_zero, mul_zero, mul_one] at h10; linarith

private lemma gram_matrix_posDef_of_linearIndependent_pcs {ι κ : Type*} [Fintype ι] [Finite κ]
    (v : κ → EuclideanSpace ℝ ι) (hv : LinearIndependent ℝ v) :
    (Matrix.of fun a b : κ ↦ ⟪v a, v b⟫_ℝ).PosDef := by
  classical
  cases nonempty_fintype κ
  let G : Matrix κ κ ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨by ext a b; simp [real_inner_comm], fun c hc ↦ ?_⟩
  have hsum_eq : star c ⬝ᵥ (G *ᵥ c) = ‖∑ a : κ, c a • v a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
      G, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [real_inner_comm (v b) (v a)]; ring
  rw [hsum_eq]
  exact sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦
    hc (funext ((Fintype.linearIndependent_iff.1 hv) c h0)))

private lemma linearIndependent_of_gram_det_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (v : κ → EuclideanSpace ℝ ι)
    (hdet : (Matrix.of fun a b : κ ↦ ⟪v a, v b⟫_ℝ).det ≠ 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let G : Matrix κ κ ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
  have hGc : G *ᵥ c = 0 := by
    ext i
    have h0 := congr_arg (fun z : EuclideanSpace ℝ ι ↦ ⟪v i, z⟫_ℝ) hc
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h0
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply]
    simpa [mul_comm] using h0
  have hdetU : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
  have hc0 := congr_arg (G⁻¹ *ᵥ ·) hGc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdetU, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hc0
  exact fun i ↦ congr_fun hc0 i

private lemma continuousAt_of_ball_lip_pcs {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x₀ : X} {r₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) {f : X → Y}
    (hf : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, dist (f x) (f y) ≤ L₀ * dist x y)
    {x : X} (hx : x ∈ Metric.ball x₀ r₀) : ContinuousAt f x := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hx)
  refine ⟨min δ (ε / (L₀ + 1)), lt_min hδ (div_pos hε (by linarith)), fun {y} hy ↦ ?_⟩
  have hyx : y ∈ Metric.ball x δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hle := hf y (hsub hyx) x hx
  have hylt : dist y x < ε / (L₀ + 1) := lt_of_lt_of_le hy (min_le_right _ _)
  have h1 : L₀ * dist y x ≤ L₀ * (ε / (L₀ + 1)) := mul_le_mul_of_nonneg_left hylt.le hL₀
  have h2 : L₀ * (ε / (L₀ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

private lemma convex_saddle_locally_lipschitz {X ι κIneq : Type*} [NormedAddCommGroup X]
    [Fintype ι] [Finite κIneq]
    (v : X → EuclideanSpace ℝ ι)
    (c : κIneq → EuclideanSpace ℝ ι → X → ℝ)
    (W : κIneq → EuclideanSpace ℝ ι → X → EuclideanSpace ℝ ι)
    {ξ₀ : EuclideanSpace ℝ ι} {x₀ : X} {ρ₀ r₀ L₀ : ℝ}
    (hc_conv : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ConvexOn ℝ Set.univ (fun ζ ↦ c k ζ x))
    (hc_grad : ∀ k ξ, ∀ x ∈ Metric.ball x₀ r₀, HasGradientAt (fun ζ ↦ c k ζ x) (W k ξ x) ξ)
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hL₀ : 0 ≤ L₀)
    (hvLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖v x - v y‖ ≤ L₀ * ‖x - y‖)
    (hcLip : ∀ k, ∀ ξ₁ ∈ Metric.ball ξ₀ ρ₀, ∀ ξ₂ ∈ Metric.ball ξ₀ ρ₀,
      ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
        |c k ξ₁ x - c k ξ₂ y| ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖))
    (hWLip : ∀ k, ∀ ξ₁ ∈ Metric.ball ξ₀ ρ₀, ∀ ξ₂ ∈ Metric.ball ξ₀ ρ₀,
      ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
        ‖W k ξ₁ x - W k ξ₂ y‖ ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖))
    (I : Finset κIneq) (hli₀ : LinearIndependent ℝ (fun j : I ↦ W j.1 ξ₀ x₀)) :
    ∃ ρI > 0, ρI ≤ ρ₀ ∧ ∃ rI > 0, rI ≤ r₀ ∧ ∃ LI ≥ 0,
      (∀ ξ ∈ Metric.ball ξ₀ ρI, ∀ x ∈ Metric.ball x₀ rI,
        LinearIndependent ℝ (fun j : I ↦ W j.1 ξ x)) ∧
      ∀ x ∈ Metric.ball x₀ rI, ∀ y ∈ Metric.ball x₀ rI,
        ∀ ξx ∈ Metric.ball ξ₀ ρI, ∀ ξy ∈ Metric.ball ξ₀ ρI,
          (∃ αx : I → ℝ, (∀ j, 0 ≤ αx j) ∧
            ξx - v x + ∑ j : I, αx j • W j.1 ξx x = 0 ∧ ∀ j : I, c j.1 ξx x = 0) →
          (∃ αy : I → ℝ, (∀ j, 0 ≤ αy j) ∧
            ξy - v y + ∑ j : I, αy j • W j.1 ξy y = 0 ∧ ∀ j : I, c j.1 ξy y = 0) →
          ‖ξx - ξy‖ ≤ LI * ‖x - y‖ := by
  classical
  let p₀ : EuclideanSpace ℝ ι × X := (ξ₀, x₀)
  let δ₀ : ℝ := min ρ₀ r₀
  have hδ₀ : 0 < δ₀ := lt_min hρ₀ hr₀
  have hball_prod : ∀ p ∈ Metric.ball p₀ δ₀,
      p.1 ∈ Metric.ball ξ₀ ρ₀ ∧ p.2 ∈ Metric.ball x₀ r₀ := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    exact ⟨lt_of_lt_of_le hp.1 (min_le_left _ _), lt_of_lt_of_le hp.2 (min_le_right _ _)⟩
  have hW_lip_prod : ∀ j : I, ∀ p ∈ Metric.ball p₀ δ₀, ∀ q ∈ Metric.ball p₀ δ₀,
      ‖W j.1 p.1 p.2 - W j.1 q.1 q.2‖ ≤ (2 * L₀) * dist p q := by
    intro j p hp q hq
    have hp' := hball_prod p hp
    have hq' := hball_prod q hq
    have h1 := hWLip j.1 p.1 hp'.1 q.1 hq'.1 p.2 hp'.2 q.2 hq'.2
    have hd1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_left _ _
    have hd2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_right _ _
    calc ‖W j.1 p.1 p.2 - W j.1 q.1 q.2‖
        ≤ L₀ * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := h1
      _ ≤ L₀ * (dist p q + dist p q) := mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hL₀
      _ = (2 * L₀) * dist p q := by ring
  have hW_cont : ∀ j : I, ContinuousAt (fun p : EuclideanSpace ℝ ι × X ↦ W j.1 p.1 p.2) p₀ :=
    fun j ↦ continuousAt_of_ball_lip_pcs (L₀ := 2 * L₀) (by positivity)
      (fun p hp q hq ↦ by rw [dist_eq_norm]; exact hW_lip_prod j p hp q hq)
      (Metric.mem_ball_self hδ₀)
  let MW : ℝ := (∑ j : I, ‖W j.1 ξ₀ x₀‖) + 2 * L₀ * δ₀ + 1
  have hMW_pos : 0 < MW := by
    have : 0 ≤ ∑ j : I, ‖W j.1 ξ₀ x₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : 0 ≤ 2 * L₀ * δ₀ := by positivity
    linarith
  have hW_bnd : ∀ p ∈ Metric.ball p₀ δ₀, ∀ j : I, ‖W j.1 p.1 p.2‖ ≤ MW := fun p hp j ↦ by
    have h1 := hW_lip_prod j p hp p₀ (Metric.mem_ball_self hδ₀)
    have h2 : ‖W j.1 p.1 p.2‖ ≤ ‖W j.1 ξ₀ x₀‖ + ‖W j.1 p.1 p.2 - W j.1 ξ₀ x₀‖ := by
      calc ‖W j.1 p.1 p.2‖ = ‖W j.1 ξ₀ x₀ + (W j.1 p.1 p.2 - W j.1 ξ₀ x₀)‖ := by
            congr 1; abel
        _ ≤ ‖W j.1 ξ₀ x₀‖ + ‖W j.1 p.1 p.2 - W j.1 ξ₀ x₀‖ := norm_add_le _ _
    have h3 : ‖W j.1 ξ₀ x₀‖ ≤ ∑ k : I, ‖W k.1 ξ₀ x₀‖ :=
      Finset.single_le_sum (f := fun k : I ↦ ‖W k.1 ξ₀ x₀‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)
    have hdp : dist p p₀ < δ₀ := Metric.mem_ball.1 hp
    have h4 : 2 * L₀ * dist p p₀ ≤ 2 * L₀ * δ₀ := mul_le_mul_of_nonneg_left hdp.le (by positivity)
    dsimp only [MW]; linarith
  let G : EuclideanSpace ℝ ι × X → Matrix I I ℝ := fun p ↦
    Matrix.of fun a b ↦ ⟪W a.1 p.1 p.2, W b.1 p.1 p.2⟫_ℝ
  have hG_det₀ : (G p₀).det ≠ 0 := isUnit_iff_ne_zero.1
    ((G p₀).isUnit_iff_isUnit_det.1
      (gram_matrix_posDef_of_linearIndependent_pcs (fun j : I ↦ W j.1 ξ₀ x₀) hli₀).isUnit)
  have hG_cont : ContinuousAt G p₀ :=
    continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun b ↦ (hW_cont a).inner (hW_cont b)
  let LG : ℝ := 4 * MW * L₀
  have hLG_nn : 0 ≤ LG := by positivity
  have hG_lip : ∀ p ∈ Metric.ball p₀ δ₀, ∀ q ∈ Metric.ball p₀ δ₀,
      ∀ a b : I, |G p a b - G q a b| ≤ LG * dist p q := fun p hp q hq a b ↦ by
    have hsplit : G p a b - G q a b =
        ⟪W a.1 p.1 p.2 - W a.1 q.1 q.2, W b.1 p.1 p.2⟫_ℝ +
        ⟪W a.1 q.1 q.2, W b.1 p.1 p.2 - W b.1 q.1 q.2⟫_ℝ := by
      simp only [G, Matrix.of_apply, inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have h1 := (abs_real_inner_le_norm (W a.1 p.1 p.2 - W a.1 q.1 q.2) (W b.1 p.1 p.2)).trans
      (mul_le_mul (hW_lip_prod a p hp q hq) (hW_bnd p hp b) (norm_nonneg _) (by positivity))
    have h2 := (abs_real_inner_le_norm (W a.1 q.1 q.2) (W b.1 p.1 p.2 - W b.1 q.1 q.2)).trans
      (mul_le_mul (hW_bnd q hq a) (hW_lip_prod b p hp q hq) (norm_nonneg _) hMW_pos.le)
    calc |⟪W a.1 p.1 p.2 - W a.1 q.1 q.2, W b.1 p.1 p.2⟫_ℝ +
            ⟪W a.1 q.1 q.2, W b.1 p.1 p.2 - W b.1 q.1 q.2⟫_ℝ|
        ≤ |⟪W a.1 p.1 p.2 - W a.1 q.1 q.2, W b.1 p.1 p.2⟫_ℝ| +
            |⟪W a.1 q.1 q.2, W b.1 p.1 p.2 - W b.1 q.1 q.2⟫_ℝ| := abs_add_le _ _
      _ ≤ 2 * L₀ * dist p q * MW + MW * (2 * L₀ * dist p q) := add_le_add h1 h2
      _ = LG * dist p q := by dsimp only [LG]; ring
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, C_inv, hC_inv_nn, hG_inv_bnd, hG_inv_lip⟩ :=
    matrix_inv_locally_bounded_and_lipschitz_pcs hG_det₀ hG_cont hδ₀ hLG_nn hG_lip
  let LG_inv : ℝ := (Fintype.card I : ℝ) ^ 2 * C_inv ^ 2 * LG
  have hLG_inv_nn : 0 ≤ LG_inv := by positivity
  let Mv : ℝ := δ₁ + ‖ξ₀ - v x₀‖ + L₀ * δ₁ + 1
  have hMv_nn : 0 ≤ Mv := by positivity
  let Mα : ℝ := (Fintype.card I : ℝ) * C_inv * MW * Mv
  have hMα_nn : 0 ≤ Mα := by positivity
  let Lrhs : ℝ := 2 * MW * (1 + L₀) + 2 * Mv * L₀
  have hLrhs_nn : 0 ≤ Lrhs := by positivity
  let Cα : ℝ := (Fintype.card I : ℝ) * (LG_inv * MW * Mv + C_inv * Lrhs)
  have hCα_nn : 0 ≤ Cα := by positivity
  let cardI : ℝ := Fintype.card I
  let A_const : ℝ := L₀ + cardI * (Mα * L₀ + Cα * L₀)
  let B_const : ℝ := cardI * (Cα * L₀)
  have hA_nn : 0 ≤ A_const := by positivity
  have hB_nn : 0 ≤ B_const := by positivity
  let LI : ℝ := A_const + B_const + 1
  have hLI_nn : 0 ≤ LI := by positivity
  refine ⟨δ₁, hδ₁_pos, hδ₁_le.trans (min_le_left _ _),
    δ₁, hδ₁_pos, hδ₁_le.trans (min_le_right _ _), LI, hLI_nn, ?_, ?_⟩
  · intro ξ hξ x hx
    have hp : (ξ, x) ∈ Metric.ball p₀ δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.1 hξ, Metric.mem_ball.1 hx⟩
    exact linearIndependent_of_gram_det_ne_zero _ (hG_inv_bnd (ξ, x) hp).1
  · intro x hx y hy ξx hξx ξy hξy ⟨αx, hαx_nn, hst_x, hact_x⟩ ⟨αy, hαy_nn, hst_y, hact_y⟩
    let px : EuclideanSpace ℝ ι × X := (ξx, x)
    let py : EuclideanSpace ℝ ι × X := (ξy, y)
    have hpx₁ : px ∈ Metric.ball p₀ δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.1 hξx, Metric.mem_ball.1 hx⟩
    have hpy₁ : py ∈ Metric.ball p₀ δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.1 hξy, Metric.mem_ball.1 hy⟩
    have hpx₀ : px ∈ Metric.ball p₀ δ₀ := Metric.ball_subset_ball hδ₁_le hpx₁
    have hpy₀ : py ∈ Metric.ball p₀ δ₀ := Metric.ball_subset_ball hδ₁_le hpy₁
    have hx₀ : x ∈ Metric.ball x₀ r₀ := (hball_prod px hpx₀).2
    have hy₀ : y ∈ Metric.ball x₀ r₀ := (hball_prod py hpy₀).2
    have hξx₀ : ξx ∈ Metric.ball ξ₀ ρ₀ := (hball_prod px hpx₀).1
    have hξy₀ : ξy ∈ Metric.ball ξ₀ ρ₀ := (hball_prod py hpy₀).1
    have hsolve : ∀ (p : EuclideanSpace ℝ ι × X) (α : I → ℝ),
        p ∈ Metric.ball p₀ δ₁ →
        p.1 - v p.2 + ∑ j : I, α j • W j.1 p.1 p.2 = 0 →
        α = (G p)⁻¹ *ᵥ (fun i : I ↦ -⟪W i.1 p.1 p.2, p.1 - v p.2⟫_ℝ) := by
      intro p α hp hst
      have hGα : G p *ᵥ α = fun i : I ↦ -⟪W i.1 p.1 p.2, p.1 - v p.2⟫_ℝ := by
        ext i
        have h0 := congr_arg (fun z : EuclideanSpace ℝ ι ↦ ⟪W i.1 p.1 p.2, z⟫_ℝ) hst
        simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_zero_right] at h0
        simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply]
        have hsum : ∑ b : I, ⟪W i.1 p.1 p.2, W b.1 p.1 p.2⟫_ℝ * α b =
            ∑ b : I, α b * ⟪W i.1 p.1 p.2, W b.1 p.1 p.2⟫_ℝ :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
      have hdetU : IsUnit (G p).det := isUnit_iff_ne_zero.2 (hG_inv_bnd p hp).1
      have h1 := congr_arg ((G p)⁻¹ *ᵥ ·) hGα
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (G p) hdetU, Matrix.one_mulVec] at h1
    have hαx_eq := hsolve px αx hpx₁ hst_x
    have hαy_eq := hsolve py αy hpy₁ hst_y
    have hres_bnd : ∀ p ∈ Metric.ball p₀ δ₁, ‖p.1 - v p.2‖ ≤ Mv := by
      intro p hp
      have hp' := hball_prod p (Metric.ball_subset_ball hδ₁_le hp)
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      have h1 : ‖p.1 - ξ₀‖ < δ₁ := by simpa [dist_eq_norm] using hp.1
      have h2 : ‖p.2 - x₀‖ < δ₁ := by simpa [dist_eq_norm] using hp.2
      have h3 : ‖v x₀ - v p.2‖ ≤ L₀ * ‖x₀ - p.2‖ := hvLip x₀ (Metric.mem_ball_self hr₀) p.2 hp'.2
      have h4 : ‖x₀ - p.2‖ = ‖p.2 - x₀‖ := norm_sub_rev x₀ p.2
      rw [h4] at h3
      have h5 : ‖p.1 - v p.2‖ ≤ ‖p.1 - ξ₀‖ + ‖ξ₀ - v x₀‖ + ‖v x₀ - v p.2‖ := by
        calc ‖p.1 - v p.2‖ = ‖(p.1 - ξ₀) + ((ξ₀ - v x₀) + (v x₀ - v p.2))‖ := by
              congr 1; abel
          _ ≤ ‖p.1 - ξ₀‖ + ‖(ξ₀ - v x₀) + (v x₀ - v p.2)‖ := norm_add_le _ _
          _ ≤ ‖p.1 - ξ₀‖ + (‖ξ₀ - v x₀‖ + ‖v x₀ - v p.2‖) := by
              gcongr; exact norm_add_le _ _
          _ = ‖p.1 - ξ₀‖ + ‖ξ₀ - v x₀‖ + ‖v x₀ - v p.2‖ := by ring
      have h6 : L₀ * ‖p.2 - x₀‖ ≤ L₀ * δ₁ := mul_le_mul_of_nonneg_left h2.le hL₀
      dsimp only [Mv]; linarith
    let rx : I → ℝ := fun i ↦ -⟪W i.1 px.1 px.2, px.1 - v px.2⟫_ℝ
    let ry : I → ℝ := fun i ↦ -⟪W i.1 py.1 py.2, py.1 - v py.2⟫_ℝ
    have hry_bnd : ∀ i : I, |ry i| ≤ MW * Mv := fun i ↦ by
      dsimp only [ry]; rw [abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hW_bnd py hpy₀ i) (hres_bnd py hpy₁)
        (norm_nonneg _) hMW_pos.le)
    have hαy_bnd : ∀ j : I, |αy j| ≤ Mα := fun j ↦ by
      rw [hαy_eq]; simp only [Matrix.mulVec, dotProduct]
      calc |∑ i : I, (G py)⁻¹ j i * ry i|
          ≤ ∑ i : I, |(G py)⁻¹ j i * ry i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I, (C_inv * (MW * Mv)) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul ((hG_inv_bnd py hpy₁).2 j i) (hry_bnd i) (abs_nonneg _) hC_inv_nn
        _ = Mα := by simp [Finset.sum_const, Mα]; ring
    have hrhs_lip : ∀ i : I, |rx i - ry i| ≤ Lrhs * (‖ξx - ξy‖ + ‖x - y‖) := fun i ↦ by
      have hsub : rx i - ry i =
          -⟪W i.1 px.1 px.2 - W i.1 py.1 py.2, px.1 - v px.2⟫_ℝ -
          ⟪W i.1 py.1 py.2, (px.1 - py.1) - (v px.2 - v py.2)⟫_ℝ := by
        dsimp only [rx, ry]
        simp only [inner_sub_left, inner_sub_right]; ring
      have hdpxy : dist px py ≤ ‖ξx - ξy‖ + ‖x - y‖ := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      have hWxy : ‖W i.1 px.1 px.2 - W i.1 py.1 py.2‖ ≤ 2 * L₀ * (‖ξx - ξy‖ + ‖x - y‖) :=
        (hW_lip_prod i px hpx₀ py hpy₀).trans
          (mul_le_mul_of_nonneg_left hdpxy (by positivity))
      have h1 : |⟪W i.1 px.1 px.2 - W i.1 py.1 py.2, px.1 - v px.2⟫_ℝ| ≤
          (2 * Mv * L₀) * (‖ξx - ξy‖ + ‖x - y‖) := by
        calc |⟪W i.1 px.1 px.2 - W i.1 py.1 py.2, px.1 - v px.2⟫_ℝ|
            ≤ ‖W i.1 px.1 px.2 - W i.1 py.1 py.2‖ * ‖px.1 - v px.2‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (2 * L₀ * (‖ξx - ξy‖ + ‖x - y‖)) * Mv :=
              mul_le_mul hWxy (hres_bnd px hpx₁) (norm_nonneg _) (by positivity)
          _ = (2 * Mv * L₀) * (‖ξx - ξy‖ + ‖x - y‖) := by ring
      have hres_diff : ‖(px.1 - py.1) - (v px.2 - v py.2)‖ ≤ (1 + L₀) * (‖ξx - ξy‖ + ‖x - y‖) := by
        have hvxy : ‖v x - v y‖ ≤ L₀ * ‖x - y‖ := hvLip x hx₀ y hy₀
        calc ‖(px.1 - py.1) - (v px.2 - v py.2)‖
            ≤ ‖ξx - ξy‖ + ‖v x - v y‖ := norm_sub_le _ _
          _ ≤ ‖ξx - ξy‖ + L₀ * ‖x - y‖ := add_le_add le_rfl hvxy
          _ ≤ (1 + L₀) * (‖ξx - ξy‖ + ‖x - y‖) := by
              nlinarith [norm_nonneg (ξx - ξy), norm_nonneg (x - y)]
      have h2 : |⟪W i.1 py.1 py.2, (px.1 - py.1) - (v px.2 - v py.2)⟫_ℝ| ≤
          (MW * (1 + L₀)) * (‖ξx - ξy‖ + ‖x - y‖) := by
        calc |⟪W i.1 py.1 py.2, (px.1 - py.1) - (v px.2 - v py.2)⟫_ℝ|
            ≤ ‖W i.1 py.1 py.2‖ * ‖(px.1 - py.1) - (v px.2 - v py.2)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ MW * ((1 + L₀) * (‖ξx - ξy‖ + ‖x - y‖)) :=
              mul_le_mul (hW_bnd py hpy₀ i) hres_diff (norm_nonneg _) hMW_pos.le
          _ = (MW * (1 + L₀)) * (‖ξx - ξy‖ + ‖x - y‖) := by ring
      have htri : |rx i - ry i| ≤
          |⟪W i.1 px.1 px.2 - W i.1 py.1 py.2, px.1 - v px.2⟫_ℝ| +
          |⟪W i.1 py.1 py.2, (px.1 - py.1) - (v px.2 - v py.2)⟫_ℝ| := by
        rw [hsub]
        exact (abs_sub _ _).trans_eq (by rw [abs_neg])
      have hsum : (2 * Mv * L₀) * (‖ξx - ξy‖ + ‖x - y‖) +
            (MW * (1 + L₀)) * (‖ξx - ξy‖ + ‖x - y‖) ≤
          Lrhs * (‖ξx - ξy‖ + ‖x - y‖) := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        have h_nn : 0 ≤ MW * (1 + L₀) := mul_nonneg hMW_pos.le (add_nonneg zero_le_one hL₀)
        dsimp only [Lrhs]; linarith only [h_nn]
      exact htri.trans ((add_le_add h1 h2).trans hsum)
    have hα_lip : ∀ j : I, |αx j - αy j| ≤ Cα * (‖ξx - ξy‖ + ‖x - y‖) := fun j ↦ by
      rw [hαx_eq, hαy_eq]; simp only [Matrix.mulVec, dotProduct]
      have hdiff : (∑ i : I, (G px)⁻¹ j i * rx i) - (∑ i : I, (G py)⁻¹ j i * ry i) =
          ∑ i : I, (((G px)⁻¹ j i - (G py)⁻¹ j i) * ry i + (G px)⁻¹ j i * (rx i - ry i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiff]
      have hdpxy : dist px py ≤ ‖ξx - ξy‖ + ‖x - y‖ := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      calc |∑ i : I, (((G px)⁻¹ j i - (G py)⁻¹ j i) * ry i + (G px)⁻¹ j i * (rx i - ry i))|
          ≤ ∑ i : I, |((G px)⁻¹ j i - (G py)⁻¹ j i) * ry i + (G px)⁻¹ j i * (rx i - ry i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I, ((LG_inv * MW * Mv + C_inv * Lrhs) * (‖ξx - ξy‖ + ‖x - y‖)) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hinv1 := (hG_inv_lip px hpx₁ py hpy₁ j i).trans
                (mul_le_mul_of_nonneg_left hdpxy hLG_inv_nn)
              have ht1 : |((G px)⁻¹ j i - (G py)⁻¹ j i) * ry i| ≤
                  (LG_inv * MW * Mv) * (‖ξx - ξy‖ + ‖x - y‖) := by
                rw [abs_mul]
                calc |(G px)⁻¹ j i - (G py)⁻¹ j i| * |ry i|
                    ≤ (LG_inv * (‖ξx - ξy‖ + ‖x - y‖)) * (MW * Mv) :=
                      mul_le_mul hinv1 (hry_bnd i) (abs_nonneg _)
                        (mul_nonneg hLG_inv_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
                  _ = (LG_inv * MW * Mv) * (‖ξx - ξy‖ + ‖x - y‖) := by ring
              have ht2 : |(G px)⁻¹ j i * (rx i - ry i)| ≤
                  (C_inv * Lrhs) * (‖ξx - ξy‖ + ‖x - y‖) := by
                rw [abs_mul]
                calc |(G px)⁻¹ j i| * |rx i - ry i|
                    ≤ C_inv * (Lrhs * (‖ξx - ξy‖ + ‖x - y‖)) :=
                      mul_le_mul ((hG_inv_bnd px hpx₁).2 j i) (hrhs_lip i)
                        (abs_nonneg _) hC_inv_nn
                  _ = (C_inv * Lrhs) * (‖ξx - ξy‖ + ‖x - y‖) := by ring
              exact (abs_add_le _ _).trans (by
                calc |((G px)⁻¹ j i - (G py)⁻¹ j i) * ry i| + |(G px)⁻¹ j i * (rx i - ry i)|
                    ≤ (LG_inv * MW * Mv) * (‖ξx - ξy‖ + ‖x - y‖) +
                        (C_inv * Lrhs) * (‖ξx - ξy‖ + ‖x - y‖) := add_le_add ht1 ht2
                  _ = (LG_inv * MW * Mv + C_inv * Lrhs) * (‖ξx - ξy‖ + ‖x - y‖) := by ring)
        _ = Cα * (‖ξx - ξy‖ + ‖x - y‖) := by
            simp [Finset.sum_const, Cα]; ring
    have hdiff_stat : (ξx - ξy) - (v x - v y) =
        ∑ j : I, (-(αx j • W j.1 ξx x) + αy j • W j.1 ξy y) := by
      calc (ξx - ξy) - (v x - v y)
          = (ξx - v x) - (ξy - v y) := by abel
        _ = -(∑ j : I, αx j • W j.1 ξx x) - -(∑ j : I, αy j • W j.1 ξy y) := by
            have h1 : ξx - v x = -∑ j : I, αx j • W j.1 ξx x := eq_neg_of_add_eq_zero_left hst_x
            have h2 : ξy - v y = -∑ j : I, αy j • W j.1 ξy y := eq_neg_of_add_eq_zero_left hst_y
            rw [h1, h2]
        _ = ∑ j : I, (-(αx j • W j.1 ξx x) + αy j • W j.1 ξy y) := by
            rw [neg_sub_neg, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by abel
    have hnorm_sq : ‖ξx - ξy‖ ^ 2 = ⟪v x - v y, ξx - ξy⟫_ℝ +
        ∑ j : I, (-αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ + αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪(ξx - ξy) - (v x - v y), ξx - ξy⟫_ℝ =
          ⟪ξx - ξy, ξx - ξy⟫_ℝ - ⟪v x - v y, ξx - ξy⟫_ℝ :=
        inner_sub_left _ _ _
      have h2 := congr_arg (fun z : EuclideanSpace ℝ ι ↦ ⟪z, ξx - ξy⟫_ℝ) hdiff_stat
      rw [h1, sum_inner] at h2
      have hsum_eq : ∑ j : I, ⟪-(αx j • W j.1 ξx x) + αy j • W j.1 ξy y, ξx - ξy⟫_ℝ =
          ∑ j : I, (-αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ + αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ) := by
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left]; ring
      linarith
    have hterm_le : ∀ j : I,
        -αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ + αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ ≤
          (Mα * L₀ + Cα * L₀) * ‖ξx - ξy‖ * ‖x - y‖ + (Cα * L₀) * ‖x - y‖ ^ 2 := by
      intro j
      have hsub_x : ⟪W j.1 ξx x, ξy - ξx⟫_ℝ ≤ c j.1 ξy x - c j.1 ξx x :=
        _root_.Optimization.hasGradientAt_inner_sub_le_of_convexOn (hc_conv j.1 x hx₀)
          (Set.mem_univ ξx) (Set.mem_univ ξy) (hc_grad j.1 ξx x hx₀)
      have hsub_y : ⟪W j.1 ξy y, ξx - ξy⟫_ℝ ≤ c j.1 ξx y - c j.1 ξy y :=
        _root_.Optimization.hasGradientAt_inner_sub_le_of_convexOn (hc_conv j.1 y hy₀)
          (Set.mem_univ ξy) (Set.mem_univ ξx) (hc_grad j.1 ξy y hy₀)
      have hx_in : -⟪W j.1 ξx x, ξx - ξy⟫_ℝ ≤ c j.1 ξy x - c j.1 ξy y := by
        have hrew : ⟪W j.1 ξx x, ξy - ξx⟫_ℝ = -⟪W j.1 ξx x, ξx - ξy⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        rw [hact_x j] at hsub_x; rw [hact_y j]; linarith
      have hy_in : ⟪W j.1 ξy y, ξx - ξy⟫_ℝ ≤ c j.1 ξx y - c j.1 ξx x := by
        rw [hact_y j] at hsub_y; rw [hact_x j]; exact hsub_y
      have h1 : -αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ + αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ ≤
          αy j * ((c j.1 ξy x - c j.1 ξy y) - (c j.1 ξx x - c j.1 ξx y)) +
            (αx j - αy j) * (c j.1 ξy x - c j.1 ξy y) := by
        have ha : -αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ ≤ αx j * (c j.1 ξy x - c j.1 ξy y) := by
          simpa [neg_mul] using mul_le_mul_of_nonneg_left hx_in (hαx_nn j)
        have hb : αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ ≤ αy j * (c j.1 ξx y - c j.1 ξx x) :=
          mul_le_mul_of_nonneg_left hy_in (hαy_nn j)
        linarith
      let φ : EuclideanSpace ℝ ι → ℝ := fun ζ ↦ c j.1 ζ x - c j.1 ζ y
      have hφ_deriv : ∀ ζ ∈ Metric.ball ξ₀ ρ₀,
          HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (W j.1 ζ x - W j.1 ζ y)) ζ := fun ζ _ ↦ by
        have hfx := (hc_grad j.1 ζ x hx₀).hasFDerivAt
        have hfy := (hc_grad j.1 ζ y hy₀).hasFDerivAt
        have hsub_der : HasFDerivAt ((fun ζ ↦ c j.1 ζ x) - fun ζ ↦ c j.1 ζ y)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (W j.1 ζ x - W j.1 ζ y)) ζ := by
          rw [map_sub]; exact hfx.sub hfy
        exact hsub_der
      have hφ_norm : ∀ ζ ∈ Metric.ball ξ₀ ρ₀,
          ‖InnerProductSpace.toDual ℝ _ (W j.1 ζ x - W j.1 ζ y)‖ ≤ L₀ * ‖x - y‖ := fun ζ hζ ↦ by
        rw [(InnerProductSpace.toDual ℝ _).norm_map]
        have hWdiff := hWLip j.1 ζ hζ ζ hζ x hx₀ y hy₀
        simpa [sub_self, norm_zero, zero_add] using hWdiff
      have hφ_mvt : |φ ξy - φ ξx| ≤ (L₀ * ‖x - y‖) * ‖ξx - ξy‖ := by
        have hle := (convex_ball ξ₀ ρ₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun ζ hζ ↦ (hφ_deriv ζ hζ).hasFDerivWithinAt) hφ_norm hξx₀ hξy₀
        simpa [Real.norm_eq_abs, norm_sub_rev ξy ξx] using hle
      have hc_diff : |c j.1 ξy x - c j.1 ξy y| ≤ L₀ * ‖x - y‖ := by
        simpa [sub_self, norm_zero, zero_add] using hcLip j.1 ξy hξy₀ ξy hξy₀ x hx₀ y hy₀
      have ht1 : αy j * ((c j.1 ξy x - c j.1 ξy y) - (c j.1 ξx x - c j.1 ξx y)) ≤
          (Mα * L₀) * ‖ξx - ξy‖ * ‖x - y‖ := by
        have hle1 : αy j * (φ ξy - φ ξx) ≤ |αy j| * |φ ξy - φ ξx| :=
          (le_abs_self _).trans (by rw [abs_mul])
        have hle2 : |αy j| * |φ ξy - φ ξx| ≤ Mα * ((L₀ * ‖x - y‖) * ‖ξx - ξy‖) :=
          mul_le_mul (hαy_bnd j) hφ_mvt (abs_nonneg _) hMα_nn
        have hrew : φ ξy - φ ξx = (c j.1 ξy x - c j.1 ξy y) - (c j.1 ξx x - c j.1 ξx y) := rfl
        rw [← hrew]; linarith
      have ht2 : (αx j - αy j) * (c j.1 ξy x - c j.1 ξy y) ≤
          (Cα * L₀) * ‖ξx - ξy‖ * ‖x - y‖ + (Cα * L₀) * ‖x - y‖ ^ 2 := by
        have hle1 : (αx j - αy j) * (c j.1 ξy x - c j.1 ξy y) ≤
            |αx j - αy j| * |c j.1 ξy x - c j.1 ξy y| :=
          (le_abs_self _).trans (by rw [abs_mul])
        have hle2 : |αx j - αy j| * |c j.1 ξy x - c j.1 ξy y| ≤
            (Cα * (‖ξx - ξy‖ + ‖x - y‖)) * (L₀ * ‖x - y‖) :=
          mul_le_mul (hα_lip j) hc_diff (abs_nonneg _)
            (mul_nonneg hCα_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        linarith
      linarith
    have hv_term : ⟪v x - v y, ξx - ξy⟫_ℝ ≤ L₀ * ‖ξx - ξy‖ * ‖x - y‖ := by
      have h1 : ⟪v x - v y, ξx - ξy⟫_ℝ ≤ ‖v x - v y‖ * ‖ξx - ξy‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 : ‖v x - v y‖ * ‖ξx - ξy‖ ≤ (L₀ * ‖x - y‖) * ‖ξx - ξy‖ :=
        mul_le_mul_of_nonneg_right (hvLip x hx₀ y hy₀) (norm_nonneg _)
      linarith
    have hsum_le : ∑ j : I, (-αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ + αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ) ≤
        cardI * ((Mα * L₀ + Cα * L₀) * ‖ξx - ξy‖ * ‖x - y‖ + (Cα * L₀) * ‖x - y‖ ^ 2) := by
      calc ∑ j : I, (-αx j * ⟪W j.1 ξx x, ξx - ξy⟫_ℝ + αy j * ⟪W j.1 ξy y, ξx - ξy⟫_ℝ)
          ≤ ∑ _j : I, ((Mα * L₀ + Cα * L₀) * ‖ξx - ξy‖ * ‖x - y‖ + (Cα * L₀) * ‖x - y‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardI]
    have hquad : ‖ξx - ξy‖ ^ 2 ≤ A_const * ‖ξx - ξy‖ * ‖x - y‖ + B_const * ‖x - y‖ ^ 2 := by
      dsimp only [A_const, B_const]; linarith
    exact quad_bound_pcs hA_nn hB_nn (norm_nonneg _) hquad

/-- **Janin–Liu Local Lipschitz Stability of Parametric Euclidean Projections onto Moving Convex
Sets under MFCQ and Constant Rank**:
For a real normed parameter space `X`, `E = EuclideanSpace ℝ ι` (`[Fintype ι]`), target
`v : X → E`, and finite family of convex differentiable inequality constraints
`c : κIneq → E → X → ℝ` with gradients `W : κIneq → E → X → E`, if:
- `c k · x` is convex on `Set.univ` with gradient `W k ξ x` at `ξ` for all `x ∈ Metric.ball x₀ r₀`,
- `v` is Lipschitz on `Metric.ball x₀ r₀`,
- `c k` and `W k` are Lipschitz on `Metric.ball ξ₀ ρ₀ ×ˢ Metric.ball x₀ r₀` (and `c k` is
  jointly continuous on `Set.univ ×ˢ Metric.ball x₀ r₀`),
- MFCQ and CRCQ hold at `(ξ₀, x₀)` where `ξ₀` is the projection of `v x₀` onto `K x₀`,
then there exist `r > 0`, `L ≥ 0`, and `P : X → E` such that `P x₀ = ξ₀`, `P x` is the metric
projection of `v x` onto `K x` for all `x ∈ Metric.ball x₀ r`, and `P` is `L`-Lipschitz on
`Metric.ball x₀ r`. -/
theorem exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank
    {X ι κIneq : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [Finite κIneq]
    (v : X → EuclideanSpace ℝ ι)
    (c : κIneq → EuclideanSpace ℝ ι → X → ℝ)
    (W : κIneq → EuclideanSpace ℝ ι → X → EuclideanSpace ℝ ι)
    {x₀ : X} {ξ₀ : EuclideanSpace ℝ ι} {ρ₀ r₀ L₀ : ℝ}
    (hc_conv : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ConvexOn ℝ Set.univ (fun ζ ↦ c k ζ x))
    (hc_grad : ∀ k ξ, ∀ x ∈ Metric.ball x₀ r₀, HasGradientAt (fun ζ ↦ c k ζ x) (W k ξ x) ξ)
    (hc_cont_on : ∀ k, ContinuousOn (fun p : EuclideanSpace ℝ ι × X ↦ c k p.1 p.2)
      (Set.univ ×ˢ Metric.ball x₀ r₀))
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hL₀ : 0 ≤ L₀)
    (hvLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖v x - v y‖ ≤ L₀ * ‖x - y‖)
    (hcLip : ∀ k, ∀ ξ₁ ∈ Metric.ball ξ₀ ρ₀, ∀ ξ₂ ∈ Metric.ball ξ₀ ρ₀,
      ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
        |c k ξ₁ x - c k ξ₂ y| ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖))
    (hWLip : ∀ k, ∀ ξ₁ ∈ Metric.ball ξ₀ ρ₀, ∀ ξ₂ ∈ Metric.ball ξ₀ ρ₀,
      ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
        ‖W k ξ₁ x - W k ξ₂ y‖ ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖))
    (hξ₀_feas : ∀ k, c k ξ₀ x₀ ≤ 0)
    (hξ₀_proj : ∀ ξ : EuclideanSpace ℝ ι, (∀ k, c k ξ x₀ ≤ 0) → ⟪v x₀ - ξ₀, ξ - ξ₀⟫_ℝ ≤ 0)
    (hSlater : ∃ dir : EuclideanSpace ℝ ι, ∀ k, c k ξ₀ x₀ = 0 → ⟪W k ξ₀ x₀, dir⟫_ℝ < 0)
    (hCRCQ : ∀ I : Finset κIneq, (∀ k ∈ I, c k ξ₀ x₀ = 0) →
      ∀ᶠ p : EuclideanSpace ℝ ι × X in 𝓝 (ξ₀, x₀),
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 p.1 p.2)) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 ξ₀ x₀))) :
    ∃ r > 0, ∃ L ≥ 0, ∃ P : X → EuclideanSpace ℝ ι,
      P x₀ = ξ₀ ∧
      (∀ x ∈ Metric.ball x₀ r,
        (∀ k, c k (P x) x ≤ 0) ∧
        (∀ ξ, (∀ k, c k ξ x ≤ 0) → ⟪v x - P x, ξ - P x⟫_ℝ ≤ 0)) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, ‖P x - P y‖ ≤ L * ‖x - y‖) := by
  classical
  cases nonempty_fintype κIneq
  let K : X → Set (EuclideanSpace ℝ ι) := fun x ↦ {ξ | ∀ k, c k ξ x ≤ 0}
  have hK_closed : ∀ x ∈ Metric.ball x₀ r₀, IsClosed (K x) := fun x hx ↦ by
    have heq : K x = ⋂ k : κIneq, {ξ : EuclideanSpace ℝ ι | c k ξ x ≤ 0} := by ext ξ; simp [K]
    rw [heq]; refine isClosed_iInter fun k ↦ ?_
    have hcont_k : Continuous (fun ξ ↦ c k ξ x) :=
      (hc_cont_on k).comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hx⟩
    exact isClosed_le hcont_k continuous_const
  have hK_conv : ∀ x ∈ Metric.ball x₀ r₀, Convex ℝ (K x) :=
    fun x hx ξ₁ h₁ ξ₂ h₂ a₁ a₂ ha₁ ha₂ hab k ↦ by
      calc c k (a₁ • ξ₁ + a₂ • ξ₂) x
          ≤ a₁ * c k ξ₁ x + a₂ * c k ξ₂ x :=
            (hc_conv k x hx).2 (Set.mem_univ ξ₁) (Set.mem_univ ξ₂) ha₁ ha₂ hab
        _ ≤ a₁ * 0 + a₂ * 0 :=
            add_le_add (mul_le_mul_of_nonneg_left (h₁ k) ha₁)
              (mul_le_mul_of_nonneg_left (h₂ k) ha₂)
        _ = 0 := by ring
  have hc_cont_prod : ∀ k, ∀ p : EuclideanSpace ℝ ι × X, p.2 ∈ Metric.ball x₀ r₀ →
      ContinuousAt (fun q : EuclideanSpace ℝ ι × X ↦ c k q.1 q.2) p := fun k p hp ↦
    (hc_cont_on k).continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, hp⟩)
  have hv_cont : ContinuousAt v x₀ := continuousAt_of_ball_lip_pcs hL₀
    (fun x hx y hy ↦ by simpa only [dist_eq_norm] using hvLip x hx y hy)
    (Metric.mem_ball_self hr₀)
  obtain ⟨dir, hdir⟩ := hSlater
  have hex_t_slater : ∀ ε > 0, ∃ t : ℝ, 0 < t ∧ ‖t • dir‖ < ε ∧
      ∀ k, c k (ξ₀ + t • dir) x₀ < 0 := fun ε hε ↦ by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t • dir‖ < ε := nhdsWithin_le_nhds <|
      ((continuous_norm.comp (continuous_id.smul continuous_const)).tendsto 0).eventually
        (Iio_mem_nhds (by simpa using hε))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ k : κIneq, c k (ξ₀ + t • dir) x₀ < 0 :=
      Filter.eventually_all.2 fun k ↦ by
        by_cases hk : c k ξ₀ x₀ = 0
        · have hderiv : HasDerivAt (fun t : ℝ ↦ c k (ξ₀ + t • dir) x₀)
              ⟪W k ξ₀ x₀, dir⟫_ℝ 0 := by
            have hline : HasFDerivAt (fun t : ℝ ↦ ξ₀ + t • dir)
                (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dir) 0 :=
              ((hasFDerivAt_id (0 : ℝ)).smul_const dir).const_add ξ₀
            have hgrad0 : HasFDerivAt (fun ζ ↦ c k ζ x₀)
                (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (W k ξ₀ x₀))
                (ξ₀ + (0 : ℝ) • dir) := by
              simpa only [zero_smul, add_zero] using
                (hc_grad k ξ₀ x₀ (Metric.mem_ball_self hr₀)).hasFDerivAt
            have hcomp := (hgrad0.comp (0 : ℝ) hline).hasDerivAt
            simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
              InnerProductSpace.toDual_apply_apply] using hcomp
          have hslope : Tendsto (fun t : ℝ ↦ (c k (ξ₀ + t • dir) x₀ - c k ξ₀ x₀) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 ⟪W k ξ₀ x₀, dir⟫_ℝ) := by
            have h' := hderiv.tendsto_slope_zero.mono_left
              (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) (t := ({(0 : ℝ)} : Set ℝ)ᶜ)
                fun _ ht ↦ ne_of_gt ht)
            simpa [slope_def_field, div_eq_inv_mul, zero_smul, add_zero] using h'
          filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
            hslope.eventually (Iio_mem_nhds (hdir k hk))] with t ht_pos hlt
          have hsub_neg : c k (ξ₀ + t • dir) x₀ - c k ξ₀ x₀ < 0 :=
            (div_neg_iff.mp hlt).elim (fun h ↦ absurd ht_pos (not_lt.2 h.2.le)) (fun h ↦ h.1)
          linarith
        · have hline0 : ContinuousAt (fun t : ℝ ↦ (ξ₀ + t • dir, x₀)) 0 :=
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk
              continuousAt_const
          have hc0 : ContinuousAt (fun q : EuclideanSpace ℝ ι × X ↦ c k q.1 q.2)
              (ξ₀ + (0 : ℝ) • dir, x₀) := by
            simpa only [zero_smul, add_zero] using
              hc_cont_prod k (ξ₀, x₀) (Metric.mem_ball_self hr₀)
          have hc : ContinuousAt (fun t : ℝ ↦ c k (ξ₀ + t • dir) x₀) 0 :=
            hc0.tendsto.comp hline0.tendsto
          exact nhdsWithin_le_nhds (hc.eventually
            (Iio_mem_nhds (by simpa using lt_of_le_of_ne (hξ₀_feas k) hk)))
    exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) (h1.and h2)).exists
  have hev_z_mem : ∀ t : ℝ, (∀ k, c k (ξ₀ + t • dir) x₀ < 0) →
      ∀ᶠ x in 𝓝 x₀, ∀ k, c k (ξ₀ + t • dir) x < 0 := fun t hstrict ↦
    Filter.eventually_all.2 fun k ↦ by
      have hc : ContinuousAt (fun x ↦ c k (ξ₀ + t • dir) x) x₀ :=
        (hc_cont_prod k (ξ₀ + t • dir, x₀) (Metric.mem_ball_self hr₀)).comp
          (continuousAt_const.prodMk continuousAt_id)
      exact hc.eventually (Iio_mem_nhds (hstrict k))
  obtain ⟨t₁, _, _, ht₁_strict⟩ := hex_t_slater 1 zero_lt_one
  have hev_z₁_strict := hev_z_mem t₁ ht₁_strict
  have hev_z₁_mem : ∀ᶠ x in 𝓝 x₀, (ξ₀ + t₁ • dir) ∈ K x :=
    hev_z₁_strict.mono fun _ hx k ↦ (hx k).le
  let P : X → EuclideanSpace ℝ ι := fun x ↦
    if h : (K x).Nonempty ∧ x ∈ Metric.ball x₀ r₀ then
      _root_.GameTheory.hilbertProjection
        (K x) h.1 (hK_closed x h.2).isComplete (hK_conv x h.2) (v x)
    else ξ₀
  have hP_x₀ : P x₀ = ξ₀ := by
    have hne : (K x₀).Nonempty := ⟨ξ₀, hξ₀_feas⟩
    have hx₀b : x₀ ∈ Metric.ball x₀ r₀ := Metric.mem_ball_self hr₀
    dsimp only [P]; rw [dite_eq_left ⟨hne, hx₀b⟩]
    exact ((_root_.GameTheory.eq_hilbertProjection_iff hne
      (hK_closed x₀ hx₀b).isComplete (hK_conv x₀ hx₀b)).2 ⟨hξ₀_feas, hξ₀_proj⟩).symm
  have hP_spec : ∀ x ∈ Metric.ball x₀ r₀, (K x).Nonempty →
      P x ∈ K x ∧ ∀ ξ ∈ K x, ⟪v x - P x, ξ - P x⟫_ℝ ≤ 0 := by
    intro x hxb hne; dsimp only [P]; rw [dite_eq_left ⟨hne, hxb⟩]
    exact ⟨_root_.GameTheory.hilbertProjection_mem (K x) hne _ _ (v x),
      fun ξ hξ ↦ _root_.GameTheory.inner_hilbertProjection_le_zero hne _ _ (v x) hξ⟩
  have hP_dist_le : ∀ x ∈ Metric.ball x₀ r₀, ∀ z, z ∈ K x → ‖v x - P x‖ ≤ ‖v x - z‖ :=
    fun x hxb z hz ↦ by
      have hproj := (hP_spec x hxb ⟨z, hz⟩).2 z hz
      have hsq : ‖v x - z‖ ^ 2 = ‖v x - P x‖ ^ 2 + ‖P x - z‖ ^ 2 - 2 * ⟪v x - P x, z - P x⟫_ℝ := by
        have hsp : v x - z = (v x - P x) - (z - P x) := by abel
        rw [hsp, norm_sub_sq_real, norm_sub_rev z]; ring
      nlinarith [sq_nonneg ‖P x - z‖, norm_nonneg (v x - P x), norm_nonneg (v x - z)]
  have hP_cont : ContinuousAt P x₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε; by_contra! hnot
    choose xs hxs_dist hxs_far using fun n : ℕ ↦ hnot ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hxs_tend : Tendsto xs atTop (𝓝 x₀) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn ↦ (hxs_dist n).trans_le (le_trans (by gcongr) hN.le)⟩
    let z₁ : EuclideanSpace ℝ ι := ξ₀ + t₁ • dir
    let R : ℝ := 2 * (‖v x₀‖ + 1) + ‖z₁‖ + 1
    have hP_ev : ∀ᶠ n in atTop,
        ‖P (xs n)‖ ≤ R ∧ (K (xs n)).Nonempty ∧ xs n ∈ Metric.ball x₀ r₀ := by
      filter_upwards [hxs_tend.eventually hev_z₁_mem,
        ((continuous_norm.tendsto _).comp (hv_cont.tendsto.comp hxs_tend)).eventually
          (Iio_mem_nhds (lt_add_one ‖v x₀‖)),
        hxs_tend.eventually (Metric.ball_mem_nhds x₀ hr₀)] with n hzn hvn hbn
      refine ⟨?_, ⟨z₁, hzn⟩, hbn⟩
      have hle := hP_dist_le (xs n) hbn z₁ hzn
      have h1 : ‖P (xs n)‖ ≤ ‖v (xs n)‖ + ‖v (xs n) - P (xs n)‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (v (xs n)) (v (xs n) - P (xs n))
      change ‖v (xs n)‖ < ‖v x₀‖ + 1 at hvn
      dsimp only [R]; linarith [norm_sub_le (v (xs n)) z₁]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hP_ev
    obtain ⟨ξ_lim, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).tendsto_subseq
        (x := fun n ↦ P (xs (n + N₀))) fun n ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
    let ψ : ℕ → ℕ := fun n ↦ φ n + N₀
    have hxsψ : Tendsto (xs ∘ ψ) atTop (𝓝 x₀) :=
      hxs_tend.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    have hξlim_K : ξ_lim ∈ K x₀ := fun k ↦
      le_of_tendsto ((hc_cont_prod k (ξ_lim, x₀) (Metric.mem_ball_self hr₀)).tendsto.comp
          (hφ_lim.prodMk_nhds hxsψ))
        (Eventually.of_forall fun n ↦
          (hP_spec _ (hN₀ (ψ n) (Nat.le_add_left _ _)).2.2
            (hN₀ (ψ n) (Nat.le_add_left _ _)).2.1).1 k)
    have hnorm_le : ‖v x₀ - ξ_lim‖ ≤ ‖v x₀ - ξ₀‖ := le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨t, _, ht_norm, ht_strict⟩ := hex_t_slater δ hδ
      have hrv : Tendsto (fun n ↦ ‖v (xs (ψ n)) - (ξ₀ + t • dir)‖) atTop
          (𝓝 ‖v x₀ - (ξ₀ + t • dir)‖) :=
        (continuous_norm.tendsto _).comp ((hv_cont.tendsto.comp hxsψ).sub tendsto_const_nhds)
      have hle := le_of_tendsto_of_tendsto
        ((continuous_norm.tendsto _).comp ((hv_cont.tendsto.comp hxsψ).sub hφ_lim)) hrv
        ((hxsψ.eventually (hev_z_mem t ht_strict)).mono fun n hzt ↦
          hP_dist_le (xs (ψ n)) (hN₀ (ψ n) (Nat.le_add_left _ _)).2.2
            (ξ₀ + t • dir) fun k ↦ (hzt k).le)
      calc ‖v x₀ - ξ_lim‖ ≤ ‖v x₀ - (ξ₀ + t • dir)‖ := hle
        _ = ‖(v x₀ - ξ₀) - t • dir‖ := by abel_nf
        _ ≤ ‖v x₀ - ξ₀‖ + δ := by linarith [norm_sub_le (v x₀ - ξ₀) (t • dir)]
    have hξlim_eq : ξ_lim = ξ₀ := by
      have hproj0 := hξ₀_proj ξ_lim hξlim_K
      have hsq : ‖v x₀ - ξ_lim‖ ^ 2 = ‖v x₀ - ξ₀‖ ^ 2 + ‖ξ_lim - ξ₀‖ ^ 2 -
          2 * ⟪v x₀ - ξ₀, ξ_lim - ξ₀⟫_ℝ := by
        have hsp : v x₀ - ξ_lim = (v x₀ - ξ₀) - (ξ_lim - ξ₀) := by abel
        rw [hsp, norm_sub_sq_real]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (by
        nlinarith [sq_nonneg ‖v x₀ - ξ_lim‖, sq_nonneg ‖v x₀ - ξ₀‖,
          norm_nonneg (v x₀ - ξ_lim), norm_nonneg (v x₀ - ξ₀), norm_nonneg (ξ_lim - ξ₀)]))
    have hfar_lim : ε ≤ dist ξ_lim (P x₀) :=
      ge_of_tendsto ((continuous_id.dist continuous_const).tendsto _ |>.comp hφ_lim)
        (Eventually.of_forall fun n ↦ hxs_far (ψ n))
    rw [hξlim_eq, hP_x₀, dist_self] at hfar_lim; linarith
  let A₀ : Finset κIneq := Finset.univ.filter fun k ↦ c k ξ₀ x₀ = 0
  have hev_inact : ∀ᶠ x in 𝓝 x₀, ∀ k : κIneq, k ∉ A₀ → c k (P x) x < 0 :=
    Filter.eventually_all.2 fun k ↦ by
      by_cases hk : k ∈ A₀
      · exact Eventually.of_forall fun _ h ↦ absurd hk h
      · have hlt := lt_of_le_of_ne (hξ₀_feas k) (by simpa [A₀] using hk)
        have hc0 : ContinuousAt (fun q : EuclideanSpace ℝ ι × X ↦ c k q.1 q.2) (P x₀, x₀) := by
          simpa [hP_x₀] using hc_cont_prod k (ξ₀, x₀) (Metric.mem_ball_self hr₀)
        have hc : ContinuousAt (fun x ↦ c k (P x) x) x₀ :=
          hc0.tendsto.comp (hP_cont.prodMk continuousAt_id).tendsto
        have hlt0 : c k (P x₀) x₀ < 0 := by rw [hP_x₀]; exact hlt
        exact (hc.eventually (Iio_mem_nhds hlt0)).mono fun _ hx _ ↦ hx
  let IndepSubsets : Finset (Finset κIneq) :=
    A₀.powerset.filter fun I ↦ LinearIndependent ℝ (fun j : I ↦ W j.1 ξ₀ x₀)
  have hev_crcq_all : ∀ᶠ x in 𝓝 x₀, ∀ I ∈ A₀.powerset,
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 (P x) x)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 ξ₀ x₀)) := by
    have hPx_tend : Tendsto (fun x ↦ (P x, x)) (𝓝 x₀) (𝓝 (ξ₀, x₀)) := by
      simpa [hP_x₀] using (hP_cont.prodMk continuousAt_id).tendsto
    exact (Finset.eventually_all A₀.powerset).2 fun I hI ↦
      hPx_tend.eventually (hCRCQ I fun j hj ↦ (Finset.mem_filter.1 (Finset.mem_powerset.1 hI hj)).2)
  choose ρI hρI_pos _ rI hrI_pos _ LI hLI_nn hSI using fun I : IndepSubsets ↦
    convex_saddle_locally_lipschitz v c W hc_conv hc_grad
      hρ₀ hr₀ hL₀ hvLip hcLip hWLip I.1 (Finset.mem_filter.1 I.2).2
  have hev_P_ball : ∀ I : IndepSubsets, ∀ᶠ x in 𝓝 x₀, P x ∈ Metric.ball ξ₀ (ρI I / 2) := fun I ↦
    hP_cont.eventually (by
      rw [hP_x₀]; exact Metric.ball_mem_nhds ξ₀ (half_pos (hρI_pos I)))
  have hev_P_ball₀ : ∀ᶠ x in 𝓝 x₀, P x ∈ Metric.ball ξ₀ (ρ₀ / 2) :=
    hP_cont.eventually (by rw [hP_x₀]; exact Metric.ball_mem_nhds ξ₀ (half_pos hρ₀))
  have hev_all : ∀ᶠ x in 𝓝 x₀,
      x ∈ Metric.ball x₀ r₀ ∧ (∀ k, c k (ξ₀ + t₁ • dir) x < 0) ∧
      (∀ k, k ∉ A₀ → c k (P x) x < 0) ∧
      (∀ I ∈ A₀.powerset,
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 (P x) x)) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 ξ₀ x₀))) ∧
      (∀ I : IndepSubsets, x ∈ Metric.ball x₀ (rI I)) ∧
      (∀ I : IndepSubsets, P x ∈ Metric.ball ξ₀ (ρI I / 2)) ∧
      P x ∈ Metric.ball ξ₀ (ρ₀ / 2) :=
    Filter.Eventually.and (Metric.ball_mem_nhds x₀ hr₀) (hev_z₁_strict.and
      (hev_inact.and (hev_crcq_all.and ((Filter.eventually_all.2 fun I ↦
        Metric.ball_mem_nhds x₀ (hrI_pos I)).and ((Filter.eventually_all.2 hev_P_ball).and
          hev_P_ball₀)))))
  obtain ⟨r, hr_pos, hball_all⟩ := Metric.eventually_nhds_iff.1 hev_all
  have hEmpty_mem : (∅ : Finset κIneq) ∈ IndepSubsets :=
    Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by
      rw [Fintype.linearIndependent_iff]; intro g _ ⟨j, hj⟩
      exact (Finset.notMem_empty j hj).elim⟩
  let L : ℝ := Finset.univ.sup' ⟨⟨∅, hEmpty_mem⟩, Finset.mem_univ _⟩ LI
  have hL_nn : 0 ≤ L :=
    le_trans (hLI_nn ⟨∅, hEmpty_mem⟩) (Finset.le_sup' LI (Finset.mem_univ ⟨∅, hEmpty_mem⟩))
  let Cell : IndepSubsets → Set X := fun I ↦
    {x ∈ Metric.ball x₀ r | ∃ α : I.1 → ℝ, (∀ j : I.1, 0 ≤ α j) ∧
      P x - v x + ∑ j : I.1, α j • W j.1 (P x) x = 0 ∧ ∀ j : I.1, c j.1 (P x) x = 0}
  have hcover : ∀ x ∈ Metric.ball x₀ r, ∃ I : IndepSubsets, x ∈ Cell I := by
    intro x hx
    have hall := hball_all (Metric.mem_ball.1 hx)
    have hne_x : (K x).Nonempty := ⟨ξ₀ + t₁ • dir, fun k ↦ (hall.2.1 k).le⟩
    have ⟨hPxK, _⟩ := hP_spec x hall.1 hne_x
    let Act : Finset κIneq := Finset.univ.filter fun k ↦ c k (P x) x = 0
    have hAct_sub : Act ⊆ A₀ := fun k hk ↦ by
      by_contra hnot; linarith [hall.2.2.1 k hnot, (Finset.mem_filter.1 hk).2]
    let fObj : EuclideanSpace ℝ ι → ℝ := fun ζ ↦ (1 / 2 : ℝ) * ‖ζ - v x‖ ^ 2
    have hfObj_conv : ConvexOn ℝ Set.univ fObj := by
      refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
      dsimp only [fObj]
      have hcomb : a₁ • ξ₁ + a₂ • ξ₂ - v x = a₁ • (ξ₁ - v x) + a₂ • (ξ₂ - v x) := by
        calc a₁ • ξ₁ + a₂ • ξ₂ - v x
            = a₁ • ξ₁ + a₂ • ξ₂ - (a₁ • v x + a₂ • v x) := by rw [← add_smul, hab, one_smul]
          _ = a₁ • (ξ₁ - v x) + a₂ • (ξ₂ - v x) := by simp only [smul_sub]; abel
      have hcv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        refine ⟨convex_univ, fun u _ w _ c₁ c₂ hc₁ hc₂ hcw ↦ ?_⟩
        change (1 / 2 : ℝ) * ‖c₁ • u + c₂ • w‖ ^ 2 ≤
          c₁ * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + c₂ * ((1 / 2 : ℝ) * ‖w‖ ^ 2)
        have htri : ‖c₁ • u + c₂ • w‖ ≤ c₁ * ‖u‖ + c₂ * ‖w‖ := by
          calc ‖c₁ • u + c₂ • w‖ ≤ ‖c₁ • u‖ + ‖c₂ • w‖ := norm_add_le _ _
            _ = c₁ * ‖u‖ + c₂ * ‖w‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
        have hsq : ‖c₁ • u + c₂ • w‖ ^ 2 ≤ (c₁ * ‖u‖ + c₂ * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hc2 : c₂ = 1 - c₁ := by linarith
        have hconv_sq : (c₁ * ‖u‖ + c₂ * ‖w‖) ^ 2 ≤ c₁ * ‖u‖ ^ 2 + c₂ * ‖w‖ ^ 2 := by
          have hid : c₁ * ‖u‖ ^ 2 + (1 - c₁) * ‖w‖ ^ 2 - (c₁ * ‖u‖ + (1 - c₁) * ‖w‖) ^ 2 =
              c₁ * (1 - c₁) * (‖u‖ - ‖w‖) ^ 2 := by ring
          have hnn : 0 ≤ c₁ * (1 - c₁) * (‖u‖ - ‖w‖) ^ 2 :=
            mul_nonneg (mul_nonneg hc₁ (by linarith)) (sq_nonneg _)
          rw [hc2]; linarith
        linarith
      simpa [hcomb] using hcv.2 (Set.mem_univ (ξ₁ - v x)) (Set.mem_univ (ξ₂ - v x)) ha₁ ha₂ hab
    have hfObj_grad : HasGradientAt fObj (P x - v x) (P x) := by
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) (by positivity : 0 < 2 * ε)]
        with h hh
      have hnorm_h : ‖h‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hh
      have hsq : fObj (P x + h) - fObj (P x) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (P x - v x) h =
          (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
        dsimp only [fObj]
        have hsp : P x + h - v x = (P x - v x) + h := by abel
        rw [hsp, norm_add_sq_real, InnerProductSpace.toDual_apply_apply]
        ring
      rw [hsq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg h]
    have hfObj_min : IsMinOn fObj
        (_root_.Optimization.stdConvexFeasibleSet Set.univ (fun k ζ ↦ c k ζ x)
          (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0) (P x) := by
      intro ξ hξ
      have hξK : ξ ∈ K x := hξ.2.1
      have hle := hP_dist_le x hall.1 ξ hξK
      change (1 / 2 : ℝ) * ‖P x - v x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖ξ - v x‖ ^ 2
      rw [norm_sub_rev ξ (v x), norm_sub_rev (P x) (v x)]
      exact mul_le_mul_of_nonneg_left (sq_le_sq'
        (by linarith [norm_nonneg (v x - P x), norm_nonneg (v x - ξ)]) hle) (by norm_num)
    obtain ⟨lam, _, hkkt⟩ := _root_.Optimization.exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater
      hfObj_conv (fun k ↦ hc_conv k x hall.1) hfObj_grad.differentiableAt
      (fun k ↦ (hc_grad k (P x) x hall.1).differentiableAt)
      ⟨ξ₀ + t₁ • dir, trivial, hall.2.1, by simp⟩
      ⟨trivial, hPxK, by simp⟩ hfObj_min
    have hlam_nn : ∀ k, 0 ≤ lam k := hkkt.lam_nonneg
    have hlam_supp : ∀ k, k ∉ Act → lam k = 0 := fun k hk ↦ by
      have hcs := hkkt.compl_slackness k
      rcases mul_eq_zero.1 hcs with h0 | hc0
      · exact h0
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hc0⟩) hk
    have hstat_lam : v x - P x = ∑ k : Act, lam k.1 • W k.1 (P x) x := by
      have hst := hkkt.stationarity
      simp only [hfObj_grad.gradient, map_zero, zero_apply, add_zero] at hst
      have hgrad_c : ∀ k, gradient (fun ζ ↦ c k ζ x) (P x) = W k (P x) x := fun k ↦
        (hc_grad k (P x) x hall.1).gradient
      simp only [hgrad_c] at hst
      have hsum_act : ∑ k : Act, lam k.1 • W k.1 (P x) x = ∑ k : κIneq, lam k • W k (P x) x := by
        rw [(Finset.sum_subset (Finset.subset_univ Act) fun k _ hk ↦ by
          rw [hlam_supp k hk, zero_smul]).symm]
        exact Finset.sum_bij (fun (k : Act) _ ↦ k.1) (fun k _ ↦ k.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_act]
      exact eq_of_sub_eq_zero (by
        have h0 := congr_arg Neg.neg hst
        abel_nf at h0 ⊢; exact h0)
    obtain ⟨J, _, lam', hlam'_nn, hlam'_supp, hJli, hJw⟩ :=
      PaperLib.Optimization.exists_linearIndependent_conic_combination
        (Fin.elim0 : Fin 0 → EuclideanSpace ℝ ι) (fun k : Act ↦ W k.1 (P x) x) (v x - P x)
        linearIndependent_empty_type
        ⟨Fin.elim0, fun k ↦ lam k.1, fun k ↦ hlam_nn k.1, by simpa using hstat_lam⟩
    let I : Finset κIneq := J.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI_Act : I ⊆ Act := fun k hk ↦ by
      obtain ⟨⟨_, hk'⟩, _, h⟩ := Finset.mem_map.1 hk; exact h ▸ hk'
    have hI_A₀ : I ⊆ A₀ := hI_Act.trans hAct_sub
    have hI_li_x : LinearIndependent ℝ (fun j : I ↦ W j.1 (P x) x) := by
      let e : I ≃ J :=
        { toFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hI_Act hk⟩, by
            obtain ⟨⟨k', hk'⟩, hJm, hEq⟩ := Finset.mem_map.1 hk; subst hEq; exact hJm⟩
          invFun := fun ⟨k, hk⟩ ↦ ⟨k.1, Finset.mem_map.2 ⟨k, hk, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hJli' : LinearIndependent ℝ (fun j : J ↦ W j.1.1 (P x) x) := by
        have hcomp : (fun j : J ↦ W j.1.1 (P x) x) =
            (Sum.elim Fin.elim0 fun j : J ↦ W j.1.1 (P x) x) ∘ Sum.inr := rfl
        rw [hcomp]; exact hJli.comp Sum.inr Sum.inr_injective
      have hfun : (fun j : J ↦ W j.1.1 (P x) x) ∘ e = (fun j : I ↦ W j.1 (P x) x) :=
        funext fun _ ↦ rfl
      rw [← hfun]; exact hJli'.comp e e.injective
    have hI_mem : I ∈ IndepSubsets := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI_A₀, by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank] at hI_li_x ⊢
      rw [← hall.2.2.2.1 I (Finset.mem_powerset.2 hI_A₀), ← hI_li_x]⟩
    let α : I → ℝ := fun j ↦ lam' ⟨j.1, hI_Act j.2⟩
    refine ⟨⟨I, hI_mem⟩, hx, α, fun j ↦ hlam'_nn ⟨j.1, hI_Act j.2⟩, ?_, fun j ↦ ?_⟩
    · have hsum_I : ∑ j : I, lam' ⟨j.1, hI_Act j.2⟩ • W j.1 (P x) x =
          ∑ j : Act, lam' j • W j.1 (P x) x := by
        rw [(Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by
          rw [hlam'_supp j hj, zero_smul]).symm]
        exact Finset.sum_bij (fun (j : I) _ ↦ (⟨j.1, hI_Act j.2⟩ : Act))
          (fun j _ ↦ by
            obtain ⟨⟨j', hj'⟩, hJm, hEq⟩ := Finset.mem_map.1 j.2
            have : (⟨j.1, hI_Act j.2⟩ : Act) = ⟨j', hj'⟩ := Subtype.ext hEq.symm; rwa [this])
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j hj ↦ ⟨⟨j.1, Finset.mem_map.2 ⟨j, hj, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hJw' : v x - P x = ∑ j : Act, lam' j • W j.1 (P x) x := by
        simpa using hJw
      have hsum_all : ∑ j : I, α j • W j.1 (P x) x = v x - P x := by
        dsimp only [α]; rw [hsum_I, ← hJw']
      rw [hsum_all]; abel
    · exact (Finset.mem_filter.1 (hI_Act j.2)).2
  have hCell_lip : ∀ I : IndepSubsets, ∀ x ∈ Cell I, ∀ y ∈ Cell I, ‖P x - P y‖ ≤ L * ‖x - y‖ := by
    intro I x hx y hy
    obtain ⟨αx, hnn_x, hst_x, hact_x⟩ := hx.2
    obtain ⟨αy, hnn_y, hst_y, hact_y⟩ := hy.2
    have hallx := hball_all (Metric.mem_ball.1 hx.1)
    have hally := hball_all (Metric.mem_ball.1 hy.1)
    have hPx_ball : P x ∈ Metric.ball ξ₀ (ρI I) :=
      Metric.ball_subset_ball (half_le_self (hρI_pos I).le) (hallx.2.2.2.2.2.1 I)
    have hPy_ball : P y ∈ Metric.ball ξ₀ (ρI I) :=
      Metric.ball_subset_ball (half_le_self (hρI_pos I).le) (hally.2.2.2.2.2.1 I)
    exact (hSI I).2 x (hallx.2.2.2.2.1 I) y (hally.2.2.2.2.1 I)
      (P x) hPx_ball (P y) hPy_ball ⟨αx, hnn_x, hst_x, hact_x⟩ ⟨αy, hnn_y, hst_y, hact_y⟩ |>.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' LI (Finset.mem_univ I)) (norm_nonneg _))
  have hP_cont_ball : ContinuousOn P (Metric.ball x₀ r) := by
    intro x hx; refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]; by_contra! hnot; obtain ⟨ε, hε, hbad⟩ := hnot
    choose ys hys_dist hys_far using fun n : ℕ ↦ hbad ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hys_tend : Tendsto ys atTop (𝓝 x) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn ↦ (hys_dist n).trans_le (le_trans (by gcongr) hN.le)⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
      (hys_tend.eventually (Metric.isOpen_ball.mem_nhds hx))
    let zs : ℕ → X := fun n ↦ ys (n + N₀)
    have hzs_tend : Tendsto zs atTop (𝓝 x) := hys_tend.comp (tendsto_add_atTop_nat N₀)
    choose idx hidx using fun n : ℕ ↦ hcover (zs n) (hN₀ (n + N₀) (Nat.le_add_left _ _))
    obtain ⟨I, hfreq⟩ := exists_frequently_eq_of_finite_pcs idx
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    let ws : ℕ → X := fun n ↦ zs (φ n)
    have hws_tend : Tendsto ws atTop (𝓝 x) := hzs_tend.comp hφ_mono.tendsto_atTop
    have hws_cell : ∀ n, ws n ∈ Cell I := fun n ↦ by have := hidx (φ n); rwa [hφ_eq n] at this
    have hP_cauchy : CauchySeq (fun n ↦ P (ws n)) := Metric.cauchySeq_iff.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hws_tend.cauchySeq (δ / (L + 1))
        (div_pos hδ (by linarith))
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have h1 := hCell_lip I (ws m) (hws_cell m) (ws n) (hws_cell n)
      have h2 : ‖ws m - ws n‖ < δ / (L + 1) := by simpa [dist_eq_norm] using hN m hm n hn
      have h3 : L * (δ / (L + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    obtain ⟨ξs, hξs_lim⟩ := cauchySeq_tendsto_of_complete hP_cauchy
    have hws_ne : ∀ n, (K (ws n)).Nonempty := fun n ↦
      ⟨ξ₀ + t₁ • dir, fun k ↦ ((hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.1 k).le⟩
    have hx_ball₀ : x ∈ Metric.ball x₀ r₀ := (hball_all (Metric.mem_ball.1 hx)).1
    have hξs_K : ξs ∈ K x := fun k ↦
      le_of_tendsto
        ((hc_cont_prod k (ξs, x) hx_ball₀).tendsto.comp (hξs_lim.prodMk_nhds hws_tend))
        (Eventually.of_forall fun n ↦
          (hP_spec _ (hball_all (Metric.mem_ball.1 (hws_cell n).1)).1 (hws_ne n)).1 k)
    have hξs_ball₀ : ξs ∈ Metric.ball ξ₀ ρ₀ := by
      have hmem_cb : ξs ∈ Metric.closedBall ξ₀ (ρ₀ / 2) :=
        Metric.isClosed_closedBall.mem_of_tendsto hξs_lim (Eventually.of_forall fun n ↦
          Metric.ball_subset_closedBall
            ((hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.2.2.2.2.2))
      rw [Metric.mem_closedBall] at hmem_cb
      rw [Metric.mem_ball]; linarith
    have hξs_ballI : ξs ∈ Metric.ball ξ₀ (ρI I) := by
      have hmem_cb : ξs ∈ Metric.closedBall ξ₀ (ρI I / 2) :=
        Metric.isClosed_closedBall.mem_of_tendsto hξs_lim (Eventually.of_forall fun n ↦
          Metric.ball_subset_closedBall
            ((hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.2.2.2.2.1 I))
      rw [Metric.mem_closedBall] at hmem_cb
      rw [Metric.mem_ball]; linarith [hρI_pos I]
    have hx_ballI : x ∈ Metric.ball x₀ (rI I) := (hball_all (Metric.mem_ball.1 hx)).2.2.2.2.1 I
    have hv_x : ContinuousAt v x := continuousAt_of_ball_lip_pcs hL₀
      (fun u hu w hw ↦ by simpa only [dist_eq_norm] using hvLip u hu w hw) hx_ball₀
    have hW_x : ∀ j : I.1, ContinuousAt (fun p : EuclideanSpace ℝ ι × X ↦ W j.1 p.1 p.2) (ξs, x) :=
      fun j ↦ by
        let δx : ℝ := min (ρ₀ - dist ξs ξ₀) (r₀ - dist x x₀)
        have hδx_pos : 0 < δx := lt_min (sub_pos.2 (Metric.mem_ball.1 hξs_ball₀))
          (sub_pos.2 (Metric.mem_ball.1 hx_ball₀))
        refine continuousAt_of_ball_lip_pcs (L₀ := 2 * L₀) (by positivity) (x₀ := (ξs, x))
          (r₀ := δx) (fun p hp q hq ↦ ?_) (Metric.mem_ball_self hδx_pos)
        have hmem : ∀ z ∈ Metric.ball (ξs, x) δx,
            z.1 ∈ Metric.ball ξ₀ ρ₀ ∧ z.2 ∈ Metric.ball x₀ r₀ := fun z hz ↦ by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
          have hδ1 : δx ≤ ρ₀ - dist ξs ξ₀ := min_le_left _ _
          have hδ2 : δx ≤ r₀ - dist x x₀ := min_le_right _ _
          exact ⟨lt_of_le_of_lt (dist_triangle z.1 ξs ξ₀) (by linarith),
            lt_of_le_of_lt (dist_triangle z.2 x x₀) (by linarith)⟩
        have hp' := hmem p hp
        have hq' := hmem q hq
        have hd1 : ‖p.1 - q.1‖ ≤ dist p q := by
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_left _ _
        have hd2 : ‖p.2 - q.2‖ ≤ dist p q := by
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_right _ _
        rw [dist_eq_norm]
        exact (hWLip j.1 p.1 hp'.1 q.1 hq'.1 p.2 hp'.2 q.2 hq'.2).trans
          (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hL₀])
    let W_fun : EuclideanSpace ℝ ι × X → I.1 → EuclideanSpace ℝ ι :=
      fun p j ↦ W j.1 p.1 p.2
    let G_fun : EuclideanSpace ℝ ι × X → Matrix I.1 I.1 ℝ :=
      fun p ↦ Matrix.of fun a b ↦ ⟪W_fun p a, W_fun p b⟫_ℝ
    have hli_x : LinearIndependent ℝ (W_fun (ξs, x)) :=
      (hSI I).1 ξs hξs_ballI x hx_ballI
    have hG_x : ContinuousAt G_fun (ξs, x) :=
      continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun b ↦ (hW_x a).inner (hW_x b)
    have hGinv_x := continuousAt_matrix_inv_pcs hG_x (isUnit_iff_ne_zero.1
      ((G_fun (ξs, x)).isUnit_iff_isUnit_det.1
        (gram_matrix_posDef_of_linearIndependent_pcs (W_fun (ξs, x)) hli_x).isUnit))
    let αFun : EuclideanSpace ℝ ι × X → I.1 → ℝ := fun p ↦
      (G_fun p)⁻¹ *ᵥ (fun a ↦ -⟪W_fun p a, p.1 - v p.2⟫_ℝ)
    have hα_x : ∀ j : I.1, ContinuousAt (fun p ↦ αFun p j) (ξs, x) := fun j ↦
      tendsto_finsetSum _ fun a _ ↦
        ((continuous_apply a).continuousAt.comp
          ((continuous_apply j).continuousAt.comp hGinv_x)).mul
            (((hW_x a).inner (continuousAt_fst.sub (hv_x.comp continuousAt_snd))).neg)
    have hα_spec : ∀ n, (∀ j : I.1, 0 ≤ αFun (P (ws n), ws n) j) ∧
        P (ws n) - v (ws n) + ∑ j : I.1, αFun (P (ws n), ws n) j • W j.1 (P (ws n)) (ws n) = 0 ∧
        ∀ j : I.1, c j.1 (P (ws n)) (ws n) = 0 := fun n ↦ by
      obtain ⟨αn, hnn, hst, hact⟩ := (hws_cell n).2
      have hPx_ball : P (ws n) ∈ Metric.ball ξ₀ (ρI I) :=
        Metric.ball_subset_ball (half_le_self (hρI_pos I).le)
          ((hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.2.2.2.2.1 I)
      have hwx_ball : ws n ∈ Metric.ball x₀ (rI I) :=
        (hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.2.2.2.1 I
      have hli_n : LinearIndependent ℝ (W_fun (P (ws n), ws n)) :=
        (hSI I).1 (P (ws n)) hPx_ball (ws n) hwx_ball
      have hGα : G_fun (P (ws n), ws n) *ᵥ αn =
          fun a ↦ -⟪W_fun (P (ws n), ws n) a, P (ws n) - v (ws n)⟫_ℝ := by
        ext a
        have h0 := congr_arg (fun z : EuclideanSpace ℝ ι ↦ ⟪W a.1 (P (ws n)) (ws n), z⟫_ℝ) hst
        simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_zero_right] at h0
        simp only [Matrix.mulVec, dotProduct, G_fun, Matrix.of_apply, W_fun]
        have hsum : ∑ b : I.1, ⟪W a.1 (P (ws n)) (ws n), W b.1 (P (ws n)) (ws n)⟫_ℝ * αn b =
            ∑ b : I.1, αn b * ⟪W a.1 (P (ws n)) (ws n), W b.1 (P (ws n)) (ws n)⟫_ℝ :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
      have hdetU : IsUnit (G_fun (P (ws n), ws n)).det :=
        (G_fun (P (ws n), ws n)).isUnit_iff_isUnit_det.1
          (gram_matrix_posDef_of_linearIndependent_pcs _ hli_n).isUnit
      have hα_eq : αn = αFun (P (ws n), ws n) := by
        have h1 := congr_arg ((G_fun (P (ws n), ws n))⁻¹ *ᵥ ·) hGα
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mulVec] at h1
      rw [← hα_eq]; exact ⟨hnn, hst, hact⟩
    have hpx_tend : Tendsto (fun n ↦ (P (ws n), ws n)) atTop (𝓝 (ξs, x)) :=
      hξs_lim.prodMk_nhds hws_tend
    have hα_nn : ∀ j : I.1, 0 ≤ αFun (ξs, x) j := fun j ↦
      ge_of_tendsto ((hα_x j).tendsto.comp hpx_tend)
        (Eventually.of_forall fun n ↦ (hα_spec n).1 j)
    have hstat_lim : ξs - v x + ∑ j : I.1, αFun (ξs, x) j • W j.1 ξs x = 0 :=
      tendsto_nhds_unique ((hξs_lim.sub (hv_x.tendsto.comp hws_tend)).add
        (tendsto_finsetSum _ fun j _ ↦ ((hα_x j).tendsto.comp hpx_tend).smul
          ((hW_x j).tendsto.comp hpx_tend)))
        (tendsto_const_nhds.congr fun n ↦ ((hα_spec n).2.1).symm)
    have hact_lim : ∀ j : I.1, c j.1 ξs x = 0 := fun j ↦
      tendsto_nhds_unique ((hc_cont_prod j.1 (ξs, x) hx_ball₀).tendsto.comp hpx_tend)
        (tendsto_const_nhds.congr fun n ↦ ((hα_spec n).2.2 j).symm)
    have hξs_proj : ∀ ξ ∈ K x, ⟪v x - ξs, ξ - ξs⟫_ℝ ≤ 0 := fun ξ hξ ↦ by
      have hv_sub : v x - ξs = ∑ j : I.1, αFun (ξs, x) j • W j.1 ξs x :=
        eq_of_sub_eq_zero (by have h0 := congr_arg Neg.neg hstat_lim; abel_nf at h0 ⊢; exact h0)
      rw [hv_sub, sum_inner]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [real_inner_smul_left]
      have hconv_j : ⟪W j.1 ξs x, ξ - ξs⟫_ℝ ≤ c j.1 ξ x - c j.1 ξs x :=
        _root_.Optimization.hasGradientAt_inner_sub_le_of_convexOn (hc_conv j.1 x hx_ball₀)
          (Set.mem_univ ξs) (Set.mem_univ ξ) (hc_grad j.1 ξs x hx_ball₀)
      rw [hact_lim j, sub_zero] at hconv_j
      exact mul_nonpos_of_nonneg_of_nonpos (hα_nn j) (hconv_j.trans (hξ j.1))
    have hne_x : (K x).Nonempty :=
      ⟨ξ₀ + t₁ • dir, fun k ↦ ((hball_all (Metric.mem_ball.1 hx)).2.1 k).le⟩
    have hξs_eq : ξs = P x := by
      dsimp only [P]; rw [dite_eq_left ⟨hne_x, hx_ball₀⟩]
      exact (_root_.GameTheory.eq_hilbertProjection_iff hne_x
        (hK_closed x hx_ball₀).isComplete (hK_conv x hx_ball₀)).2 ⟨hξs_K, hξs_proj⟩
    have hfar_lim : ε ≤ dist ξs (P x) :=
      ge_of_tendsto ((continuous_id.dist continuous_const).tendsto _ |>.comp hξs_lim)
        (Eventually.of_forall fun n ↦ hys_far (φ n + N₀))
    rw [hξs_eq, dist_self] at hfar_lim; linarith
  refine ⟨r, hr_pos, L, hL_nn, P, hP_x₀, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hall := hball_all (Metric.mem_ball.1 hx)
    exact hP_spec x hall.1 ⟨ξ₀ + t₁ • dir, fun k ↦ (hall.2.1 k).le⟩
  · let γ : ℝ → X := fun t ↦ x + t • (y - x)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r := fun t ht ↦ by
      have hconv : γ t = (1 - t) • x + t • y := by
        dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hconv]; exact convex_ball x₀ r hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hf_cont : ContinuousOn (P ∘ γ) (Set.Icc (0 : ℝ) 1) :=
      hP_cont_ball.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hγ_mem
    let S : IndepSubsets → Set ℝ := fun I ↦ Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' Cell I
    have hS_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ I : IndepSubsets, S I := fun t ht ↦ by
      obtain ⟨I, hI⟩ := hcover (γ t) (hγ_mem t ht); exact Set.mem_iUnion.2 ⟨I, ht, hI⟩
    have hS_lip : ∀ I : IndepSubsets, ∀ s ∈ S I, ∀ t ∈ S I,
        ‖(P ∘ γ) t - (P ∘ γ) s‖ ≤ (L * ‖y - x‖) * |t - s| := fun I s hs t ht ↦ by
      have h1 := hCell_lip I (γ t) ht.2 (γ s) hs.2
      have hdiff : γ t - γ s = (t - s) • (y - x) := by dsimp only [γ]; rw [sub_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs] at h1
      calc ‖P (γ t) - P (γ s)‖ ≤ L * (|t - s| * ‖y - x‖) := h1
        _ = (L * ‖y - x‖) * |t - s| := by ring
    have hres := norm_sub_le_of_finite_lipschitz_cover_pcs hf_cont S hS_cov hS_lip
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ]
    change ‖P (γ 1) - P (γ 0)‖ ≤ L * ‖y - x‖ at hres
    rw [hγ1, hγ0, norm_sub_rev (P y) (P x), norm_sub_rev y x] at hres; exact hres

end Papers.arxiv_2504_08249
