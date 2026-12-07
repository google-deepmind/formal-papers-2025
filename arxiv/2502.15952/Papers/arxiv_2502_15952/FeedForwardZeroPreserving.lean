module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.FeedForwardGradBounds

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Zero-Preserving Subsets Theorem for Feed-Forward Networks (`zp_subs_ff`)

Formalization of Lemma `\label{zp_subs_ff}` from Section 4 and
Appendix D of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `ffNet_coord_grad_bounds_on_closedBall`: coupled coordinate-gradient bounds linking row `j`
  partial derivatives of `ffNet` at layer `l₀` to `‖projZeroSub (ffLayerColSet dims l₁ j) w‖`
  and column `j` partial derivatives at layer `l₁ = l₀ + 1` to
  `‖projZeroSub (ffLayerRowSet dims l₀ j) w‖` on any compact ball `closedBall 0 R`.
* `zp_subs_ff`: for any $M$-layer feed-forward network ($M \ge 2$) with $C^1$ activation
  `σ 0 = 0` and smooth convex loss, every architectural union `ffZeroPreservingSet dims S` of
  paired incoming rows and outgoing columns of hidden neurons is a zero-preserving subset under
  gradient flow.

## Source correspondence

* `sample.tex`:
  - Eq. `\label{bd_gd}`, `\label{bd_nm_w}`: `ffNet_coord_grad_bounds_on_closedBall`, `zp_subs_ff`.
  - Lem. `\label{zp_subs_ff}`: `zp_subs_ff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Coupled Layerwise Coordinate Gradient Bounds on Compact Balls (`bd_gd`) -/

section CoordGradBounds

private lemma ffNet_coord_grad_bounds_on_closedBall {M : ℕ} (hM : 2 ≤ M)
    {dims : Fin (M + 1) → ℕ} (hlast : dims (Fin.last M) = 1) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ0 : σ 0 = 0) (x : EuclideanSpace ℝ (Fin (dims 0)))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ (0 : ℝ), ∀ (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩))
      (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))), w ∈ closedBall 0 R →
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      (∀ idx ∈ ffLayerRowSet dims l₀ j,
        |(∇ (ffNet hlast σ x) w) idx| ≤ K * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) ∧
      (∀ idx ∈ ffLayerColSet dims l₁ j,
        |(∇ (ffNet hlast σ x) w) idx| ≤ K * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) := by
  obtain ⟨C_b, D_b, K_σ, hCb1, hDb1, hKσ1, hbounds⟩ :=
    exists_ffLayerAct_bounds_on_closedBall hσ hσ0 x hR
  let maxDim : ℕ := Finset.univ.sup fun l : Fin (M + 1) ↦ dims l
  let stepMul : ℝ := D_b * ((maxDim : ℝ) * max R 1 + 1)
  have hstep1 : 1 ≤ stepMul := by
    have h0 : 0 ≤ (maxDim : ℝ) * max R 1 := by positivity
    dsimp [stepMul]; nlinarith
  let boundFactor : ℝ :=
    (D_b ^ 2 * C_b + K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ M
  have hbf_nn : 0 ≤ boundFactor := by positivity
  refine ⟨boundFactor, hbf_nn, ?_⟩
  intro m j w hw l₀ l₁
  obtain ⟨hCb_w, hDb_w, hsig_w⟩ := hbounds w hw
  have hw_norm : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  have hW_entry : ∀ (l : Fin M) i r, |ffUnpack dims w l i r| ≤ R := fun l i r ↦ by
    have h1 := PiLp.norm_apply_le w (ffIdxEquiv dims ⟨l, (i, r)⟩)
    simpa only [ffUnpack_apply, Real.norm_eq_abs] using h1.trans hw_norm
  have hdim_cast : ∀ (l' : Fin M), (dims l'.castSucc : ℝ) ≤ (maxDim : ℝ) := fun l' ↦
    Nat.cast_le.mpr (Finset.le_sup (f := fun l : Fin (M + 1) ↦ dims l)
      (Finset.mem_univ l'.castSucc))
  have hrow_step : ∀ (idx : Fin (ffTotalDim dims)), idx ∈ ffLayerRowSet dims l₀ j →
      ∀ (l : ℕ) (hl : l ≤ M), l₁.val + 1 ≤ l →
        ∀ i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩),
          |ffLayerActDeriv σ (ffUnpack dims w) x idx l hl i| ≤
            (D_b ^ 2 * C_b) * stepMul ^ (l - (l₁.val + 1)) *
              ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := by
    intro idx hidx_mem
    obtain ⟨r₀, hr₀⟩ := mem_ffLayerRowSet_iff.mp hidx_mem
    have hidx_symm : (ffIdxEquiv dims).symm idx = ⟨l₀, (j, r₀)⟩ := by
      rw [← hr₀]; exact Equiv.symm_apply_apply _ _
    have hzero_l₀ : ∀ i, ffLayerActDeriv σ (ffUnpack dims w) x idx l₀.val
        (Nat.le_of_lt l₀.isLt) i = 0 :=
      ffLayerActDeriv_eq_zero_of_le σ (ffUnpack dims w) x hidx_symm l₀.val
        (Nat.le_of_lt l₀.isLt) le_rfl
    have hl₁_act_zero : ∀ i : Fin (dims ⟨l₁.val, Nat.lt_succ_of_le (Nat.le_of_lt l₁.isLt)⟩),
        i ≠ j → ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val (Nat.le_of_lt l₁.isLt) i = 0 := by
      intro i hij
      have hl₁_eq : l₁.val = l₀.val + 1 := rfl
      suffices h : ∀ hl : l₀.val + 1 ≤ M, ∀ i' : Fin (dims ⟨l₀.val + 1, Nat.lt_succ_of_le hl⟩),
          i' ≠ j → ffLayerActDeriv σ (ffUnpack dims w) x idx (l₀.val + 1) hl i' = 0 from
        h (Nat.le_of_lt l₁.isLt) i hij
      intro hl_m i' hi'j
      have hind : ∀ r : Fin (dims ⟨l₀.val, by omega⟩),
          ffIdxEquiv dims ⟨⟨l₀.val, by omega⟩, (i', r)⟩ ≠ idx := fun r heq ↦ by
        have h1 : (⟨l₀, (i', r)⟩ : FFWeightIdx dims) = ⟨l₀, (j, r₀)⟩ := by
          rw [← hidx_symm]
          have heq' : ffIdxEquiv dims ⟨l₀, (i', r)⟩ = idx := by
            simpa only [Fin.eta] using heq
          exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
        have hpair : (i', r) = (j, r₀) := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        exact hi'j (Prod.mk.inj hpair).1
      rw [ffLayerActDeriv_succ]
      dsimp only
      have hsum : (∑ r : Fin (dims ⟨l₀.val, by omega⟩),
          ((if ffIdxEquiv dims ⟨⟨l₀.val, by omega⟩, (i', r)⟩ = idx then (1 : ℝ) else 0) *
            ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_succ_le hl_m) r +
            ffUnpack dims w ⟨l₀.val, by omega⟩ i' r *
              ffLayerActDeriv σ (ffUnpack dims w) x idx l₀.val
                (Nat.le_of_succ_le hl_m) r)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hzero_l₀ r, mul_zero, add_zero]
        simp only [hind r, ↓reduceIte, zero_mul]
      rw [hsum]
      split_ifs <;> simp
    have hl₁_act_j : |ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
        (Nat.le_of_lt l₁.isLt) j| ≤ D_b * C_b := by
      have hl₁_eq : l₁.val = l₀.val + 1 := rfl
      suffices h : ∀ hl : l₀.val + 1 ≤ M,
          |ffLayerActDeriv σ (ffUnpack dims w) x idx (l₀.val + 1) hl j| ≤ D_b * C_b from
        h (Nat.le_of_lt l₁.isLt)
      intro hl_m
      rw [ffLayerActDeriv_succ]
      dsimp only
      have hdpre_eq : (∑ r : Fin (dims ⟨l₀.val, by omega⟩),
          ((if ffIdxEquiv dims ⟨⟨l₀.val, by omega⟩, (j, r)⟩ = idx then (1 : ℝ) else 0) *
            ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_succ_le hl_m) r +
            ffUnpack dims w ⟨l₀.val, by omega⟩ j r *
              ffLayerActDeriv σ (ffUnpack dims w) x idx l₀.val
                (Nat.le_of_succ_le hl_m) r)) =
          ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r₀ := by
        have hsingle : ∀ r : Fin (dims ⟨l₀.val, by omega⟩),
            ((if ffIdxEquiv dims ⟨⟨l₀.val, by omega⟩, (j, r)⟩ = idx then (1 : ℝ) else 0) *
              ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_succ_le hl_m) r +
              ffUnpack dims w ⟨l₀.val, by omega⟩ j r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx l₀.val
                  (Nat.le_of_succ_le hl_m) r) =
              if r = r₀ then
                ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r else 0 := by
          intro r
          rw [hzero_l₀ r, mul_zero, add_zero]
          by_cases hrr₀ : r = r₀
          · have heq : ffIdxEquiv dims ⟨⟨l₀.val, by omega⟩, (j, r₀)⟩ = idx := by
              simpa only [Fin.eta] using hr₀
            simp only [hrr₀, heq, ↓reduceIte, one_mul]
          · have hneq : ffIdxEquiv dims ⟨⟨l₀.val, by omega⟩, (j, r)⟩ ≠ idx := fun heq ↦ by
              have h1 : (⟨l₀, (j, r)⟩ : FFWeightIdx dims) = ⟨l₀, (j, r₀)⟩ := by
                rw [← hidx_symm]
                have heq' : ffIdxEquiv dims ⟨l₀, (j, r)⟩ = idx := by
                  simpa only [Fin.eta] using heq
                exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
              have hpair : (j, r) = (j, r₀) := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
              exact hrr₀ (Prod.mk.inj hpair).2
            simp only [hrr₀, hneq, ↓reduceIte, zero_mul]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hdpre_eq]
      have hdpre_bd : |ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r₀| ≤ C_b :=
        hCb_w l₀.val (Nat.le_of_lt l₀.isLt) r₀
      split_ifs with hlt
      · rw [abs_mul]
        exact mul_le_mul (hDb_w l₀.val l₀.isLt j) hdpre_bd (abs_nonneg _)
          (zero_le_one.trans hDb1)
      · exact hdpre_bd.trans (le_mul_of_one_le_left (zero_le_one.trans hCb1) hDb1)
    intro l hl hge i
    have hk_rec : ∀ (k l : ℕ) (hl : l ≤ M), l = (l₁.val + 1) + k →
        ∀ i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩),
          |ffLayerActDeriv σ (ffUnpack dims w) x idx l hl i| ≤
            (D_b ^ 2 * C_b) * stepMul ^ k * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := by
      intro k
      induction k with
      | zero =>
        intro l hlk h_eq i
        have hl_eq : l = l₁.val + 1 := by omega
        subst hl_eq
        have hl₁_lt : l₁.val < M := l₁.isLt
        rw [ffLayerActDeriv_succ]
        dsimp only
        have hind0 : ∀ r : Fin (dims ⟨l₁.val, by omega⟩),
            ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ ≠ idx := fun r heq ↦ by
          have h1 : (⟨l₁, (i, r)⟩ : FFWeightIdx dims) = ⟨l₀, (j, r₀)⟩ := by
            rw [← hidx_symm]
            have heq' : ffIdxEquiv dims ⟨l₁, (i, r)⟩ = idx := by
              simpa only [Fin.eta] using heq
            exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
          have h2 : l₁ = l₀ := (Sigma.mk.inj_iff.mp h1).1
          have h3 : l₁.val = l₀.val := congrArg Fin.val h2
          have : l₁.val = m.val + 1 := rfl
          have : l₀.val = m.val := rfl
          omega
        have hsum_eq : (∑ r : Fin (dims ⟨l₁.val, by omega⟩),
            ((if ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
              ffLayerAct σ (ffUnpack dims w) x l₁.val (Nat.le_of_succ_le hlk) r +
              ffUnpack dims w ⟨l₁.val, by omega⟩ i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
                  (Nat.le_of_succ_le hlk) r)) =
            ffUnpack dims w l₁ i j *
              ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val (Nat.le_of_lt hl₁_lt) j := by
          have hterm : ∀ r : Fin (dims ⟨l₁.val, by omega⟩),
              ((if ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
                ffLayerAct σ (ffUnpack dims w) x l₁.val (Nat.le_of_succ_le hlk) r +
                ffUnpack dims w ⟨l₁.val, by omega⟩ i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
                    (Nat.le_of_succ_le hlk) r) =
                if r = j then
                  ffUnpack dims w l₁ i r *
                    ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val (Nat.le_of_lt hl₁_lt) r
                else 0 := by
            intro r
            simp only [hind0 r, ↓reduceIte, zero_mul, zero_add]
            by_cases hrj : r = j
            · simp only [hrj, ↓reduceIte, ffUnpack_apply, Fin.eta]
            · simp only [hrj, ↓reduceIte, hl₁_act_zero r hrj, mul_zero]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_eq]
        have hdpre_bd : |ffUnpack dims w l₁ i j *
            ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val (Nat.le_of_lt hl₁_lt) j| ≤
            D_b * C_b * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := by
          rw [abs_mul, mul_comm (D_b * C_b)]
          exact mul_le_mul (abs_ffUnpack_le_norm_proj_colSet dims l₁ i j w) hl₁_act_j
            (abs_nonneg _) (norm_nonneg _)
        rw [pow_zero, mul_one]
        split_ifs with hlt
        · rw [abs_mul]
          calc |deriv σ _| * |ffUnpack dims w l₁ i j * _| ≤
                D_b * (D_b * C_b * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) :=
                mul_le_mul (hDb_w l₁.val hl₁_lt i) hdpre_bd (abs_nonneg _)
                  (zero_le_one.trans hDb1)
            _ = D_b ^ 2 * C_b * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := by ring
        · calc |ffUnpack dims w l₁ i j * _| ≤
                D_b * C_b * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := hdpre_bd
            _ ≤ D_b * (D_b * C_b * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) :=
                le_mul_of_one_le_left (by positivity) hDb1
            _ = D_b ^ 2 * C_b * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := by ring
      | succ k ihk =>
        intro l hlk h_eq i
        let lp : ℕ := (l₁.val + 1) + k
        have hl_eq : l = lp + 1 := by omega
        subst hl_eq
        have hlp_lt : lp < M := by omega
        let lpf : Fin M := ⟨lp, hlp_lt⟩
        have hind0 : ∀ r : Fin (dims ⟨lp, by omega⟩),
            ffIdxEquiv dims ⟨⟨lp, by omega⟩, (i, r)⟩ ≠ idx := fun r heq ↦ by
          have h1 : (⟨lpf, (i, r)⟩ : FFWeightIdx dims) = ⟨l₀, (j, r₀)⟩ := by
            rw [← hidx_symm]
            have heq' : ffIdxEquiv dims ⟨lpf, (i, r)⟩ = idx := by
              simpa only [Fin.eta] using heq
            exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
          have h2 : lpf = l₀ := (Sigma.mk.inj_iff.mp h1).1
          have h3 : lp = l₀.val := congrArg Fin.val h2
          have : l₀.val = m.val := rfl
          have : l₁.val = m.val + 1 := rfl
          omega
        rw [ffLayerActDeriv_succ]
        dsimp only
        have hdpre_bd : |∑ r : Fin (dims ⟨lp, by omega⟩),
            ((if ffIdxEquiv dims ⟨⟨lp, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
              ffLayerAct σ (ffUnpack dims w) x lp (Nat.le_of_succ_le hlk) r +
              ffUnpack dims w ⟨lp, by omega⟩ i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_succ_le hlk) r)| ≤
            ((maxDim : ℝ) * max R 1 + 1) *
              ((D_b ^ 2 * C_b) * stepMul ^ k * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) := by
          have hsum_eq : (∑ r : Fin (dims ⟨lp, by omega⟩),
              ((if ffIdxEquiv dims ⟨⟨lp, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
                ffLayerAct σ (ffUnpack dims w) x lp (Nat.le_of_succ_le hlk) r +
                ffUnpack dims w ⟨lp, by omega⟩ i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_succ_le hlk) r)) =
              ∑ r : Fin (dims lpf.castSucc), ffUnpack dims w lpf i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [hind0 r, ↓reduceIte, zero_mul, zero_add]
            dsimp only [lpf]
          rw [hsum_eq]
          calc |∑ r : Fin (dims lpf.castSucc), ffUnpack dims w lpf i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r|
              ≤ ∑ r : Fin (dims lpf.castSucc), |ffUnpack dims w lpf i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ r : Fin (dims lpf.castSucc), |ffUnpack dims w lpf i r| *
                  |ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r| := by
                simp_rw [abs_mul]
            _ ≤ ∑ _r : Fin (dims lpf.castSucc), (max R 1) *
                  ((D_b ^ 2 * C_b) * stepMul ^ k *
                    ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) := by
                refine Finset.sum_le_sum fun r _ ↦ mul_le_mul
                  ((hW_entry lpf i r).trans (le_max_left R 1))
                  (ihk lp (Nat.le_of_lt hlp_lt) rfl r) (abs_nonneg _)
                  (le_max_of_le_right zero_le_one)
            _ = (dims lpf.castSucc : ℝ) * (max R 1) *
                  ((D_b ^ 2 * C_b) * stepMul ^ k * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ((maxDim : ℝ) * max R 1 + 1) *
                  ((D_b ^ 2 * C_b) * stepMul ^ k * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) := by
                have hdim : (dims lpf.castSucc : ℝ) * max R 1 ≤ (maxDim : ℝ) * max R 1 + 1 := by
                  have hle := hdim_cast lpf
                  have : (dims lpf.castSucc : ℝ) * max R 1 ≤ (maxDim : ℝ) * max R 1 :=
                    mul_le_mul_of_nonneg_right hle (le_max_of_le_right zero_le_one)
                  linarith
                exact mul_le_mul_of_nonneg_right hdim (by positivity)
        have hgoal_eq : (D_b ^ 2 * C_b) * stepMul ^ (k + 1) *
              ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ =
            D_b * (((maxDim : ℝ) * max R 1 + 1) *
              ((D_b ^ 2 * C_b) * stepMul ^ k * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖)) := by
          rw [pow_succ]; dsimp [stepMul]; ring
        rw [hgoal_eq]
        split_ifs with hlt
        · rw [abs_mul]
          exact mul_le_mul (hDb_w lp hlp_lt i) hdpre_bd (abs_nonneg _) (zero_le_one.trans hDb1)
        · exact hdpre_bd.trans (le_mul_of_one_le_left (by positivity) hDb1)
    exact hk_rec (l - (l₁.val + 1)) l hl (by omega) i
  have hcol_step : ∀ (idx : Fin (ffTotalDim dims)), idx ∈ ffLayerColSet dims l₁ j →
      ∀ (l : ℕ) (hl : l ≤ M), l₁.val + 1 ≤ l →
        ∀ i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩),
          |ffLayerActDeriv σ (ffUnpack dims w) x idx l hl i| ≤
            (K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ (l - (l₁.val + 1)) *
              ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
    intro idx hidx_mem
    obtain ⟨q₀, hq₀⟩ := mem_ffLayerColSet_iff.mp hidx_mem
    have hidx_symm : (ffIdxEquiv dims).symm idx = ⟨l₁, (q₀, j)⟩ := by
      rw [← hq₀]; exact Equiv.symm_apply_apply _ _
    have hzero_l₁ : ∀ i, ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
        (Nat.le_of_lt l₁.isLt) i = 0 :=
      ffLayerActDeriv_eq_zero_of_le σ (ffUnpack dims w) x hidx_symm l₁.val
        (Nat.le_of_lt l₁.isLt) le_rfl
    intro l hl hge i
    have hk_rec : ∀ (k l : ℕ) (hl : l ≤ M), l = (l₁.val + 1) + k →
        ∀ i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩),
          |ffLayerActDeriv σ (ffUnpack dims w) x idx l hl i| ≤
            (K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ k *
              ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
      intro k
      induction k with
      | zero =>
        intro l hlk h_eq i
        have hl_eq : l = l₁.val + 1 := by omega
        subst hl_eq
        have hl₁_lt : l₁.val < M := l₁.isLt
        rw [ffLayerActDeriv_succ]
        dsimp only
        have hdpre_bd : |∑ r : Fin (dims ⟨l₁.val, by omega⟩),
            ((if ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
              ffLayerAct σ (ffUnpack dims w) x l₁.val (Nat.le_of_succ_le hlk) r +
              ffUnpack dims w ⟨l₁.val, by omega⟩ i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
                  (Nat.le_of_succ_le hlk) r)| ≤
            K_σ * (maxDim : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
          by_cases hiq : i = q₀
          · subst hiq
            have hterm : ∀ r : Fin (dims ⟨l₁.val, by omega⟩),
                ((if ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
                  ffLayerAct σ (ffUnpack dims w) x l₁.val (Nat.le_of_succ_le hlk) r +
                  ffUnpack dims w ⟨l₁.val, by omega⟩ i r *
                    ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
                      (Nat.le_of_succ_le hlk) r) =
                  if r = j then
                    ffLayerAct σ (ffUnpack dims w) x l₁.val (Nat.le_of_lt hl₁_lt) r else 0 := by
              intro r
              rw [hzero_l₁ r, mul_zero, add_zero]
              by_cases hrj : r = j
              · have heq : ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, j)⟩ = idx := by
                  simpa only [Fin.eta] using hq₀
                simp only [hrj, heq, ↓reduceIte, one_mul]
              · have hneq : ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ ≠ idx := fun heq ↦ by
                  have h1 : (⟨l₁, (i, r)⟩ : FFWeightIdx dims) = ⟨l₁, (i, j)⟩ := by
                    rw [← hidx_symm]
                    have heq' : ffIdxEquiv dims ⟨l₁, (i, r)⟩ = idx := by
                      simpa only [Fin.eta] using heq
                    exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
                  have hpair : (i, r) = (i, j) := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
                  exact hrj (Prod.mk.inj hpair).2
                simp only [hrj, hneq, ↓reduceIte, zero_mul]
            simp_rw [hterm]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hsig := hsig_w l₀ hl₁_lt j
            have hdim : (dims l₀.castSucc : ℝ) ≤ (maxDim : ℝ) := hdim_cast l₀
            have hK_nn : 0 ≤ K_σ := zero_le_one.trans hKσ1
            have hCb_nn : 0 ≤ C_b := zero_le_one.trans hCb1
            calc |ffLayerAct σ (ffUnpack dims w) x (l₀.val + 1) (Nat.le_of_lt hl₁_lt) j|
                ≤ K_σ * (dims l₀.castSucc : ℝ) * C_b *
                    ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := hsig
              _ ≤ K_σ * (maxDim : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
                  gcongr
          · have hzero_sum : (∑ r : Fin (dims ⟨l₁.val, by omega⟩),
                ((if ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
                  ffLayerAct σ (ffUnpack dims w) x l₁.val (Nat.le_of_succ_le hlk) r +
                  ffUnpack dims w ⟨l₁.val, by omega⟩ i r *
                    ffLayerActDeriv σ (ffUnpack dims w) x idx l₁.val
                      (Nat.le_of_succ_le hlk) r)) = 0 := by
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              rw [hzero_l₁ r, mul_zero, add_zero]
              have hneq : ffIdxEquiv dims ⟨⟨l₁.val, by omega⟩, (i, r)⟩ ≠ idx := fun heq ↦ by
                have h1 : (⟨l₁, (i, r)⟩ : FFWeightIdx dims) = ⟨l₁, (q₀, j)⟩ := by
                  rw [← hidx_symm]
                  have heq' : ffIdxEquiv dims ⟨l₁, (i, r)⟩ = idx := by
                    simpa only [Fin.eta] using heq
                  exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
                have hpair : (i, r) = (q₀, j) := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
                exact hiq (Prod.mk.inj hpair).1
              simp only [hneq, ↓reduceIte, zero_mul]
            rw [hzero_sum, abs_zero]
            positivity
        rw [pow_zero, mul_one]
        split_ifs with hlt
        · rw [abs_mul]
          calc |deriv σ _| * |∑ r : Fin (dims ⟨l₁.val, by omega⟩), _| ≤
                D_b * (K_σ * (maxDim : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) :=
                mul_le_mul (hDb_w l₁.val hl₁_lt i) hdpre_bd (abs_nonneg _)
                  (zero_le_one.trans hDb1)
            _ = K_σ * (maxDim : ℝ) * C_b * D_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
                ring
        · calc |∑ r : Fin (dims ⟨l₁.val, by omega⟩), _| ≤
                K_σ * (maxDim : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := hdpre_bd
            _ ≤ D_b * (K_σ * (maxDim : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) :=
                le_mul_of_one_le_left (by positivity) hDb1
            _ = K_σ * (maxDim : ℝ) * C_b * D_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
                ring
      | succ k ihk =>
        intro l hlk h_eq i
        let lp : ℕ := (l₁.val + 1) + k
        have hl_eq : l = lp + 1 := by omega
        subst hl_eq
        have hlp_lt : lp < M := by omega
        let lpf : Fin M := ⟨lp, hlp_lt⟩
        have hind0 : ∀ r : Fin (dims ⟨lp, by omega⟩),
            ffIdxEquiv dims ⟨⟨lp, by omega⟩, (i, r)⟩ ≠ idx := fun r heq ↦ by
          have h1 : (⟨lpf, (i, r)⟩ : FFWeightIdx dims) = ⟨l₁, (q₀, j)⟩ := by
            rw [← hidx_symm]
            have heq' : ffIdxEquiv dims ⟨lpf, (i, r)⟩ = idx := by
              simpa only [Fin.eta] using heq
            exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq'.symm).symm
          have h2 : lpf = l₁ := (Sigma.mk.inj_iff.mp h1).1
          have h3 : lp = l₁.val := congrArg Fin.val h2
          omega
        rw [ffLayerActDeriv_succ]
        dsimp only
        have hdpre_bd : |∑ r : Fin (dims ⟨lp, by omega⟩),
            ((if ffIdxEquiv dims ⟨⟨lp, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
              ffLayerAct σ (ffUnpack dims w) x lp (Nat.le_of_succ_le hlk) r +
              ffUnpack dims w ⟨lp, by omega⟩ i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_succ_le hlk) r)| ≤
            ((maxDim : ℝ) * max R 1 + 1) *
              ((K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ k *
                ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) := by
          have hsum_eq : (∑ r : Fin (dims ⟨lp, by omega⟩),
              ((if ffIdxEquiv dims ⟨⟨lp, by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
                ffLayerAct σ (ffUnpack dims w) x lp (Nat.le_of_succ_le hlk) r +
                ffUnpack dims w ⟨lp, by omega⟩ i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_succ_le hlk) r)) =
              ∑ r : Fin (dims lpf.castSucc), ffUnpack dims w lpf i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [hind0 r, ↓reduceIte, zero_mul, zero_add]
            dsimp only [lpf]
          rw [hsum_eq]
          calc |∑ r : Fin (dims lpf.castSucc), ffUnpack dims w lpf i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r|
              ≤ ∑ r : Fin (dims lpf.castSucc), |ffUnpack dims w lpf i r *
                  ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ r : Fin (dims lpf.castSucc), |ffUnpack dims w lpf i r| *
                  |ffLayerActDeriv σ (ffUnpack dims w) x idx lp (Nat.le_of_lt hlp_lt) r| := by
                simp_rw [abs_mul]
            _ ≤ ∑ _r : Fin (dims lpf.castSucc), (max R 1) *
                  ((K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ k *
                    ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) := by
                refine Finset.sum_le_sum fun r _ ↦ mul_le_mul
                  ((hW_entry lpf i r).trans (le_max_left R 1))
                  (ihk lp (Nat.le_of_lt hlp_lt) rfl r) (abs_nonneg _)
                  (le_max_of_le_right zero_le_one)
            _ = (dims lpf.castSucc : ℝ) * (max R 1) *
                  ((K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ k *
                    ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ((maxDim : ℝ) * max R 1 + 1) *
                  ((K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ k *
                    ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) := by
                have hdim : (dims lpf.castSucc : ℝ) * max R 1 ≤ (maxDim : ℝ) * max R 1 + 1 := by
                  have hle := hdim_cast lpf
                  have : (dims lpf.castSucc : ℝ) * max R 1 ≤ (maxDim : ℝ) * max R 1 :=
                    mul_le_mul_of_nonneg_right hle (le_max_of_le_right zero_le_one)
                  linarith
                exact mul_le_mul_of_nonneg_right hdim (by positivity)
        have hgoal_eq : (K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ (k + 1) *
              ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ =
            D_b * (((maxDim : ℝ) * max R 1 + 1) *
              ((K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ k *
                ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖)) := by
          rw [pow_succ]; dsimp [stepMul]; ring
        rw [hgoal_eq]
        split_ifs with hlt
        · rw [abs_mul]
          exact mul_le_mul (hDb_w lp hlp_lt i) hdpre_bd (abs_nonneg _) (zero_le_one.trans hDb1)
        · exact hdpre_bd.trans (le_mul_of_one_le_left (by positivity) hDb1)
    exact hk_rec (l - (l₁.val + 1)) l hl (by omega) i
  have hm_le : l₁.val + 1 ≤ M := by have : l₁.val = m.val + 1 := rfl; omega
  have hpow_le : stepMul ^ (M - (l₁.val + 1)) ≤ stepMul ^ M :=
    pow_le_pow_right₀ hstep1 (Nat.sub_le M _)
  constructor
  · intro idx hidx
    rw [ffNet_grad_apply hlast hσ x w idx]
    have h1 := hrow_step idx hidx M le_rfl hm_le
      ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc (D_b ^ 2 * C_b) * stepMul ^ (M - (l₁.val + 1))
        ≤ (D_b ^ 2 * C_b) * stepMul ^ M := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ boundFactor := by
          dsimp [boundFactor]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro idx hidx
    rw [ffNet_grad_apply hlast hσ x w idx]
    have h1 := hcol_step idx hidx M le_rfl hm_le
      ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc (K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ (M - (l₁.val + 1))
        ≤ (K_σ * (maxDim : ℝ) * C_b * D_b) * stepMul ^ M :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ boundFactor := by
          dsimp [boundFactor]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end CoordGradBounds

/-! ### 2. Zero-Preserving Subsets Theorem (`zp_subs_ff`) -/

section ZeroPreservingTheorem

/-- **Lemma `zp_subs_ff`** (`sample.tex` `\label{zp_subs_ff}`): for any $M$-layer feed-forward
network ($M \ge 2$) with $C^1$ activation satisfying $\sigma(0) = 0$ and any smooth convex loss,
every union of paired incoming row weights $W_l[j, :]$ and outgoing column weights $W_{l+1}[:, j]$
over hidden-neuron subsets $\mathcal{S}_l$ forms a zero-preserving subset. -/
theorem zp_subs_ff {M n : ℕ} (hM : 2 ≤ M) {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ0 : σ 0 = 0)
    {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ} (hℓ : IsSmoothConvexLoss ℓ y)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (S : ∀ l : Fin (M - 1), Finset (Fin (dims ⟨l.val + 1, by omega⟩))) :
    IsZeroPreservingSubset (fun z w ↦ ffNet hlast σ z w) x y ℓ (ffZeroPreservingSet dims S) := by
  let H : EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (ffTotalDim dims)) → ℝ :=
    fun z w ↦ ffNet hlast σ z w
  intro a b u ha hb hu hz0 t ht
  have hu_cont : ContinuousOn u (Icc a b) := hu.continuousOn
  have hcomp_ab : IsCompact (Icc a b) := isCompact_Icc
  have hne_ab : (Icc a b).Nonempty := ⟨0, ⟨ha, hb⟩⟩
  obtain ⟨tmax, _, htmax⟩ := hcomp_ab.exists_isMaxOn hne_ab (hu_cont.norm)
  let R : ℝ := max ‖u tmax‖ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hu_ball : ∀ s ∈ Icc a b, u s ∈ closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims))) R :=
    fun s hs ↦ mem_closedBall_zero_iff.mpr ((htmax hs).trans (le_max_left _ _))
  have hK_i : ∀ i : Fin n, ∃ K_i ≥ (0 : ℝ), ∀ (m : Fin (M - 1))
      (j : Fin (dims ⟨m.val + 1, by omega⟩))
      (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))), w ∈ closedBall 0 R →
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      (∀ idx ∈ ffLayerRowSet dims l₀ j,
        |(∇ (H (x i)) w) idx| ≤ K_i * ‖projZeroSub (ffLayerColSet dims l₁ j) w‖) ∧
      (∀ idx ∈ ffLayerColSet dims l₁ j,
        |(∇ (H (x i)) w) idx| ≤ K_i * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) :=
    fun i ↦ ffNet_coord_grad_bounds_on_closedBall hM hlast hσ hσ0 (x i) hR
  choose K_i hK_i0 hK_i using hK_i
  have hL_i : ∀ i : Fin n, ∃ L_i ≥ (0 : ℝ),
      ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims))) R,
        |deriv (fun p ↦ ℓ p (y i)) (H (x i) w)| ≤ L_i := fun i ↦ by
    have hcont : ContinuousOn (fun w ↦ |deriv (fun p ↦ ℓ p (y i)) (H (x i) w)|)
        (closedBall 0 R) := by
      have hc1 : Continuous (fun p ↦ deriv (fun q ↦ ℓ q (y i)) p) :=
        ((hℓ.contDiff_one i).continuous_deriv le_rfl)
      have hc2 : Continuous (H (x i)) := (ffNet_contDiff_one hlast hσ (x i)).continuous
      exact (hc1.comp hc2).abs.continuousOn
    obtain ⟨wmax, _, hwmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims)))
      R).exists_isMaxOn ⟨0, mem_closedBall_self hR⟩ hcont
    exact ⟨max |deriv (fun p ↦ ℓ p (y i)) (H (x i) wmax)| 0, le_max_right _ _,
      fun w hw ↦ (hwmax hw).trans (le_max_left _ _)⟩
  choose L_i hL_i0 hL_i using hL_i
  let N := ffTotalDim dims
  let B_pair : ℝ := ∑ i : Fin n, L_i i * (N : ℝ) * K_i i
  have hB_nn : 0 ≤ B_pair :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hL_i0 i) (Nat.cast_nonneg N)) (hK_i0 i)
  have hpair_vanish : ∀ (m : Fin (M - 1)) j, j ∈ S m →
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      ∀ s ∈ Icc a b,
        ‖projZeroSub (ffLayerRowSet dims l₀ j) (u s)‖ = 0 ∧
        ‖projZeroSub (ffLayerColSet dims l₁ j) (u s)‖ = 0 := by
    intro m j hj l₀ l₁
    let Rset := ffLayerRowSet dims l₀ j
    let Cset := ffLayerColSet dims l₁ j
    let V : ℝ → ℝ := fun s ↦ ‖projZeroSub Rset (u s)‖ ^ 2 + ‖projZeroSub Cset (u s)‖ ^ 2
    have hV_deriv_bd : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ‖projZeroSub Rset (trainingLossGrad H x y ℓ w)‖ ≤ B_pair * ‖projZeroSub Cset w‖ ∧
        ‖projZeroSub Cset (trainingLossGrad H x y ℓ w)‖ ≤ B_pair * ‖projZeroSub Rset w‖ := by
      intro w hw
      have hsub_le : ∀ (A Bset : Finset (Fin N)),
          (∀ i : Fin n, ∀ idx ∈ A, |(∇ (H (x i)) w) idx| ≤ K_i i * ‖projZeroSub Bset w‖) →
          ‖projZeroSub A (trainingLossGrad H x y ℓ w)‖ ≤ B_pair * ‖projZeroSub Bset w‖ := by
        intro A Bset hAB
        have hcomp_bd : ∀ idx ∈ A, |(trainingLossGrad H x y ℓ w) idx| ≤
            (∑ i : Fin n, L_i i * K_i i) * ‖projZeroSub Bset w‖ := fun idx hidx ↦ by
          have hsum_idx : (trainingLossGrad H x y ℓ w) idx =
              ∑ i : Fin n, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) * (∇ (H (x i)) w) idx := by
            rw [trainingLossGrad_apply]
            have hm := map_sum (EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
              (fun i : Fin n ↦ deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w)
              Finset.univ
            change (∑ i : Fin n,
                deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w) idx =
              ∑ i : Fin n,
                (deriv (fun u ↦ ℓ u (y i)) (H (x i) w) • ∇ (H (x i)) w) idx at hm
            simpa only [PiLp.smul_apply, smul_eq_mul] using hm
          rw [hsum_idx]
          calc |∑ i : Fin n, deriv (fun u ↦ ℓ u (y i)) (H (x i) w) * (∇ (H (x i)) w) idx|
              ≤ ∑ i : Fin n, |deriv (fun u ↦ ℓ u (y i)) (H (x i) w) * (∇ (H (x i)) w) idx| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin n, |deriv (fun u ↦ ℓ u (y i)) (H (x i) w)| * |(∇ (H (x i)) w) idx| := by
                simp_rw [abs_mul]
            _ ≤ ∑ i : Fin n, L_i i * (K_i i * ‖projZeroSub Bset w‖) := by
                refine Finset.sum_le_sum fun i _ ↦
                  mul_le_mul (hL_i i w hw) (hAB i idx hidx) (abs_nonneg _) (hL_i0 i)
            _ = (∑ i : Fin n, L_i i * K_i i) * ‖projZeroSub Bset w‖ := by
                simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
        have hsq_le : ‖projZeroSub A (trainingLossGrad H x y ℓ w)‖ ^ 2 ≤
            (B_pair * ‖projZeroSub Bset w‖) ^ 2 := by
          rw [norm_projZeroSub_sq]
          have hcard : (A.card : ℝ) ≤ (N : ℝ) ^ 2 := by
            have h1 : (A.card : ℝ) ≤ (N : ℝ) :=
              Nat.cast_le.mpr (le_trans (Finset.card_le_univ A) (by simp [N]))
            by_cases hN0 : N = 0
            · have hA0 : A.card = 0 := by
                have h := Finset.card_le_univ A; simp only [Fintype.card_fin, hN0] at h; omega
              simp [hA0, hN0]
            · have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN0)
              nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
          have hB_eq : (N : ℝ) * ∑ i : Fin n, L_i i * K_i i = B_pair := by
            dsimp [B_pair]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          calc ∑ idx ∈ A, ((trainingLossGrad H x y ℓ w) idx) ^ 2
              ≤ ∑ _idx ∈ A, ((∑ i : Fin n, L_i i * K_i i) * ‖projZeroSub Bset w‖) ^ 2 := by
                refine Finset.sum_le_sum fun idx hidx ↦ ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_bd idx hidx) 2
            _ = (A.card : ℝ) * ((∑ i : Fin n, L_i i * K_i i) * ‖projZeroSub Bset w‖) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) ^ 2 * ((∑ i : Fin n, L_i i * K_i i) * ‖projZeroSub Bset w‖) ^ 2 :=
                mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
            _ = (B_pair * ‖projZeroSub Bset w‖) ^ 2 := by rw [← mul_pow, ← mul_assoc, hB_eq]
        nlinarith [norm_nonneg (projZeroSub A (trainingLossGrad H x y ℓ w)),
          mul_nonneg hB_nn (norm_nonneg (projZeroSub Bset w))]
      exact ⟨hsub_le Rset Cset fun i idx hidx ↦ (hK_i i m j w hw).1 idx hidx,
        hsub_le Cset Rset fun i idx hidx ↦ (hK_i i m j w hw).2 idx hidx⟩
    have hR0 : ‖projZeroSub Rset (u 0)‖ = 0 := by
      rw [norm_projZeroSub_eq_zero_iff]
      intro idx hidx
      exact norm_projZeroSub_eq_zero_iff.mp hz0 idx
        (mem_ffZeroPreservingSet_iff.mpr ⟨m, j, hj, Or.inl hidx⟩)
    have hC0 : ‖projZeroSub Cset (u 0)‖ = 0 := by
      rw [norm_projZeroSub_eq_zero_iff]
      intro idx hidx
      exact norm_projZeroSub_eq_zero_iff.mp hz0 idx
        (mem_ffZeroPreservingSet_iff.mpr ⟨m, j, hj, Or.inr hidx⟩)
    have hV0 : V 0 = 0 := by simp [V, hR0, hC0]
    have hV_gronwall : ∀ {a' b' : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin N)},
        a' ≤ b' → ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a' b' γ ∨
          ODE.IsLocalODESolIcc (fun w ↦ trainingLossGrad H x y ℓ w) univ a' b' γ →
        (∀ s ∈ Icc a' b', γ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R) →
        ‖projZeroSub Rset (γ a')‖ ^ 2 + ‖projZeroSub Cset (γ a')‖ ^ 2 = 0 →
        ∀ s ∈ Icc a' b',
          ‖projZeroSub Rset (γ s)‖ ^ 2 + ‖projZeroSub Cset (γ s)‖ ^ 2 ≤ 0 := by
      intro a' b' γ _ hsol hγ_ball hγ0 s hs
      let W : ℝ → ℝ := fun τ ↦ ‖projZeroSub Rset (γ τ)‖ ^ 2 + ‖projZeroSub Cset (γ τ)‖ ^ 2
      have hcont_γ : ContinuousOn γ (Icc a' b') := by
        rcases hsol with h1 | h2
        · exact h1.continuousOn
        · exact h2.continuousOn
      have hW_cont : ContinuousOn W (Icc a' b') :=
        ((projZeroSubCLM Rset).continuous.comp_continuousOn hcont_γ).norm.pow 2 |>.add
          (((projZeroSubCLM Cset).continuous.comp_continuousOn hcont_γ).norm.pow 2)
      have hstep : ∀ τ ∈ Ico a' b', ∃ W' : ℝ,
          HasDerivWithinAt W W' (Ici τ) τ ∧ W' ≤ -(-(2 * B_pair)) * W τ := fun τ hτ ↦ by
        have hτ_ball : γ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
          hγ_ball τ (Ico_subset_Icc_self hτ)
        obtain ⟨hbdR, hbdC⟩ := hV_deriv_bd (γ τ) hτ_ball
        have hderiv_γ : HasDerivWithinAt γ (-trainingLossGrad H x y ℓ (γ τ)) (Ici τ) τ ∨
            HasDerivWithinAt γ (trainingLossGrad H x y ℓ (γ τ)) (Ici τ) τ := by
          rcases hsol with h1 | h2
          · exact Or.inl (h1.hasDerivWithinAt_Ici hτ)
          · exact Or.inr (h2.hasDerivWithinAt_Ici hτ)
        have hinner_bd : ∀ {v : EuclideanSpace ℝ (Fin N)},
            v = -trainingLossGrad H x y ℓ (γ τ) ∨ v = trainingLossGrad H x y ℓ (γ τ) →
            HasDerivWithinAt γ v (Ici τ) τ →
            HasDerivWithinAt W
              (2 * ⟪projZeroSub Rset (γ τ), projZeroSub Rset v⟫_ℝ +
                2 * ⟪projZeroSub Cset (γ τ), projZeroSub Cset v⟫_ℝ) (Ici τ) τ ∧
            2 * ⟪projZeroSub Rset (γ τ), projZeroSub Rset v⟫_ℝ +
              2 * ⟪projZeroSub Cset (γ τ), projZeroSub Cset v⟫_ℝ ≤
              -(-(2 * B_pair)) * W τ := by
          intro v hv hdv
          have hdR : HasDerivWithinAt (fun u' ↦ ‖projZeroSub Rset (γ u')‖ ^ 2)
              (2 * ⟪projZeroSub Rset (γ τ), projZeroSub Rset v⟫_ℝ) (Ici τ) τ :=
            ODE.hasDerivWithinAt_norm_sq
              (((projZeroSubCLM Rset).hasFDerivAt.comp_hasDerivWithinAt τ hdv))
          have hdC : HasDerivWithinAt (fun u' ↦ ‖projZeroSub Cset (γ u')‖ ^ 2)
              (2 * ⟪projZeroSub Cset (γ τ), projZeroSub Cset v⟫_ℝ) (Ici τ) τ :=
            ODE.hasDerivWithinAt_norm_sq
              (((projZeroSubCLM Cset).hasFDerivAt.comp_hasDerivWithinAt τ hdv))
          refine ⟨hdR.add hdC, ?_⟩
          have hvR : ‖projZeroSub Rset v‖ ≤ B_pair * ‖projZeroSub Cset (γ τ)‖ := by
            rcases hv with rfl | rfl
            · simpa only [projZeroSub_neg, norm_neg] using hbdR
            · exact hbdR
          have hvC : ‖projZeroSub Cset v‖ ≤ B_pair * ‖projZeroSub Rset (γ τ)‖ := by
            rcases hv with rfl | rfl
            · simpa only [projZeroSub_neg, norm_neg] using hbdC
            · exact hbdC
          have h1 : ⟪projZeroSub Rset (γ τ), projZeroSub Rset v⟫_ℝ ≤
              ‖projZeroSub Rset (γ τ)‖ * (B_pair * ‖projZeroSub Cset (γ τ)‖) :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hvR (norm_nonneg _))
          have h2 : ⟪projZeroSub Cset (γ τ), projZeroSub Cset v⟫_ℝ ≤
              ‖projZeroSub Cset (γ τ)‖ * (B_pair * ‖projZeroSub Rset (γ τ)‖) :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hvC (norm_nonneg _))
          have hcross : 2 * (‖projZeroSub Rset (γ τ)‖ * ‖projZeroSub Cset (γ τ)‖) ≤
              W τ := by
            dsimp [W]
            nlinarith [sq_nonneg (‖projZeroSub Rset (γ τ)‖ - ‖projZeroSub Cset (γ τ)‖)]
          calc 2 * ⟪projZeroSub Rset (γ τ), projZeroSub Rset v⟫_ℝ +
                2 * ⟪projZeroSub Cset (γ τ), projZeroSub Cset v⟫_ℝ
              ≤ 2 * (‖projZeroSub Rset (γ τ)‖ * (B_pair * ‖projZeroSub Cset (γ τ)‖)) +
                  2 * (‖projZeroSub Cset (γ τ)‖ * (B_pair * ‖projZeroSub Rset (γ τ)‖)) := by
                linarith
            _ = (2 * B_pair) * (2 * (‖projZeroSub Rset (γ τ)‖ * ‖projZeroSub Cset (γ τ)‖)) := by
                ring
            _ ≤ (2 * B_pair) * W τ := mul_le_mul_of_nonneg_left hcross (by positivity)
            _ = -(-(2 * B_pair)) * W τ := by ring
        rcases hderiv_γ with hd1 | hd2
        · exact ⟨_, hinner_bd (Or.inl rfl) hd1⟩
        · exact ⟨_, hinner_bd (Or.inr rfl) hd2⟩
      choose W' hW'_d hW'_le using fun τ (hτ : τ ∈ Ico a' b') ↦ hstep τ hτ
      have hres := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := W)
        (V' := fun τ ↦ if hτ : τ ∈ Ico a' b' then W' τ hτ else 0)
        (a := a') (b := b') (lam := -(2 * B_pair)) hW_cont
        (fun τ hτ ↦ by split_ifs; exact hW'_d τ hτ)
        (fun τ hτ ↦ by split_ifs; exact hW'_le τ hτ) hs
      simpa only [W, hγ0, zero_mul] using hres
    have hV_pos : ∀ s ∈ Icc 0 b, V s ≤ 0 :=
      hV_gronwall hb (Or.inl (hu.restrict_Icc ha hb le_rfl))
        (fun s hs ↦ hu_ball s ⟨ha.trans hs.1, hs.2⟩) hV0
    have hV_neg : ∀ s ∈ Icc a 0, V s ≤ 0 := by
      intro s hs
      let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ u (-τ)
      have hrev_full := hu.timeReverse
      have hrev : ODE.IsLocalODESolIcc (fun w ↦ trainingLossGrad H x y ℓ w) univ 0 (-a) γ := by
        have h1 := hrev_full.restrict_Icc (neg_nonpos.mpr hb) (neg_nonneg.mpr ha) le_rfl
        convert h1 using 1
        funext w; dsimp only [H]; simp only [Pi.neg_apply, neg_neg]
      have hγ_ball : ∀ τ ∈ Icc 0 (-a), γ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
        fun τ hτ ↦ hu_ball (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hb]⟩
      have hγ0 : ‖projZeroSub Rset (γ 0)‖ ^ 2 + ‖projZeroSub Cset (γ 0)‖ ^ 2 = 0 := by
        simpa [γ, V] using hV0
      have hres := hV_gronwall (neg_nonneg.mpr ha) (Or.inr hrev) hγ_ball hγ0 (-s)
        ⟨neg_nonneg.mpr hs.2, neg_le_neg hs.1⟩
      simpa [γ, V] using hres
    intro s hs
    have hVs_le : V s ≤ 0 := by
      rcases le_total s 0 with hs0 | hs0
      · exact hV_neg s ⟨hs.1, hs0⟩
      · exact hV_pos s ⟨hs0, hs.2⟩
    have hR_zero : ‖projZeroSub Rset (u s)‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖projZeroSub Rset (u s)‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖projZeroSub Cset (u s)‖ ^ 2 := sq_nonneg _
      dsimp [V] at hVs_le; linarith
    have hC_zero : ‖projZeroSub Cset (u s)‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖projZeroSub Rset (u s)‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖projZeroSub Cset (u s)‖ ^ 2 := sq_nonneg _
      dsimp [V] at hVs_le; linarith
    exact ⟨sq_eq_zero_iff.mp hR_zero, sq_eq_zero_iff.mp hC_zero⟩
  rw [norm_projZeroSub_eq_zero_iff]
  intro idx hidx
  obtain ⟨m, j, hj, hm_or⟩ := mem_ffZeroPreservingSet_iff.mp hidx
  obtain ⟨hR_t, hC_t⟩ := hpair_vanish m j hj t ht
  rcases hm_or with hR | hC
  · exact (norm_projZeroSub_eq_zero_iff.mp hR_t) idx hR
  · exact (norm_projZeroSub_eq_zero_iff.mp hC_t) idx hC

end ZeroPreservingTheorem

end Papers.arxiv_2502_15952
