module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03648.Defs
public import Papers.arxiv_2502_03648.SignChanges
public import Papers.arxiv_2502_03648.LinearReduction
public import Papers.arxiv_2502_03648.Monotonicity
public import Papers.arxiv_2502_03648.ZeroInvariance
public import Papers.arxiv_2502_03648.DroppingHelpers

public import Papers.arxiv_2502_03648.DroppingCases
import Papers.arxiv_2502_03648.LinearDynamicsHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strict Dropping of the Discrete Lyapunov Functional at Double Zeros

Formalizes Theorem 3.4 of Balázs and Garab (`arXiv:2502.03648`) for
all dimensions $N \ge 0$: if $x$ is a solution of `\eqref{eq:x_unidir}` on $I$, $t, \eta^2(t)
\in I$, $x_t$ does not vanish identically on the active delay domain $\mathbb{K}_{-\tau(t)}$, and
$x_t(i) = x_t(i + 1) = 0$ for some $i \in \{0, \dots, N\}$, then either
$V(x_t, -\tau(t)) = \infty$ or $V(x_{\eta^2(t)}, -\tau(\eta^2(t))) > V(x_t, -\tau(t))$.

## Main declarations

- `lyapunovVAt_strict_drop_of_double_zero`: Theorem 3.4 under the
  sharp non-vanishing hypothesis on $\mathbb{K}_{-\tau(t)}$.
- `lyapunovVAt_strict_drop_of_double_zero_of_hist`: literal-segment corollary assuming
  $t - r \in I$ and $x_t \ne 0 \in \mathcal{C}_{\mathbb{K}}$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 3.1, Theorem 3.4: `lyapunovVAt_strict_drop_of_double_zero`,
    `lyapunovVAt_strict_drop_of_double_zero_of_hist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section ZeroDimAndCase3

/-- Rolle/MVT sign-change increase for $N = 0$: if $y^0(t) = y^0(\eta(t)) = 0$ and $y^0$ is not
identically zero on $[\eta(t), t]$ with $\mathrm{sc}(y^0, [\eta(t), t]) = m$, then
$\mathrm{sc}(y^0, [\eta^2(t), \eta(t)]) \ge m + 1$. -/
private lemma signChanges_eta_ge_succ_of_zero_dim {sys : CyclicDDE 0} {t₀ t : ℝ}
    {x y : Fin 1 → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc (sys.η^[2] t) t) x t₀)
      (Icc (sys.η^[2] t) t) y)
    (hz_t : y 0 t = 0) (hz_η : y 0 (sys.η t) = 0)
    (hne : ∃ u ∈ Ioo (sys.η t) t, y 0 u ≠ 0) {m : ℕ}
    (hm : signChanges (y 0) (Icc (sys.η t) t) = (m : ℕ∞)) :
    ((m + 1 : ℕ) : ℕ∞) ≤ signChanges (y 0) (Icc (sys.η^[2] t) (sys.η t)) := by
  obtain ⟨hη_lt_t, hη2_lt_η, _, _, _⟩ := eta_iter2_bounds hdelay t
  have hsub_ηt : Icc (sys.η t) t ⊆ Icc (sys.η^[2] t) t := Icc_subset_Icc_left hη2_lt_η.le
  have hderiv_at : ∀ w ∈ Ioo (sys.η t) t,
      HasDerivAt (y 0)
        (rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 w * y 0 (sys.η w)) w := by
    intro w hw
    have hdw := ((hy.hasDerivWithinAt 0 w (hsub_ηt ⟨hw.1.le, hw.2.le⟩)).mono hsub_ηt).hasDerivAt
      (Icc_mem_nhds hw.1 hw.2)
    convert hdw using 1
    change _ = rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 w * nextCoord 0 sys.η y 0 w
    rw [nextCoord_last, coord_of_le _ le_rfl]; rfl
  have hc_same : ∀ v₁ v₂ : ℝ,
      0 < rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v₁ *
        rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v₂ := by
    intro v₁ v₂
    have h1 := delta_mul_rescaledCoeffC_pos sys (Icc (sys.η^[2] t) t) hf1 hf2 x t₀ v₁
    have h2 := delta_mul_rescaledCoeffC_pos sys (Icc (sys.η^[2] t) t) hf1 hf2 x t₀ v₂
    have hm := mul_pos h1 h2
    have hsq : sys.δ ^ 2 = 1 := by rcases hf2.1 with h | h <;> rw [h] <;> norm_num
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast] at hm
    have hid : (sys.δ * rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v₁) *
        (sys.δ * rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v₂) =
        sys.δ ^ 2 * (rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v₁ *
          rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v₂) := by ring
    rwa [hid, hsq, one_mul] at hm
  have hmvt_sign : ∀ {p q : ℝ} (hpq : p < q) (hp : sys.η t ≤ p) (hq : q ≤ t) {sgn : ℝ}
      (hdiff : 0 < sgn * (y 0 q - y 0 p)),
      ∃ v ∈ Ioo p q,
        0 < sgn * (rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v * y 0 (sys.η v)) := by
    intro p q hpq hp hq sgn hdiff
    have hsub_pq : Icc p q ⊆ Icc (sys.η t) t := Icc_subset_Icc hp hq
    obtain ⟨v, hv_Ioo, hv_eq⟩ := exists_hasDerivAt_eq_slope (y 0)
      (fun w ↦ rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 w * y 0 (sys.η w)) hpq
      ((hy.contDiffOn_coord 0).continuousOn.mono (hsub_pq.trans hsub_ηt))
      (fun w hw ↦ hderiv_at w ⟨hp.trans_lt hw.1, hw.2.trans_le hq⟩)
    refine ⟨v, hv_Ioo, ?_⟩
    rw [hv_eq]
    have hqp : 0 < q - p := sub_pos.mpr hpq
    rw [← mul_div_assoc]
    exact div_pos hdiff hqp
  -- Pick u : Fin (m + 1) → ℝ in (η(t), t) with strictly decreasing order, y 0 (u j) ≠ 0,
  -- and alternating consecutive products:
  have hex_u : ∃ u : Fin (m + 1) → ℝ,
      (∀ j : Fin (m + 1), u j ∈ Ioo (sys.η t) t) ∧
      (∀ j : Fin m, u j.succ < u j.castSucc) ∧
      (∀ j : Fin m, y 0 (u j.succ) * y 0 (u j.castSucc) < 0) ∧
      (∀ j : Fin (m + 1), y 0 (u j) ≠ 0) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨u₀, hu₀_Ioo, hu₀_ne⟩ := hne
      exact ⟨fun _ ↦ u₀, fun _ ↦ hu₀_Ioo, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun _ ↦ hu₀_ne⟩
    · obtain ⟨u, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges hm_pos hm.ge
      refine ⟨u, fun j ↦ ?_, halt.2.1, halt.2.2, fun j ↦ halt.ne_zero hm_pos j⟩
      have hj := halt.1 j
      refine ⟨lt_of_le_of_ne hj.1 fun heq ↦ halt.ne_zero hm_pos j (heq ▸ hz_η),
        lt_of_le_of_ne hj.2 fun heq ↦ halt.ne_zero hm_pos j (heq ▸ hz_t)⟩
  obtain ⟨u, hu_Ioo, hu_anti, hu_alt, hu_ne⟩ := hex_u
  -- Apply MVT on (u 0, t), each (u (j+1), u j), and (η(t), u (Fin.last m)):
  have hex_v : ∀ j : Fin (m + 2), ∃ v : ℝ,
      v ∈ Ioo (if h : j.val < m + 1 then u ⟨j.val, h⟩ else sys.η t)
        (if h : 0 < j.val then u ⟨j.val - 1, by omega⟩ else t) ∧
      (if h : 0 < j.val then
        0 < y 0 (u ⟨j.val - 1, by omega⟩) *
          (rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v * y 0 (sys.η v))
      else
        0 < (-y 0 (u 0)) *
          (rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 v * y 0 (sys.η v))) := by
    intro j
    by_cases hj0 : 0 < j.val
    · by_cases hjm : j.val < m + 1
      · have hlt : u ⟨j.val, hjm⟩ < u ⟨j.val - 1, by omega⟩ := by
          have h1 := hu_anti ⟨j.val - 1, by omega⟩
          have hs : (⟨j.val - 1, by omega⟩ : Fin m).succ = ⟨j.val, hjm⟩ := by
            ext; dsimp; omega
          rwa [hs] at h1
        have halt_j : y 0 (u ⟨j.val, hjm⟩) * y 0 (u ⟨j.val - 1, by omega⟩) < 0 := by
          have h1 := hu_alt ⟨j.val - 1, by omega⟩
          have hs : (⟨j.val - 1, by omega⟩ : Fin m).succ = ⟨j.val, hjm⟩ := by
            ext; dsimp; omega
          rwa [hs] at h1
        have hdiff : 0 < y 0 (u ⟨j.val - 1, by omega⟩) *
            (y 0 (u ⟨j.val - 1, by omega⟩) - y 0 (u ⟨j.val, hjm⟩)) := by
          have hsq : 0 < y 0 (u ⟨j.val - 1, by omega⟩) ^ 2 := sq_pos_of_ne_zero (hu_ne _)
          nlinarith
        obtain ⟨v, hv_Ioo, hv_pos⟩ := hmvt_sign hlt (hu_Ioo _).1.le (hu_Ioo _).2.le hdiff
        refine ⟨v, ?_, ?_⟩
        · rw [dite_eq_left hjm, dite_eq_left hj0]; exact hv_Ioo
        · rw [dite_eq_left hj0]; exact hv_pos
      · have hj_eq : j.val - 1 = m := by omega
        have hlast : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hj_eq
        have hdiff : 0 < y 0 (u (Fin.last m)) * (y 0 (u (Fin.last m)) - y 0 (sys.η t)) := by
          rw [hz_η, sub_zero]; exact mul_self_pos.mpr (hu_ne _)
        obtain ⟨v, hv_Ioo, hv_pos⟩ := hmvt_sign (hu_Ioo (Fin.last m)).1 le_rfl
          (hu_Ioo (Fin.last m)).2.le hdiff
        refine ⟨v, ?_, ?_⟩
        · rw [dite_eq_right hjm, dite_eq_left hj0, hlast]; exact hv_Ioo
        · rw [dite_eq_left hj0, hlast]; exact hv_pos
    · have hj_eq : j.val = 0 := by omega
      have hjm : j.val < m + 1 := by omega
      have h0 : (⟨j.val, hjm⟩ : Fin (m + 1)) = 0 := Fin.ext hj_eq
      have hdiff : 0 < (-y 0 (u 0)) * (y 0 t - y 0 (u 0)) := by
        rw [hz_t, zero_sub]; have := mul_self_pos.mpr (hu_ne 0); linarith
      obtain ⟨v, hv_Ioo, hv_pos⟩ := hmvt_sign (hu_Ioo 0).2 (hu_Ioo 0).1.le le_rfl hdiff
      refine ⟨v, ?_, ?_⟩
      · rw [dite_eq_left hjm, dite_eq_right hj0, h0]; exact hv_Ioo
      · rw [dite_eq_right hj0]; exact hv_pos
  choose v hv_Ioo hv_sign using hex_v
  have hv_in : ∀ j : Fin (m + 2), v j ∈ Ioo (sys.η t) t := by
    intro j
    have h := hv_Ioo j
    constructor
    · by_cases hjm : j.val < m + 1
      · rw [dite_eq_left hjm] at h; exact (hu_Ioo _).1.trans h.1
      · rw [dite_eq_right hjm] at h; exact h.1
    · by_cases hj0 : 0 < j.val
      · rw [dite_eq_left hj0] at h; exact h.2.trans (hu_Ioo _).2
      · rw [dite_eq_right hj0] at h; exact h.2
  have hv_anti : ∀ j : Fin (m + 1), v j.succ < v j.castSucc := by
    intro j
    have h1 := hv_Ioo j.succ
    have h2 := hv_Ioo j.castSucc
    have hs1 : 0 < j.succ.val := Nat.succ_pos j.val
    have hc2 : j.castSucc.val < m + 1 := j.isLt
    rw [dite_eq_left hs1] at h1
    rw [dite_eq_left hc2] at h2
    have hidx : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = ⟨j.castSucc.val, hc2⟩ :=
      Fin.ext (by simp)
    rw [hidx] at h1
    exact h1.2.trans h2.1
  have hv_alt : ∀ j : Fin (m + 1), y 0 (sys.η (v j.succ)) * y 0 (sys.η (v j.castSucc)) < 0 := by
    intro j
    set d₁ := rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 (v j.succ) * y 0 (sys.η (v j.succ))
    set d₂ := rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 (v j.castSucc) *
      y 0 (sys.η (v j.castSucc))
    have hd12 : d₁ * d₂ < 0 := by
      have hs1 := hv_sign j.succ
      have hs2 := hv_sign j.castSucc
      rw [dite_eq_left (show 0 < j.succ.val from Nat.succ_pos j.val)] at hs1
      by_cases hj0 : 0 < j.val
      · rw [dite_eq_left (show 0 < j.castSucc.val from hj0)] at hs2
        have hidx1 : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = ⟨j.val, j.isLt⟩ :=
          Fin.ext (by simp)
        have hidx2 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (m + 1)) = ⟨j.val - 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hidx1] at hs1
        rw [hidx2] at hs2
        change 0 < y 0 (u ⟨j.val, j.isLt⟩) * d₁ at hs1
        change 0 < y 0 (u ⟨j.val - 1, by omega⟩) * d₂ at hs2
        have halt_j : y 0 (u ⟨j.val, j.isLt⟩) * y 0 (u ⟨j.val - 1, by omega⟩) < 0 := by
          have h := hu_alt ⟨j.val - 1, by omega⟩
          have hs : (⟨j.val - 1, by omega⟩ : Fin m).succ = ⟨j.val, j.isLt⟩ := by
            ext; dsimp; omega
          rwa [hs] at h
        have hm := mul_neg_of_pos_of_neg (mul_pos hs1 hs2) halt_j
        have hid : ((y 0 (u ⟨j.val, j.isLt⟩) * d₁) * (y 0 (u ⟨j.val - 1, by omega⟩) * d₂)) *
            (y 0 (u ⟨j.val, j.isLt⟩) * y 0 (u ⟨j.val - 1, by omega⟩)) =
            (y 0 (u ⟨j.val, j.isLt⟩) ^ 2 * y 0 (u ⟨j.val - 1, by omega⟩) ^ 2) * (d₁ * d₂) := by
          ring
        rw [hid] at hm
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hge) hm
      · have hj_eq : j.val = 0 := by omega
        rw [dite_eq_right (show ¬ 0 < j.castSucc.val by simp [hj_eq])] at hs2
        have hidx1 : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [hj_eq])
        rw [hidx1] at hs1
        change 0 < y 0 (u 0) * d₁ at hs1
        change 0 < (-y 0 (u 0)) * d₂ at hs2
        have hm := mul_pos hs1 hs2
        have hid : (y 0 (u 0) * d₁) * ((-y 0 (u 0)) * d₂) = -(y 0 (u 0) ^ 2 * (d₁ * d₂)) := by ring
        rw [hid] at hm
        by_contra hge; push Not at hge
        have : 0 ≤ y 0 (u 0) ^ 2 * (d₁ * d₂) := mul_nonneg (sq_nonneg _) hge
        linarith
    have hc := hc_same (v j.succ) (v j.castSucc)
    have hid : d₁ * d₂ =
        (rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 (v j.succ) *
          rescaledCoeffC sys (Icc (sys.η^[2] t) t) x t₀ 0 (v j.castSucc)) *
        (y 0 (sys.η (v j.succ)) * y 0 (sys.η (v j.castSucc))) := by dsimp [d₁, d₂]; ring
    rw [hid] at hd12
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_nonneg hc.le hge) hd12
  let θ : Fin (m + 2) → ℝ := fun j ↦ sys.η (v j)
  have halt_θ : IsAltSeq (y 0) (Icc (sys.η^[2] t) (sys.η t)) (m + 1) θ := by
    refine ⟨fun j ↦ ?_, fun j ↦ hdelay.2.2.1 (hv_anti j), hv_alt⟩
    have hη2_eq : sys.η^[2] t = sys.η (sys.η t) := by simp [Function.iterate_succ_apply']
    rw [hη2_eq]
    exact ⟨(hdelay.2.2.1 (hv_in j).1).le, (hdelay.2.2.1 (hv_in j).2).le⟩
  exact natCast_le_signChanges_of_isAltSeq halt_θ

/-- If $\mathrm{sc}(\varphi, A) = k$ has the same parity as $V^\delta$ (even for $\delta = 1$, odd
for $\delta = -1$) and $\mathrm{sc}(\psi, B) \ge k + 1$, then $V(\varphi, A) < V(\psi, B)$. -/
lemma lyapunovV_lt_of_succ_le_of_parity {δ : ℝ} {φ ψ : ℝ → ℝ} {A B : Set ℝ} {k : ℕ}
    (hk : signChanges φ A = (k : ℕ∞)) (hB : ((k + 1 : ℕ) : ℕ∞) ≤ signChanges ψ B)
    (hpar : (δ = 1 ∧ Even k) ∨ (δ = -1 ∧ Odd k)) :
    lyapunovV δ φ A < lyapunovV δ ψ B := by
  rw [lyapunovV_def, lyapunovV_def, hk]
  rcases hpar with ⟨rfl, heven⟩ | ⟨rfl, hodd⟩
  · simp only [↓reduceIte]
    exact (vPlus_lt_vPlus_succ_of_even heven).trans_le (vPlus_mono hB)
  · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [ite_eq_right hne1]
    exact (vMinus_lt_vMinus_succ_of_odd hodd).trans_le (vMinus_mono hB)

/-- Walking up from a double zero `(i, i + 1)` in dimension $N \ge 1$ yields Case 1, Case 2, or
Case 3 (all coordinates from `i` through `N` and `v_η` vanish). -/
private lemma double_zero_trichotomy {N : ℕ} (hN : 1 ≤ N) (v : Fin (N + 1) → ℝ) (v_η : ℝ)
    {i : ℕ} (hi : i ≤ N) (hzi : v ⟨i, by omega⟩ = 0)
    (hzn : (if h : i < N then v ⟨i + 1, by omega⟩ else v_η) = 0) :
    (∃ (j : ℕ) (hj : j + 2 ≤ N), v ⟨j, by omega⟩ = 0 ∧ v ⟨j + 1, by omega⟩ = 0 ∧
      v ⟨j + 2, by omega⟩ ≠ 0) ∨
    (v ⟨N - 1, by omega⟩ = 0 ∧ v (Fin.last N) = 0 ∧ v_η ≠ 0) ∨
    ((∀ l : Fin (N + 1), i ≤ l.val → v l = 0) ∧ v_η = 0) := by
  classical
  by_cases hall : ∀ l : Fin (N + 1), i ≤ l.val → v l = 0
  · by_cases hvη : v_η = 0
    · exact Or.inr (Or.inr ⟨hall, hvη⟩)
    · right; left
      have hi_lt : i < N := by
        by_contra hge
        have hiN : i = N := by omega
        subst hiN
        simp only [lt_self_iff_false, ↓reduceDIte] at hzn
        exact hvη hzn
      exact ⟨hall ⟨N - 1, by omega⟩ (by dsimp; omega), hall (Fin.last N) hi, hvη⟩
  · left
    push Not at hall
    have hex : ∃ k : ℕ, ∃ hk : k ≤ N, i ≤ k ∧ v ⟨k, by omega⟩ ≠ 0 := by
      obtain ⟨l, hli, hne⟩ := hall
      exact ⟨l.val, Nat.le_of_lt_succ l.isLt, hli, hne⟩
    let k := Nat.find hex
    obtain ⟨hkN, hik, hkne⟩ := Nat.find_spec hex
    have hki : k ≠ i := fun h ↦ by
      have h1 : (⟨k, by omega⟩ : Fin (N + 1)) = ⟨i, by omega⟩ := Fin.ext h
      exact hkne (h1 ▸ hzi)
    have hi_lt : i < N := by omega
    rw [dite_eq_left hi_lt] at hzn
    have hki1 : k ≠ i + 1 := fun h ↦ by
      have h1 : (⟨k, by omega⟩ : Fin (N + 1)) = ⟨i + 1, by omega⟩ := Fin.ext h
      exact hkne (h1 ▸ hzn)
    have hk_ge : i + 2 ≤ k := by omega
    have hzero_lt : ∀ m : ℕ, (hm : m ≤ N) → i ≤ m → m < k → v ⟨m, by omega⟩ = 0 := by
      intro m hm him hmk
      by_contra hne
      exact Nat.find_min hex hmk ⟨hm, him, hne⟩
    refine ⟨k - 2, by omega, hzero_lt (k - 2) (by omega) (by omega) (by omega),
      ?_, ?_⟩
    · have h1 : (⟨k - 2 + 1, by omega⟩ : Fin (N + 1)) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1]; exact hzero_lt (k - 1) (by omega) (by omega) (by omega)
    · have h2 : (⟨k - 2 + 2, by omega⟩ : Fin (N + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [h2]

/-- Full $N = 0$ case of Theorem 3.4 on the rescaled linear solution $y$. -/
private lemma drop_zero_dim {sys : CyclicDDE 0} {t₀ t : ℝ}
    {x y : Fin 1 → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay)
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc (sys.η^[2] t) t) x t₀)
      (Icc (sys.η^[2] t) t) y)
    (hanti : ∀ {u v : ℝ}, u ∈ Icc (sys.η^[2] t) t → v ∈ Icc (sys.η^[2] t) t → u ≤ v →
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y v) (-sys.delay v) ≤
        lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y u) (-sys.delay u))
    (hfin_η2 : lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y (sys.η^[2] t))
      (-sys.delay (sys.η^[2] t)) < ⊤)
    (hz_t : y 0 t = 0) (hz_η : y 0 (sys.η t) = 0)
    (hne : ∃ s ∈ truncKSet (-sys.delay t) 0,
      extendByZero sys.r 0 (segment sys.r 0 y t) s ≠ 0) :
    lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y t) (-sys.delay t) <
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y (sys.η^[2] t))
        (-sys.delay (sys.η^[2] t)) := by
  let lsys := linearizedCyclicDDE sys (Icc (sys.η^[2] t) t) x t₀
  have hldelay : lsys.IsValidDelay := hdelay
  obtain ⟨hη_lt_t, hη2_lt_η, hη2_lt_t, hd_t_le, _⟩ := eta_iter2_bounds hdelay t
  have hη_mem : sys.η t ∈ Icc (sys.η^[2] t) t := ⟨hη2_lt_η.le, hη_lt_t.le⟩
  have hη2_mem : sys.η^[2] t ∈ Icc (sys.η^[2] t) t := left_mem_Icc.mpr hη2_lt_t.le
  have ht_mem : t ∈ Icc (sys.η^[2] t) t := right_mem_Icc.mpr hη2_lt_t.le
  have htr0 : ∀ a : ℝ, truncKSet a 0 = Icc a 0 := fun a ↦ by
    ext z; simp [truncKSet_def]
  have hsc_y0 : ∀ s ∈ Icc (sys.η^[2] t) t,
      signChangesAt sys.r 0 (segment sys.r 0 y s) (-sys.delay s) =
        signChanges (y 0) (Icc (sys.η s) s) := fun s hs ↦ by
    rw [signChangesAt_def, htr0]
    exact (signChanges_y0_Icc_eq_segment (sys := lsys) hldelay hy hs).symm
  have hsc_fin : ∀ s ∈ Icc (sys.η^[2] t) t,
      signChangesAt sys.r 0 (segment sys.r 0 y s) (-sys.delay s) < ⊤ := fun s hs ↦ by
    have hVs := lt_of_le_of_lt (hanti hη2_mem hs hs.1) hfin_η2
    rw [lyapunovVAt_def, lyapunovV_lt_top_iff] at hVs
    exact hVs
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hsc_fin t ht_mem).ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hsc_fin (sys.η t) hη_mem).ne
  have hm_eq : signChanges (y 0) (Icc (sys.η t) t) = (m : ℕ∞) := by
    rw [← hsc_y0 t ht_mem]; exact hm.symm
  have hk_eq : signChanges (y 0) (Icc (sys.η^[2] t) (sys.η t)) = (k : ℕ∞) := by
    have hη2_eq : sys.η (sys.η t) = sys.η^[2] t := by simp [Function.iterate_succ_apply']
    rw [← hη2_eq, ← hsc_y0 (sys.η t) hη_mem]; exact hk.symm
  have hne_Ioo : ∃ u ∈ Ioo (sys.η t) t, y 0 u ≠ 0 := by
    obtain ⟨s, hs, hs_ne⟩ := hne
    rw [htr0] at hs
    have hs_r : s ∈ Icc (-sys.r) 0 := ⟨by linarith [hs.1, hd_t_le], hs.2⟩
    rw [CyclicDDE.delay_def] at hs
    rw [segment_apply_Icc hdelay.1 0 (hy.continuousOn_Icc ht_mem) hs_r,
      coord_of_le _ le_rfl] at hs_ne
    refine ⟨t + s, ⟨lt_of_le_of_ne (by linarith [hs.1]) (fun h ↦ hs_ne (by rw [← h]; exact hz_η)),
      lt_of_le_of_ne (by linarith [hs.2]) (fun h ↦ hs_ne (by rw [h]; exact hz_t))⟩, hs_ne⟩
  have hkm : m + 1 ≤ k := by
    have h := signChanges_eta_ge_succ_of_zero_dim hf1 hf2 hdelay hy hz_t hz_η hne_Ioo hm_eq
    rw [hk_eq] at h
    exact Nat.cast_le.mp h
  by_cases hdrop_η : lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y t) (-sys.delay t) <
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y (sys.η t)) (-sys.delay (sys.η t))
  · exact lt_of_lt_of_le hdrop_η (hanti hη2_mem hη_mem hη2_lt_η.le)
  · have hV_eq_η : lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y t) (-sys.delay t) =
        lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 y (sys.η t)) (-sys.delay (sys.η t)) :=
      le_antisymm (hanti hη_mem ht_mem hη_lt_t.le) (not_lt.mp hdrop_η)
    have hpar_k : (sys.δ = 1 ∧ Even k) ∨ (sys.δ = -1 ∧ Odd k) := by
      rcases hf2.1 with hδ | hδ
      · rcases Nat.even_or_odd k with hev | hodd
        · exact Or.inl ⟨hδ, hev⟩
        · exfalso
          have hlt := lyapunovV_lt_of_succ_le_and_parity hf2.1 hm.symm hk.symm hkm
            (Or.inl ⟨hδ, hodd⟩)
          exact hdrop_η (by simpa only [lyapunovVAt_def] using hlt)
      · rcases Nat.even_or_odd k with hev | hodd
        · exfalso
          have hlt := lyapunovV_lt_of_succ_le_and_parity hf2.1 hm.symm hk.symm hkm
            (Or.inr ⟨hδ, hev⟩)
          exact hdrop_η (by simpa only [lyapunovVAt_def] using hlt)
        · exact Or.inr ⟨hδ, hodd⟩
    have hnon0_η : ∃ s ∈ Icc (sys.η^[2] t) (sys.η t), y 0 s ≠ 0 := by
      obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges (by omega : 1 ≤ k) hk_eq.ge
      exact ⟨θ 0, halt.1 0, halt.ne_zero (by omega) 0⟩
    obtain ⟨t_star, htstar_mem, hzero_right, hnon0_left⟩ :=
      exists_last_nonzero_tstar (sys := lsys) hldelay hy hz_η hnon0_η
    change t_star ∈ Ioc (sys.η^[2] t) (sys.η t) at htstar_mem
    change ∀ s ∈ Icc t_star (sys.η t), y 0 s = 0 at hzero_right
    have htstar_Icc : t_star ∈ Icc (sys.η^[2] t) t :=
      ⟨htstar_mem.1.le, htstar_mem.2.trans hη_lt_t.le⟩
    have hall0 : ∀ i : Fin 1, y i t_star = 0 := fun i ↦ by
      rw [Fin.eq_zero i]; exact hzero_right t_star (left_mem_Icc.mpr htstar_mem.2)
    obtain ⟨ε₀, σ', hε₀_pos, hε₀_gt, hσ', hη_weak, hη_strict⟩ :=
      exists_left_sign_at_eta_tstar hdelay hy (hsc_fin (sys.η^[2] t) hη2_mem) htstar_mem
        hall0 hnon0_left
    have hbw := backward_strict_sign_of_all_zero hf1 hf2 hdelay hy
      (Icc_subset_Icc hε₀_gt.le (htstar_mem.2.trans hη_lt_t.le)) hall0 hη_weak hη_strict 0 le_rfl
    have hbw0 : ∀ u ∈ Ico (t_star - ε₀) t_star, 0 < (-(sys.δ * σ')) * y 0 u := fun u hu ↦ by
      have h := hbw u hu; simpa using h
    have hδσ' : -(sys.δ * σ') = 1 ∨ -(sys.δ * σ') = -1 := by
      rcases hf2.1 with hδ | hδ <;> rcases hσ' with hσ | hσ <;> rw [hδ, hσ] <;> norm_num
    obtain ⟨k_star, hkstar⟩ := ENat.ne_top_iff_exists.mp (hsc_fin t_star htstar_Icc).ne
    have hkstar_eq : signChanges (y 0) (Icc (sys.η t_star) t_star) = (k_star : ℕ∞) := by
      rw [← hsc_y0 t_star htstar_Icc]; exact hkstar.symm
    have hk_le_kstar : k ≤ k_star := by
      obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges (by omega : 1 ≤ k) hk_eq.ge
      have hη_le_η2 : sys.η t_star ≤ sys.η^[2] t := by
        simpa [Function.iterate_succ_apply'] using hdelay.2.2.1.monotone htstar_mem.2
      have halt' : IsAltSeq (y 0) (Icc (sys.η t_star) t_star) k θ := by
        refine ⟨fun i ↦ ⟨hη_le_η2.trans (halt.1 i).1, ?_⟩, halt.2.1, halt.2.2⟩
        by_contra hgt; push Not at hgt
        exact halt.ne_zero (by omega) i (hzero_right (θ i) ⟨hgt.le, (halt.1 i).2⟩)
      have hle := natCast_le_signChanges_of_isAltSeq halt'
      rw [hkstar_eq] at hle; exact Nat.cast_le.mp hle
    by_cases hk_lt : k < k_star
    · have hB : ((k + 1 : ℕ) : ℕ∞) ≤
          signChanges (extendByZero sys.r 0 (segment sys.r 0 y t_star))
            (truncKSet (-sys.delay t_star) 0) := by
        rw [← signChangesAt_def, ← hkstar]; exact Nat.cast_le.mpr hk_lt
      have hlt := lyapunovV_lt_of_succ_le_of_parity hk.symm hB hpar_k
      rw [hV_eq_η]
      exact lt_of_lt_of_le (by simpa only [lyapunovVAt_def] using hlt)
        (hanti hη2_mem htstar_Icc htstar_mem.1.le)
    · have hkstar_eq_k : k_star = k := by omega
      rw [hkstar_eq_k] at hkstar_eq
      obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges (by omega : 1 ≤ k) hkstar_eq.ge
      have hθ0_lt : θ 0 < t_star :=
        lt_of_le_of_ne (halt.1 0).2 (fun h ↦ halt.ne_zero (by omega) 0 (h ▸ hall0 0))
      have hθ0_sign : 0 < (-(sys.δ * σ')) * y 0 (θ 0) := by
        by_contra hle; push Not at hle
        have hlt_opp : (-(sys.δ * σ')) * y 0 (θ 0) < 0 :=
          lt_of_le_of_ne hle (mul_ne_zero (by rcases hδσ' with h | h <;> rw [h] <;> norm_num)
            (halt.ne_zero (by omega) 0))
        let p := (max (t_star - ε₀) (θ 0) + t_star) / 2
        have hmax_p : max (t_star - ε₀) (θ 0) < t_star :=
          max_lt (by linarith) hθ0_lt
        have hp_gt0 : θ 0 < p := by dsimp [p]; linarith [le_max_right (t_star - ε₀) (θ 0)]
        have hp_Ico : p ∈ Ico (t_star - ε₀) t_star :=
          ⟨by dsimp [p]; linarith [le_max_left (t_star - ε₀) (θ 0), hmax_p],
            by dsimp [p]; linarith [hmax_p]⟩
        have hp_neg : y 0 (θ 0) * y 0 p < 0 := by
          have hm' := mul_neg_of_neg_of_pos hlt_opp (hbw0 p hp_Ico)
          have hsq : (-(sys.δ * σ')) ^ 2 = 1 := by rcases hδσ' with h | h <;> rw [h] <;> norm_num
          have hid : ((-(sys.δ * σ')) * y 0 (θ 0)) * ((-(sys.δ * σ')) * y 0 p) =
              (-(sys.δ * σ')) ^ 2 * (y 0 (θ 0) * y 0 p) := by ring
          rwa [hid, hsq, one_mul] at hm'
        let θ' : Fin (k + 2) → ℝ := Fin.cons p θ
        have halt' : IsAltSeq (y 0) (Icc (sys.η t_star) t_star) (k + 1) θ' := by
          refine ⟨fun i ↦ Fin.cases ⟨(halt.1 0).1.trans hp_gt0.le, hp_Ico.2.le⟩ halt.1 i,
            fun i ↦ Fin.cases (by simpa [θ'] using hp_gt0) halt.2.1 i,
            fun i ↦ Fin.cases (by simpa [θ'] using hp_neg) halt.2.2 i⟩
        have hle' := natCast_le_signChanges_of_isAltSeq halt'
        rw [hkstar_eq] at hle'
        exact not_lt_of_ge (Nat.cast_le.mp hle') (Nat.lt_succ_self k)
      have hlast_sign : 0 < (-σ') * y 0 (θ (Fin.last k)) := by
        have hend := altSeq_endpoint_sign (by omega : 1 ≤ k) halt
        rcases hpar_k with ⟨hδ, hev⟩ | ⟨hδ, hodd⟩
        · have h1 := hend.1 hev
          rw [hδ, one_mul] at hθ0_sign
          have hm' := mul_pos h1 hθ0_sign
          have hid : (y 0 (θ (Fin.last k)) * y 0 (θ 0)) * ((-σ') * y 0 (θ 0)) =
              y 0 (θ 0) ^ 2 * ((-σ') * y 0 (θ (Fin.last k))) := by ring
          rw [hid] at hm'
          exact pos_of_mul_pos_right hm' (sq_nonneg _)
        · have h1 := hend.2 hodd
          rw [hδ] at hθ0_sign
          have hθ0_s' : 0 < σ' * y 0 (θ 0) := by linarith
          have hm' := mul_neg_of_neg_of_pos h1 hθ0_s'
          have hid : (y 0 (θ (Fin.last k)) * y 0 (θ 0)) * (σ' * y 0 (θ 0)) =
              -(y 0 (θ 0) ^ 2 * ((-σ') * y 0 (θ (Fin.last k)))) := by ring
          rw [hid] at hm'
          have hpos : 0 < y 0 (θ 0) ^ 2 * ((-σ') * y 0 (θ (Fin.last k))) := by linarith
          exact pos_of_mul_pos_right hpos (sq_nonneg _)
      have hη_lt_last : sys.η t_star < θ (Fin.last k) := by
        refine lt_of_le_of_ne (halt.1 (Fin.last k)).1 fun heq ↦ ?_
        have hw := hη_weak t_star (right_mem_Icc.mpr (by linarith))
        rw [heq] at hw; linarith
      have hmax : max (sys.η^[2] t) (θ 0) < t_star := max_lt htstar_mem.1 hθ0_lt
      let u := (max (sys.η^[2] t) (θ 0) + t_star) / 2
      have hu_gt_η2 : sys.η^[2] t < u := by
        have h1 : sys.η^[2] t ≤ max (sys.η^[2] t) (θ 0) := le_max_left _ _
        dsimp only [u]; linarith
      have hu_gt_θ0 : θ 0 < u := by
        have h1 : θ 0 ≤ max (sys.η^[2] t) (θ 0) := le_max_right _ _
        dsimp only [u]; linarith
      have hu_lt : u < t_star := by dsimp only [u]; linarith
      have hu_Icc : u ∈ Icc (sys.η^[2] t) t :=
        ⟨hu_gt_η2.le, (hu_lt.trans_le htstar_mem.2).le.trans hη_lt_t.le⟩
      have hηu_lt : sys.η u < sys.η t_star := hdelay.2.2.1 hu_lt
      obtain ⟨w, hw_mem, hw_pos⟩ := hη_strict (sys.η t_star - sys.η u) (sub_pos.mpr hηu_lt)
      have hw_lt_last : w < θ (Fin.last k) := hw_mem.2.trans hη_lt_last
      have hw_neg : y 0 w * y 0 (θ (Fin.last k)) < 0 := mul_neg_of_opp_sign hσ' hw_pos hlast_sign
      let θ' : Fin (k + 2) → ℝ := Fin.snoc θ w
      have halt' : IsAltSeq (y 0) (Icc (sys.η u) u) (k + 1) θ' := by
        refine ⟨fun i ↦ Fin.lastCases
            (by simpa [θ'] using ⟨by linarith [hw_mem.1],
              hw_lt_last.le.trans ((halt.strictAnti.antitone (Fin.zero_le _)).trans hu_gt_θ0.le)⟩)
            (fun j ↦ by simpa [θ'] using ⟨hηu_lt.le.trans (halt.1 j).1,
              (halt.strictAnti.antitone (Fin.zero_le j)).trans hu_gt_θ0.le⟩) i,
          fun i ↦ Fin.lastCases (by simpa [θ'] using hw_lt_last)
            (fun j ↦ by simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]; exact halt.2.1 j) i,
          fun i ↦ Fin.lastCases (by simpa [θ'] using hw_neg)
            (fun j ↦ by simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]; exact halt.2.2 j) i⟩
      have hsc_u : ((k + 1 : ℕ) : ℕ∞) ≤
          signChangesAt sys.r 0 (segment sys.r 0 y u) (-sys.delay u) := by
        rw [hsc_y0 u hu_Icc]; exact natCast_le_signChanges_of_isAltSeq halt'
      have hlt_u := lyapunovV_lt_of_succ_le_of_parity hk.symm hsc_u hpar_k
      rw [hV_eq_η]
      exact lt_of_lt_of_le (by simpa only [lyapunovVAt_def] using hlt_u)
        (hanti hη2_mem hu_Icc hu_gt_η2.le)

/-- Case 3 of Theorem 3.4 ($N \ge 1$): $y^N(t) = 0$ and $y^0(\eta(t)) = 0$. -/
private lemma drop_case3 {N : ℕ} {sys : CyclicDDE N} {t : ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hN : 1 ≤ N)
    (hxJ : IsSolOn sys (Icc (sys.η^[2] t) t) x)
    (hfin_η2 : lyapunovVAt sys.δ sys.r N
      (segment sys.r N (rescaledSol sys (Icc (sys.η^[2] t) t) x t) (sys.η^[2] t))
      (-sys.delay (sys.η^[2] t)) < ⊤)
    (hzN : rescaledSol sys (Icc (sys.η^[2] t) t) x t (Fin.last N) t = 0)
    (hzη : rescaledSol sys (Icc (sys.η^[2] t) t) x t 0 (sys.η t) = 0)
    (hne : ∃ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N (rescaledSol sys (Icc (sys.η^[2] t) t) x t) t) s ≠ 0) :
    lyapunovVAt sys.δ sys.r N
        (segment sys.r N (rescaledSol sys (Icc (sys.η^[2] t) t) x t) t) (-sys.delay t) <
      lyapunovVAt sys.δ sys.r N
        (segment sys.r N (rescaledSol sys (Icc (sys.η^[2] t) t) x t) (sys.η^[2] t))
        (-sys.delay (sys.η^[2] t)) := by
  let J := Icc (sys.η^[2] t) t
  let y := rescaledSol sys J x t
  let lsys := linearizedCyclicDDE sys J x t
  have hldelay : lsys.IsValidDelay := hdelay
  obtain ⟨hη_lt_t, hη2_lt_η, hη2_lt_t, hd_t_le, hd_η_le⟩ := eta_iter2_bounds hdelay t
  have hη_mem : sys.η t ∈ J := ⟨hη2_lt_η.le, hη_lt_t.le⟩
  have hη2_mem : sys.η^[2] t ∈ J := left_mem_Icc.mpr hη2_lt_t.le
  have ht_mem : t ∈ J := right_mem_Icc.mpr hη2_lt_t.le
  have hy : IsSolOn lsys J y :=
    linearReduction_isSolOn hf1 hf2 hdelay hxJ (leftClosed_Icc hη2_lt_t.le) ht_mem
  have hV_eq : ∀ s ∈ J,
      lyapunovVAt sys.δ sys.r N (segment sys.r N x s) (-sys.delay s) =
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := fun s hs ↦
    (linearReduction_signChanges_and_lyapunovV_eq hf1 hdelay hxJ
      (leftClosed_Icc hη2_lt_t.le) ht_mem hs).2
  have hanti : ∀ {u v : ℝ}, u ∈ J → v ∈ J → u ≤ v →
      lyapunovVAt sys.δ sys.r N (segment sys.r N y v) (-sys.delay v) ≤
        lyapunovVAt sys.δ sys.r N (segment sys.r N y u) (-sys.delay u) := fun hu hv huv ↦ by
    rw [← hV_eq _ hu, ← hV_eq _ hv]
    exact lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hxJ hu hv huv
  have hsc_fin : ∀ s ∈ J, signChangesAt sys.r N (segment sys.r N y s) (-sys.delay s) < ⊤ :=
    fun s hs ↦ by
      have hVs := lt_of_le_of_lt (hanti hη2_mem hs hs.1) hfin_η2
      rwa [lyapunovVAt_def, lyapunovV_lt_top_iff] at hVs
  have hy_nat : ∀ {s : ℝ} (hs : s ∈ J) {k : ℕ} (hk : k ≤ N),
      extendByZero sys.r N (segment sys.r N y s) (k : ℝ) = y ⟨k, Nat.lt_succ_of_le hk⟩ s := by
    intro s hs k hk
    have h := segment_apply_nat_all (sys := lsys) hldelay hy hs hk
    rw [coord_of_le _ hk] at h
    exact h
  -- Subcase 3.1: y^0 ≡ 0 on [η²(t), η(t)] leads to contradiction via forward zero invariance:
  by_cases hall0_η : ∀ s ∈ Icc (sys.η^[2] t) (sys.η t), y 0 s = 0
  · exfalso
    have hyi_η := zero_coords_of_Icc_y0_zero hf1 hf2 hy le_rfl hη2_lt_η hη_lt_t.le hall0_η
    have hx_zero_η : ∀ s ∈ truncKSet (-sys.delay (sys.η t)) N,
        extendByZero sys.r N (segment sys.r N x (sys.η t)) s = 0 := by
      intro s hs
      have hsK : s ∈ KSet sys.r N := by
        rcases hs with hsIcc | hNat
        · exact Or.inl ⟨by linarith [hd_η_le, hsIcc.1], hsIcc.2⟩
        · exact Or.inr hNat
      obtain ⟨c, hc, heq⟩ :=
        linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc hη2_lt_t.le) hf1
          ht_mem hη_mem hsK
      have hy_val : extendByZero sys.r N (segment sys.r N y (sys.η t)) s = 0 := by
        rcases hs with hsIcc | ⟨k, hk, rfl⟩
        · have hs_r : s ∈ Icc (-sys.r) 0 := ⟨by linarith [hsIcc.1, hd_η_le], hsIcc.2⟩
          rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hη_mem) hs_r,
            coord_of_le _ (Nat.zero_le N)]
          have hη2_eq : sys.η^[2] t = sys.η (sys.η t) := by simp [Function.iterate_succ_apply']
          rw [CyclicDDE.delay_def] at hsIcc
          exact hall0_η (sys.η t + s) ⟨by linarith [hsIcc.1, hη2_eq], by linarith [hsIcc.2]⟩
        · rw [hy_nat hη_mem hk.2]
          exact hyi_η ⟨k, Nat.lt_succ_of_le hk.2⟩ (sys.η t) (right_mem_Icc.mpr hη2_lt_η.le)
      rw [hy_val] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left hc.ne'
    have hx_zero_t := (trunc_zero_forward_of_isSolOn hf1 hf2 hdelay hxJ hη_mem ht_mem hη_lt_t.le
      hx_zero_η).2.2
    obtain ⟨s, hs, hs_ne⟩ := hne
    have hsK : s ∈ KSet sys.r N := by
      rcases hs with hsIcc | hNat
      · exact Or.inl ⟨by linarith [hd_t_le, hsIcc.1], hsIcc.2⟩
      · exact Or.inr hNat
    obtain ⟨c, _, heq⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc hη2_lt_t.le) hf1
        ht_mem ht_mem hsK
    exact hs_ne (by rw [heq, hx_zero_t s hs, mul_zero])
  · push Not at hall0_η
    -- Subcase 3.2.1: y^1(η(t)) ≠ 0:
    by_cases hy1_ne : y ⟨1, by omega⟩ (sys.η t) ≠ 0
    · have hd0 : HasDerivAt (y 0)
          (rescaledCoeffC sys J x t 0 (sys.η t) * y ⟨1, by omega⟩ (sys.η t)) (sys.η t) := by
        have h := (hy.hasDerivWithinAt 0 (sys.η t) hη_mem).hasDerivAt
          (Icc_mem_nhds hη2_lt_η hη_lt_t)
        convert h using 1
        change _ = rescaledCoeffC sys J x t 0 (sys.η t) * nextCoord N sys.η y 0 (sys.η t)
        rw [nextCoord_of_lt _ _ (by omega : 0 < N), coord_of_le _ hN]
      have hd_ne : rescaledCoeffC sys J x t 0 (sys.η t) * y ⟨1, by omega⟩ (sys.η t) ≠ 0 :=
        mul_ne_zero (rescaledCoeffC_pos sys J hf1 hf2 x t (by change 0 < N; omega) (sys.η t)).ne'
          hy1_ne
      obtain ⟨hσ₁, _, δ₁, hδ₁_pos, hleft_η, hright_η⟩ :=
        simple_zero_sign_around hd0 hzη hd_ne
      set σ₁ : ℝ := if rescaledCoeffC sys J x t 0 (sys.η t) * y ⟨1, by omega⟩ (sys.η t) < 0
        then 1 else -1
      have hev_η := hdelay.2.1.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (show sys.η t - δ₁ < sys.η t by linarith))
      rw [Metric.eventually_nhds_iff] at hev_η
      obtain ⟨δη, hδη_pos, hδη_spec⟩ := hev_η
      let δ₀ := min (δη / 2) ((t - sys.η^[2] t) / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδη_pos) (half_pos (sub_pos.mpr hη2_lt_t))
      have hδ₀_gt : sys.η^[2] t < t - δ₀ := by
        have h1 : δ₀ ≤ (t - sys.η^[2] t) / 2 := min_le_right _ _
        linarith [half_lt_self (sub_pos.mpr hη2_lt_t)]
      have hsub₀ : Icc (t - δ₀) t ⊆ J := Icc_subset_Icc hδ₀_gt.le le_rfl
      have hη_Ico : ∀ w ∈ Ico (t - δ₀) t, 0 < σ₁ * y 0 (sys.η w) := fun w hw ↦ by
        refine hleft_η (sys.η w) ⟨hδη_spec ?_, hdelay.2.2.1 hw.2⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw.2)]
        have h1 : δ₀ ≤ δη / 2 := min_le_left _ _
        linarith [hw.1, half_lt_self hδη_pos]
      have hN_sign : ∀ w ∈ Ico (t - δ₀) t, 0 < (-(sys.δ * σ₁)) * y (Fin.last N) w := by
        have hbw := sign_backwards_of_end_zero hf1 hf2 hy hsub₀ (Fin.last N) hzN (σ := σ₁)
          (fun u hu ↦ by
            rw [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
            exact hη_Ico u hu)
        intro w hw
        have h := hbw w hw
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at h
        linarith
      obtain ⟨s, hs_Ioo, hs_lt⟩ := strict_drop_of_eta_sign_change_and_boundary_flip (sys := lsys)
        (linearizedCyclicDDE_hasFeedback sys J hf1 hf2 x t) hldelay hy hη2_lt_t le_rfl
        (hsc_fin t ht_mem) hσ₁ hδ₁_pos hleft_η hright_η hδ₀_pos (fun s hs ↦ by
          have hsJ : s ∈ J := hsub₀ ⟨hs.1.le, hs.2.le⟩
          rw [segment_apply_nat_all (sys := lsys) hldelay hy hsJ le_rfl, coord_of_le _ le_rfl,
            segment_apply_neg_delay (sys := lsys) hldelay hy hsJ]
          change sys.δ * y (Fin.last N) s * y 0 (sys.η s) < 0
          have hm' := mul_pos (hN_sign s ⟨hs.1.le, hs.2⟩) (hη_Ico s ⟨hs.1.le, hs.2⟩)
          have hsq : σ₁ ^ 2 = 1 := by rcases hσ₁ with h | h <;> rw [h] <;> norm_num
          have hid : (-(sys.δ * σ₁) * y (Fin.last N) s) * (σ₁ * y 0 (sys.η s)) =
              -(σ₁ ^ 2 * (sys.δ * y (Fin.last N) s * y 0 (sys.η s))) := by ring
          rw [hid, hsq, one_mul] at hm'; linarith)
      exact lt_of_lt_of_le hs_lt (hanti hη2_mem ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ hs_Ioo.1.le)
    · push Not at hy1_ne
      have htri := double_zero_trichotomy hN (fun l ↦ y l (sys.η t)) (y 0 (sys.η^[2] t))
        (i := 0) (Nat.zero_le N) hzη (by rw [dite_eq_left (by omega : 0 < N)]; exact hy1_ne)
      rcases htri with ⟨j, hj, hzj0, hzj1, hzj2⟩ | ⟨hzNm1, hzNη, hneη2⟩ | ⟨hall_η, hzη2⟩
      · -- Subcase 3.2.2 (interior double zero at η(t)):
        obtain ⟨s, hs_Ioo, hs_lt⟩ := drop_case1 hf1 hf2 hdelay hy hη2_lt_η hη_lt_t.le
          (hsc_fin (sys.η t) hη_mem) hj hzj0 hzj1 hzj2
        exact lt_of_le_of_lt (hanti hη_mem ht_mem hη_lt_t.le)
          (lt_of_lt_of_le hs_lt
            (hanti hη2_mem ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans hη_lt_t.le⟩ hs_Ioo.1.le))
      · -- Subcase 3.2.2 (last-coordinate double zero at η(t)):
        have hη2_eq : sys.η (sys.η t) = sys.η^[2] t := by simp [Function.iterate_succ_apply']
        obtain ⟨s, hs_Ioo, hs_lt⟩ := drop_case2 hf1 hf2 hdelay hy hη2_lt_η hη_lt_t.le hN
          (hsc_fin (sys.η t) hη_mem) hzNm1 hzNη (by rwa [hη2_eq])
        exact lt_of_le_of_lt (hanti hη_mem ht_mem hη_lt_t.le)
          (lt_of_lt_of_le hs_lt
            (hanti hη2_mem ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans hη_lt_t.le⟩ hs_Ioo.1.le))
      · -- Subcase 3.2.3 (full zero at η(t) and y^0(η²(t)) = 0):
        obtain ⟨t_star, htstar_mem, hzero_right, hnon0_left⟩ :=
          exists_last_nonzero_tstar (sys := lsys) hldelay hy hzη hall0_η
        change t_star ∈ Ioc (sys.η^[2] t) (sys.η t) at htstar_mem
        change ∀ s ∈ Icc t_star (sys.η t), y 0 s = 0 at hzero_right
        have htstar_J : t_star ∈ J := ⟨htstar_mem.1.le, htstar_mem.2.trans hη_lt_t.le⟩
        have hall0_star : ∀ i : Fin (N + 1), y i t_star = 0 := fun i ↦ by
          rcases eq_or_lt_of_le htstar_mem.2 with heq | hlt
          · rw [heq]; exact hall_η i (Nat.zero_le _)
          · exact zero_coords_of_Icc_y0_zero hf1 hf2 hy htstar_mem.1.le hlt hη_lt_t.le
              hzero_right i t_star (left_mem_Icc.mpr hlt.le)
        obtain ⟨ε₀, σ', hε₀_pos, hε₀_gt, hσ', hη_weak, hη_strict⟩ :=
          exists_left_sign_at_eta_tstar hdelay hy (hsc_fin (sys.η^[2] t) hη2_mem) htstar_mem
            hall0_star hnon0_left
        have hbw := backward_strict_sign_of_all_zero hf1 hf2 hdelay hy
          (Icc_subset_Icc hε₀_gt.le (htstar_mem.2.trans hη_lt_t.le)) hall0_star hη_weak hη_strict
        obtain ⟨k_star, hkstar⟩ := ENat.ne_top_iff_exists.mp (hsc_fin t_star htstar_J).ne
        have hkstar_eq : signChanges (extendByZero sys.r N (segment sys.r N y t_star))
            (truncKSet (-sys.delay t_star) N) = (k_star : ℕ∞) := hkstar.symm
        -- Common helper: at any u ∈ [t_* - ε₀, t_*), y_u(0..N) has ≥ N sign changes in ≥ 0,
        -- and y_u(0) ≠ 0:
        have hR_and_0 : ∀ u ∈ Ico (t_star - ε₀) t_star,
            extendByZero sys.r N (segment sys.r N y u) 0 ≠ 0 ∧
            (N : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y u))
              (truncKSet (-sys.delay u) N ∩ Ici (0 : ℝ)) := by
          intro u hu
          have huJ : u ∈ J := ⟨hε₀_gt.le.trans hu.1, hu.2.le.trans (htstar_mem.2.trans hη_lt_t.le)⟩
          have hd_u := hdelay.2.2.2 u
          have hy0_pos := hbw N le_rfl u hu
          have h0_val : extendByZero sys.r N (segment sys.r N y u) 0 = y 0 u := by
            simpa using hy_nat huJ (Nat.zero_le N)
          have h0_ne : extendByZero sys.r N (segment sys.r N y u) 0 ≠ 0 := by
            rw [h0_val]
            have h0idx : (⟨N - N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
            rw [h0idx] at hy0_pos
            intro h0; rw [h0, mul_zero] at hy0_pos; exact lt_irrefl 0 hy0_pos
          let θR : Fin (N + 1) → ℝ := fun i ↦ ((N - i.val : ℕ) : ℝ)
          have haltR : IsAltSeq (extendByZero sys.r N (segment sys.r N y u))
              (truncKSet (-sys.delay u) N ∩ Ici (0 : ℝ)) N θR := by
            refine ⟨fun i ↦ ⟨nat_mem_truncKSet (a := -sys.delay u) (by linarith [hd_u.1])
                (Nat.sub_le N i.val), Nat.cast_nonneg _⟩,
              fun i ↦ Nat.cast_lt.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
              fun i ↦ ?_⟩
            dsimp only [θR]
            rw [hy_nat huJ (Nat.sub_le N i.succ.val), hy_nat huJ (Nat.sub_le N i.castSucc.val)]
            have h1 := hbw i.succ.val (Nat.le_of_lt_succ i.succ.isLt) u hu
            have h2 := hbw i.castSucc.val (by omega) u hu
            have hsign : (-1 : ℝ) ^ (i.castSucc.val + 1) * (sys.δ * σ') = 1 ∨
                (-1 : ℝ) ^ (i.castSucc.val + 1) * (sys.δ * σ') = -1 := by
              rcases hf2.1 with hδ | hδ <;> rcases hσ' with hσ | hσ <;>
                rcases neg_one_pow_eq_or ℝ (i.castSucc.val + 1) with hp | hp <;>
                rw [hp, hδ, hσ] <;> norm_num
            have h1' : 0 < (-((-1 : ℝ) ^ (i.castSucc.val + 1) * (sys.δ * σ'))) *
                y ⟨N - i.succ.val, by omega⟩ u := by
              convert h1 using 2
              simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
            have hneg := mul_neg_of_opp_sign hsign h2 h1'
            linarith [mul_comm (y ⟨N - i.castSucc.val, by omega⟩ u)
              (y ⟨N - i.succ.val, by omega⟩ u)]
          exact ⟨h0_ne, natCast_le_signChanges_of_isAltSeq haltR⟩
        -- Helper: pick w ∈ (η(u), η(t_*)) with 0 < σ' * y 0 w and check p = w - u:
        have hpick_w : ∀ u ∈ Ico (t_star - ε₀) t_star,
            ∃ w ∈ Ioo (sys.η u) (sys.η t_star), 0 < σ' * y 0 w ∧
              w - u ∈ Icc (-sys.delay u) 0 ∧
              extendByZero sys.r N (segment sys.r N y u) (w - u) = y 0 w := by
          intro u hu
          have huJ : u ∈ J := ⟨hε₀_gt.le.trans hu.1, hu.2.le.trans (htstar_mem.2.trans hη_lt_t.le)⟩
          have hd_u := hdelay.2.2.2 u
          have hηu_lt : sys.η u < sys.η t_star := hdelay.2.2.1 hu.2
          obtain ⟨w, hw_mem, hw_pos⟩ := hη_strict (sys.η t_star - sys.η u) (sub_pos.mpr hηu_lt)
          have hη_le_η2 : sys.η t_star ≤ sys.η^[2] t := by
            simpa [Function.iterate_succ_apply'] using hdelay.2.2.1.monotone htstar_mem.2
          have hw_lt_u : w < u := hw_mem.2.trans_le (hη_le_η2.trans (hε₀_gt.le.trans hu.1))
          have hwu_Icc : w - u ∈ Icc (-sys.delay u) 0 := by
            rw [CyclicDDE.delay_def]; exact ⟨by linarith [hw_mem.1], by linarith⟩
          have hwu_r : w - u ∈ Icc (-sys.r) 0 := ⟨by linarith [hwu_Icc.1, hd_u.2], hwu_Icc.2⟩
          refine ⟨w, ⟨by linarith [hw_mem.1], hw_mem.2⟩, hw_pos, hwu_Icc, ?_⟩
          rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc huJ) hwu_r,
            coord_of_le _ (Nat.zero_le N)]
          have heq : u + (w - u) = w := by ring
          rw [heq]; rfl
        -- Suffices to find u ∈ [t_* - ε₀, t_*) with V(y_{t_*}) < V(y_u):
        suffices hex_u : ∃ u ∈ Ico (t_star - ε₀) t_star,
            lyapunovVAt sys.δ sys.r N (segment sys.r N y t_star) (-sys.delay t_star) <
              lyapunovVAt sys.δ sys.r N (segment sys.r N y u) (-sys.delay u) by
          obtain ⟨u, hu, hlt_u⟩ := hex_u
          have huJ : u ∈ J := ⟨hε₀_gt.le.trans hu.1, hu.2.le.trans (htstar_mem.2.trans hη_lt_t.le)⟩
          exact lt_of_le_of_lt (hanti htstar_J ht_mem (htstar_mem.2.trans hη_lt_t.le))
            (lt_of_lt_of_le hlt_u (hanti hη2_mem huJ huJ.1))
        rcases Nat.eq_zero_or_pos k_star with rfl | hk_pos
        · let u := t_star - ε₀
          have hu_Ico : u ∈ Ico (t_star - ε₀) t_star := ⟨le_rfl, by dsimp [u]; linarith⟩
          have huJ : u ∈ J := ⟨hε₀_gt.le, by dsimp [u]; linarith [htstar_mem.2, hη_lt_t]⟩
          have hd_u := hdelay.2.2.2 u
          obtain ⟨h0_ne, hR_ge⟩ := hR_and_0 u hu_Ico
          have h0_mem : (0 : ℝ) ∈ truncKSet (-sys.delay u) N :=
            Or.inl ⟨by linarith [hd_u.1], le_rfl⟩
          have hsp := signChanges_eq_add_of_ne_zero
            (φ := extendByZero sys.r N (segment sys.r N y u)) h0_mem h0_ne
          refine ⟨u, hu_Ico, ?_⟩
          by_cases hN2 : 2 ≤ N
          · rw [lyapunovVAt_def, lyapunovVAt_def]
            refine lyapunovV_lt_of_add_two_le hkstar_eq ?_
            rw [hsp]
            exact le_add_of_nonneg_of_le bot_le ((Nat.cast_le.mpr hN2).trans hR_ge)
          · have hN1 : N = 1 := by omega
            rcases hf2.1 with hδ | hδ
            · rw [lyapunovVAt_def, lyapunovVAt_def]
              refine lyapunovV_lt_of_succ_le_of_parity hkstar_eq ?_ (Or.inl ⟨hδ, Even.zero⟩)
              rw [hsp]
              exact le_add_of_nonneg_of_le bot_le ((Nat.cast_le.mpr hN).trans hR_ge)
            · obtain ⟨w, hw_mem, hw_pos, hwu_Icc, hwu_val⟩ := hpick_w u hu_Ico
              have hy0_neg : 0 < (-σ') * y 0 u := by
                have h := hbw N le_rfl u hu_Ico
                have h0idx : (⟨N - N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
                rw [h0idx] at h
                have hpow : (-1 : ℝ) ^ (N + 1) = 1 := by rw [hN1]; norm_num
                rw [hpow, one_mul, hδ] at h
                linarith
              have h0_val : extendByZero sys.r N (segment sys.r N y u) 0 = y 0 u := by
                simpa using hy_nat huJ (Nat.zero_le N)
              have hη_le_η2 : sys.η t_star ≤ sys.η^[2] t := by
                simpa [Function.iterate_succ_apply'] using hdelay.2.2.1.monotone htstar_mem.2
              have hwu_lt0 : w - u < 0 := by linarith [hw_mem.2, hη_le_η2, hε₀_gt, hu_Ico.1]
              let θL : Fin 2 → ℝ := ![0, w - u]
              have haltL : IsAltSeq (extendByZero sys.r N (segment sys.r N y u))
                  (truncKSet (-sys.delay u) N ∩ Iic (0 : ℝ)) 1 θL := by
                refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
                · fin_cases i
                  · dsimp [θL]; exact ⟨Or.inl ⟨by linarith [hd_u.1], le_rfl⟩, le_rfl⟩
                  · dsimp [θL]; exact ⟨Or.inl hwu_Icc, hwu_lt0.le⟩
                · fin_cases i; simpa [θL] using hwu_lt0
                · fin_cases i
                  simpa [θL, hwu_val, h0_val] using mul_neg_of_opp_sign hσ' hw_pos hy0_neg
              have hL_ge1 : (1 : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y u))
                  (truncKSet (-sys.delay u) N ∩ Iic (0 : ℝ)) :=
                natCast_le_signChanges_of_isAltSeq haltL
              rw [lyapunovVAt_def, lyapunovVAt_def]
              refine lyapunovV_lt_of_add_two_le hkstar_eq ?_
              rw [hsp]
              calc ((0 + 2 : ℕ) : ℕ∞) = 1 + 1 := by norm_num
                _ ≤ _ := add_le_add hL_ge1 ((Nat.cast_le.mpr hN).trans hR_ge)
        · -- Case k_star ≥ 1:
          obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges hk_pos hkstar_eq.ge
          have hd_star := hdelay.2.2.2 t_star
          have hθ_lt0 : ∀ j : Fin (k_star + 1), θ j ∈ Ico (-sys.delay t_star) 0 := by
            intro j
            have hne_j := halt.ne_zero hk_pos j
            rcases halt.1 j with hIcc | ⟨m, hm, hm_eq⟩
            · refine ⟨hIcc.1, lt_of_le_of_ne hIcc.2 fun h0 ↦ hne_j ?_⟩
              rw [h0]
              have h : extendByZero sys.r N (segment sys.r N y t_star) 0 = y 0 t_star := by
                simpa using hy_nat htstar_J (Nat.zero_le N)
              exact h.trans (hall0_star 0)
            · exfalso; apply hne_j; rw [← hm_eq]
              exact (hy_nat htstar_J hm.2).trans (hall0_star ⟨m, Nat.lt_succ_of_le hm.2⟩)
          have hθ0_neg : θ 0 < 0 := (hθ_lt0 0).2
          let σ₀ : ℝ := (-1 : ℝ) ^ (N + 1) * (sys.δ * σ')
          have hσ₀ : σ₀ = 1 ∨ σ₀ = -1 := by
            rcases hf2.1 with hδ | hδ <;> rcases hσ' with hσ | hσ <;>
              rcases neg_one_pow_eq_or ℝ (N + 1) with hp | hp <;>
              dsimp only [σ₀] <;> rw [hp, hδ, hσ] <;> norm_num
          have hθ0_sign : 0 < σ₀ * extendByZero sys.r N (segment sys.r N y t_star) (θ 0) := by
            by_contra hle; push Not at hle
            have hlt_opp : σ₀ * extendByZero sys.r N (segment sys.r N y t_star) (θ 0) < 0 :=
              lt_of_le_of_ne hle (mul_ne_zero (by rcases hσ₀ with h | h <;> rw [h] <;> norm_num)
                (halt.ne_zero hk_pos 0))
            let p := (max (t_star - ε₀) (t_star + θ 0) + t_star) / 2
            have hmax_lt : max (t_star - ε₀) (t_star + θ 0) < t_star :=
              max_lt (by linarith) (by linarith)
            have hp_Ico : p ∈ Ico (t_star - ε₀) t_star :=
              ⟨by dsimp [p]; linarith [le_max_left (t_star - ε₀) (t_star + θ 0), hmax_lt],
                by dsimp [p]; linarith [hmax_lt]⟩
            have hp_gt0 : θ 0 < p - t_star := by
              dsimp [p]; linarith [le_max_right (t_star - ε₀) (t_star + θ 0),
                max_lt (by linarith : t_star - ε₀ < t_star) (by linarith : t_star + θ 0 < t_star)]
            have hp_Icc : p - t_star ∈ Icc (-sys.delay t_star) 0 :=
              ⟨(hθ_lt0 0).1.trans hp_gt0.le, by linarith [hp_Ico.2]⟩
            have hp_val : extendByZero sys.r N (segment sys.r N y t_star) (p - t_star) = y 0 p := by
              rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc htstar_J)
                ⟨by linarith [hp_Icc.1, hd_star.2], hp_Icc.2⟩, coord_of_le _ (Nat.zero_le N)]
              have heq : t_star + (p - t_star) = p := by ring
              rw [heq]; rfl
            have hp_sign :
                0 < σ₀ * extendByZero sys.r N (segment sys.r N y t_star) (p - t_star) := by
              rw [hp_val]
              have h := hbw N le_rfl p hp_Ico
              have h0idx : (⟨N - N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
              rwa [h0idx] at h
            have hprod_neg : extendByZero sys.r N (segment sys.r N y t_star) (θ 0) *
                extendByZero sys.r N (segment sys.r N y t_star) (p - t_star) < 0 := by
              have hm' := mul_neg_of_neg_of_pos hlt_opp hp_sign
              have hsq : σ₀ ^ 2 = 1 := by rcases hσ₀ with h | h <;> rw [h] <;> norm_num
              have hid : (σ₀ * extendByZero sys.r N (segment sys.r N y t_star) (θ 0)) *
                  (σ₀ * extendByZero sys.r N (segment sys.r N y t_star) (p - t_star)) =
                  σ₀ ^ 2 * (extendByZero sys.r N (segment sys.r N y t_star) (θ 0) *
                    extendByZero sys.r N (segment sys.r N y t_star) (p - t_star)) := by ring
              rwa [hid, hsq, one_mul] at hm'
            let θ' : Fin (k_star + 2) → ℝ := Fin.cons (p - t_star) θ
            have halt' : IsAltSeq (extendByZero sys.r N (segment sys.r N y t_star))
                (truncKSet (-sys.delay t_star) N) (k_star + 1) θ' :=
              ⟨fun i ↦ Fin.cases (Or.inl hp_Icc) halt.1 i,
                fun i ↦ Fin.cases (by simpa [θ'] using hp_gt0) halt.2.1 i,
                fun i ↦ Fin.cases (by simpa [θ'] using hprod_neg) halt.2.2 i⟩
            have hle' := natCast_le_signChanges_of_isAltSeq halt'
            rw [hkstar_eq] at hle'
            exact not_lt_of_ge (Nat.cast_le.mp hle') (Nat.lt_succ_self k_star)
          let ε := min (ε₀ / 2) ((-θ 0) / 2)
          have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos (neg_pos.mpr hθ0_neg))
          have hε_lt0 : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
          have hε_lt_θ0 : ε < -θ 0 :=
            (min_le_right _ _).trans_lt (half_lt_self (neg_pos.mpr hθ0_neg))
          let u := t_star - ε
          have hu_Ico : u ∈ Ico (t_star - ε₀) t_star :=
            ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
          have huJ : u ∈ J :=
            ⟨hε₀_gt.le.trans hu_Ico.1, hu_Ico.2.le.trans (htstar_mem.2.trans hη_lt_t.le)⟩
          have hd_u := hdelay.2.2.2 u
          obtain ⟨h0_ne, hR_ge⟩ := hR_and_0 u hu_Ico
          have h0_mem : (0 : ℝ) ∈ truncKSet (-sys.delay u) N :=
            Or.inl ⟨by linarith [hd_u.1], le_rfl⟩
          have hsp := signChanges_eq_add_of_ne_zero
            (φ := extendByZero sys.r N (segment sys.r N y u)) h0_mem h0_ne
          let ψ : Fin (k_star + 1) → ℝ := fun j ↦ θ j + ε
          have hψ_mem : ∀ j : Fin (k_star + 1), ψ j ∈ Ioo (-sys.delay u) 0 := by
            intro j
            have hηu_lt : sys.η u < sys.η t_star := hdelay.2.2.1 hu_Ico.2
            have hj1 := (hθ_lt0 j).1
            rw [CyclicDDE.delay_def] at hj1 ⊢
            refine ⟨by dsimp [ψ, u]; linarith, ?_⟩
            have hj_le : θ j ≤ θ 0 := halt.strictAnti.antitone (Fin.zero_le j)
            dsimp [ψ]; linarith
          have hψ_val : ∀ j : Fin (k_star + 1),
              extendByZero sys.r N (segment sys.r N y u) (ψ j) =
                extendByZero sys.r N (segment sys.r N y t_star) (θ j) := by
            intro j
            have h1 : ψ j ∈ Icc (-sys.r) 0 := ⟨by linarith [(hψ_mem j).1, hd_u.2], (hψ_mem j).2.le⟩
            have h2 : θ j ∈ Icc (-sys.r) 0 :=
              ⟨by linarith [(hθ_lt0 j).1, hd_star.2], (hθ_lt0 j).2.le⟩
            rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc huJ) h1,
              segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc htstar_J) h2]
            have heq : u + ψ j = t_star + θ j := by dsimp [u, ψ]; ring
            rw [heq]
          have halt_ψ : IsAltSeq (extendByZero sys.r N (segment sys.r N y u))
              (truncKSet (-sys.delay u) N ∩ Iic (0 : ℝ)) k_star ψ :=
            ⟨fun j ↦ ⟨Or.inl ⟨(hψ_mem j).1.le, (hψ_mem j).2.le⟩, (hψ_mem j).2.le⟩,
              fun j ↦ by dsimp [ψ]; linarith [halt.2.1 j],
              fun j ↦ by rw [hψ_val, hψ_val]; exact halt.2.2 j⟩
          have hL_ge : (k_star : ℕ∞) ≤ signChanges (extendByZero sys.r N (segment sys.r N y u))
              (truncKSet (-sys.delay u) N ∩ Iic (0 : ℝ)) :=
            natCast_le_signChanges_of_isAltSeq halt_ψ
          refine ⟨u, hu_Ico, ?_⟩
          by_cases hN2 : 2 ≤ N
          · rw [lyapunovVAt_def, lyapunovVAt_def]
            refine lyapunovV_lt_of_add_two_le hkstar_eq ?_
            rw [hsp]
            calc ((k_star + 2 : ℕ) : ℕ∞) = (k_star : ℕ∞) + 2 := by norm_cast
              _ ≤ _ := add_le_add hL_ge ((Nat.cast_le.mpr hN2).trans hR_ge)
          · have hN1 : N = 1 := by omega
            by_cases hpar : (sys.δ = 1 ∧ Even k_star) ∨ (sys.δ = -1 ∧ Odd k_star)
            · rw [lyapunovVAt_def, lyapunovVAt_def]
              refine lyapunovV_lt_of_succ_le_of_parity hkstar_eq ?_ hpar
              rw [hsp]
              calc ((k_star + 1 : ℕ) : ℕ∞) = (k_star : ℕ∞) + 1 := by norm_cast
                _ ≤ _ := add_le_add hL_ge ((Nat.cast_le.mpr hN).trans hR_ge)
            · have hpar_opp : (sys.δ = 1 ∧ Odd k_star) ∨ (sys.δ = -1 ∧ Even k_star) := by
                rcases hf2.1 with hδ | hδ <;> rcases Nat.even_or_odd k_star with hev | hodd
                · exact absurd (Or.inl ⟨hδ, hev⟩) hpar
                · exact Or.inl ⟨hδ, hodd⟩
                · exact Or.inr ⟨hδ, hev⟩
                · exact absurd (Or.inr ⟨hδ, hodd⟩) hpar
              have hlast_sign : 0 < (-σ') *
                  extendByZero sys.r N (segment sys.r N y t_star) (θ (Fin.last k_star)) := by
                have hend := altSeq_endpoint_sign hk_pos halt
                have hσ₀_eq : σ₀ = sys.δ * σ' := by
                  have hpow : (-1 : ℝ) ^ (N + 1) = 1 := by rw [hN1]; norm_num
                  dsimp only [σ₀]; rw [hpow, one_mul]
                rw [hσ₀_eq] at hθ0_sign
                rcases hpar_opp with ⟨hδ, hodd⟩ | ⟨hδ, hev⟩
                · rw [hδ, one_mul] at hθ0_sign
                  have hm' := mul_neg_of_neg_of_pos (hend.2 hodd) hθ0_sign
                  have hid :
                      (extendByZero sys.r N (segment sys.r N y t_star) (θ (Fin.last k_star)) *
                        extendByZero sys.r N (segment sys.r N y t_star) (θ 0)) *
                      (σ' * extendByZero sys.r N (segment sys.r N y t_star) (θ 0)) =
                      -(extendByZero sys.r N (segment sys.r N y t_star) (θ 0) ^ 2 *
                        ((-σ') * extendByZero sys.r N (segment sys.r N y t_star)
                          (θ (Fin.last k_star)))) := by ring
                  rw [hid] at hm'
                  have hpos : 0 < extendByZero sys.r N (segment sys.r N y t_star) (θ 0) ^ 2 *
                      ((-σ') * extendByZero sys.r N (segment sys.r N y t_star)
                        (θ (Fin.last k_star))) := by linarith
                  exact pos_of_mul_pos_right hpos (sq_nonneg _)
                · rw [hδ] at hθ0_sign
                  have hθ0_neg' :
                      0 < (-σ') * extendByZero sys.r N (segment sys.r N y t_star) (θ 0) :=
                    by linarith
                  have hm' := mul_pos (hend.1 hev) hθ0_neg'
                  have hid :
                      (extendByZero sys.r N (segment sys.r N y t_star) (θ (Fin.last k_star)) *
                        extendByZero sys.r N (segment sys.r N y t_star) (θ 0)) *
                      ((-σ') * extendByZero sys.r N (segment sys.r N y t_star) (θ 0)) =
                      extendByZero sys.r N (segment sys.r N y t_star) (θ 0) ^ 2 *
                        ((-σ') * extendByZero sys.r N (segment sys.r N y t_star)
                          (θ (Fin.last k_star))) := by ring
                  rw [hid] at hm'
                  exact pos_of_mul_pos_right hm' (sq_nonneg _)
              obtain ⟨w, hw_mem, hw_pos, hwu_Icc, hwu_val⟩ := hpick_w u hu_Ico
              have hwu_lt : w - u < ψ (Fin.last k_star) := by
                have h1 := (hθ_lt0 (Fin.last k_star)).1
                rw [CyclicDDE.delay_def] at h1
                dsimp [ψ, u]; linarith [hw_mem.2]
              have hwu_neg : extendByZero sys.r N (segment sys.r N y u) (w - u) *
                  extendByZero sys.r N (segment sys.r N y u) (ψ (Fin.last k_star)) < 0 := by
                rw [hwu_val, hψ_val]
                exact mul_neg_of_opp_sign hσ' hw_pos hlast_sign
              let ψ' : Fin (k_star + 2) → ℝ := Fin.snoc ψ (w - u)
              have halt_ψ' : IsAltSeq (extendByZero sys.r N (segment sys.r N y u))
                  (truncKSet (-sys.delay u) N ∩ Iic (0 : ℝ)) (k_star + 1) ψ' :=
                ⟨fun i ↦ Fin.lastCases
                    (by simp only [ψ', Fin.snoc_last]; exact ⟨Or.inl hwu_Icc, hwu_Icc.2⟩)
                    (fun j ↦ by simp only [ψ', Fin.snoc_castSucc]; exact halt_ψ.1 j) i,
                  fun i ↦ Fin.lastCases (by simpa [ψ'] using hwu_lt)
                    (fun j ↦ by
                      simp only [ψ', Fin.succ_castSucc, Fin.snoc_castSucc]
                      exact halt_ψ.2.1 j) i,
                  fun i ↦ Fin.lastCases (by simpa [ψ'] using hwu_neg)
                    (fun j ↦ by
                      simp only [ψ', Fin.succ_castSucc, Fin.snoc_castSucc]
                      exact halt_ψ.2.2 j) i⟩
              have hL_ge1 : ((k_star + 1 : ℕ) : ℕ∞) ≤
                  signChanges (extendByZero sys.r N (segment sys.r N y u))
                    (truncKSet (-sys.delay u) N ∩ Iic (0 : ℝ)) :=
                natCast_le_signChanges_of_isAltSeq halt_ψ'
              rw [lyapunovVAt_def, lyapunovVAt_def]
              refine lyapunovV_lt_of_add_two_le hkstar_eq ?_
              rw [hsp]
              calc ((k_star + 2 : ℕ) : ℕ∞) = ((k_star + 1 : ℕ) : ℕ∞) + 1 := by norm_cast
                _ ≤ _ := add_le_add hL_ge1 ((Nat.cast_le.mpr hN).trans hR_ge)

end ZeroDimAndCase3

section MainTheorems

/-- Theorem 3.4 under the sharp active-domain non-vanishing hypothesis:
if $x$ solves `\eqref{eq:x_unidir}` on $I$, $t, \eta^2(t) \in I$, $x_t$ does not vanish
identically on $\mathbb{K}_{-\tau(t)}$, and $x_t(i) = x_t(i + 1) = 0$ for some
$i \in \{0, \dots, N\}$, then either $V(x_t, -\tau(t)) = \infty$ or
$V(x_t, -\tau(t)) < V(x_{\eta^2(t)}, -\tau(\eta^2(t)))$. -/
theorem lyapunovVAt_strict_drop_of_double_zero {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I) (hη2 : sys.η^[2] t ∈ I)
    (hne : ∃ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N x t) s ≠ 0)
    {i : ℕ} (hi : i ≤ N)
    (hzi : coord N x i t = 0) (hznext : nextCoord N sys.η x i t = 0) :
    lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = ⊤ ∨
      lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N x (sys.η^[2] t))
          (-sys.delay (sys.η^[2] t)) := by
  by_cases htop : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = ⊤
  · exact Or.inl htop
  right
  by_cases htop2 : lyapunovVAt sys.δ sys.r N (segment sys.r N x (sys.η^[2] t))
      (-sys.delay (sys.η^[2] t)) = ⊤
  · rw [htop2]; exact lt_top_iff_ne_top.mpr htop
  have hfin2_x : lyapunovVAt sys.δ sys.r N (segment sys.r N x (sys.η^[2] t))
      (-sys.delay (sys.η^[2] t)) < ⊤ := lt_top_iff_ne_top.mpr htop2
  obtain ⟨_, _, hη2_lt_t, hd_t_le, _⟩ := eta_iter2_bounds hdelay t
  let J := Icc (sys.η^[2] t) t
  have hxJ : IsSolOn sys J x := isSolOn_Icc_of_ordConnected hx hη2 ht hη2_lt_t
  have hη2_mem : sys.η^[2] t ∈ J := left_mem_Icc.mpr hη2_lt_t.le
  have ht_mem : t ∈ J := right_mem_Icc.mpr hη2_lt_t.le
  let y := rescaledSol sys J x t
  let lsys := linearizedCyclicDDE sys J x t
  have hldelay : lsys.IsValidDelay := hdelay
  have hy : IsSolOn lsys J y :=
    linearReduction_isSolOn hf1 hf2 hdelay hxJ (leftClosed_Icc hη2_lt_t.le) ht_mem
  have hV_eq : ∀ s ∈ J,
      lyapunovVAt sys.δ sys.r N (segment sys.r N x s) (-sys.delay s) =
        lyapunovVAt sys.δ sys.r N (segment sys.r N y s) (-sys.delay s) := fun s hs ↦
    (linearReduction_signChanges_and_lyapunovV_eq hf1 hdelay hxJ
      (leftClosed_Icc hη2_lt_t.le) ht_mem hs).2
  rw [hV_eq t ht_mem, hV_eq (sys.η^[2] t) hη2_mem]
  have hfin2 : lyapunovVAt sys.δ sys.r N (segment sys.r N y (sys.η^[2] t))
      (-sys.delay (sys.η^[2] t)) < ⊤ := by rwa [← hV_eq (sys.η^[2] t) hη2_mem]
  have hanti : ∀ {u v : ℝ}, u ∈ J → v ∈ J → u ≤ v →
      lyapunovVAt sys.δ sys.r N (segment sys.r N y v) (-sys.delay v) ≤
        lyapunovVAt sys.δ sys.r N (segment sys.r N y u) (-sys.delay u) := fun hu hv huv ↦ by
    rw [← hV_eq _ hu, ← hV_eq _ hv]
    exact lyapunovVAt_antitone_along_sol hf1 hf2 hdelay hxJ hu hv huv
  have hne_y : ∃ s ∈ truncKSet (-sys.delay t) N,
      extendByZero sys.r N (segment sys.r N y t) s ≠ 0 := by
    obtain ⟨s, hs, hs_ne⟩ := hne
    have hsK : s ∈ KSet sys.r N := by
      rcases hs with hsIcc | hNat
      · exact Or.inl ⟨by linarith [hd_t_le, hsIcc.1], hsIcc.2⟩
      · exact Or.inr hNat
    obtain ⟨c, hc, heq⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc hη2_lt_t.le) hf1
        ht_mem ht_mem hsK
    exact ⟨s, hs, by rw [heq]; exact mul_ne_zero hc.ne' hs_ne⟩
  have hy_coord_eq_zero : ∀ {k : ℕ} (hk : k ≤ N), coord N x k t = 0 →
      y ⟨k, Nat.lt_succ_of_le hk⟩ t = 0 := by
    intro k hk hzk
    have hkK : (k : ℝ) ∈ KSet sys.r N := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Or.inl ⟨by linarith [hdelay.1], by simp⟩
      · exact Or.inr ⟨k, ⟨hk_pos, hk⟩, rfl⟩
    obtain ⟨c, _, heq⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc hη2_lt_t.le) hf1
        ht_mem ht_mem hkK
    have hyk : extendByZero sys.r N (segment sys.r N y t) (k : ℝ) =
        y ⟨k, Nat.lt_succ_of_le hk⟩ t := by
      have h := segment_apply_nat_all (sys := lsys) hldelay hy ht_mem hk
      rwa [coord_of_le _ hk] at h
    have hxk : extendByZero sys.r N (segment sys.r N x t) (k : ℝ) = coord N x k t :=
      segment_apply_nat_all hdelay hxJ ht_mem hk
    rw [hyk, hxk, hzk, mul_zero] at heq
    exact heq
  have hzi_y : y ⟨i, by omega⟩ t = 0 := hy_coord_eq_zero hi hzi
  have hzn_y : (if h : i < N then y ⟨i + 1, by omega⟩ t else y 0 (sys.η t)) = 0 := by
    split_ifs with hlt
    · rw [nextCoord_of_lt _ _ hlt] at hznext
      exact hy_coord_eq_zero (by omega) hznext
    · have hiN : i = N := by omega
      rw [hiN, nextCoord_last, coord_of_le _ (Nat.zero_le N)] at hznext
      change x 0 (sys.η t) = 0 at hznext
      have hsK : (-sys.delay t) ∈ KSet sys.r N :=
        Or.inl ⟨by linarith [hd_t_le], by linarith [(hdelay.2.2.2 t).1]⟩
      obtain ⟨c, _, heq⟩ :=
        linearReduction_segment_eq_factor_mul hdelay hxJ (leftClosed_Icc hη2_lt_t.le) hf1
          ht_mem ht_mem hsK
      have hyη : extendByZero sys.r N (segment sys.r N y t) (-sys.delay t) = y 0 (sys.η t) :=
        segment_apply_neg_delay (sys := lsys) hldelay hy ht_mem
      have hxη : extendByZero sys.r N (segment sys.r N x t) (-sys.delay t) = x 0 (sys.η t) :=
        segment_apply_neg_delay hdelay hxJ ht_mem
      rw [hyη, hxη, hznext, mul_zero] at heq
      exact heq
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hi0 : i = 0 := by omega
    subst hi0
    simp only [lt_self_iff_false, ↓reduceDIte] at hzn_y
    exact drop_zero_dim hf1 hf2 hdelay hy hanti hfin2 hzi_y hzn_y hne_y
  · have hsc_t_fin : signChangesAt sys.r N (segment sys.r N y t) (-sys.delay t) < ⊤ := by
      have hVt := lt_of_le_of_lt (hanti hη2_mem ht_mem hη2_lt_t.le) hfin2
      rwa [lyapunovVAt_def, lyapunovV_lt_top_iff] at hVt
    rcases double_zero_trichotomy hN (fun l ↦ y l t) (y 0 (sys.η t)) hi hzi_y hzn_y with
        ⟨j, hj, hzj0, hzj1, hzj2⟩ | ⟨hzNm1, hzN, hneη⟩ | ⟨hall_t, hzη⟩
    · obtain ⟨s, hs_Ioo, hs_lt⟩ := drop_case1 hf1 hf2 hdelay hy hη2_lt_t le_rfl hsc_t_fin
        hj hzj0 hzj1 hzj2
      exact lt_of_lt_of_le hs_lt (hanti hη2_mem ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ hs_Ioo.1.le)
    · obtain ⟨s, hs_Ioo, hs_lt⟩ := drop_case2 hf1 hf2 hdelay hy hη2_lt_t le_rfl hN hsc_t_fin
        hzNm1 hzN hneη
      exact lt_of_lt_of_le hs_lt (hanti hη2_mem ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ hs_Ioo.1.le)
    · exact drop_case3 hf1 hf2 hdelay hN hxJ hfin2 (hall_t (Fin.last N) hi) hzη hne_y

/-- Theorem 3.4, literal-segment corollary assuming $t - r \in I$ and
$x_t \ne 0 \in \mathcal{C}_{\mathbb{K}}$. -/
theorem lyapunovVAt_strict_drop_of_double_zero_of_hist {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I) (htr : t - sys.r ∈ I) (hη2 : sys.η^[2] t ∈ I)
    (hxne : segment sys.r N x t ≠ 0)
    {i : ℕ} (hi : i ≤ N)
    (hzi : coord N x i t = 0) (hznext : nextCoord N sys.η x i t = 0) :
    lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = ⊤ ∨
      lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) <
        lyapunovVAt sys.δ sys.r N (segment sys.r N x (sys.η^[2] t))
          (-sys.delay (sys.η^[2] t)) :=
  lyapunovVAt_strict_drop_of_double_zero hf1 hf2 hdelay hx ht hη2
    (exists_ne_zero_on_truncKSet_of_segment_ne_zero_of_hist hf1 hf2 hdelay hx ht htr hxne)
    hi hzi hznext

end MainTheorems

end Papers.arxiv_2502_03648

