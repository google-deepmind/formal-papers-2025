module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Fernández, Isabel Lasheras, Cecilia
   Pola, "A mathematical perspective on the paradox that chemotherapy sometimes works
   backwards", arXiv:2503.10670 (v1), https://arxiv.org/abs/2503.10670v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10670.Model

import Papers.arxiv_2503_10670.GlobalExistence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Asymptotics of the Untreated Tumor-Vasculature System for `λ₁ > 0`

Global asymptotic convergence of solutions to the untreated Gompertz-Hahnfeldt system
(Eq. (9)) when `λ₁ > 0` (Theorem 1):

- When `b > λ₂`, every solution starting in `(0, ∞)²` converges to the unique positive
  equilibrium `(V_c, V_c)` as `t → +∞` via a Liénard-type energy functional.
- When `b ≤ λ₂`, every solution starting in `(0, ∞)²` converges to `(0, 0)` as `t → +∞` via a
  linear-logarithmic Lyapunov functional.

## Main declarations

- `Papers.arxiv_2503_10670.untreated_tendsto_criticalVolume_of_gt`: Theorem 1(a) (`b > λ₂`).
- `Papers.arxiv_2503_10670.untreated_tendsto_zero_of_le`: Theorem 1(b) (`b ≤ λ₂`).
- `Papers.arxiv_2503_10670.theorem1_untreated_pos_lam1`: combined Theorem 1.

## Source correspondence

* `arxiv.tex`: Theorem 1 (lines 147–161).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_10670

private lemma antitoneOn_of_hasDerivWithinAt_nonpos_Ici {L L' : ℝ → ℝ}
    (hLd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (L' t) (Ici 0) t)
    (hnonpos : ∀ t ∈ Ici (0 : ℝ), L' t ≤ 0) :
    AntitoneOn L (Ici 0) := by
  intro a ha b _ hab
  have hsub : Icc a b ⊆ Ici 0 := fun s hs ↦ ha.trans hs.1
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := L) (f' := L') (B := fun _ ↦ L a) (B' := fun _ ↦ 0)
    (fun s hs ↦ (hLd s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs ↦ (hLd s (hsub ⟨hs.1, hs.2.le⟩)).mono (Ici_subset_Ici.mpr (ha.trans hs.1)))
    (le_rfl : L a ≤ L a) continuousOn_const
    (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (L a))
    (fun s hs ↦ hnonpos s (hsub ⟨hs.1, hs.2.le⟩)) ⟨hab, le_rfl⟩

private lemma linear_drop_of_deriv_le {L L' : ℝ → ℝ} {a b m : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hLd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (L' t) (Ici 0) t)
    (hbound : ∀ s ∈ Ico a b, L' s ≤ -m) :
    L b ≤ L a - m * (b - a) := by
  have hsub : Icc a b ⊆ Ici 0 := fun s hs ↦ ha.trans hs.1
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := L) (f' := L') (B := fun s ↦ L a - m * (s - a)) (B' := fun _ ↦ -m)
    (fun s hs ↦ (hLd s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs ↦ (hLd s (hsub ⟨hs.1, hs.2.le⟩)).mono (Ici_subset_Ici.mpr (ha.trans hs.1)))
    (by simp)
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    (fun s _ ↦ ((hasDerivWithinAt_const s (Ici s) (L a)).sub
      (((hasDerivWithinAt_id s (Ici s)).sub_const a).const_mul m)).congr_deriv
      (by simp only [mul_one, zero_sub]))
    hbound ⟨hab, le_rfl⟩
  simpa using hle

private lemma tendsto_zero_of_lyapunov_step {L L' f f' : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hL_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ L t)
    (hLd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (L' t) (Ici 0) t)
    (hL'_le : ∀ t ∈ Ici (0 : ℝ), L' t ≤ -c * f t)
    (hf_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hfd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t)
    (hf'_bound : ∀ t ∈ Ici (0 : ℝ), |f' t| ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  have hL_anti : AntitoneOn L (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hLd fun t ht ↦
    (hL'_le t ht).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf_nn t ht))
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot; push Not at hnot
  let h : ℝ := ε / (2 * (C + 1))
  have hh : 0 < h := div_pos hε (by linarith)
  have hstep : ∀ t₀ ∈ Ici (0 : ℝ), ε ≤ f t₀ → L (t₀ + h) ≤ L t₀ - c * (ε / 2) * h := by
    intro t₀ ht₀ hft₀
    have hsub : Icc t₀ (t₀ + h) ⊆ Ici 0 := fun s hs ↦ ht₀.trans hs.1
    refine (linear_drop_of_deriv_le (b := t₀ + h) (m := c * (ε / 2)) ht₀ (by linarith) hLd
      fun s hs ↦ ?_).trans_eq (by ring)
    have hlip := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hfd (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hf'_bound x hx)
      ht₀ (hsub ⟨hs.1, hs.2.le⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hlip
    have hch : C * (s - t₀) < ε / 2 := by
      calc C * (s - t₀) ≤ C * h := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC
        _ < (C + 1) * h := mul_lt_mul_of_pos_right (by linarith) hh
        _ = ε / 2 := by dsimp [h]; field_simp [(by linarith : C + 1 ≠ 0)]
    have hfs : ε / 2 ≤ f s := by linarith [(abs_le.mp hlip).1]
    exact (hL'_le s (hsub ⟨hs.1, hs.2.le⟩)).trans (by nlinarith)
  have hex : ∀ T : ℝ, 0 ≤ T → ∃ t : ℝ, T ≤ t ∧ ε ≤ f t := fun T hT ↦ by
    obtain ⟨t, htT, hft⟩ := hnot T
    exact ⟨t, htT, le_of_not_gt
      (by simpa [Real.dist_eq, abs_of_nonneg (hf_nn t (hT.trans htT))] using hft)⟩
  let seq : ℕ → {t : ℝ // 0 ≤ t ∧ ε ≤ f t} :=
    Nat.rec ⟨Classical.choose (hex 0 le_rfl), Classical.choose_spec (hex 0 le_rfl)⟩
      (fun _ prev ↦
        let hprev := Classical.choose_spec (hex (prev.1 + h) (by linarith [prev.2.1]))
        ⟨Classical.choose (hex (prev.1 + h) (by linarith [prev.2.1])),
          ⟨by linarith [prev.2.1, hprev.1], hprev.2⟩⟩)
  let δ : ℝ := c * (ε / 2) * h
  have hδ : 0 < δ := by positivity
  have hdecay : ∀ n : ℕ, L ((seq n).1 + h) ≤ L 0 - (n + 1 : ℝ) * δ := by
    intro n
    induction n with
    | zero =>
      have h0 := hstep (seq 0).1 (seq 0).2.1 (seq 0).2.2
      have hL0 : L (seq 0).1 ≤ L 0 := hL_anti le_rfl (seq 0).2.1 (seq 0).2.1
      simp only [Nat.cast_zero, zero_add, one_mul]
      dsimp [δ]; linarith
    | succ n ih =>
      have h1 := hstep (seq (n + 1)).1 (seq (n + 1)).2.1 (seq (n + 1)).2.2
      have hgap : (seq n).1 + h ≤ (seq (n + 1)).1 :=
        (Classical.choose_spec (hex ((seq n).1 + h) (by linarith [(seq n).2.1]))).1
      have hL_le : L (seq (n + 1)).1 ≤ L ((seq n).1 + h) :=
        hL_anti (a := (seq n).1 + h) (add_nonneg (seq n).2.1 hh.le) (seq (n + 1)).2.1 hgap
      push_cast; dsimp [δ] at ih ⊢; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (L 0 / δ)
  have hlt : L 0 < (n + 1 : ℝ) * δ := by
    have hn1 : L 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    linarith
  linarith [hdecay n, hL_nn ((seq n).1 + h) (add_nonneg (seq n).2.1 hh.le)]

private lemma exists_first_zero_Ioc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hfa : f a < 0) (hfb : 0 ≤ f b) :
    ∃ tstar ∈ Ioc a b, f tstar = 0 ∧ ∀ s ∈ Ico a tstar, f s < 0 := by
  let S : Set ℝ := {s ∈ Icc a b | 0 ≤ f s}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hfb⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt_a : a < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hneg : ∀ s ∈ Ico a tstar, f s < 0 := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have htend : Tendsto f (𝓝[<] tstar) (𝓝 (f tstar)) :=
    (hf tstar hmem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hlt_a)
      fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩))
  have hle0 : f tstar ≤ 0 := le_of_tendsto htend
    (mem_of_superset (Ioo_mem_nhdsLT hlt_a) fun s hs ↦ (hneg s ⟨hs.1.le, hs.2⟩).le)
  exact ⟨tstar, ⟨hlt_a, hmem.1.2⟩, le_antisymm hle0 hmem.2, hneg⟩

private lemma exists_last_zero_Ico {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hfa : f a ≤ 0) (hfb : 0 < f b) :
    ∃ tstar ∈ Ico a b, f tstar = 0 ∧ ∀ s ∈ Ioc tstar b, 0 < f s := by
  obtain ⟨rstar, hr, hr0, hr_neg⟩ := exists_first_zero_Ioc
    ((hf.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg)
    (neg_le_neg hab) (by simpa using hfb) (by simpa using hfa)
  refine ⟨-rstar, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simpa using hr0, fun s hs ↦ ?_⟩
  have h1 : -f (-(-s)) < 0 := hr_neg (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [neg_neg] at h1; linarith

private lemma taylor_rem_bound_Ici {z z' z'' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hzd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' t) (Ici 0) t)
    (hz'd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z' (z'' t) (Ici 0) t)
    (hz'' : ∀ t ∈ Ici (0 : ℝ), |z'' t| ≤ C)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    |z (t + h) - z t - h * z' t| ≤ C * h ^ 2 := by
  have hsub : Icc t (t + h) ⊆ Ici 0 := fun s hs ↦ ht.trans hs.1
  let g : ℝ → ℝ := fun s ↦ z s - z' t * s
  have hgd : ∀ s ∈ Icc t (t + h), HasDerivWithinAt g (z' s - z' t) (Icc t (t + h)) s :=
    fun s hs ↦ (((hzd s (hsub hs)).mono hsub).sub
      ((hasDerivWithinAt_id s (Icc t (t + h))).const_mul (z' t))).congr_deriv (by simp)
  have hbound : ∀ s ∈ Icc t (t + h), ‖z' s - z' t‖ ≤ C * h := fun s hs ↦ by
    have hlip := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hz'd (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hz'' x hx) ht (hsub hs)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC)
  have hrem := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hgd hbound ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hrem
  have hgeq : g (t + h) - g t = z (t + h) - z t - h * z' t := by dsimp [g]; ring
  rw [hgeq] at hrem; nlinarith

/-- **Theorem 1(b)** (`arxiv.tex:153`): when `λ₁, b, d > 0`, `λ₂ ≥ 0`, and `b ≤ λ₂`, every global
forward solution `(V, K)` of (Eq. (9)) in `(0, ∞)²` satisfies
`lim_{t → +∞} (V(t), K(t)) = (0, 0)`. -/
theorem untreated_tendsto_zero_of_le {lam1 lam2 b d : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : b ≤ lam2)
    {V K : ℝ → ℝ} (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    Tendsto V atTop (𝓝 0) ∧ Tendsto K atTop (𝓝 0) := by
  have hV_pos : ∀ t ∈ Ici (0 : ℝ), 0 < V t := fun t ht ↦ (hsol t ht).1
  have hK_pos : ∀ t ∈ Ici (0 : ℝ), 0 < K t := fun t ht ↦ (hsol t ht).2.1
  have hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (untreatedTumorRHS lam1 (V t) (K t)) (Ici 0) t :=
    fun t ht ↦ (hsol t ht).2.2.1
  have hKd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) (Ici 0) t :=
    fun t ht ↦ (hsol t ht).2.2.2
  let M₀ : ℝ := max (max (V 0) (K 0)) ((b / d) ^ ((3 : ℝ) / 2)) + 1
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ (b / d) ^ ((3 : ℝ) / 2) := rpow_nonneg (div_nonneg hb.le hd.le) _
    dsimp [M₀]; linarith [le_max_right (max (V 0) (K 0)) ((b / d) ^ ((3 : ℝ) / 2))]
  have hupper := untreated_pos_lam1_le_upper hlam1 hlam2 hb hd rfl rfl hsol
  let L : ℝ → ℝ := fun t ↦ K t + (b / lam1) * V t
  let L' : ℝ → ℝ := fun t ↦
    untreatedVasculatureRHS lam2 b d (V t) (K t) + (b / lam1) * untreatedTumorRHS lam1 (V t) (K t)
  have hL_pos : ∀ t ∈ Ici (0 : ℝ), 0 < L t := fun t ht ↦ by
    dsimp [L]; positivity [hK_pos t ht, hV_pos t ht]
  have hLd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L (L' t) (Ici 0) t := fun t ht ↦
    (hKd t ht).add ((hVd t ht).const_mul (b / lam1))
  have hL'_le : ∀ t ∈ Ici (0 : ℝ), L' t ≤ -d * K t * V t ^ ((2 : ℝ) / 3) := fun t ht ↦ by
    have hVt := hV_pos t ht; have hKt := hK_pos t ht
    have hlog_inv : Real.log (V t / K t) = -Real.log (K t / V t) := by rw [← Real.log_inv, inv_div]
    have hlog_le : Real.log (K t / V t) ≤ K t / V t - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hKt hVt)
    have hmul_le : b * V t * Real.log (K t / V t) ≤ b * K t - b * V t := by
      calc b * V t * Real.log (K t / V t)
          ≤ b * V t * (K t / V t - 1) := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hb.le hVt.le)
        _ = b * K t - b * V t := by field_simp [hVt.ne']
    have hL'_eq : L' t =
        -lam2 * K t + b * V t - d * K t * V t ^ ((2 : ℝ) / 3) + b * V t * Real.log (K t / V t) := by
      dsimp [L']; rw [untreatedVasculatureRHS_def, untreatedTumorRHS_def, hlog_inv]
      field_simp [hlam1.ne']
    rw [hL'_eq]; nlinarith [rpow_nonneg hVt.le ((2 : ℝ) / 3)]
  have hL_anti : AntitoneOn L (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hLd fun t ht ↦
    (hL'_le t ht).trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hK_pos t ht).le)
      (rpow_nonneg (hV_pos t ht).le ((2 : ℝ) / 3)))
  have hL_tendsto : Tendsto L atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    by_contra hnot; push Not at hnot
    have hL_ge : ∀ t ∈ Ici (0 : ℝ), ε ≤ L t := fun t ht ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨s, hst, hs_ge⟩ := hnot t
      have hLs_le : L s ≤ L t := hL_anti ht (ht.trans hst) hst
      rw [Real.dist_eq, sub_zero, abs_of_pos (hL_pos s (ht.trans hst))] at hs_ge; linarith
    let v₁ : ℝ := min (ε * lam1 / (4 * b)) (ε / 4)
    have hv₁ : 0 < v₁ := lt_min (by positivity) (by linarith)
    have hV_high : ∀ T ∈ Ici (0 : ℝ), ∃ t ∈ Ici T, v₁ ≤ V t := by
      intro T hT; by_contra hall; push Not at hall
      let α : ℝ := lam1 * Real.log 2
      have hα : 0 < α := mul_pos hlam1 (Real.log_pos (by norm_num))
      have hV_exp : ∀ t ∈ Ici T, V T * Real.exp (α * (t - T)) ≤ V t := fun t ht ↦ by
        have hsub : Icc T t ⊆ Ici 0 := fun s hs ↦ hT.trans hs.1
        have hle := image_le_of_deriv_right_le_deriv_boundary
          (f := fun s ↦ -V s * Real.exp (-α * (s - T)))
          (f' := fun s ↦ -(untreatedTumorRHS lam1 (V s) (K s) - α * V s) *
            Real.exp (-α * (s - T)))
          (B := fun _ ↦ -V T) (B' := fun _ ↦ 0)
          ((ContinuousOn.neg fun s (hs : s ∈ Icc T t) ↦
            (hVd s (hsub hs)).continuousWithinAt.mono hsub).mul
            (Continuous.continuousOn (by fun_prop)))
          (fun s hs ↦ by
            have hd1 := ((hVd s (hsub ⟨hs.1, hs.2.le⟩)).mono
              (Ici_subset_Ici.mpr (hT.trans hs.1))).neg
            have hd2 : HasDerivWithinAt (fun r ↦ Real.exp (-α * (r - T)))
                (-α * Real.exp (-α * (s - T))) (Ici s) s :=
              ((((hasDerivWithinAt_id s (Ici s)).sub_const T).const_mul (-α)).exp).congr_deriv
                (by simp only [id_eq, mul_one]; ring)
            exact (hd1.mul hd2).congr_deriv (by simp only [Pi.neg_apply]; ring))
          (by simp) continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (-V T))
          (fun s hs ↦ by
            have hsT : s ∈ Ici T := hs.1; have hs0 : s ∈ Ici 0 := hT.trans hsT
            have hVs_lt : V s < v₁ := hall s hsT
            have hbv : (b / lam1) * V s ≤ ε / 4 := by
              calc (b / lam1) * V s ≤ (b / lam1) * v₁ :=
                    mul_le_mul_of_nonneg_left hVs_lt.le (by positivity)
                _ ≤ (b / lam1) * (ε * lam1 / (4 * b)) :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
                _ = ε / 4 := by field_simp [hlam1.ne', hb.ne']
            have hKs_ge : 3 * v₁ ≤ K s := by
              have h1 : (3 / 4) * ε ≤ K s := by linarith [hL_ge s hs0]
              have h2 : v₁ ≤ ε / 4 := min_le_right _ _; linarith
            have hdiv_le : V s / K s ≤ 1 / 2 := by rw [div_le_iff₀ (hK_pos s hs0)]; linarith
            have hlog_le : Real.log (V s / K s) ≤ -Real.log 2 := by
              calc Real.log (V s / K s) ≤ Real.log (1 / 2) :=
                    Real.log_le_log (div_pos (hV_pos s hs0) (hK_pos s hs0)) hdiv_le
                _ = -Real.log 2 := by rw [one_div, Real.log_inv]
            have hge_α : α * V s ≤ untreatedTumorRHS lam1 (V s) (K s) := by
              rw [untreatedTumorRHS_def]; dsimp [α]; nlinarith [mul_pos hlam1 (hV_pos s hs0)]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
          ⟨ht, le_rfl⟩
        have h1 : V T ≤ V t * Real.exp (-α * (t - T)) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (α * (t - T))).le
        have h3 : V t * Real.exp (-α * (t - T)) * Real.exp (α * (t - T)) = V t := by
          rw [mul_assoc (V t), ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        exact h2.trans_eq h3
      have htend : Tendsto (fun t ↦ V T * Real.exp (α * (t - T))) atTop atTop :=
        Tendsto.const_mul_atTop (hV_pos T hT) (tendsto_exp_atTop.comp
          (Tendsto.const_mul_atTop hα (tendsto_atTop_add_const_right _ (-T) tendsto_id)))
      obtain ⟨t, ht_ge, ht_gt⟩ :=
        ((eventually_ge_atTop T).and (htend.eventually (eventually_gt_atTop v₁))).exists
      exact not_lt_of_ge (ht_gt.le.trans (hV_exp t ht_ge)) (hall t ht_ge)
    have hV_low : ∀ T ∈ Ici (0 : ℝ), ∃ t ∈ Ici T, V t ≤ v₁ / 2 := by
      intro T hT; by_contra hall; push Not at hall
      let cK : ℝ := lam2 + d * M₀ ^ ((2 : ℝ) / 3)
      have hcK : 0 < cK := add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hM₀_pos _))
      let k₀ : ℝ := min (K T) (b * (v₁ / 2) / cK)
      have hk₀ : 0 < k₀ := lt_min (hK_pos T hT) (by positivity)
      have hK_ge : ∀ t ∈ Ici T, k₀ ≤ K t := fun t ht ↦ by
        have hsub : Icc T t ⊆ Ici 0 := fun s hs ↦ hT.trans hs.1
        have hle := image_le_of_deriv_right_le_deriv_boundary
          (f := fun s ↦ (k₀ - K s) * Real.exp (cK * (s - T)))
          (f' := fun s ↦ (-untreatedVasculatureRHS lam2 b d (V s) (K s) + cK * (k₀ - K s)) *
            Real.exp (cK * (s - T)))
          (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
          ((continuousOn_const.sub
            (fun s (hs : s ∈ Icc T t) ↦ (hKd s (hsub hs)).continuousWithinAt.mono hsub)).mul
            (Continuous.continuousOn (by fun_prop)))
          (fun s hs ↦ by
            have hd1 := (hasDerivWithinAt_const s (Ici s) k₀).sub
              ((hKd s (hsub ⟨hs.1, hs.2.le⟩)).mono (Ici_subset_Ici.mpr (hT.trans hs.1)))
            have hd2 : HasDerivWithinAt (fun r ↦ Real.exp (cK * (r - T)))
                (cK * Real.exp (cK * (s - T))) (Ici s) s :=
              ((((hasDerivWithinAt_id s (Ici s)).sub_const T).const_mul cK).exp).congr_deriv
                (by simp only [id_eq, mul_one]; ring)
            exact (hd1.mul hd2).congr_deriv (by simp only [Pi.sub_apply]; ring))
          (by simp [k₀]) continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Ici s) 0)
          (fun s hs ↦ by
            have hsT : s ∈ Ici T := hs.1; have hs0 : s ∈ Ici 0 := hT.trans hsT
            have hVs_gt : v₁ / 2 < V s := hall s hsT
            have hpow : V s ^ ((2 : ℝ) / 3) ≤ M₀ ^ ((2 : ℝ) / 3) :=
              rpow_le_rpow (hV_pos s hs0).le (hupper s hs0).1 (by norm_num)
            have hKd_ge : -cK * K s + b * (v₁ / 2) ≤
                untreatedVasculatureRHS lam2 b d (V s) (K s) := by
              rw [untreatedVasculatureRHS_def]; dsimp [cK]
              nlinarith [mul_nonneg hd.le (hK_pos s hs0).le]
            have hk₀_le : cK * k₀ ≤ b * (v₁ / 2) := by
              have hmin : k₀ ≤ b * (v₁ / 2) / cK := min_le_right _ _
              linarith [(le_div_iff₀ hcK).mp hmin]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
          ⟨ht, le_rfl⟩
        have h1 : (k₀ - K t) * Real.exp (cK * (t - T)) ≤ 0 := by linarith
        have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos (-cK * (t - T))).le
        rw [mul_assoc, ← Real.exp_add, show cK * (t - T) + -cK * (t - T) = 0 by ring,
          Real.exp_zero, mul_one] at h2; linarith
      let δ₀ : ℝ := d * k₀ * (v₁ / 2) ^ ((2 : ℝ) / 3)
      have hδ₀ : 0 < δ₀ := by positivity
      have hL_drop : ∀ t ∈ Ici T, L t ≤ L T - δ₀ * (t - T) := fun t ht ↦
        linear_drop_of_deriv_le hT ht hLd fun s hs ↦ by
          have hsT : s ∈ Ici T := hs.1; have hs0 : s ∈ Ici 0 := hT.trans hsT
          have hVs_gt : v₁ / 2 < V s := hall s hsT
          have hpow : (v₁ / 2) ^ ((2 : ℝ) / 3) ≤ V s ^ ((2 : ℝ) / 3) :=
            rpow_le_rpow (by linarith) hVs_gt.le (by norm_num)
          have h1 : δ₀ ≤ d * K s * V s ^ ((2 : ℝ) / 3) := by
            dsimp [δ₀]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hK_ge s hsT) hd.le) hpow
              (rpow_nonneg (by linarith) _) (mul_nonneg hd.le (hK_pos s hs0).le)
          linarith [hL'_le s hs0]
      obtain ⟨t, ht_ge, ht_gt⟩ := ((eventually_ge_atTop T).and
        ((tendsto_atTop_add_const_right _ (-T) tendsto_id).eventually
          (eventually_gt_atTop (L T / δ₀)))).exists
      simp only [id_eq] at ht_gt
      have h1 : L T < δ₀ * (t - T) := by linarith [(div_lt_iff₀ hδ₀).mp ht_gt]
      linarith [hL_drop t ht_ge, hL_pos t (hT.trans ht_ge)]
    have hv₁_le_M₀ : v₁ ≤ M₀ := by
      obtain ⟨t, ht, hVt⟩ := hV_high 0 le_rfl; exact hVt.trans (hupper t ht).1
    let Cup : ℝ := lam1 * v₁ * Real.log (2 * M₀ / v₁)
    have hlog2_pos : 0 < Real.log (2 * M₀ / v₁) :=
      Real.log_pos (by rw [one_lt_div hv₁]; linarith)
    have hCup : 0 < Cup := by positivity
    let δL : ℝ := d * ((3 / 4) * ε) * (v₁ / 2) ^ ((2 : ℝ) / 3) * ((v₁ / 2) / Cup)
    have hδL : 0 < δL := by positivity
    have hcross : ∀ T ∈ Ici (0 : ℝ), ∃ T' ∈ Ici T, L T' ≤ L T - δL := by
      intro T hT
      obtain ⟨t₁, ht₁T, hVt₁⟩ := hV_low T hT
      obtain ⟨t₂, ht₂t₁, hVt₂⟩ := hV_high t₁ (hT.trans ht₁T)
      have ht₁t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂t₁ fun h ↦ by linarith [h ▸ hVt₁]
      have hsub₁ : Icc t₁ t₂ ⊆ Ici 0 := fun s hs ↦ (hT.trans ht₁T).trans hs.1
      obtain ⟨ta, hta, hVta, hV_gt_half⟩ := exists_last_zero_Ico (f := fun s ↦ V s - v₁ / 2)
        (ContinuousOn.sub (fun s hs ↦ (hVd s (hsub₁ hs)).continuousWithinAt.mono hsub₁)
          continuousOn_const) ht₁t₂.le (by linarith) (by linarith)
      have hVta_eq : V ta = v₁ / 2 := by linarith
      have hsub₂ : Icc ta t₂ ⊆ Ici 0 := fun s hs ↦ (hT.trans (ht₁T.trans hta.1)).trans hs.1
      obtain ⟨tb, htb, hVtb, hV_lt_v₁⟩ := exists_first_zero_Ioc (f := fun s ↦ V s - v₁)
        (ContinuousOn.sub (fun s hs ↦ (hVd s (hsub₂ hs)).continuousWithinAt.mono hsub₂)
          continuousOn_const) hta.2.le (by linarith) (by linarith)
      have hVtb_eq : V tb = v₁ := by linarith
      have hsub_ab : Icc ta tb ⊆ Ici 0 := fun s hs ↦ (hT.trans (ht₁T.trans hta.1)).trans hs.1
      have hV_band : ∀ s ∈ Icc ta tb, v₁ / 2 ≤ V s ∧ V s ≤ v₁ := fun s hs ↦
        ⟨by rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · exact hVta_eq.ge
            · linarith [hV_gt_half s ⟨hgt, hs.2.trans htb.2⟩],
         by rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · exact hVtb_eq.le
            · linarith [hV_lt_v₁ s ⟨hs.1, hlt⟩]⟩
      have hK_band : ∀ s ∈ Icc ta tb, (3 / 4) * ε ≤ K s := fun s hs ↦ by
        have hbv : (b / lam1) * V s ≤ ε / 4 := by
          calc (b / lam1) * V s ≤ (b / lam1) * v₁ :=
                mul_le_mul_of_nonneg_left (hV_band s hs).2 (by positivity)
            _ ≤ (b / lam1) * (ε * lam1 / (4 * b)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = ε / 4 := by field_simp [hlam1.ne', hb.ne']
        linarith [hL_ge s (hsub_ab hs)]
      have hVd_ab : ∀ s ∈ Icc ta tb, ‖untreatedTumorRHS lam1 (V s) (K s)‖ ≤ Cup := fun s hs ↦ by
        have hs0 := hsub_ab hs; have hVs_band := hV_band s hs
        have hVs_le_Ks : V s ≤ K s := by
          have : v₁ ≤ ε / 4 := min_le_right _ _; linarith [hK_band s hs]
        have hdiv_ge1 : 1 ≤ K s / V s := (one_le_div (hV_pos s hs0)).mpr hVs_le_Ks
        have hdiv_le : K s / V s ≤ 2 * M₀ / v₁ := by
          rw [div_le_div_iff₀ (hV_pos s hs0) hv₁]; nlinarith [(hupper s hs0).2, hVs_band.1]
        have hlog_nn : 0 ≤ Real.log (K s / V s) := Real.log_nonneg hdiv_ge1
        have hlog_le : Real.log (K s / V s) ≤ Real.log (2 * M₀ / v₁) :=
          Real.log_le_log (by linarith) hdiv_le
        have hlog_inv : Real.log (V s / K s) = -Real.log (K s / V s) := by
          rw [← Real.log_inv, inv_div]
        have hV'_eq : untreatedTumorRHS lam1 (V s) (K s) =
            lam1 * V s * Real.log (K s / V s) := by
          rw [untreatedTumorRHS_def, hlog_inv]; ring
        rw [hV'_eq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hlam1.le
          (hV_pos s hs0).le) hlog_nn)]
        dsimp [Cup]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hVs_band.2 hlam1.le) hlog_le hlog_nn
          (mul_nonneg hlam1.le hv₁.le)
      have hlip := (convex_Icc ta tb).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hVd s (hsub_ab hs)).mono hsub_ab) hVd_ab
        ⟨le_rfl, htb.1.le⟩ ⟨htb.1.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hVtb_eq, hVta_eq,
        abs_of_pos (by linarith : 0 < v₁ - v₁ / 2), abs_of_pos (sub_pos.mpr htb.1)] at hlip
      have hdt : (v₁ / 2) / Cup ≤ tb - ta := by rw [div_le_iff₀ hCup]; linarith
      let δK : ℝ := d * ((3 / 4) * ε) * (v₁ / 2) ^ ((2 : ℝ) / 3)
      have hδK : 0 < δK := by positivity
      have hL_tb : L tb ≤ L ta - δK * (tb - ta) :=
        linear_drop_of_deriv_le (hT.trans (ht₁T.trans hta.1)) htb.1.le hLd fun s hs ↦ by
          have hs_ab : s ∈ Icc ta tb := ⟨hs.1, hs.2.le⟩
          have hpow : (v₁ / 2) ^ ((2 : ℝ) / 3) ≤ V s ^ ((2 : ℝ) / 3) :=
            rpow_le_rpow (by linarith) (hV_band s hs_ab).1 (by norm_num)
          have h1 : δK ≤ d * K s * V s ^ ((2 : ℝ) / 3) := by
            dsimp [δK]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hK_band s hs_ab) hd.le) hpow
              (rpow_nonneg (by linarith) _) (mul_nonneg hd.le (hK_pos s (hsub_ab hs_ab)).le)
          linarith [hL'_le s (hsub_ab hs_ab)]
      have hLta_le : L ta ≤ L T := hL_anti hT (hT.trans (ht₁T.trans hta.1)) (ht₁T.trans hta.1)
      have hδ_eq : δK * ((v₁ / 2) / Cup) = δL := by dsimp [δK, δL]
      have htb_mem : tb ∈ Ici T := le_trans ht₁T (le_trans hta.1 htb.1.le)
      exact ⟨tb, htb_mem, by nlinarith⟩
    let Tseq : ℕ → {T : ℝ // 0 ≤ T} := Nat.rec ⟨0, le_rfl⟩
      (fun _ prev ↦ ⟨Classical.choose (hcross prev.1 prev.2),
        prev.2.trans (Classical.choose_spec (hcross prev.1 prev.2)).1⟩)
    have hL_seq : ∀ n : ℕ, L (Tseq n).1 ≤ L 0 - (n : ℝ) * δL := fun n ↦ by
      induction n with
      | zero => simp [Tseq]
      | succ n ih =>
        have hstep : L (Tseq (n + 1)).1 ≤ L (Tseq n).1 - δL :=
          (Classical.choose_spec (hcross (Tseq n).1 (Tseq n).2)).2
        push_cast; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (L 0 / δL)
    have hlt : L 0 < (n : ℝ) * δL := (div_lt_iff₀ hδL).mp hn
    linarith [hL_seq n, hL_pos (Tseq n).1 (Tseq n).2]
  have hK_tendsto : Tendsto K atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL_tendsto
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hK_pos t ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp [L]; linarith [mul_pos (div_pos hb hlam1) (hV_pos t ht)])
  have hV_tendsto : Tendsto V atTop (𝓝 0) := by
    have hscaled : Tendsto (fun t ↦ (lam1 / b) * L t) atTop (𝓝 ((lam1 / b) * 0)) :=
      hL_tendsto.const_mul (lam1 / b)
    rw [mul_zero] at hscaled
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hV_pos t ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have h1 : (b / lam1) * V t ≤ L t := by dsimp [L]; linarith [hK_pos t ht]
    calc V t = (lam1 / b) * ((b / lam1) * V t) := by field_simp [hlam1.ne', hb.ne']
      _ ≤ (lam1 / b) * L t := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ⟨hV_tendsto, hK_tendsto⟩

/-- **Theorem 1(a)** (`arxiv.tex:152`): when `λ₁, b, d > 0`, `λ₂ ≥ 0`, and `b > λ₂`, every global
forward solution `(V, K)` of (Eq. (9)) in `(0, ∞)²` converges to the unique positive
equilibrium `(V_c, V_c)` as `t → +∞`. -/
theorem untreated_tendsto_criticalVolume_of_gt {lam1 lam2 b d : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hbl : lam2 < b)
    {V K : ℝ → ℝ} (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    Tendsto V atTop (𝓝 (criticalVolume lam2 b d)) ∧
    Tendsto K atTop (𝓝 (criticalVolume lam2 b d)) := by
  have hb : 0 < b := hlam2.trans_lt hbl
  have hV_pos : ∀ t ∈ Ici (0 : ℝ), 0 < V t := fun t ht ↦ (hsol t ht).1
  have hK_pos : ∀ t ∈ Ici (0 : ℝ), 0 < K t := fun t ht ↦ (hsol t ht).2.1
  have hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (untreatedTumorRHS lam1 (V t) (K t)) (Ici 0) t :=
    fun t ht ↦ (hsol t ht).2.2.1
  have hKd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) (Ici 0) t :=
    fun t ht ↦ (hsol t ht).2.2.2
  let Vc : ℝ := criticalVolume lam2 b d
  have hVc : 0 < Vc := criticalVolume_pos hbl hd
  let μ : ℝ := b - lam2
  have hμ : 0 < μ := sub_pos.mpr hbl
  have hdVc : d * Vc ^ ((2 : ℝ) / 3) = μ := by
    dsimp [Vc, μ]; rw [criticalVolume_rpow_two_thirds hbl.le hd]; field_simp [hd.ne']
  let u : ℝ → ℝ := fun t ↦ Real.log (V t / Vc)
  let z : ℝ → ℝ := fun t ↦ Real.log (V t / K t)
  let u' : ℝ → ℝ := fun t ↦ -lam1 * z t
  let z' : ℝ → ℝ := fun t ↦
    -lam1 * z t - b * (Real.exp (z t) - 1) + μ * (Real.exp (((2 : ℝ) / 3) * u t) - 1)
  have hud : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t := fun t ht ↦ by
    refine (((hVd t ht).div_const Vc).log (div_pos (hV_pos t ht) hVc).ne').congr_deriv ?_
    rw [untreatedTumorRHS_def]; dsimp [z, u']; field_simp [hVc.ne', (hV_pos t ht).ne']
  have hzd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' t) (Ici 0) t := fun t ht ↦ by
    have hVt := hV_pos t ht; have hKt := hK_pos t ht
    refine (((hVd t ht).div (hKd t ht) hKt.ne').log (div_pos hVt hKt).ne').congr_deriv ?_
    have hexp_z : Real.exp (z t) = V t / K t := Real.exp_log (div_pos hVt hKt)
    have hexp_u : Real.exp (((2 : ℝ) / 3) * u t) = (V t / Vc) ^ ((2 : ℝ) / 3) := by
      dsimp [u]; rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hVt hVc)]
    have hV_rpow : d * K t * V t ^ ((2 : ℝ) / 3) = μ * K t * (V t / Vc) ^ ((2 : ℝ) / 3) := by
      have h1 : V t = Vc * (V t / Vc) := (mul_div_cancel₀ _ hVc.ne').symm
      calc d * K t * V t ^ ((2 : ℝ) / 3)
          = d * K t * (Vc * (V t / Vc)) ^ ((2 : ℝ) / 3) := by nth_rw 1 [h1]
        _ = (d * Vc ^ ((2 : ℝ) / 3)) * K t * (V t / Vc) ^ ((2 : ℝ) / 3) := by
            rw [Real.mul_rpow hVc.le (div_pos hVt hVc).le]; ring
        _ = μ * K t * (V t / Vc) ^ ((2 : ℝ) / 3) := by rw [hdVc]
    dsimp [z']
    rw [untreatedTumorRHS_def, untreatedVasculatureRHS_def, hexp_z, hexp_u, hV_rpow]
    dsimp [μ]; field_simp [hVt.ne', hKt.ne']; ring
  let E : ℝ → ℝ := fun t ↦
    (1 / 2) * (z t) ^ 2 + (μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t)
  let E' : ℝ → ℝ := fun t ↦ -lam1 * (z t) ^ 2 - b * z t * (Real.exp (z t) - 1)
  have hEd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E (E' t) (Ici 0) t := fun t ht ↦ by
    have hd1 : HasDerivWithinAt (fun s ↦ (1 / 2) * (z s) ^ 2) ((1 / 2) * (2 * z t * z' t))
        (Ici 0) t := (((hzd t ht).pow 2).const_mul ((1 : ℝ) / 2)).congr_deriv (by ring)
    have hd2 : HasDerivWithinAt
        (fun s ↦ (μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u s) - 1) - u s))
        ((μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) * (((2 : ℝ) / 3) * u' t)) -
          u' t)) (Ici 0) t :=
      (((((hud t ht).const_mul ((2 : ℝ) / 3)).exp.sub_const 1).const_mul (3 / 2)).sub
        (hud t ht)).const_mul (μ / lam1)
    refine (hd1.add hd2).congr_deriv ?_
    dsimp [E', z', u']; field_simp [hlam1.ne']; ring
  have hΦ_nn : ∀ w : ℝ, 0 ≤ (3 / 2) * (Real.exp (((2 : ℝ) / 3) * w) - 1) - w := fun w ↦ by
    linarith [Real.add_one_le_exp (((2 : ℝ) / 3) * w)]
  have hE_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ E t := fun t _ ↦ by
    dsimp [E]; have := sq_nonneg (z t); have := hΦ_nn (u t)
    have : 0 ≤ μ / lam1 := by positivity
    nlinarith
  have hE'_le : ∀ t ∈ Ici (0 : ℝ), E' t ≤ -lam1 * (z t) ^ 2 := fun t _ ↦ by
    have hzx : 0 ≤ z t * (Real.exp (z t) - 1) := by
      rcases le_or_gt 0 (z t) with hz | hz
      · exact mul_nonneg hz (sub_nonneg.mpr (Real.one_le_exp hz))
      · exact mul_nonneg_of_nonpos_of_nonpos hz.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hz.le))
    dsimp [E']; nlinarith
  have hE_anti : AntitoneOn E (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hEd fun t ht ↦
    (hE'_le t ht).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (z t)))
  have hE_le0 : ∀ t ∈ Ici (0 : ℝ), E t ≤ E 0 := fun t ht ↦ hE_anti le_rfl ht ht
  let Mz : ℝ := 1 + 2 * E 0
  have hMz_nn : 0 ≤ Mz := by dsimp [Mz]; linarith [hE_nn 0 le_rfl]
  have hz_bound : ∀ t ∈ Ici (0 : ℝ), |z t| ≤ Mz := fun t ht ↦ by
    have hsq : (z t) ^ 2 ≤ 2 * E 0 := by
      have := hΦ_nn (u t); have : 0 ≤ μ / lam1 := by positivity
      have h3 := hE_le0 t ht
      change (1 / 2) * (z t) ^ 2 +
        (μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t) ≤ E 0 at h3
      nlinarith
    have habs_le : |z t| ≤ 1 + (z t) ^ 2 := by nlinarith [sq_abs (z t)]
    dsimp [Mz]; linarith
  let B₀ : ℝ := (lam1 / μ) * E 0
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (by positivity) (hE_nn 0 le_rfl)
  let Mu : ℝ := max (B₀ + 3 / 2) (1 + 6 * B₀)
  have hMu_nn : 0 ≤ Mu := le_trans (by linarith) (le_max_left _ _)
  have hu_bound : ∀ t ∈ Ici (0 : ℝ), |u t| ≤ Mu := fun t ht ↦ by
    have hΦ_le : (3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t ≤ B₀ := by
      have h1 : (μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t) ≤ E 0 := by
        have hEt := hE_le0 t ht
        change (1 / 2) * (z t) ^ 2 +
          (μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t) ≤ E 0 at hEt
        nlinarith [sq_nonneg (z t)]
      calc (3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t
          = (lam1 / μ) * ((μ / lam1) * ((3 / 2) * (Real.exp (((2 : ℝ) / 3) * u t) - 1) - u t)) := by
            field_simp [hlam1.ne', hμ.ne']
        _ ≤ B₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have : 0 < Real.exp (((2 : ℝ) / 3) * u t) := Real.exp_pos _
      linarith [le_max_left (B₀ + 3 / 2) (1 + 6 * B₀)]
    · rcases le_or_gt (u t) 0 with hu | hu
      · linarith
      · let y : ℝ := ((2 : ℝ) / 3) * u t
        have hhalf : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
        have hquad : 1 + y + y ^ 2 / 4 ≤ Real.exp y := by
          have hsq := pow_le_pow_left₀ (by dsimp [y]; linarith) hhalf 2
          have hexp2 : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [sq, ← Real.exp_add, add_halves]
          linarith
        have hΦ_ge : (1 / 6) * (u t) ^ 2 ≤ (3 / 2) * (Real.exp y - 1) - u t := by
          dsimp [y] at hquad ⊢; linarith
        have hu_sq : (u t) ^ 2 ≤ 6 * B₀ := by dsimp [y] at hΦ_ge; linarith
        have hu_le : u t ≤ 1 + 6 * B₀ := by nlinarith
        linarith [le_max_right (B₀ + 3 / 2) (1 + 6 * B₀)]
  let Cz : ℝ := lam1 * Mz + b * (Real.exp Mz + 1) + μ * (Real.exp (((2 : ℝ) / 3) * Mu) + 1)
  have hz'_bound : ∀ t ∈ Ici (0 : ℝ), |z' t| ≤ Cz := fun t ht ↦ by
    have h2 : |Real.exp (z t) - 1| ≤ Real.exp Mz + 1 := by
      calc |Real.exp (z t) - 1| ≤ |Real.exp (z t)| + |(1 : ℝ)| := abs_sub _ _
        _ = Real.exp (z t) + 1 := by rw [abs_of_pos (Real.exp_pos _), abs_one]
        _ ≤ Real.exp Mz + 1 := by linarith [Real.exp_le_exp.mpr (abs_le.mp (hz_bound t ht)).2]
    have h3 : |Real.exp (((2 : ℝ) / 3) * u t) - 1| ≤ Real.exp (((2 : ℝ) / 3) * Mu) + 1 := by
      calc |Real.exp (((2 : ℝ) / 3) * u t) - 1|
          ≤ |Real.exp (((2 : ℝ) / 3) * u t)| + |(1 : ℝ)| := abs_sub _ _
        _ = Real.exp (((2 : ℝ) / 3) * u t) + 1 := by rw [abs_of_pos (Real.exp_pos _), abs_one]
        _ ≤ Real.exp (((2 : ℝ) / 3) * Mu) + 1 := by
            linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (abs_le.mp (hu_bound t ht)).2 (by norm_num : (0 : ℝ) ≤ 2 / 3))]
    calc |z' t|
        ≤ |-lam1 * z t - b * (Real.exp (z t) - 1)| +
            |μ * (Real.exp (((2 : ℝ) / 3) * u t) - 1)| := abs_add_le _ _
      _ ≤ |-lam1 * z t| + |b * (Real.exp (z t) - 1)| +
            |μ * (Real.exp (((2 : ℝ) / 3) * u t) - 1)| := by
            linarith [abs_sub (-lam1 * z t) (b * (Real.exp (z t) - 1))]
      _ = lam1 * |z t| + b * |Real.exp (z t) - 1| +
            μ * |Real.exp (((2 : ℝ) / 3) * u t) - 1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam1, abs_of_pos hb, abs_of_pos hμ]
      _ ≤ Cz := by dsimp [Cz]; nlinarith [hz_bound t ht]
  have hz_sq_tendsto : Tendsto (fun t ↦ (z t) ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_step (f' := fun t ↦ 2 * z t * z' t)
      hlam1 (by positivity : 0 ≤ 2 * Mz * Cz) hE_nn hEd hE'_le
      (fun t _ ↦ sq_nonneg (z t))
      (fun t ht ↦ ((hzd t ht).pow 2).congr_deriv (by norm_num))
      (fun t ht ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul (by linarith [hz_bound t ht])
          (hz'_bound t ht) (abs_nonneg _) (by positivity))
  have hz_tendsto : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_sq_tendsto (δ ^ 2) (sq_pos_of_pos hδ)
    refine ⟨N, fun t ht ↦ ?_⟩
    have hsq := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (z t))] at hsq
    have habs : |z t| < δ := (abs_lt_of_sq_lt_sq' (by linarith [sq_abs (z t)]) hδ.le).2
    rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le habs (min_le_left _ _)
  let z'' : ℝ → ℝ := fun t ↦
    (-lam1 - b * Real.exp (z t)) * z' t +
      μ * ((2 / 3) * Real.exp (((2 : ℝ) / 3) * u t)) * u' t
  have hz'd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z' (z'' t) (Ici 0) t := fun t ht ↦ by
    refine ((((hzd t ht).const_mul (-lam1)).sub (((hzd t ht).exp.sub_const 1).const_mul b)).add
      (((((hud t ht).const_mul ((2 : ℝ) / 3)).exp).sub_const 1).const_mul μ)).congr_deriv ?_
    dsimp [z'']; ring
  let Cz2 : ℝ :=
    (lam1 + b * Real.exp Mz) * Cz + μ * ((2 / 3) * Real.exp (((2 : ℝ) / 3) * Mu)) * (lam1 * Mz)
  have hCz2_nn : 0 ≤ Cz2 := by positivity
  have hz''_bound : ∀ t ∈ Ici (0 : ℝ), |z'' t| ≤ Cz2 := fun t ht ↦ by
    have h1 : |-lam1 - b * Real.exp (z t)| ≤ lam1 + b * Real.exp Mz := by
      have hexp : Real.exp (z t) ≤ Real.exp Mz := Real.exp_le_exp.mpr (abs_le.mp (hz_bound t ht)).2
      calc |-lam1 - b * Real.exp (z t)|
          ≤ |-lam1| + |b * Real.exp (z t)| := abs_sub _ _
        _ = lam1 + b * Real.exp (z t) := by
            rw [abs_neg, abs_of_pos hlam1, abs_mul, abs_of_pos hb, abs_of_pos (Real.exp_pos _)]
        _ ≤ lam1 + b * Real.exp Mz := by nlinarith
    have h2 : |μ * ((2 / 3) * Real.exp (((2 : ℝ) / 3) * u t))| ≤
        μ * ((2 / 3) * Real.exp (((2 : ℝ) / 3) * Mu)) := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hu_bound t ht)).2
          (by norm_num : (0 : ℝ) ≤ 2 / 3))) (by norm_num)) hμ.le
    have h3 : |u' t| ≤ lam1 * Mz := by
      dsimp [u']; rw [abs_mul, abs_neg, abs_of_pos hlam1]
      exact mul_le_mul_of_nonneg_left (hz_bound t ht) hlam1.le
    calc |z'' t|
        ≤ |(-lam1 - b * Real.exp (z t)) * z' t| +
            |μ * ((2 / 3) * Real.exp (((2 : ℝ) / 3) * u t)) * u' t| := abs_add_le _ _
      _ = |-lam1 - b * Real.exp (z t)| * |z' t| +
            |μ * ((2 / 3) * Real.exp (((2 : ℝ) / 3) * u t))| * |u' t| := by rw [abs_mul, abs_mul]
      _ ≤ Cz2 := add_le_add
            (mul_le_mul h1 (hz'_bound t ht) (abs_nonneg _) (by positivity))
            (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
  have hz'_tendsto : Tendsto z' atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let h : ℝ := min 1 (ε / (2 * (Cz2 + 1)))
    have hh : 0 < h := lt_min zero_lt_one (div_pos hε (by linarith))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_tendsto (ε * h / 4) (by positivity)
    refine ⟨max N 0, fun t ht ↦ ?_⟩
    have hrem := taylor_rem_bound_Ici hCz2_nn hzd hz'd hz''_bound
      (le_trans (le_max_right N 0) ht) hh.le
    have hzt1 := hN t (le_trans (le_max_left N 0) ht)
    have hzt2 := hN (t + h) (by linarith [le_max_left N 0])
    rw [Real.dist_eq, sub_zero] at hzt1 hzt2 ⊢
    have htri : h * |z' t| ≤ |z (t + h) - z t - h * z' t| + |z (t + h)| + |z t| := by
      have heq : h * z' t = (-(z (t + h) - z t - h * z' t) + z (t + h)) - z t := by ring
      calc h * |z' t| = |h * z' t| := by rw [abs_mul, abs_of_pos hh]
        _ = |(-(z (t + h) - z t - h * z' t) + z (t + h)) - z t| := by conv_lhs => rw [heq]
        _ ≤ |-(z (t + h) - z t - h * z' t) + z (t + h)| + |z t| := abs_sub _ _
        _ ≤ |-(z (t + h) - z t - h * z' t)| + |z (t + h)| + |z t| := by
            linarith [abs_add_le (-(z (t + h) - z t - h * z' t)) (z (t + h))]
        _ = |z (t + h) - z t - h * z' t| + |z (t + h)| + |z t| := by rw [abs_neg]
    have hch : Cz2 * h ^ 2 < (ε / 2) * h := by
      calc Cz2 * h ^ 2 = (Cz2 * h) * h := by ring
        _ < (ε / 2) * h := mul_lt_mul_of_pos_right (by
            calc Cz2 * h ≤ Cz2 * (ε / (2 * (Cz2 + 1))) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) hCz2_nn
              _ < (Cz2 + 1) * (ε / (2 * (Cz2 + 1))) :=
                  mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
              _ = ε / 2 := by field_simp [(by linarith : Cz2 + 1 ≠ 0)]) hh
    exact lt_of_mul_lt_mul_left (by linarith : h * |z' t| < h * ε) hh.le
  have hexp_u_tendsto : Tendsto (fun t ↦ Real.exp (((2 : ℝ) / 3) * u t)) atTop (𝓝 1) := by
    have hcomb : Tendsto
        (fun t ↦ 1 + (z' t + lam1 * z t + b * (Real.exp (z t) - 1)) / μ) atTop
        (𝓝 (1 + (0 + lam1 * 0 + b * (Real.exp 0 - 1)) / μ)) :=
      tendsto_const_nhds.add (((hz'_tendsto.add (hz_tendsto.const_mul lam1)).add
        (((Real.continuous_exp.tendsto 0).comp hz_tendsto).sub
          tendsto_const_nhds |>.const_mul b)).div_const μ)
    have hval : 1 + (0 + lam1 * 0 + b * (Real.exp 0 - 1)) / μ = 1 := by rw [Real.exp_zero]; ring
    rw [hval] at hcomb
    refine hcomb.congr fun t ↦ ?_
    dsimp [z']; field_simp [hμ.ne']; ring
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_u_tendsto
    rw [Real.log_one] at hlog
    have hlog' : Tendsto (fun t ↦ ((2 : ℝ) / 3) * u t) atTop (𝓝 0) :=
      hlog.congr fun t ↦ Real.log_exp _
    have hu_eq : u = fun t ↦ ((3 : ℝ) / 2) * (((2 : ℝ) / 3) * u t) := funext fun t ↦ by ring
    rw [hu_eq]; simpa using hlog'.const_mul ((3 : ℝ) / 2)
  have hV_tendsto : Tendsto V atTop (𝓝 Vc) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hu_tendsto |>.const_mul Vc
    rw [Real.exp_zero, mul_one] at h1
    refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp [u]; rw [Real.exp_log (div_pos (hV_pos t ht) hVc), mul_div_cancel₀ _ hVc.ne']
  have hK_tendsto : Tendsto K atTop (𝓝 Vc) := by
    have hz_neg : Tendsto (fun t ↦ -z t) atTop (𝓝 0) := by simpa using hz_tendsto.neg
    have h1 := hV_tendsto.mul ((Real.continuous_exp.tendsto 0).comp hz_neg)
    rw [Real.exp_zero, mul_one] at h1
    refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp [z]
    rw [Real.exp_neg, Real.exp_log (div_pos (hV_pos t ht) (hK_pos t ht)), inv_div,
      mul_div_cancel₀ _ (hV_pos t ht).ne']
  exact ⟨hV_tendsto, hK_tendsto⟩

/-- **Theorem 1** (`arxiv.tex:147-156`): for `λ₁, b, d > 0`, `λ₂ ≥ 0`, and
`(V₀, K₀) ∈ (0, ∞)²`, the untreated system (Eq. (9)) admits a unique `C^∞` solution `(V, K)`
on `[0, ∞)` staying in `(0, ∞)²`, converging to `(V_c, V_c)` when `b > λ₂` and to `(0, 0)` when
`b ≤ λ₂`. -/
theorem theorem1_untreated_pos_lam1 {lam1 lam2 b d V0 K0 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hV0 : 0 < V0) (hK0 : 0 < K0) :
    ∃ V K : ℝ → ℝ,
      V 0 = V0 ∧ K 0 = K0 ∧
      IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t ∧
        HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V (Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) K (Ici 0) ∧
      (∀ V₁ K₁ : ℝ → ℝ, V₁ 0 = V0 → K₁ 0 = K0 →
        IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₁ K₁ →
        EqOn V₁ V (Ici 0) ∧ EqOn K₁ K (Ici 0)) ∧
      (lam2 < b →
        Tendsto (fun t ↦ (V t, K t)) atTop
          (𝓝 (criticalVolume lam2 b d, criticalVolume lam2 b d))) ∧
      (b ≤ lam2 → Tendsto (fun t ↦ (V t, K t)) atTop (𝓝 (0, 0))) := by
  obtain ⟨V, K, hV_init, hK_init, hsol, hderiv, hV_smooth, hK_smooth, huniq⟩ :=
    existsUnique_global_untreated_pos_lam1 hlam1 hlam2 hb hd hV0 hK0
  refine ⟨V, K, hV_init, hK_init, hsol, hderiv, hV_smooth, hK_smooth, huniq, fun hgt ↦ ?_,
    fun hle ↦ ?_⟩
  · obtain ⟨hVt, hKt⟩ := untreated_tendsto_criticalVolume_of_gt hlam1 hlam2 hd hgt hsol
    exact hVt.prodMk_nhds hKt
  · obtain ⟨hVt, hKt⟩ := untreated_tendsto_zero_of_le hlam1 hlam2 hb hd hle hsol
    exact hVt.prodMk_nhds hKt

end Papers.arxiv_2503_10670

end
