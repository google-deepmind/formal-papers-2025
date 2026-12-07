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
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Phase-Plane Asymptotics for `λ₁ < 0`

Formalization of Theorem 2 (`arxiv.tex:175-229`) under standard Lean axioms:

- Phase-plane regions `Q₁`–`Q₄` (`b > λ₂`) and `\tilde{Q}_1`–`\tilde{Q}_3` (`b ≤ λ₂`).
- Unconditional asymptotic dichotomy (`V(t) → 0` or `(V(t), K(t)) → (+∞, +∞)`) for `b ≤ λ₂`.
- Sharp three-way trichotomy (`V(t) → 0`, `(V(t), K(t)) → (+∞, +∞)`, or `(V(t), K(t)) → (V_c, V_c)`)
  for `b > λ₂`, together with two-way dichotomy off the stable manifold.

## Main declarations

- `Papers.arxiv_2503_10670.sectorQ1`, `sectorQ2`, `sectorQ3`, `sectorQ4`
- `Papers.arxiv_2503_10670.sectorQ1Tilde`, `sectorQ2Tilde`, `sectorQ3Tilde`
- `Papers.arxiv_2503_10670.theorem2_untreated_neg_lam1_le`
- `Papers.arxiv_2503_10670.theorem2_untreated_neg_lam1_gt_trichotomy`
- `Papers.arxiv_2503_10670.theorem2_untreated_neg_lam1_gt_off_separatrix`

## Source correspondence

* `arxiv.tex`: Theorem 2 (lines 175–229),
  and phase-plane sectors (`192`–`195`, `210`–`212`).

## Formalization Notes

See `README.md#formalization-notes` and `SaddleSeparatrix.lean` for the missing
stable-separatrix branch when `b > λ₂`.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2503_10670

/-! ### Phase-plane sectors (`arxiv.tex:192-195, 210-212`) -/

/-- Phase-plane sector `Q₁` (`b > λ₂`, `arxiv.tex:192`): `K > max {V, γ(V)}`. -/
def sectorQ1 (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ max p.1 (vasculatureNullcline lam2 b d p.1) < p.2}

theorem mem_sectorQ1_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ sectorQ1 lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ max p.1 (vasculatureNullcline lam2 b d p.1) < p.2 := Iff.rfl

/-- Phase-plane sector `Q₂` (`b > λ₂`, `arxiv.tex:193`): `V < K < γ(V)`. -/
def sectorQ2 (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < p.2 ∧ p.2 < vasculatureNullcline lam2 b d p.1}

theorem mem_sectorQ2_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ sectorQ2 lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 < p.2 ∧ p.2 < vasculatureNullcline lam2 b d p.1 := Iff.rfl

/-- Phase-plane sector `Q₃` (`b > λ₂`, `arxiv.tex:194`): `γ(V) < K < V`. -/
def sectorQ3 (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ vasculatureNullcline lam2 b d p.1 < p.2 ∧ p.2 < p.1}

theorem mem_sectorQ3_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ sectorQ3 lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ vasculatureNullcline lam2 b d p.1 < p.2 ∧ p.2 < p.1 := Iff.rfl

/-- Phase-plane sector `Q₄` (`b > λ₂`, `arxiv.tex:195`): `K < min {V, γ(V)}`. -/
def sectorQ4 (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < min p.1 (vasculatureNullcline lam2 b d p.1)}

theorem mem_sectorQ4_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ sectorQ4 lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.2 < min p.1 (vasculatureNullcline lam2 b d p.1) := Iff.rfl

/-- Phase-plane sector `\tilde{Q}_1` (`b ≤ λ₂`, `arxiv.tex:210`): `V < K`. -/
def sectorQ1Tilde : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < p.2}

theorem mem_sectorQ1Tilde_iff (p : ℝ × ℝ) :
    p ∈ sectorQ1Tilde ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 < p.2 := Iff.rfl

/-- Phase-plane sector `\tilde{Q}_2` (`b ≤ λ₂`, `arxiv.tex:211`): `γ(V) < K < V`. -/
def sectorQ2Tilde (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ vasculatureNullcline lam2 b d p.1 < p.2 ∧ p.2 < p.1}

theorem mem_sectorQ2Tilde_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ sectorQ2Tilde lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ vasculatureNullcline lam2 b d p.1 < p.2 ∧ p.2 < p.1 := Iff.rfl

/-- Phase-plane sector `\tilde{Q}_3` (`b ≤ λ₂`, `arxiv.tex:212`): `K < γ(V)`. -/
def sectorQ3Tilde (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < vasculatureNullcline lam2 b d p.1}

theorem mem_sectorQ3Tilde_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ sectorQ3Tilde lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.2 < vasculatureNullcline lam2 b d p.1 := Iff.rfl

/-- Forward-invariant escape region `{(V, K) ∈ (0, ∞)² : K < V ∧ (b ≤ λ₂ ∨ V_c ≤ V)}`. -/
def escapeSet (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧ (b ≤ lam2 ∨ criticalVolume lam2 b d ≤ p.1)}

theorem mem_escapeSet_iff (lam2 b d : ℝ) (p : ℝ × ℝ) :
    p ∈ escapeSet lam2 b d ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧ (b ≤ lam2 ∨ criticalVolume lam2 b d ≤ p.1) := Iff.rfl

/-! ### Elementary real-analysis helpers -/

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

private lemma deriv_nonneg_of_le_left {a tstar df : ℝ} {f : ℝ → ℝ}
    (hat : a < tstar) (hdf : HasDerivAt f df tstar) (hle : ∀ s ∈ Ioo a tstar, f s ≤ f tstar) :
    0 ≤ df := by
  have hslope : Tendsto (slope f tstar) (𝓝[<] tstar) (𝓝 df) :=
    (hasDerivAt_iff_tendsto_slope.mp hdf).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  exact ge_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsLT hat) fun s hs ↦
    show 0 ≤ slope f tstar s by
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle s hs)) (sub_nonpos.mpr hs.2.le))

private lemma deriv_nonpos_of_ge_left {a tstar df : ℝ} {f : ℝ → ℝ}
    (hat : a < tstar) (hdf : HasDerivAt f df tstar) (hge : ∀ s ∈ Ioo a tstar, f tstar ≤ f s) :
    df ≤ 0 := by
  have h1 := deriv_nonneg_of_le_left hat hdf.neg fun s hs ↦ neg_le_neg (hge s hs)
  linarith

private lemma eventually_lt_of_hasDerivWithinAt_Ici_neg {t₀ df : ℝ} {f : ℝ → ℝ}
    (hf0 : f t₀ = 0) (hdf : HasDerivWithinAt f df (Ici t₀) t₀) (hdf_neg : df < 0) :
    ∀ᶠ t in 𝓝[>] t₀, f t < 0 := by
  have hslope : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 df) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdf).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ⟨ht.le, ne_of_gt ht⟩)
  filter_upwards [hslope.eventually (Iio_mem_nhds hdf_neg), self_mem_nhdsWithin] with t ht hgt
  rw [slope_def_field, hf0, sub_zero, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at ht
  exact ht

private lemma le_of_hasDerivWithinAt_nonpos_of_gt_Ico {a T B : ℝ} {y y' : ℝ → ℝ}
    (hyd : ∀ s ∈ Ico a T, HasDerivWithinAt y (y' s) (Ici a) s) (hya : y a ≤ B)
    (hdec : ∀ s ∈ Ico a T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Ico a T, y t ≤ B := fun t ht ↦ by
  have hIco_sub : Ico 0 (T - a) ⊆ Ici 0 := fun _ h ↦ h.1
  have hy_shift : ∀ r ∈ Ico 0 (T - a),
      HasDerivWithinAt (fun s ↦ y (a + s)) (y' (a + r)) (Ici r) r := fun r hr ↦ by
    have h1 := ((hyd (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).comp r
      ((hasDerivWithinAt_id r (Ici r)).const_add a)
      (fun s hs ↦ by change a ≤ a + s; linarith [hr.1, show r ≤ s from hs])).congr_deriv
      (mul_one _)
    exact h1
  have hy_cont : ContinuousOn (fun r ↦ y (a + r)) (Ico 0 (T - a)) := fun r hr ↦ by
    have h1 : HasDerivWithinAt (fun s ↦ y (a + s)) (y' (a + r)) (Ici 0) r :=
      ((hyd (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).comp r
        ((hasDerivWithinAt_id r (Ici 0)).const_add a)
        (fun s hs ↦ by change a ≤ a + s; linarith [show 0 ≤ s from hs])).congr_deriv
        (mul_one _)
    exact h1.continuousWithinAt.mono hIco_sub
  simpa only [add_sub_cancel] using ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := T - a) (B := B)
    (y := fun r ↦ y (a + r)) (y' := fun r ↦ y' (a + r))
    hy_cont hy_shift (by simpa using hya)
    (fun r hr hgt ↦ hdec (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ hgt)
    (t - a) ⟨sub_nonneg.mpr ht.1, sub_lt_sub_right ht.2 a⟩

private lemma tendsto_deriv_zero_of_lipschitz_deriv {f f' : ℝ → ℝ} {L M t₀ : ℝ}
    (hM : 0 < M) (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t)
    (hlim : Tendsto f atTop (𝓝 L))
    (hlip : ∀ t ≥ t₀, ∀ s ∈ Icc t (t + 1), |f' s - f' t| ≤ M * (s - t)) :
    Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hMδ : M * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hM.le
    have h3 : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε * δ / 3) (by positivity)
  refine ⟨max t₀ N₀, fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have htN : N₀ ≤ t := (le_max_right _ _).trans ht
  have hftL : |f t - L| < ε * δ / 3 := by simpa [Real.dist_eq] using hN₀ t htN
  have hftδL : |f (t + δ) - L| < ε * δ / 3 := by
    simpa [Real.dist_eq] using hN₀ (t + δ) (by linarith)
  have hdiff : |f (t + δ) - f t| < 2 * (ε * δ / 3) := by
    calc |f (t + δ) - f t| = |(f (t + δ) - L) - (f t - L)| := by ring_nf
      _ ≤ |f (t + δ) - L| + |f t - L| := abs_sub _ _
      _ < ε * δ / 3 + ε * δ / 3 := add_lt_add hftδL hftL
      _ = 2 * (ε * δ / 3) := by ring
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + δ)
    (fun s hs ↦ (hf s (ht0.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf s (ht0.trans hs.1.le))
  have hξ_sl : f' ξ = (f (t + δ) - f t) / δ := by
    rw [hξ_eq, add_sub_cancel_left]
  have hf'ξ : |f' ξ| < 2 * ε / 3 := by
    rw [hξ_sl, abs_div, abs_of_pos hδ_pos, div_lt_iff₀ hδ_pos]
    linarith
  have hlip_t : |f' t - f' ξ| ≤ ε / 3 := by
    rw [abs_sub_comm]
    exact (hlip t ht0 ξ ⟨hξ.1.le, by linarith [hξ.2]⟩).trans
      (by nlinarith [hξ.2])
  rw [Real.dist_eq, sub_zero]
  calc |f' t| = |(f' t - f' ξ) + f' ξ| := by ring_nf
    _ ≤ |f' t - f' ξ| + |f' ξ| := abs_add_le _ _
    _ < ε / 3 + 2 * ε / 3 := add_lt_add_of_le_of_lt hlip_t hf'ξ
    _ = ε := by ring

/-! ### Barbalat convergence in compact positive boxes -/

private lemma tendsto_criticalVolume_of_in_box {lam1 lam2 b d Vmin Vmax Kmin Kmax L t₀ : ℝ}
    {V K : ℝ → ℝ} (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hd : 0 < d)
    (hVmin : 0 < Vmin) (hKmin : 0 < Kmin)
    (hVd : ∀ t ≥ t₀, HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t)
    (hKd : ∀ t ≥ t₀, HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t)
    (hbox : ∀ t ≥ t₀, V t ∈ Icc Vmin Vmax ∧ K t ∈ Icc Kmin Kmax)
    (hVlim : Tendsto V atTop (𝓝 L)) :
    lam2 < b ∧ L = criticalVolume lam2 b d ∧
      Tendsto (fun t ↦ (V t, K t)) atTop
        (𝓝 (criticalVolume lam2 b d, criticalVolume lam2 b d)) := by
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  let B : Set (ℝ × ℝ) := Icc Vmin Vmax ×ˢ Icc Kmin Kmax
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_pos : ∀ p ∈ B, 0 < p.1 ∧ 0 < p.2 := fun _ hp ↦
    ⟨lt_of_lt_of_le hVmin hp.1.1, lt_of_lt_of_le hKmin hp.2.1⟩
  have hF_cont : ContinuousOn (untreatedField lam1 lam2 b d) B :=
    (contDiffOn_untreatedField lam1 lam2 b d).continuousOn.mono hB_pos
  have hV_rhs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ untreatedTumorRHS lam1 p.1 p.2) B :=
    continuous_fst.comp_continuousOn hF_cont
  have hK_rhs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ untreatedVasculatureRHS lam2 b d p.1 p.2) B :=
    continuous_snd.comp_continuousOn hF_cont
  let V' : ℝ → ℝ := fun t ↦ untreatedTumorRHS lam1 (V t) (K t)
  let K' : ℝ → ℝ := fun t ↦ untreatedVasculatureRHS lam2 b d (V t) (K t)
  let gV : ℝ × ℝ → ℝ := fun p ↦
    α * untreatedTumorRHS lam1 p.1 p.2 * (Real.log p.1 - Real.log p.2) +
      α * p.1 * (untreatedTumorRHS lam1 p.1 p.2 / p.1 -
        untreatedVasculatureRHS lam2 b d p.1 p.2 / p.2)
  have hgV_cont : ContinuousOn gV B := by
    have hlog1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.1) B :=
      continuous_fst.continuousOn.log fun p hp ↦ (hB_pos p hp).1.ne'
    have hlog2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.2) B :=
      continuous_snd.continuousOn.log fun p hp ↦ (hB_pos p hp).2.ne'
    refine ((continuousOn_const.mul hV_rhs_cont).mul (hlog1.sub hlog2)).add
      ((continuousOn_const.mul continuous_fst.continuousOn).mul ?_)
    exact (hV_rhs_cont.div continuous_fst.continuousOn fun p hp ↦ (hB_pos p hp).1.ne').sub
      (hK_rhs_cont.div continuous_snd.continuousOn fun p hp ↦ (hB_pos p hp).2.ne')
  obtain ⟨MV0, hMV0⟩ := hB_comp.exists_bound_of_continuousOn hgV_cont
  let MV2 : ℝ := max MV0 0 + 1
  have hMV2_pos : 0 < MV2 := by dsimp [MV2]; positivity
  have hV'd : ∀ t ≥ t₀ + 1, HasDerivAt V' (gV (V t, K t)) t := fun t ht ↦ by
    obtain ⟨hV_in, hK_in⟩ := hbox t (by linarith)
    have hVp : 0 < V t := lt_of_lt_of_le hVmin hV_in.1
    have hKp : 0 < K t := lt_of_lt_of_le hKmin hK_in.1
    have hlog_eq : EqOn V' (fun s ↦ α * V s * (Real.log (V s) - Real.log (K s))) (Ici t₀) :=
      fun s hs ↦ by
        obtain ⟨hVs_in, hKs_in⟩ := hbox s hs
        have hVs : 0 < V s := lt_of_lt_of_le hVmin hVs_in.1
        have hKs : 0 < K s := lt_of_lt_of_le hKmin hKs_in.1
        dsimp [V', α]; rw [untreatedTumorRHS_def, Real.log_div hVs.ne' hKs.ne']
    have hd_log : HasDerivAt (fun s ↦ α * V s * (Real.log (V s) - Real.log (K s)))
        (gV (V t, K t)) t := by
      exact ((hVd t (by linarith)).const_mul α).mul
        (((hVd t (by linarith)).log hVp.ne').sub ((hKd t (by linarith)).log hKp.ne'))
    exact (hd_log.hasDerivWithinAt.congr_of_eventuallyEq
      (hlog_eq.eventuallyEq_of_mem
        (nhdsWithin_le_nhds (Ici_mem_nhds (by linarith : t₀ < t))))
      (hlog_eq (by linarith : t₀ ≤ t))).hasDerivAt (Ici_mem_nhds (by linarith : t₀ < t))
  have hV'_lim : Tendsto V' atTop (𝓝 0) :=
    tendsto_deriv_zero_of_lipschitz_deriv (t₀ := t₀ + 1) hMV2_pos (fun t ht ↦ hVd t (by linarith))
      hVlim fun t ht s hs ↦ by
        have hsub : ∀ r ∈ Icc t (t + 1), t₀ + 1 ≤ r := fun r hr ↦ ht.trans hr.1
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] using
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r hr ↦ (hV'd r (hsub r hr)).hasDerivWithinAt)
            (fun r hr ↦ by
              have h1 := hMV0 (V r, K r) (hbox r (le_trans (by linarith : t₀ ≤ t₀ + 1) (hsub r hr)))
              rw [Real.norm_eq_abs] at h1 ⊢
              dsimp [MV2]; linarith [le_max_left MV0 0])
            (convex_Icc t (t + 1)) (left_mem_Icc.mpr (by linarith)) hs
  have hL_ge : Vmin ≤ L :=
    ge_of_tendsto hVlim ((eventually_ge_atTop t₀).mono fun t ht ↦ (hbox t ht).1.1)
  have hL_pos : 0 < L := lt_of_lt_of_le hVmin hL_ge
  have hlog_lim : Tendsto (fun t ↦ Real.log (V t / K t)) atTop (𝓝 0) := by
    have hquot : Tendsto (fun t ↦ V' t / (α * V t)) atTop (𝓝 (0 / (α * L))) :=
      hV'_lim.div (hVlim.const_mul α) (mul_ne_zero hα.ne' hL_pos.ne')
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hVp : 0 < V t := lt_of_lt_of_le hVmin (hbox t ht).1.1
    dsimp [V', α]; rw [untreatedTumorRHS_def]; field_simp [hlam1.ne, hVp.ne']
  have hdiv_lim : Tendsto (fun t ↦ V t / K t) atTop (𝓝 1) := by
    have hexp : Tendsto (fun t ↦ Real.exp (Real.log (V t / K t))) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hlog_lim
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    obtain ⟨hV_in, hK_in⟩ := hbox t ht
    exact Real.exp_log (div_pos (lt_of_lt_of_le hVmin hV_in.1) (lt_of_lt_of_le hKmin hK_in.1))
  have hKlim : Tendsto K atTop (𝓝 L) := by
    have hquot : Tendsto (fun t ↦ V t / (V t / K t)) atTop (𝓝 (L / 1)) :=
      hVlim.div hdiv_lim one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    obtain ⟨hV_in, hK_in⟩ := hbox t ht
    have hVp : V t ≠ 0 := (lt_of_lt_of_le hVmin hV_in.1).ne'
    have hKp : K t ≠ 0 := (lt_of_lt_of_le hKmin hK_in.1).ne'
    field_simp [hVp, hKp]
  let gK : ℝ × ℝ → ℝ := fun p ↦
    -lam2 * untreatedVasculatureRHS lam2 b d p.1 p.2 + b * untreatedTumorRHS lam1 p.1 p.2 -
      d * (untreatedVasculatureRHS lam2 b d p.1 p.2 * p.1 ^ ((2 : ℝ) / 3) +
        p.2 * (untreatedTumorRHS lam1 p.1 p.2 * ((2 : ℝ) / 3) * p.1 ^ ((2 : ℝ) / 3 - 1)))
  have hgK_cont : ContinuousOn gK B := by
    have hp23 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ ((2 : ℝ) / 3)) B :=
      continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inl (hB_pos p hp).1.ne'
    have hpm13 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ ((2 : ℝ) / 3 - 1)) B :=
      continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inl (hB_pos p hp).1.ne'
    exact ((continuousOn_const.mul hK_rhs_cont).add (continuousOn_const.mul hV_rhs_cont)).sub
      (continuousOn_const.mul ((hK_rhs_cont.mul hp23).add
        (continuous_snd.continuousOn.mul
          ((hV_rhs_cont.mul continuousOn_const).mul hpm13))))
  obtain ⟨MK0, hMK0⟩ := hB_comp.exists_bound_of_continuousOn hgK_cont
  let MK2 : ℝ := max MK0 0 + 1
  have hMK2_pos : 0 < MK2 := by dsimp [MK2]; positivity
  have hK'd : ∀ t ≥ t₀, HasDerivAt K' (gK (V t, K t)) t := fun t ht ↦ by
    obtain ⟨hV_in, _⟩ := hbox t ht
    have hVp : 0 < V t := lt_of_lt_of_le hVmin hV_in.1
    have hKp_eq : ∀ s, K' s = -lam2 * K s + b * V s - d * (K s * V s ^ ((2 : ℝ) / 3)) := fun s ↦ by
      dsimp [K']; rw [untreatedVasculatureRHS_def]; ring
    rw [show K' = fun s ↦ -lam2 * K s + b * V s - d * (K s * V s ^ ((2 : ℝ) / 3)) from
      funext hKp_eq]
    exact (((hKd t ht).const_mul (-lam2)).add ((hVd t ht).const_mul b)).sub
      (((hKd t ht).mul ((hVd t ht).rpow_const (Or.inl hVp.ne'))).const_mul d)
  have hK'_lim : Tendsto K' atTop (𝓝 0) :=
    tendsto_deriv_zero_of_lipschitz_deriv hMK2_pos hKd hKlim fun t ht s hs ↦ by
      have hsub : ∀ r ∈ Icc t (t + 1), t₀ ≤ r := fun r hr ↦ ht.trans hr.1
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ (hK'd r (hsub r hr)).hasDerivWithinAt)
          (fun r hr ↦ by
            have h1 := hMK0 (V r, K r) (hbox r (hsub r hr))
            rw [Real.norm_eq_abs] at h1 ⊢
            dsimp [MK2]; linarith [le_max_left MK0 0])
          (convex_Icc t (t + 1)) (left_mem_Icc.mpr (by linarith)) hs
  have hK'_cont_lim : Tendsto K' atTop (𝓝 (untreatedVasculatureRHS lam2 b d L L)) := by
    have hpow_lim : Tendsto (fun t ↦ V t ^ ((2 : ℝ) / 3)) atTop (𝓝 (L ^ ((2 : ℝ) / 3))) :=
      (continuousAt_rpow_const _ _ (Or.inl hL_pos.ne')).tendsto.comp hVlim
    dsimp [K']; simp only [untreatedVasculatureRHS_def]
    exact (((hKlim.const_mul (-lam2)).add (hVlim.const_mul b)).sub
      ((hKlim.const_mul d).mul hpow_lim))
  have hLL_zero : untreatedVasculatureRHS lam2 b d L L = 0 :=
    tendsto_nhds_unique hK'_cont_lim hK'_lim
  rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hL_pos] at hLL_zero
  have hden_pos : 0 < lam2 + d * L ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hL_pos _))
  have hnull_eq : vasculatureNullcline lam2 b d L = L := by
    have hsub : vasculatureNullcline lam2 b d L - L = 0 :=
      (mul_eq_zero.mp hLL_zero).resolve_left hden_pos.ne'
    linarith
  have hnot_lt : ¬ vasculatureNullcline lam2 b d L < L := by linarith
  have hnot_gt : ¬ L < vasculatureNullcline lam2 b d L := by linarith
  rw [vasculatureNullcline_lt_self_iff hlam2 hd hL_pos, not_or] at hnot_lt
  rw [vasculatureNullcline_gt_self_iff hlam2 hd hL_pos, not_and] at hnot_gt
  have hbl : lam2 < b := lt_of_not_ge hnot_lt.1
  have hL_Vc : L = criticalVolume lam2 b d :=
    le_antisymm (not_lt.mp hnot_lt.2) (not_lt.mp (hnot_gt hbl))
  refine ⟨hbl, hL_Vc, ?_⟩
  rw [← hL_Vc]
  exact hVlim.prodMk_nhds hKlim

/-! ### Forward invariance and blowup in `escapeSet` -/

private lemma sol_hasDerivAt_of_ge {lam1 lam2 b d t₀ : ℝ} {V K : ℝ → ℝ}
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₀ : 0 < t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t ∧
    HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t :=
  ⟨(hsol t (ht₀.le.trans ht)).2.2.1.hasDerivAt (Ici_mem_nhds (lt_of_lt_of_le ht₀ ht)),
   (hsol t (ht₀.le.trans ht)).2.2.2.hasDerivAt (Ici_mem_nhds (lt_of_lt_of_le ht₀ ht))⟩

private lemma escapeSet_forward_invariant {lam1 lam2 b d t₀ : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hd : 0 < d)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₀ : 0 ≤ t₀)
    (hesc : (V t₀, K t₀) ∈ escapeSet lam2 b d) :
    ∀ t ≥ t₀, (V t, K t) ∈ escapeSet lam2 b d ∧ V t₀ ≤ V t := by
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  obtain ⟨_, _, hKV0, hdom0⟩ := hesc
  have hKV_all : ∀ t ≥ t₀, K t < V t := by
    intro t ht
    by_contra hnot; push Not at hnot
    have hlt_t : t₀ < t := lt_of_le_of_ne ht fun h ↦ by linarith [h ▸ hKV0]
    have hsub : Icc t₀ t ⊆ Ici 0 := fun s hs ↦ ht₀.trans hs.1
    have hcont : ContinuousOn (fun s ↦ K s - V s) (Icc t₀ t) :=
      ContinuousOn.sub (fun s hs ↦ (hsol s (hsub hs)).2.2.2.continuousWithinAt.mono hsub)
        (fun s hs ↦ (hsol s (hsub hs)).2.2.1.continuousWithinAt.mono hsub)
    obtain ⟨tstar, htstar, heq0, hneg_before⟩ :=
      exists_first_zero_Ioc hcont ht (sub_neg.mpr hKV0) (sub_nonneg.mpr hnot)
    have hKV_eq : K tstar = V tstar := by linarith
    have htstar_pos : 0 < tstar := lt_of_le_of_lt ht₀ htstar.1
    have hV'_pos : ∀ s ∈ Ioo t₀ tstar, 0 < untreatedTumorRHS lam1 (V s) (K s) := fun s hs ↦ by
      have hs0 : s ∈ Ici (0 : ℝ) := ht₀.trans hs.1.le
      have hKVs : K s < V s := by linarith [hneg_before s ⟨hs.1.le, hs.2⟩]
      rw [untreatedTumorRHS_def, show -lam1 * V s * Real.log (V s / K s) =
        α * V s * Real.log (V s / K s) by ring]
      exact mul_pos (mul_pos hα (hsol s hs0).1)
        (Real.log_pos ((one_lt_div (hsol s hs0).2.1).mpr hKVs))
    let tm : ℝ := (t₀ + tstar) / 2
    have htm1 : t₀ < tm := by dsimp [tm]; linarith [htstar.1]
    have htm2 : tm < tstar := by dsimp [tm]; linarith [htstar.1]
    obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) htm1
      (fun s hs ↦ ((hsol s (ht₀.trans hs.1)).2.2.1.continuousWithinAt).mono
        fun r hr ↦ ht₀.trans hr.1)
      (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt ht₀ hs.1) le_rfl).1)
    obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) htm2
      (fun s hs ↦ ((hsol s (ht₀.trans (htm1.le.trans hs.1))).2.2.1.continuousWithinAt).mono
        fun r hr ↦ ht₀.trans (htm1.le.trans hr.1))
      (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt ht₀ (htm1.trans hs.1)) le_rfl).1)
    have hV_tm : V t₀ < V tm := by
      have hp := hV'_pos ξ₁ ⟨hξ₁.1, hξ₁.2.trans htm2⟩
      rw [hξ₁_eq, div_pos_iff] at hp
      rcases hp with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    have hV_ts : V tm < V tstar := by
      have hp := hV'_pos ξ₂ ⟨htm1.trans hξ₂.1, hξ₂.2⟩
      rw [hξ₂_eq, div_pos_iff] at hp
      rcases hp with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    have hVt₀_lt : V t₀ < V tstar := hV_tm.trans hV_ts
    have hnull_lt : vasculatureNullcline lam2 b d (V tstar) < V tstar := by
      rw [vasculatureNullcline_lt_self_iff hlam2 hd (hsol tstar htstar_pos.le).1]
      rcases hdom0 with hbl | hVc
      · exact Or.inl hbl
      · exact Or.inr (hVc.trans_lt hVt₀_lt)
    obtain ⟨hVd_ts, hKd_ts⟩ := sol_hasDerivAt_of_ge hsol htstar_pos le_rfl
    have hV'_ts : untreatedTumorRHS lam1 (V tstar) (K tstar) = 0 := by
      rw [untreatedTumorRHS_def, hKV_eq, div_self (hsol tstar htstar_pos.le).1.ne',
        Real.log_one, mul_zero]
    have hK'_ts : untreatedVasculatureRHS lam2 b d (V tstar) (K tstar) < 0 := by
      rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd (hsol tstar htstar_pos.le).1,
        hKV_eq]
      exact mul_neg_of_pos_of_neg
        (add_pos_of_nonneg_of_pos hlam2
          (mul_pos hd (rpow_pos_of_pos (hsol tstar htstar_pos.le).1 _)))
        (by linarith)
    have hnn := deriv_nonneg_of_le_left htstar.1 (hKd_ts.sub hVd_ts) fun s hs ↦ by
      have h1 : K s - V s < 0 := hneg_before s ⟨hs.1.le, hs.2⟩
      change K s - V s ≤ K tstar - V tstar; linarith
    linarith
  have hV_mono : ∀ t ≥ t₀, V t₀ ≤ V t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
        (fun s hs ↦ ((hsol s (ht₀.trans hs.1)).2.2.1.continuousWithinAt).mono
          fun r hr ↦ ht₀.trans hr.1)
        (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt ht₀ hs.1) le_rfl).1)
      have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.trans hξ.1.le
      have hp : 0 < untreatedTumorRHS lam1 (V ξ) (K ξ) := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_pos (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_pos ((one_lt_div (hsol ξ hξ0).2.1).mpr (hKV_all ξ hξ.1.le)))
      rw [hξ_eq, div_pos_iff] at hp
      rcases hp with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  intro t ht
  have ht0 : t ∈ Ici (0 : ℝ) := ht₀.trans ht
  refine ⟨⟨(hsol t ht0).1, (hsol t ht0).2.1, hKV_all t ht, ?_⟩, hV_mono t ht⟩
  rcases hdom0 with hbl | hVc
  · exact Or.inl hbl
  · exact Or.inr (hVc.trans (hV_mono t ht))

private lemma escapeSet_of_eq_diag {lam1 lam2 b d t₀ : ℝ} {V K : ℝ → ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₀ : 0 ≤ t₀)
    (heq : K t₀ = V t₀) (hdom : b ≤ lam2 ∨ criticalVolume lam2 b d < V t₀) :
    ∃ t₁ > t₀, (V t₁, K t₁) ∈ escapeSet lam2 b d := by
  have hVt₀_pos : 0 < V t₀ := (hsol t₀ ht₀).1
  have hnull_lt : vasculatureNullcline lam2 b d (V t₀) < V t₀ := by
    rw [vasculatureNullcline_lt_self_iff hlam2 hd hVt₀_pos]; exact hdom
  have hV_dw : HasDerivWithinAt V (untreatedTumorRHS lam1 (V t₀) (K t₀)) (Ici t₀) t₀ :=
    (hsol t₀ ht₀).2.2.1.mono (Ici_subset_Ici.mpr ht₀)
  have hK_dw : HasDerivWithinAt K (untreatedVasculatureRHS lam2 b d (V t₀) (K t₀)) (Ici t₀) t₀ :=
    (hsol t₀ ht₀).2.2.2.mono (Ici_subset_Ici.mpr ht₀)
  have hV'_zero : untreatedTumorRHS lam1 (V t₀) (K t₀) = 0 := by
    rw [untreatedTumorRHS_def, heq, div_self hVt₀_pos.ne', Real.log_one, mul_zero]
  have hK'_neg : untreatedVasculatureRHS lam2 b d (V t₀) (K t₀) < 0 := by
    rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hVt₀_pos, heq]
    exact mul_neg_of_pos_of_neg
      (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hVt₀_pos _)))
      (by linarith)
  have hev_lt : ∀ᶠ t in 𝓝[>] t₀, K t - V t < 0 :=
    eventually_lt_of_hasDerivWithinAt_Ici_neg (by linarith) (hK_dw.sub hV_dw) (by linarith)
  have hev_dom : ∀ᶠ t in 𝓝[>] t₀, b ≤ lam2 ∨ criticalVolume lam2 b d ≤ V t := by
    rcases hdom with hbl | hVc
    · exact Eventually.of_forall fun _ ↦ Or.inl hbl
    · have hcont : ContinuousWithinAt V (Ioi t₀) t₀ :=
        ((hsol t₀ ht₀).2.2.1.continuousWithinAt).mono fun _ hs ↦ ht₀.trans hs.le
      filter_upwards [hcont.eventually (Ioi_mem_nhds hVc)] with t ht
      exact Or.inr ht.le
  have hcomb : ∀ᶠ t in 𝓝[>] t₀, K t - V t < 0 ∧ (b ≤ lam2 ∨ criticalVolume lam2 b d ≤ V t) :=
    hev_lt.and hev_dom
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcomb)
  let t₁ : ℝ := t₀ + δ / 2
  have ht₁_gt : t₀ < t₁ := by dsimp [t₁]; linarith
  have hdist : dist t₁ t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]; dsimp [t₁]; linarith
  obtain ⟨hKV₁, hdom₁⟩ := hball hdist ht₁_gt
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt ht₀ ht₁_gt
  exact ⟨t₁, ht₁_gt, (hsol t₁ ht₁_pos.le).1, (hsol t₁ ht₁_pos.le).2.1,
    by linarith, hdom₁⟩

private lemma escapeSet_tendsto_atTop {lam1 lam2 b d t₀ : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₀ : 0 ≤ t₀)
    (hesc : (V t₀, K t₀) ∈ escapeSet lam2 b d) :
    Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  have hinv := escapeSet_forward_invariant hlam1 hlam2 hd hsol ht₀ hesc
  have hV_mono : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → V t₁ ≤ V t₂ := fun t₁ t₂ ht₁ h12 ↦
    (escapeSet_forward_invariant hlam1 hlam2 hd hsol (ht₀.trans ht₁) (hinv t₁ ht₁).1 t₂ h12).2
  have hV_strict : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ < t₂ → V t₁ < V t₂ := fun t₁ t₂ ht₁ h12 ↦ by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) h12
      (fun s hs ↦ ((hsol s (ht₀.trans (ht₁.trans hs.1))).2.2.1.continuousWithinAt).mono
        fun r hr ↦ ht₀.trans (ht₁.trans hr.1))
      (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt (ht₀.trans ht₁) hs.1) le_rfl).1)
    have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.trans (ht₁.trans hξ.1.le)
    have hKVξ : K ξ < V ξ := (hinv ξ (ht₁.trans hξ.1.le)).1.2.2.1
    have hp : 0 < untreatedTumorRHS lam1 (V ξ) (K ξ) := by
      rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
        α * V ξ * Real.log (V ξ / K ξ) by ring]
      exact mul_pos (mul_pos hα (hsol ξ hξ0).1)
        (Real.log_pos ((one_lt_div (hsol ξ hξ0).2.1).mpr hKVξ))
    rw [hξ_eq, div_pos_iff] at hp
    rcases hp with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hV_atTop : Tendsto V atTop atTop := by
    by_cases hbdd : BddAbove (V '' Ici t₀)
    · exfalso
      let L : ℝ := sSup (V '' Ici t₀)
      have hlub : IsLUB (V '' Ici t₀) L := isLUB_csSup ⟨V t₀, ⟨t₀, le_rfl, rfl⟩⟩ hbdd
      have hVlim : Tendsto V atTop (𝓝 L) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨v, ⟨T₁, hT₁, rfl⟩, hv_gt⟩ := hlub.exists_between (sub_lt_self L hε)
        refine ⟨T₁, fun t ht ↦ ?_⟩
        have h1 : V T₁ ≤ V t := hV_mono T₁ t hT₁ ht
        have h2 : V t ≤ L := hlub.1 ⟨t, hT₁.trans ht, rfl⟩
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hVt₀_pos : 0 < V t₀ := (hsol t₀ ht₀).1
      have hKt₀_pos : 0 < K t₀ := (hsol t₀ ht₀).2.1
      have hL_ge : V t₀ ≤ L := hlub.1 ⟨t₀, le_rfl, rfl⟩
      have hL_pos : 0 < L := lt_of_lt_of_le hVt₀_pos hL_ge
      let c : ℝ := lam2 + d * L ^ ((2 : ℝ) / 3)
      have hc_pos : 0 < c := add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hL_pos _))
      let Kmin : ℝ := min (K t₀) (b * V t₀ / (2 * c))
      have hKmin_pos : 0 < Kmin := lt_min hKt₀_pos (div_pos (mul_pos hb hVt₀_pos) (by positivity))
      have hK_ge : ∀ t ≥ t₀, Kmin ≤ K t := fun t ht ↦ by
        have hle := le_of_hasDerivWithinAt_nonpos_of_gt_Ico (a := t₀) (T := t + 1) (B := -Kmin)
          (y := fun s ↦ -K s) (y' := fun s ↦ -untreatedVasculatureRHS lam2 b d (V s) (K s))
          (fun s hs ↦ ((hsol s (ht₀.trans hs.1)).2.2.2.mono
            (Ici_subset_Ici.mpr ht₀)).neg)
          (by dsimp [Kmin]; linarith [min_le_left (K t₀) (b * V t₀ / (2 * c))])
          (fun s hs hgt ↦ by
            have hs_ge : t₀ ≤ s := hs.1
            have hVs_ge : V t₀ ≤ V s := hV_mono t₀ s le_rfl hs_ge
            have hVs_le : V s ≤ L := hlub.1 ⟨s, hs_ge, rfl⟩
            have hKs_lt : K s < b * V t₀ / (2 * c) := by
              dsimp [Kmin] at hgt; linarith [min_le_right (K t₀) (b * V t₀ / (2 * c))]
            have hpow : V s ^ ((2 : ℝ) / 3) ≤ L ^ ((2 : ℝ) / 3) :=
              rpow_le_rpow (hsol s (ht₀.trans hs_ge)).1.le hVs_le (by norm_num)
            have hpowK : K s * V s ^ ((2 : ℝ) / 3) ≤ K s * L ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hpow (hsol s (ht₀.trans hs_ge)).2.1.le
            have hpowK_nn : 0 ≤ K s * L ^ ((2 : ℝ) / 3) :=
              mul_nonneg (hsol s (ht₀.trans hs_ge)).2.1.le (rpow_nonneg hL_pos.le _)
            have hcK : c * K s < b * V t₀ := by
              have h1 : K s * (2 * c) < b * V t₀ :=
                (lt_div_iff₀ (by positivity : 0 < 2 * c)).mp hKs_lt
              nlinarith [mul_pos hb hVt₀_pos]
            rw [untreatedVasculatureRHS_def]; dsimp [c] at hcK
            nlinarith [mul_nonneg hb.le hVt₀_pos.le, hVs_ge, mul_nonneg hd.le hpowK_nn])
          t ⟨ht, by linarith⟩
        linarith
      obtain ⟨hbl, hL_Vc, -⟩ := tendsto_criticalVolume_of_in_box (Vmin := V t₀) (Vmax := L)
        (Kmin := Kmin) (Kmax := L) (t₀ := t₀ + 1) hlam1 hlam2 hd hVt₀_pos hKmin_pos
        (fun t ht ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt ht₀ (by linarith)) ht).1)
        (fun t ht ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt ht₀ (by linarith)) ht).2)
        (fun t ht ↦
          have hge_t₀ : t₀ ≤ t := le_trans (by linarith) ht
          ⟨⟨hV_mono t₀ t le_rfl hge_t₀, hlub.1 ⟨t, hge_t₀, rfl⟩⟩,
           ⟨hK_ge t hge_t₀, ((hinv t hge_t₀).1.2.2.1).le.trans (hlub.1 ⟨t, hge_t₀, rfl⟩)⟩⟩)
        hVlim
      have hVc_le : criticalVolume lam2 b d ≤ V t₀ :=
        hesc.2.2.2.resolve_left (not_le_of_gt hbl)
      have hVt₀_lt_L : V t₀ < L :=
        (hV_strict t₀ (t₀ + 1) le_rfl (by linarith)).trans_le
          (hlub.1 ⟨t₀ + 1, le_add_of_nonneg_right zero_le_one, rfl⟩)
      have hVt₀_lt_Vc : V t₀ < criticalVolume lam2 b d := by
        calc V t₀ < L := hVt₀_lt_L
          _ = criticalVolume lam2 b d := hL_Vc
      exact absurd hVt₀_lt_Vc (not_lt_of_ge hVc_le)
    · rw [tendsto_atTop]
      intro M
      have hnot_ub : ¬ ∃ b, ∀ v ∈ V '' Ici t₀, v ≤ b := hbdd
      push Not at hnot_ub
      obtain ⟨_, ⟨T₁, hT₁, rfl⟩, hMT₁⟩ := hnot_ub M
      exact eventually_atTop.mpr ⟨T₁, fun t ht ↦ (hMT₁.trans_le (hV_mono T₁ t hT₁ ht)).le⟩
  have hK_atTop : Tendsto K atTop atTop := by
    rw [tendsto_atTop]
    intro M
    let M₁ : ℝ := max M 1
    have hM₁_ge1 : 1 ≤ M₁ := le_max_right M 1
    have hnull_lim : Tendsto (fun t ↦ vasculatureNullcline lam2 b d (V t)) atTop atTop :=
      (vasculatureNullcline_tendsto_atTop hlam2 hb hd).comp hV_atTop
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hV_atTop 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hnull_lim (M₁ + 1))
    let T₁ : ℝ := max (max t₀ N₁) N₂
    have hT₁_ge : t₀ ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
    have hK'_ge_d : ∀ s ≥ T₁, K s ≤ M₁ →
        d ≤ untreatedVasculatureRHS lam2 b d (V s) (K s) := fun s hs hKs ↦ by
      have hs0 : s ∈ Ici (0 : ℝ) := ht₀.trans (hT₁_ge.trans hs)
      have hVs_ge1 : 1 ≤ V s := hN₁ s (((le_max_right _ _).trans (le_max_left _ _)).trans hs)
      have hnull_ge : M₁ + 1 ≤ vasculatureNullcline lam2 b d (V s) :=
        hN₂ s ((le_max_right _ _).trans hs)
      have hpow_ge1 : 1 ≤ V s ^ ((2 : ℝ) / 3) :=
        one_le_rpow hVs_ge1 (by norm_num)
      rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd (hsol s hs0).1]
      have hfac1 : d ≤ lam2 + d * V s ^ ((2 : ℝ) / 3) := by nlinarith
      have hfac2 : 1 ≤ vasculatureNullcline lam2 b d (V s) - K s := by linarith
      nlinarith
    have hex_gt : ∃ t₂ ≥ T₁, M₁ < K t₂ := by
      by_cases hT1 : M₁ < K T₁
      · exact ⟨T₁, le_rfl, hT1⟩
      · push Not at hT1
        let T₂ : ℝ := T₁ + (M₁ - K T₁) / d + 1
        have hT₁_lt_T₂ : T₁ < T₂ := by
          have : 0 ≤ (M₁ - K T₁) / d := div_nonneg (sub_nonneg.mpr hT1) hd.le
          dsimp [T₂]; linarith
        by_contra hall; push Not at hall
        have hlin := le_of_hasDerivWithinAt_nonpos_of_gt_Ico (a := T₁) (T := T₂) (B := 0)
          (y := fun s ↦ K T₁ + d * (s - T₁) - K s)
          (y' := fun s ↦ d - untreatedVasculatureRHS lam2 b d (V s) (K s))
          (fun s hs ↦ by
            have hd1 : HasDerivWithinAt (fun r ↦ K T₁ + d * (r - T₁)) d (Ici T₁) s :=
              ((((hasDerivWithinAt_id s (Ici T₁)).sub_const T₁).const_mul d).const_add
                (K T₁)).congr_deriv (by simp only [mul_one])
            have hd2 := (hsol s (ht₀.trans (hT₁_ge.trans hs.1))).2.2.2.mono
              (Ici_subset_Ici.mpr (ht₀.trans hT₁_ge))
            exact hd1.sub hd2)
          (by rw [sub_self, mul_zero, add_zero, sub_self])
          (fun s hs _ ↦ by linarith [hK'_ge_d s hs.1 (hall s hs.1)])
          (T₁ + (M₁ - K T₁) / d + 1 / 2)
          ⟨by have : 0 ≤ (M₁ - K T₁) / d := div_nonneg (sub_nonneg.mpr hT1) hd.le; linarith,
           by dsimp [T₂]; linarith⟩
        have hmul_d : d * ((M₁ - K T₁) / d + 1 / 2) = M₁ - K T₁ + d / 2 := by
          field_simp [hd.ne']
        have hK_le : K (T₁ + (M₁ - K T₁) / d + 1 / 2) ≤ M₁ :=
          hall _ (by
            have : 0 ≤ (M₁ - K T₁) / d := div_nonneg (sub_nonneg.mpr hT1) hd.le; linarith)
        linarith
    obtain ⟨t₂, ht₂, hKt₂_gt⟩ := hex_gt
    refine eventually_atTop.mpr ⟨t₂, fun t ht ↦ ?_⟩
    have ht₂_le_t : t₂ ≤ t := ht
    suffices hstay : M₁ < K t from (le_max_left M 1).trans hstay.le
    by_contra hnot; push Not at hnot
    have hlt_t : t₂ < t := lt_of_le_of_ne ht₂_le_t fun h ↦ by linarith [h ▸ hKt₂_gt]
    have hsub : Icc t₂ t ⊆ Ici 0 := fun s hs ↦ ht₀.trans (hT₁_ge.trans (ht₂.trans hs.1))
    have hcont : ContinuousOn (fun s ↦ M₁ - K s) (Icc t₂ t) :=
      continuousOn_const.sub fun s hs ↦ (hsol s (hsub hs)).2.2.2.continuousWithinAt.mono hsub
    obtain ⟨tstar, htstar, heq0, hneg_before⟩ :=
      exists_first_zero_Ioc hcont ht₂_le_t (sub_neg.mpr hKt₂_gt) (sub_nonneg.mpr hnot)
    have htstar_ge : T₁ ≤ tstar := ht₂.trans htstar.1.le
    have hK'_ts : d ≤ untreatedVasculatureRHS lam2 b d (V tstar) (K tstar) :=
      hK'_ge_d tstar htstar_ge (by linarith)
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_lt (ht₀.trans (hT₁_ge.trans ht₂)) htstar.1
    have hnn := deriv_nonneg_of_le_left htstar.1
      ((sol_hasDerivAt_of_ge hsol htstar_pos le_rfl).2.neg)
      fun s hs ↦ by
        have h1 : M₁ - K s < 0 := hneg_before s ⟨hs.1.le, hs.2⟩
        change -K s ≤ -K tstar; linarith
    linarith
  exact hV_atTop.prodMk hK_atTop

/-! ### Asymptotics when `V < K` forever or `K < V < V_c` forever -/

private lemma tendsto_of_V_lt_K_forever {lam1 lam2 b d t₀ : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₀ : 0 ≤ t₀)
    (hVK : ∀ t ≥ t₀, V t < K t) :
    Tendsto V atTop (𝓝 0) ∨
      (lam2 < b ∧ Tendsto (fun t ↦ (V t, K t)) atTop
        (𝓝 (criticalVolume lam2 b d, criticalVolume lam2 b d))) := by
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  have hV_anti : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → V t₂ ≤ V t₁ := fun t₁ t₂ ht₁ h12 ↦ by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
        (fun s hs ↦ ((hsol s (ht₀.trans (ht₁.trans hs.1))).2.2.1.continuousWithinAt).mono
          fun r hr ↦ ht₀.trans (ht₁.trans hr.1))
        (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (lt_of_le_of_lt (ht₀.trans ht₁) hs.1) le_rfl).1)
      have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.trans (ht₁.trans hξ.1.le)
      have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_neg (div_pos (hsol ξ hξ0).1 (hsol ξ hξ0).2.1)
            ((div_lt_one (hsol ξ hξ0).2.1).mpr (hVK ξ (ht₁.trans hξ.1.le))))
      rw [hξ_eq, div_neg_iff] at hneg
      rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  let L : ℝ := sInf (V '' Ici t₀)
  have hbdd : BddBelow (V '' Ici t₀) := ⟨0, fun _ ⟨s, hs, hvs⟩ ↦ hvs ▸ (hsol s (ht₀.trans hs)).1.le⟩
  have hglb : IsGLB (V '' Ici t₀) L := isGLB_csInf ⟨V t₀, ⟨t₀, le_rfl, rfl⟩⟩ hbdd
  have hL_nn : 0 ≤ L := hglb.2 fun _ ⟨s, hs, hvs⟩ ↦ hvs ▸ (hsol s (ht₀.trans hs)).1.le
  have hVlim : Tendsto V atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T₁, hT₁, rfl⟩, hv_lt⟩ := hglb.exists_between (lt_add_of_pos_right L hε)
    refine ⟨T₁, fun t ht ↦ ?_⟩
    have h1 : L ≤ V t := hglb.1 ⟨t, hT₁.trans ht, rfl⟩
    have h2 : V t ≤ V T₁ := hV_anti T₁ t hT₁ ht
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · exact Or.inl (hL0 ▸ hVlim)
  · right
    have hV_ge : ∀ t ≥ t₀, L ≤ V t := fun t ht ↦ hglb.1 ⟨t, ht, rfl⟩
    have hV_le : ∀ t ≥ t₀, V t ≤ V t₀ := fun t ht ↦ hV_anti t₀ t le_rfl ht
    let c₁ : ℝ := d * L ^ ((2 : ℝ) / 3)
    have hc₁_pos : 0 < c₁ := mul_pos hd (rpow_pos_of_pos hL_pos _)
    let Kmax : ℝ := max (K t₀) (b * V t₀ / c₁) + 1
    have hK_le : ∀ t ≥ t₀, K t ≤ Kmax := fun t ht ↦
      le_of_hasDerivWithinAt_nonpos_of_gt_Ico (a := t₀) (T := t + 1) (B := Kmax)
        (y := K) (y' := fun s ↦ untreatedVasculatureRHS lam2 b d (V s) (K s))
        (fun s hs ↦ (hsol s (ht₀.trans hs.1)).2.2.2.mono (Ici_subset_Ici.mpr ht₀))
        (by dsimp [Kmax]; linarith [le_max_left (K t₀) (b * V t₀ / c₁)])
        (fun s hs hgt ↦ by
          have hs0 : s ∈ Ici (0 : ℝ) := ht₀.trans hs.1
          have hpow : L ^ ((2 : ℝ) / 3) ≤ V s ^ ((2 : ℝ) / 3) :=
            rpow_le_rpow hL_pos.le (hV_ge s hs.1) (by norm_num)
          have hKs_gt : b * V t₀ / c₁ < K s := by
            dsimp [Kmax] at hgt; linarith [le_max_right (K t₀) (b * V t₀ / c₁)]
          have hc₁K : b * V t₀ < c₁ * K s := by
            have h1 := (div_lt_iff₀ hc₁_pos).mp hKs_gt
            linarith
          rw [untreatedVasculatureRHS_def]; dsimp [c₁] at hc₁K
          nlinarith [mul_nonneg hlam2 (hsol s hs0).2.1.le, mul_pos hb (hsol s hs0).1,
            mul_pos hd (hsol s hs0).2.1, hV_le s hs.1])
        t ⟨ht, by linarith⟩
    obtain ⟨hbl, _, hlim⟩ := tendsto_criticalVolume_of_in_box (Vmin := L) (Vmax := V t₀)
      (Kmin := L) (Kmax := Kmax) (t₀ := t₀ + 1) hlam1 hlam2 hd hL_pos hL_pos
      (fun t ht ↦ (sol_hasDerivAt_of_ge hsol (by linarith) ht).1)
      (fun t ht ↦ (sol_hasDerivAt_of_ge hsol (by linarith) ht).2)
      (fun t ht ↦ ⟨⟨hV_ge t (by linarith), hV_le t (by linarith)⟩,
        ⟨(hV_ge t (by linarith)).trans (hVK t (by linarith)).le, hK_le t (by linarith)⟩⟩)
      hVlim
    exact ⟨hbl, hlim⟩

/-! ### Diagonal crossing when `V(t₀) = K(t₀) < V_c` and Theorem 2 -/

private lemma tendsto_zero_of_diag_lt_criticalVolume {lam1 lam2 b d t₀ : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₀ : 0 < t₀)
    (heq : V t₀ = K t₀) (hltVc : V t₀ < criticalVolume lam2 b d) :
    Tendsto V atTop (𝓝 0) := by
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  have hV₀ : 0 < V t₀ := (hsol t₀ ht₀.le).1
  have hdiff_deriv : HasDerivAt (fun s ↦ V s - K s)
      (untreatedTumorRHS lam1 (V t₀) (K t₀) - untreatedVasculatureRHS lam2 b d (V t₀) (K t₀)) t₀ :=
    (sol_hasDerivAt_of_ge hsol ht₀ le_rfl).1.sub (sol_hasDerivAt_of_ge hsol ht₀ le_rfl).2
  have hV'_zero : untreatedTumorRHS lam1 (V t₀) (K t₀) = 0 := by
    rw [untreatedTumorRHS_def, heq, div_self (hsol t₀ ht₀.le).2.1.ne', Real.log_one]; ring
  have hK'_pos : 0 < untreatedVasculatureRHS lam2 b d (V t₀) (K t₀) := by
    rw [← heq, untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hV₀]
    have hden : 0 < lam2 + d * V t₀ ^ ((2 : ℝ) / 3) :=
      add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV₀ _))
    have hnull : V t₀ < vasculatureNullcline lam2 b d (V t₀) :=
      (vasculatureNullcline_gt_self_iff hlam2 hd hV₀).mpr ⟨hbl, hltVc⟩
    exact mul_pos hden (sub_pos.mpr hnull)
  have hneg_right : ∀ᶠ s in 𝓝[>] t₀, V s - K s < 0 :=
    eventually_lt_of_hasDerivWithinAt_Ici_neg (sub_eq_zero.mpr heq)
      (hdiff_deriv.hasDerivWithinAt (s := Ici t₀)) (by linarith)
  obtain ⟨δ, hδ, hs_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_right)
  let t₁ : ℝ := t₀ + δ / 2
  have ht₀₁ : t₀ < t₁ := by dsimp [t₁]; linarith
  have hVK_t₁ : V t₁ < K t₁ := by
    have hdist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀₁)]; dsimp [t₁]; linarith
    have h1 := hs_ball hdist ht₀₁
    linarith
  have hVK_forever : ∀ t ≥ t₁, V t < K t := by
    intro t ht
    by_contra hge; push Not at hge
    have ht₁_lt_t : t₁ < t := lt_of_le_of_ne ht fun h ↦ by linarith [h ▸ hVK_t₁]
    have hsub : Icc t₁ t ⊆ Ici 0 := fun s hs ↦ ht₀.le.trans (ht₀₁.le.trans hs.1)
    have hcont : ContinuousOn (fun s ↦ V s - K s) (Icc t₁ t) :=
      ContinuousOn.sub (fun s hs ↦ (hsol s (hsub hs)).2.2.1.continuousWithinAt.mono hsub)
        (fun s hs ↦ (hsol s (hsub hs)).2.2.2.continuousWithinAt.mono hsub)
    obtain ⟨tstar, htstar, heq_ts, hneg_before⟩ :=
      exists_first_zero_Ioc hcont ht (sub_neg.mpr hVK_t₁) (sub_nonneg.mpr hge)
    have htstar_gt : t₀ < tstar := ht₀₁.trans htstar.1
    have hV_le_tstar : V tstar ≤ V t₁ := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) htstar.1
        (fun s hs ↦ (hsol s (ht₀.le.trans (ht₀₁.le.trans hs.1))).2.2.1.continuousWithinAt.mono
          fun r hr ↦ ht₀.le.trans (ht₀₁.le.trans hr.1))
        (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (ht₀.trans (ht₀₁.trans hs.1)) le_rfl).1)
      have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.le.trans (ht₀₁.le.trans hξ.1.le)
      have hVK_ξ : V ξ < K ξ := sub_neg.mp (hneg_before ξ ⟨hξ.1.le, hξ.2⟩)
      have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_neg (div_pos (hsol ξ hξ0).1 (hsol ξ hξ0).2.1)
            ((div_lt_one (hsol ξ hξ0).2.1).mpr hVK_ξ))
      rw [hξ_eq, div_neg_iff] at hneg
      rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [htstar.1]
    have hV_le_t₀ : V t₁ ≤ V t₀ := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) ht₀₁
        (fun s hs ↦ (hsol s (ht₀.le.trans hs.1)).2.2.1.continuousWithinAt.mono
          fun r hr ↦ ht₀.le.trans hr.1)
        (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (ht₀.trans hs.1) le_rfl).1)
      have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.le.trans hξ.1.le
      have hVK_ξ : V ξ ≤ K ξ := by
        have hdist : dist ξ t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; dsimp [t₁] at hξ; linarith [hξ.2]
        linarith [hs_ball hdist hξ.1]
      have hnonpos : untreatedTumorRHS lam1 (V ξ) (K ξ) ≤ 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hsol ξ hξ0).1.le)
          (Real.log_nonpos (div_nonneg (hsol ξ hξ0).1.le (hsol ξ hξ0).2.1.le)
            ((div_le_one (hsol ξ hξ0).2.1).mpr hVK_ξ))
      rw [hξ_eq, div_nonpos_iff] at hnonpos
      rcases hnonpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [ht₀₁]
    have hVts_lt_Vc : V tstar < criticalVolume lam2 b d := by linarith
    have heq_ts' : V tstar = K tstar := sub_eq_zero.mp heq_ts
    have hV'_ts : untreatedTumorRHS lam1 (V tstar) (K tstar) = 0 := by
      rw [untreatedTumorRHS_def, heq_ts',
        div_self (hsol tstar (ht₀.le.trans (ht₀₁.le.trans htstar.1.le))).2.1.ne', Real.log_one]
      ring
    have hK'_ts : 0 < untreatedVasculatureRHS lam2 b d (V tstar) (K tstar) := by
      have hVts_pos := (hsol tstar (ht₀.le.trans (ht₀₁.le.trans htstar.1.le))).1
      rw [← heq_ts', untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hVts_pos]
      exact mul_pos (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hVts_pos _)))
        (sub_pos.mpr ((vasculatureNullcline_gt_self_iff hlam2 hd hVts_pos).mpr ⟨hbl, hVts_lt_Vc⟩))
    have htstar_pos : 0 < tstar := ht₀.trans htstar_gt
    have hnn := deriv_nonneg_of_le_left htstar.1
      ((sol_hasDerivAt_of_ge hsol htstar_pos le_rfl).1.sub
        (sol_hasDerivAt_of_ge hsol htstar_pos le_rfl).2)
      fun s hs ↦ by
        have h1 : V s - K s < 0 := hneg_before s ⟨hs.1.le, hs.2⟩
        change V s - K s ≤ V tstar - K tstar; linarith
    linarith
  rcases tendsto_of_V_lt_K_forever hlam1 hlam2 hb hd hsol (ht₀.le.trans ht₀₁.le) hVK_forever with
    h0 | ⟨_, hVc_lim⟩
  · exact h0
  · exfalso
    have hV_lim : Tendsto V atTop (𝓝 (criticalVolume lam2 b d)) :=
      (continuous_fst.tendsto _).comp hVc_lim
    have hV_le_t₁ : ∀ t ≥ t₁, V t ≤ V t₁ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact le_rfl
      · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
          (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
          (fun s hs ↦ (hsol s (ht₀.le.trans (ht₀₁.le.trans hs.1))).2.2.1.continuousWithinAt.mono
            fun r hr ↦ ht₀.le.trans (ht₀₁.le.trans hr.1))
          (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (ht₀.trans (ht₀₁.trans hs.1)) le_rfl).1)
        have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.le.trans (ht₀₁.le.trans hξ.1.le)
        have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
          rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
            α * V ξ * Real.log (V ξ / K ξ) by ring]
          exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ0).1)
            (Real.log_neg (div_pos (hsol ξ hξ0).1 (hsol ξ hξ0).2.1)
              ((div_lt_one (hsol ξ hξ0).2.1).mpr (hVK_forever ξ hξ.1.le)))
        rw [hξ_eq, div_neg_iff] at hneg
        rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [hlt]
    have hV_le_t₀ : V t₁ ≤ V t₀ := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) ht₀₁
        (fun s hs ↦ (hsol s (ht₀.le.trans hs.1)).2.2.1.continuousWithinAt.mono
          fun r hr ↦ ht₀.le.trans hr.1)
        (fun s hs ↦ (sol_hasDerivAt_of_ge hsol (ht₀.trans hs.1) le_rfl).1)
      have hξ0 : ξ ∈ Ici (0 : ℝ) := ht₀.le.trans hξ.1.le
      have hVK_ξ : V ξ ≤ K ξ := by
        have hdist : dist ξ t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; dsimp [t₁] at hξ; linarith [hξ.2]
        linarith [hs_ball hdist hξ.1]
      have hnonpos : untreatedTumorRHS lam1 (V ξ) (K ξ) ≤ 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hsol ξ hξ0).1.le)
          (Real.log_nonpos (div_nonneg (hsol ξ hξ0).1.le (hsol ξ hξ0).2.1.le)
            ((div_le_one (hsol ξ hξ0).2.1).mpr hVK_ξ))
      rw [hξ_eq, div_nonpos_iff] at hnonpos
      rcases hnonpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [ht₀₁]
    have hle_Vc : criticalVolume lam2 b d ≤ V t₀ :=
      le_of_tendsto hV_lim ((eventually_ge_atTop t₁).mono fun t ht ↦
        (hV_le_t₁ t ht).trans hV_le_t₀)
    linarith

/-- **Theorem 2 (`b ≤ λ₂`)** (`arxiv.tex:175-184`): when `λ₁ < 0`, `λ₂ ≥ 0`,
`b, d > 0`, and `b ≤ λ₂`, every global forward solution `(V, K)` of Eq. (9) in `(0, ∞)²`
satisfies the strict asymptotic dichotomy `V(t) → 0` or `(V(t), K(t)) → (+∞, +∞)`
as `t → +∞`. -/
theorem theorem2_untreated_neg_lam1_le {lam1 lam2 b d : ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : b ≤ lam2)
    {V K : ℝ → ℝ} (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    Tendsto V atTop (𝓝 0) ∨ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  by_cases hesc : ∃ t₀ ≥ (0 : ℝ), (V t₀, K t₀) ∈ escapeSet lam2 b d
  · obtain ⟨t₀, ht₀, hmem⟩ := hesc
    exact Or.inr (escapeSet_tendsto_atTop hlam1 hlam2 hb hd hsol ht₀ hmem)
  · push Not at hesc
    have hVK_lt : ∀ t ≥ (0 : ℝ), V t < K t := by
      intro t ht
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h_eq | h_gt
      · obtain ⟨t₁, ht₁, hmem⟩ := escapeSet_of_eq_diag hlam2 hd hsol ht h_eq
          (Or.inl hbl)
        exact hesc t₁ (ht.trans ht₁.le) hmem
      · exact hesc t ht ⟨(hsol t ht).1, (hsol t ht).2.1, h_gt, Or.inl hbl⟩
    rcases tendsto_of_V_lt_K_forever hlam1 hlam2 hb hd hsol le_rfl hVK_lt with h0 | ⟨hgt, _⟩
    · exact Or.inl h0
    · linarith

/-- **Theorem 2 (`b > λ₂`, sharp trichotomy)** (`arxiv.tex:175-184`): when `λ₁ < 0`,
`λ₂ ≥ 0`, `b, d > 0`, and `b > λ₂`, every global forward solution `(V, K)` of Eq. (9) in
`(0, ∞)²` satisfies `V(t) → 0`, `(V(t), K(t)) → (+∞, +∞)`, or
`(V(t), K(t)) → (V_c, V_c)` as `t → +∞`. See `README.md#formalization-notes` for why the third
branch (convergence to the hyperbolic saddle `(V_c, V_c)` along its stable separatrix) is
required. -/
theorem theorem2_untreated_neg_lam1_gt_trichotomy {lam1 lam2 b d : ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b)
    {V K : ℝ → ℝ} (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    Tendsto V atTop (𝓝 0) ∨
      Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) ∨
      Tendsto (fun t ↦ (V t, K t)) atTop
        (𝓝 (criticalVolume lam2 b d, criticalVolume lam2 b d)) := by
  let Vc : ℝ := criticalVolume lam2 b d
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  by_cases hesc : ∃ t₀ ≥ (0 : ℝ), (V t₀, K t₀) ∈ escapeSet lam2 b d
  · obtain ⟨t₀, ht₀, hmem⟩ := hesc
    exact Or.inr (Or.inl (escapeSet_tendsto_atTop hlam1 hlam2 hb hd hsol ht₀ hmem))
  · push Not at hesc
    by_cases hdiag : ∃ t₀ > (0 : ℝ), V t₀ = K t₀
    · obtain ⟨t₀, ht₀, heq⟩ := hdiag
      rcases lt_trichotomy (V t₀) Vc with hlt | heqVc | hgt
      · exact Or.inl (tendsto_zero_of_diag_lt_criticalVolume hlam1 hlam2 hb hd hbl hsol ht₀ heq hlt)
      · right; right
        have hsol_shift : IsUntreatedSolOn lam1 lam2 b d (Ici 0)
            (fun s ↦ V (t₀ + s)) (fun s ↦ K (t₀ + s)) := fun s hs ↦ by
          have hs' : t₀ + s ∈ Ici (0 : ℝ) := by
            change 0 ≤ t₀ + s; linarith [ht₀.le, show 0 ≤ s from hs]
          refine ⟨(hsol _ hs').1, (hsol _ hs').2.1, ?_, ?_⟩
          · exact ((hsol _ hs').2.2.1.comp s ((hasDerivWithinAt_id s (Ici 0)).const_add t₀)
              (fun r hr ↦ by
                change 0 ≤ t₀ + r; linarith [ht₀.le, show 0 ≤ r from hr])).congr_deriv
              (mul_one _)
          · exact ((hsol _ hs').2.2.2.comp s ((hasDerivWithinAt_id s (Ici 0)).const_add t₀)
              (fun r hr ↦ by
                change 0 ≤ t₀ + r; linarith [ht₀.le, show 0 ≤ r from hr])).congr_deriv
              (mul_one _)
        obtain ⟨hV_eq, hK_eq⟩ := remark1_equilibrium_const_solution hbl hd hsol_shift
          (by simpa using heqVc) (by simpa using heq.symm.trans heqVc)
        exact tendsto_const_nhds.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
          have hts : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
          have h1 := hV_eq (t - t₀) hts
          have h2 := hK_eq (t - t₀) hts
          simp only [add_sub_cancel] at h1 h2
          exact Prod.ext h1.symm h2.symm)
      · obtain ⟨t₁, ht₁, hmem⟩ :=
          escapeSet_of_eq_diag hlam2 hd hsol ht₀.le heq.symm (Or.inr hgt)
        exact Or.inr (Or.inl
          (escapeSet_tendsto_atTop hlam1 hlam2 hb hd hsol (ht₀.le.trans ht₁.le) hmem))
    · push Not at hdiag
      have hconn : IsConnected ((fun t ↦ V t - K t) '' Ioi (0 : ℝ)) :=
        isConnected_Ioi.image _ fun t ht ↦
          (((hsol t ht.le).2.2.1.continuousWithinAt.mono (Ioi_subset_Ici_self)).sub
            ((hsol t ht.le).2.2.2.continuousWithinAt.mono (Ioi_subset_Ici_self)))
      have hzero_nmem : (0 : ℝ) ∉ (fun t ↦ V t - K t) '' Ioi (0 : ℝ) := by
        rintro ⟨t, ht, h0⟩; exact hdiag t ht (sub_eq_zero.mp h0)
      rcases lt_or_gt_of_ne (fun h ↦ hzero_nmem ⟨1, zero_lt_one, h⟩) with h1_neg | h1_pos
      · have hVK_lt : ∀ t ≥ (1 : ℝ), V t < K t := fun t ht ↦ by
          by_contra hge; push Not at hge
          have h0 : (0 : ℝ) ∈ Icc (V 1 - K 1) (V t - K t) := ⟨h1_neg.le, sub_nonneg.mpr hge⟩
          exact hzero_nmem (hconn.Icc_subset ⟨1, zero_lt_one, rfl⟩
            ⟨t, zero_lt_one.trans_le ht, rfl⟩ h0)
        rcases tendsto_of_V_lt_K_forever hlam1 hlam2 hb hd hsol zero_le_one hVK_lt with
          h0 | ⟨_, hVc_lim⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inr hVc_lim)
      · have hKV_lt : ∀ t ≥ (1 : ℝ), K t < V t := fun t ht ↦ by
          by_contra hge; push Not at hge
          have h0 : (0 : ℝ) ∈ Icc (V t - K t) (V 1 - K 1) := ⟨sub_nonpos.mpr hge, h1_pos.le⟩
          exact hzero_nmem (hconn.Icc_subset ⟨t, zero_lt_one.trans_le ht, rfl⟩
            ⟨1, zero_lt_one, rfl⟩ h0)
        have hV_lt_Vc : ∀ t ≥ (1 : ℝ), V t < Vc := fun t ht ↦ by
          by_contra hge; push Not at hge
          have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans ht
          exact hesc t ht0 ⟨(hsol t ht0).1, (hsol t ht0).2.1, hKV_lt t ht, Or.inr hge⟩
        have hV_mono : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → V t₁ ≤ V t₂ := fun t₁ t₂ ht₁ h12 ↦ by
          rcases eq_or_lt_of_le h12 with rfl | hlt
          · exact le_rfl
          · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
              (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
              (fun s hs ↦
                (hsol s (zero_le_one.trans (ht₁.trans hs.1))).2.2.1.continuousWithinAt.mono
                  fun r hr ↦ zero_le_one.trans (ht₁.trans hr.1))
              (fun s hs ↦ (sol_hasDerivAt_of_ge hsol
                (lt_of_le_of_lt (zero_le_one.trans ht₁) hs.1) le_rfl).1)
            have hξ0 : ξ ∈ Ici (0 : ℝ) := zero_le_one.trans (ht₁.trans hξ.1.le)
            have hpos : 0 < untreatedTumorRHS lam1 (V ξ) (K ξ) := by
              rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
                α * V ξ * Real.log (V ξ / K ξ) by ring]
              exact mul_pos (mul_pos hα (hsol ξ hξ0).1)
                (Real.log_pos ((one_lt_div (hsol ξ hξ0).2.1).mpr (hKV_lt ξ (ht₁.trans hξ.1.le))))
            rw [hξ_eq, div_pos_iff] at hpos
            rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
        let L : ℝ := sSup (V '' Ici 1)
        have hbdd : BddAbove (V '' Ici 1) := ⟨Vc, fun _ ⟨s, hs, hvs⟩ ↦ hvs ▸ (hV_lt_Vc s hs).le⟩
        have hlub : IsLUB (V '' Ici 1) L := isLUB_csSup ⟨V 1, ⟨1, le_rfl, rfl⟩⟩ hbdd
        have hVlim : Tendsto V atTop (𝓝 L) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨_, ⟨T₁, hT₁, rfl⟩, hv_gt⟩ := hlub.exists_between (sub_lt_self L hε)
          refine ⟨T₁, fun t ht ↦ ?_⟩
          have h1 : V T₁ ≤ V t := hV_mono T₁ t hT₁ ht
          have h2 : V t ≤ L := hlub.1 ⟨t, hT₁.trans ht, rfl⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        let Kmin : ℝ := min (K 1) (V 1)
        have hKmin : 0 < Kmin := lt_min (hsol 1 zero_le_one).2.1 (hsol 1 zero_le_one).1
        have hK_ge : ∀ t ≥ (1 : ℝ), Kmin ≤ K t := fun t ht ↦ by
          have hle := le_of_hasDerivWithinAt_nonpos_of_gt_Ico (a := 1) (T := t + 1) (B := -Kmin)
            (y := fun s ↦ -K s) (y' := fun s ↦ -untreatedVasculatureRHS lam2 b d (V s) (K s))
            (fun s hs ↦ ((hsol s (zero_le_one.trans hs.1)).2.2.2.mono
              (Ici_subset_Ici.mpr zero_le_one)).neg)
            (by dsimp [Kmin]; linarith [min_le_left (K 1) (V 1)])
            (fun s hs hgt ↦ by
              have hKs_lt : K s < V 1 := by
                dsimp [Kmin] at hgt; linarith [min_le_right (K 1) (V 1)]
              have hVs_ge : V 1 ≤ V s := hV_mono 1 s le_rfl hs.1
              have hKV : K s < V s := hKs_lt.trans_le hVs_ge
              have hpow : V s ^ ((2 : ℝ) / 3) ≤ Vc ^ ((2 : ℝ) / 3) :=
                rpow_le_rpow (hsol s (zero_le_one.trans hs.1)).1.le
                  (hV_lt_Vc s hs.1).le (by norm_num)
              have hdVc : d * Vc ^ ((2 : ℝ) / 3) = b - lam2 := by
                dsimp [Vc]; rw [criticalVolume_rpow_two_thirds hbl.le hd]; field_simp [hd.ne']
              rw [untreatedVasculatureRHS_def]
              have h1 : d * (K s * V s ^ ((2 : ℝ) / 3)) ≤ (b - lam2) * K s := by
                calc d * (K s * V s ^ ((2 : ℝ) / 3))
                    = K s * (d * V s ^ ((2 : ℝ) / 3)) := by ring
                  _ ≤ K s * (d * Vc ^ ((2 : ℝ) / 3)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hpow hd.le)
                        (hsol s (zero_le_one.trans hs.1)).2.1.le
                  _ = (b - lam2) * K s := by rw [hdVc]; ring
              nlinarith [hb])
            t ⟨ht, by linarith⟩
          linarith
        obtain ⟨_, _, hVc_lim⟩ := tendsto_criticalVolume_of_in_box (Vmin := V 1) (Vmax := Vc)
          (Kmin := Kmin) (Kmax := Vc) (t₀ := 1) hlam1 hlam2 hd (hsol 1 zero_le_one).1 hKmin
          (fun t ht ↦ (sol_hasDerivAt_of_ge hsol (zero_lt_one.trans_le ht) le_rfl).1)
          (fun t ht ↦ (sol_hasDerivAt_of_ge hsol (zero_lt_one.trans_le ht) le_rfl).2)
          (fun t ht ↦ ⟨⟨hV_mono 1 t le_rfl ht, (hV_lt_Vc t ht).le⟩,
            ⟨hK_ge t ht, ((hKV_lt t ht).trans (hV_lt_Vc t ht)).le⟩⟩)
          hVlim
        exact Or.inr (Or.inr hVc_lim)

/-- **Theorem 2 (`b > λ₂`, off-separatrix dichotomy)**: when `λ₁ < 0`, `λ₂ ≥ 0`, `b, d > 0`, and
`b > λ₂`, every global forward solution `(V, K)` that does not lie on the stable manifold of
`(V_c, V_c)` satisfies `V(t) → 0` or `(V(t), K(t)) → (+∞, +∞)` as `t → +∞`. In particular, this
holds unconditionally whenever `(V(0), K(0)) ∈ Q₂ ∪ Q₃`. -/
theorem theorem2_untreated_neg_lam1_gt_off_separatrix {lam1 lam2 b d : ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b)
    {V K : ℝ → ℝ} (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K)
    (hoff : ¬ Tendsto (fun t ↦ (V t, K t)) atTop
      (𝓝 (criticalVolume lam2 b d, criticalVolume lam2 b d))) :
    Tendsto V atTop (𝓝 0) ∨ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  rcases theorem2_untreated_neg_lam1_gt_trichotomy hlam1 hlam2 hb hd hbl hsol with
    h0 | hinf | hVc
  · exact Or.inl h0
  · exact Or.inr hinf
  · exact absurd hVc hoff

end Papers.arxiv_2503_10670

end
