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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Regularity

/-!
# Global Existence, Uniqueness, Positivity, and Smoothness for the Untreated ODE System

Global forward well-posedness, strict positivity, and `C^∞` regularity for the untreated
Gompertz-Hahnfeldt tumor-vasculature system (Eq. (9)) in both regimes `λ₁ > 0` and `λ₁ < 0`,
together with the equilibrium invariance and finite-time non-vanishing properties of Remark 1.

## Main declarations

- `Papers.arxiv_2503_10670.untreated_eqOn_Ici`: forward uniqueness on `[0, ∞)` in `(0, ∞)²`.
- `Papers.arxiv_2503_10670.untreated_pos_lam1_le_upper`: explicit uniform upper bound (`λ₁ > 0`).
- `Papers.arxiv_2503_10670.existsUnique_global_untreated_pos_lam1`: global solution (`λ₁ > 0`).
- `Papers.arxiv_2503_10670.existsUnique_global_untreated_neg_lam1`: global solution (`λ₁ < 0`).
- `Papers.arxiv_2503_10670.existsUnique_global_untreated`: global well-posedness (`λ₁ ≠ 0`).
- `Papers.arxiv_2503_10670.remark1_equilibrium_const_solution`: Remark 1(i) equilibrium constancy.
- `Papers.arxiv_2503_10670.remark1_tumor_never_vanishes`: Remark 1(ii) finite-time positivity.

## Source correspondence

* `arxiv.tex`: Theorem 1 (lines 147–161, well-posedness),
  Theorem 2 (lines 175–184, 216–227, well-posedness), and Remark 1 (lines 231–236).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_10670

private def posQuad : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}

private lemma isOpen_posQuad : IsOpen posQuad :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

private lemma smooth_components_of_hasDerivAt_Ici {lam1 lam2 b d : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t ∈ Ici (0 : ℝ), γ t ∈ posQuad ∧
      HasDerivAt γ (untreatedField lam1 lam2 b d (γ t)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ (γ t).1) (Ici 0) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ (γ t).2) (Ici 0) := by
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ici 0) := by
    simpa using TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (uniqueDiffOn_Ici (0 : ℝ))
      (contDiffOn_untreatedField lam1 lam2 b d) (fun t ht ↦ (hγ t ht).1)
      (fun t ht ↦ (hγ t ht).2.hasDerivWithinAt)
  exact ⟨contDiff_fst.comp_contDiffOn hsmooth, contDiff_snd.comp_contDiffOn hsmooth⟩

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
private lemma le_of_hasDerivAt_nonpos_of_gt_Ico {a T B : ℝ} {y y' : ℝ → ℝ}
    (hyd : ∀ s ∈ Ico a T, HasDerivAt y (y' s) s) (hya : y a ≤ B)
    (hdec : ∀ s ∈ Ico a T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Ico a T, y t ≤ B := fun t ht ↦ by
  have hy_shift : ∀ r ∈ Ico 0 (T - a), HasDerivAt (fun s ↦ y (a + s)) (y' (a + r)) r := fun r hr ↦
    ((hyd (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).scomp r
      ((hasDerivAt_id' r).const_add a)).congr_deriv (one_smul _ _)
  simpa only [add_sub_cancel] using ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := T - a) (B := B)
    (y := fun r ↦ y (a + r)) (y' := fun r ↦ y' (a + r))
    (fun r hr ↦ (hy_shift r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hy_shift r hr).hasDerivWithinAt) (by simpa using hya)
    (fun r hr hgt ↦ hdec (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ hgt)
    (t - a) ⟨sub_nonneg.mpr ht.1, sub_lt_sub_right ht.2 a⟩

private lemma exp_lower_of_deriv_ge_neg_mul_Ico {a T c B : ℝ} {f f' : ℝ → ℝ}
    (hfd : ∀ s ∈ Ico a T, HasDerivAt f (f' s) s) (hfa : B ≤ f a)
    (hge : ∀ s ∈ Ico a T, -c * f s ≤ f' s) :
    ∀ t ∈ Ico a T, B * Real.exp (-c * (t - a)) ≤ f t := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ -f s * Real.exp (c * (s - a))
  have hgd : ∀ s ∈ Ico a T,
      HasDerivAt g (-(f' s + c * f s) * Real.exp (c * (s - a))) s := fun s hs ↦
    (((hfd s hs).neg.mul ((((hasDerivAt_id' s).sub_const a).const_mul c).exp)).congr_deriv
      (by simp only [Pi.neg_apply, mul_one]; ring))
  have hle := le_of_hasDerivAt_nonpos_of_gt_Ico hgd (B := -B)
    (by dsimp [g]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith)
    (fun s hs _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hge s hs]) (Real.exp_pos _).le)
    t ht
  have h1 : B ≤ f t * Real.exp (c * (t - a)) := by dsimp [g] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * (t - a))).le
  rwa [mul_assoc, ← Real.exp_add, show c * (t - a) + -c * (t - a) = 0 by ring,
    Real.exp_zero, mul_one] at hmul

private lemma exp_lower_of_hasDerivWithinAt_Ico_zero {T c B : ℝ} {f f' : ℝ → ℝ}
    (hfd : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici 0) s)
    (hf0 : B ≤ f 0) (hge : ∀ s ∈ Ico 0 T, -c * f s ≤ f' s) :
    ∀ t ∈ Ico 0 T, B * Real.exp (-c * t) ≤ f t := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ -f s * Real.exp (c * s)
  have hg_cont : ContinuousOn g (Ico 0 T) :=
    ContinuousOn.mul
      (fun s hs ↦ ((hfd s hs).continuousWithinAt.mono
        (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)).neg)
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hgd : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt g (-(f' s + c * f s) * Real.exp (c * s)) (Ici s) s := fun s hs ↦ by
    have hfs : HasDerivWithinAt f (f' s) (Ici s) s := (hfd s hs).mono (Ici_subset_Ici.mpr hs.1)
    have hexp : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s :=
      (((hasDerivAt_id' s).const_mul c).congr_deriv (mul_one c)).exp
    exact (hfs.neg.mul hexp.hasDerivWithinAt).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hg_cont hgd (B := -B)
    (by dsimp [g]; rw [mul_zero, Real.exp_zero, mul_one]; linarith)
    (fun s hs _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hge s hs]) (Real.exp_pos _).le)
    t ht
  have h1 : B ≤ f t * Real.exp (c * t) := by dsimp [g] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * t)).le
  rwa [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one] at hmul

private lemma untreatedVasculatureRHS_neg_at_upper {lam2 b d V M : ℝ}
    (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hV : 0 < V) (hVM : V ≤ M)
    (hM_gt : (b / d) ^ ((3 : ℝ) / 2) < M) :
    untreatedVasculatureRHS lam2 b d V M < 0 := by
  have hM : 0 < M := lt_of_le_of_lt (rpow_nonneg (div_nonneg hb.le hd.le) _) hM_gt
  have hpow23 : b / d < M ^ ((2 : ℝ) / 3) := by
    have h1 := rpow_lt_rpow (rpow_nonneg (div_nonneg hb.le hd.le) _) hM_gt
      (by norm_num : (0 : ℝ) < 2 / 3)
    rw [← rpow_mul (div_nonneg hb.le hd.le)] at h1; norm_num at h1; exact h1
  have hbd : b < d * M ^ ((2 : ℝ) / 3) := by linarith [(div_lt_iff₀ hd).mp hpow23]
  have hV13 : V ^ ((1 : ℝ) / 3) ≤ M ^ ((1 : ℝ) / 3) := rpow_le_rpow hV.le hVM (by norm_num)
  have hV23 : 0 < V ^ ((2 : ℝ) / 3) := rpow_pos_of_pos hV _
  have hVf : V ^ ((1 : ℝ) / 3) * V ^ ((2 : ℝ) / 3) = V := by rw [← rpow_add hV]; norm_num
  have hMf : M ^ ((1 : ℝ) / 3) * M ^ ((2 : ℝ) / 3) = M := by rw [← rpow_add hM]; norm_num
  have hbdM : b * M ^ ((1 : ℝ) / 3) < d * M := by
    nth_rw 2 [← hMf]
    nlinarith [mul_lt_mul_of_pos_right hbd (rpow_pos_of_pos hM ((1 : ℝ) / 3))]
  have hbdV : b * V < d * M * V ^ ((2 : ℝ) / 3) := by
    have h1 : b * V ≤ b * M ^ ((1 : ℝ) / 3) * V ^ ((2 : ℝ) / 3) := by
      nth_rw 1 [← hVf]; nlinarith [mul_le_mul_of_nonneg_left hV13 hb.le, hV23]
    have h2 : b * M ^ ((1 : ℝ) / 3) * V ^ ((2 : ℝ) / 3) < d * M * V ^ ((2 : ℝ) / 3) :=
      mul_lt_mul_of_pos_right hbdM hV23
    linarith
  rw [untreatedVasculatureRHS_def]; nlinarith [mul_nonneg hlam2 hM.le]

private lemma untreated_pos_lam1_lt_upper_Ico {lam1 lam2 b d V0 K0 T : ℝ} {V K : ℝ → ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hV_init : V 0 = V0) (hK_init : K 0 = K0)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ico 0 T) V K) :
    let M := max (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2)) + 1
    ∀ t ∈ Ico 0 T, V t < M ∧ K t < M := by
  intro M
  have hM_gt : (b / d) ^ ((3 : ℝ) / 2) < M := by
    dsimp [M]; linarith [le_max_right (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2))]
  have hM_pos : 0 < M := lt_of_le_of_lt (rpow_nonneg (div_nonneg hb.le hd.le) _) hM_gt
  have h0_lt : max (V 0) (K 0) - M < 0 := by
    rw [hV_init, hK_init]; dsimp [M]
    linarith [max_le (le_max_left V0 K0) (le_max_right V0 K0),
      le_max_left (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2))]
  by_contra hnot; push Not at hnot
  obtain ⟨t₁, ht₁, hge⟩ := hnot
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  have hdiff_cont : ContinuousOn (fun s ↦ max (V s) (K s) - M) (Icc 0 t₁) :=
    (ContinuousOn.sup (fun s hs ↦ ((hsol s (hsub hs)).2.2.1.continuousWithinAt).mono hsub)
      (fun s hs ↦ ((hsol s (hsub hs)).2.2.2.continuousWithinAt).mono hsub)).sub continuousOn_const
  obtain ⟨tstar, htstar, hmax_eq, hlt_before⟩ := exists_first_zero_Ioc hdiff_cont ht₁.1 h0_lt
    (sub_nonneg.mpr (Or.elim (le_or_gt M (V t₁)) (fun h ↦ h.trans (le_max_left _ _))
      fun h ↦ (hge h).trans (le_max_right _ _)))
  have htstar_Ico : tstar ∈ Ico 0 T := ⟨htstar.1.le, htstar.2.trans_lt ht₁.2⟩
  have htstar_Ioo : tstar ∈ Ioo 0 T := ⟨htstar.1, htstar_Ico.2⟩
  have hVt_le : V tstar ≤ M := le_trans (le_max_left _ _) (by linarith)
  have hKt_le : K tstar ≤ M := le_trans (le_max_right _ _) (by linarith)
  have hV_pos : 0 < V tstar := (hsol tstar htstar_Ico).1
  have hK_pos : 0 < K tstar := (hsol tstar htstar_Ico).2.1
  by_cases hKM : K tstar = M
  · have hK_d := (hsol tstar htstar_Ico).2.2.2.hasDerivAt (Ico_mem_nhds htstar_Ioo.1 htstar_Ioo.2)
    have hK'_nn := deriv_nonneg_of_le_left htstar.1 hK_d fun s hs ↦ by
      have hs_lt := hlt_before s ⟨hs.1.le, hs.2⟩; linarith [le_max_right (V s) (K s)]
    have hK'_neg := untreatedVasculatureRHS_neg_at_upper hlam2 hb hd hV_pos hVt_le hM_gt
    rw [← hKM] at hK'_neg; linarith
  · have hKt_lt : K tstar < M := lt_of_le_of_ne hKt_le hKM
    have hVM : V tstar = M := by rcases max_choice (V tstar) (K tstar) with h | h <;> linarith
    have hV_d := (hsol tstar htstar_Ico).2.2.1.hasDerivAt (Ico_mem_nhds htstar_Ioo.1 htstar_Ioo.2)
    have hV'_nn := deriv_nonneg_of_le_left htstar.1 hV_d fun s hs ↦ by
      have hs_lt := hlt_before s ⟨hs.1.le, hs.2⟩; linarith [le_max_left (V s) (K s)]
    rw [untreatedTumorRHS_def, hVM] at hV'_nn
    have hpos : 0 < lam1 * M * Real.log (M / K tstar) :=
      mul_pos (mul_pos hlam1 hM_pos) (Real.log_pos ((one_lt_div hK_pos).mpr hKt_lt))
    linarith

/-- **Forward uniqueness on `[0, ∞)`**: two solutions of (Eq. (9)) in `(0, ∞)²` on `[0, ∞)`
sharing the same initial state `(V 0, K 0)` agree identically on `[0, ∞)`. -/
theorem untreated_eqOn_Ici {lam1 lam2 b d : ℝ} {V₁ K₁ V₂ K₂ : ℝ → ℝ}
    (h1 : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₁ K₁)
    (h2 : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₂ K₂)
    (hV0 : V₁ 0 = V₂ 0) (hK0 : K₁ 0 = K₂ 0) :
    EqOn V₁ V₂ (Ici 0) ∧ EqOn K₁ K₂ (Ici 0) :=
  have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_posQuad
    ((contDiffOn_untreatedField lam1 lam2 b d).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
    (fun t ht ↦ ⟨⟨(h1 t ht).1, (h1 t ht).2.1⟩, (h1 t ht).2.2.1.prodMk (h1 t ht).2.2.2⟩)
    (fun t ht ↦ ⟨⟨(h2 t ht).1, (h2 t ht).2.1⟩, (h2 t ht).2.2.1.prodMk (h2 t ht).2.2.2⟩)
    (Prod.ext hV0 hK0)
  ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

private lemma global_untreated_of_no_escape {lam1 lam2 b d V0 K0 : ℝ}
    (hV0 : 0 < V0) (hK0 : 0 < K0)
    (hno_escape : ∀ (T : ℝ) (V K : ℝ → ℝ), 0 < T → V 0 = V0 → K 0 = K0 →
      (∀ t ∈ Ico 0 T, 0 < V t) → (∀ t ∈ Ico 0 T, 0 < K t) →
      (∀ t ∈ Ico 0 T, HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t) →
      (∀ t ∈ Ico 0 T, HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t) →
      (∀ Kbox : Set (ℝ × ℝ), IsCompact Kbox → Kbox ⊆ posQuad →
        ∀ᶠ t in 𝓝[<] T, (V t, K t) ∉ Kbox) → False) :
    ∃ V K : ℝ → ℝ,
      V 0 = V0 ∧ K 0 = K0 ∧
      IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t ∧
        HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V (Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) K (Ici 0) ∧
      ∀ V₁ K₁ : ℝ → ℝ, V₁ 0 = V0 → K₁ 0 = K0 →
        IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₁ K₁ →
        EqOn V₁ V (Ici 0) ∧ EqOn K₁ K (Ici 0) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_posQuad
      ((contDiffOn_untreatedField lam1 lam2 b d).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
      (⟨hV0, hK0⟩ : (V0, K0) ∈ posQuad)
  have hVd : ∀ t ∈ J, HasDerivAt (fun s ↦ (γ s).1) (untreatedTumorRHS lam1 (γ t).1 (γ t).2) t :=
    fun t ht ↦ (hγ_sol t ht).2.fst
  have hKd : ∀ t ∈ J,
      HasDerivAt (fun s ↦ (γ s).2) (untreatedVasculatureRHS lam2 b d (γ t).1 (γ t).2) t :=
    fun t ht ↦ (hγ_sol t ht).2.snd
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hT_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      exact hno_escape (sSup J) (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) hT_pos
        (congrArg Prod.fst hγ0) (congrArg Prod.snd hγ0)
        (fun t ht ↦ (hγ_sol t (hIco_sub ht)).1.1) (fun t ht ↦ (hγ_sol t (hIco_sub ht)).1.2)
        (fun t ht ↦ hVd t (hIco_sub ht)) (fun t ht ↦ hKd t (hIco_sub ht)) (hescape hbdd)
    intro t ht; obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  obtain ⟨hV_smooth, hK_smooth⟩ :=
    smooth_components_of_hasDerivAt_Ici fun t ht ↦ hγ_sol t (hIci_sub ht)
  have hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) :=
    fun t ht ↦ ⟨(hγ_sol t (hIci_sub ht)).1.1, (hγ_sol t (hIci_sub ht)).1.2,
      (hVd t (hIci_sub ht)).hasDerivWithinAt, (hKd t (hIci_sub ht)).hasDerivWithinAt⟩
  exact ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, hsol,
    fun t ht ↦ ⟨hVd t (hIci_sub ht), hKd t (hIci_sub ht)⟩, hV_smooth, hK_smooth,
    fun V₁ K₁ hV₁0 hK₁0 hsol₁ ↦ untreated_eqOn_Ici hsol₁ hsol
      (hV₁0.trans (congrArg Prod.fst hγ0).symm) (hK₁0.trans (congrArg Prod.snd hγ0).symm)⟩

private lemma K_lower_of_V_le {lam2 b d K0 M T : ℝ} {V K : ℝ → ℝ}
    (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hK0 : 0 < K0) (hM : 0 < M)
    (hK_init : K 0 = K0) (hV_pos : ∀ t ∈ Ico 0 T, 0 < V t)
    (hK_pos : ∀ t ∈ Ico 0 T, 0 < K t) (hV_le : ∀ t ∈ Ico 0 T, V t ≤ M)
    (hKd : ∀ t ∈ Ico 0 T, HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t) :
    ∀ t ∈ Ico 0 T, K0 * Real.exp (-(lam2 + d * M ^ ((2 : ℝ) / 3)) * T) ≤ K t := by
  intro t ht
  let cK : ℝ := lam2 + d * M ^ ((2 : ℝ) / 3)
  have hlow := exp_lower_of_deriv_ge_neg_mul_Ico (a := 0) (T := T) (c := cK) (B := K0)
    hKd hK_init.ge (fun s hs ↦ by
      have hpow : V s ^ ((2 : ℝ) / 3) ≤ M ^ ((2 : ℝ) / 3) :=
        rpow_le_rpow (hV_pos s hs).le (hV_le s hs) (by norm_num)
      rw [untreatedVasculatureRHS_def]; dsimp [cK]
      nlinarith [mul_nonneg hb.le (hV_pos s hs).le, mul_pos hd (hK_pos s hs)]) t ht
  rw [sub_zero] at hlow
  have hexp_le : Real.exp (-cK * T) ≤ Real.exp (-cK * t) := Real.exp_le_exp.mpr (by
    have hcK : 0 ≤ cK := add_nonneg hlam2 (mul_nonneg hd.le (rpow_nonneg hM.le _))
    nlinarith [ht.2])
  exact (mul_le_mul_of_nonneg_left hexp_le hK0.le).trans hlow

/-- **Uniform upper bound for `λ₁ > 0`**: every global forward solution `(V, K)` of (Eq. (9))
with `λ₁ > 0`, `λ₂ ≥ 0`, `b > 0`, `d > 0` satisfies
`V(t) ≤ max (max V₀ K₀) ((b / d)^(3/2)) + 1` and `K(t) ≤ max (max V₀ K₀) ((b / d)^(3/2)) + 1`
for all `t ≥ 0`. -/
theorem untreated_pos_lam1_le_upper {lam1 lam2 b d V0 K0 : ℝ} {V K : ℝ → ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hV_init : V 0 = V0) (hK_init : K 0 = K0)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    ∀ t ∈ Ici (0 : ℝ),
      V t ≤ max (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2)) + 1 ∧
      K t ≤ max (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2)) + 1 := by
  intro t ht
  have hsub : Ico 0 (t + 1) ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hlt := untreated_pos_lam1_lt_upper_Ico hlam1 hlam2 hb hd hV_init hK_init
    (fun s hs ↦ ⟨(hsol s (hsub hs)).1, (hsol s (hsub hs)).2.1,
      (hsol s (hsub hs)).2.2.1.mono hsub, (hsol s (hsub hs)).2.2.2.mono hsub⟩) t ⟨ht, by linarith⟩
  exact ⟨hlt.1.le, hlt.2.le⟩

/-- **Global forward existence, uniqueness, positivity, and `C^∞` smoothness for `λ₁ > 0`**
(well-posedness of Theorem 1): given `λ₁, b, d > 0`, `λ₂ ≥ 0`, and
`(V₀, K₀) ∈ (0, ∞)²`, (Eq. (9)) admits a unique global forward solution `(V, K)` on
`[0, ∞)` staying in `(0, ∞)²` with `V, K ∈ C^∞([0, ∞))`. -/
theorem existsUnique_global_untreated_pos_lam1 {lam1 lam2 b d V0 K0 : ℝ}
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
      ∀ V₁ K₁ : ℝ → ℝ, V₁ 0 = V0 → K₁ 0 = K0 →
        IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₁ K₁ →
        EqOn V₁ V (Ici 0) ∧ EqOn K₁ K (Ici 0) := by
  refine global_untreated_of_no_escape hV0 hK0 fun T V K hT hV_init hK_init hV_pos hK_pos hVd hKd
      hescape ↦ ?_
  let M : ℝ := max (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2)) + 1
  have hM_pos : 0 < M := lt_of_le_of_lt (rpow_nonneg (div_nonneg hb.le hd.le) _)
    (by dsimp [M]; linarith [le_max_right (max V0 K0) ((b / d) ^ ((3 : ℝ) / 2))])
  have hsol_Ico : IsUntreatedSolOn lam1 lam2 b d (Ico 0 T) V K := fun t ht ↦
    ⟨hV_pos t ht, hK_pos t ht, (hVd t ht).hasDerivWithinAt, (hKd t ht).hasDerivWithinAt⟩
  have hupper := untreated_pos_lam1_lt_upper_Ico hlam1 hlam2 hb hd hV_init hK_init hsol_Ico
  let kT : ℝ := K0 * Real.exp (-(lam2 + d * M ^ ((2 : ℝ) / 3)) * T)
  have hkT_pos : 0 < kT := mul_pos hK0 (Real.exp_pos _)
  have hK_lower := K_lower_of_V_le hlam2 hb hd hK0 hM_pos hK_init hV_pos hK_pos
    (fun t ht ↦ (hupper t ht).1.le) hKd
  let mT : ℝ := min V0 kT / 2
  have hmT_pos : 0 < mT := half_pos (lt_min hV0 hkT_pos)
  have hV_lower : ∀ t ∈ Ico 0 T, mT < V t := by
    have hneg_lt := ODE.lt_of_hasDerivWithinAt_neg_of_ge (y := fun s ↦ -V s)
      (y' := fun s ↦ -untreatedTumorRHS lam1 (V s) (K s)) (T := T) (B := -mT)
      (fun s hs ↦ (hsol_Ico s hs).2.2.1.neg)
      (by rw [hV_init]; have : mT < V0 := by dsimp [mT]; linarith [min_le_left V0 kT]
          linarith)
      (fun s hs _ ↦ by
        have hVs_lt_Ks : V s < K s := by
          have : mT < kT := by dsimp [mT]; linarith [min_le_right V0 kT]
          linarith [hK_lower s hs]
        have hlog_neg : Real.log (V s / K s) < 0 := Real.log_neg
          (div_pos (hV_pos s hs) (hK_pos s hs)) ((div_lt_one (hK_pos s hs)).mpr hVs_lt_Ks)
        rw [untreatedTumorRHS_def]; nlinarith [mul_pos hlam1 (hV_pos s hs)])
    intro t ht; linarith [hneg_lt t ht]
  obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT)
    (hescape (Icc mT M ×ˢ Icc kT M) (isCompact_Icc.prod isCompact_Icc) fun _ hp ↦
      ⟨lt_of_lt_of_le hmT_pos hp.1.1, lt_of_lt_of_le hkT_pos hp.2.1⟩)).exists
  exact ht_notK ⟨⟨(hV_lower t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).le,
    (hupper t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).1.le⟩,
    ⟨hK_lower t ⟨ht_Ioo.1.le, ht_Ioo.2⟩, (hupper t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).2.le⟩⟩

private lemma log_gompertz_comparison_bounds {α V0 Kmin Kmax T : ℝ} {V K : ℝ → ℝ}
    (hα : 0 < α) (hV0 : 0 < V0) (hKmin : 0 < Kmin) (hKmax : 0 < Kmax)
    (hV_init : V 0 = V0) (hV_cont : ContinuousOn V (Ico 0 T))
    (hV_pos : ∀ t ∈ Ico 0 T, 0 < V t)
    (hVd : ∀ t ∈ Ioo 0 T, HasDerivAt V (α * V t * Real.log (V t / K t)) t)
    (hK_bounds : ∀ t ∈ Ico 0 T, Kmin ≤ K t ∧ K t ≤ Kmax) :
    ∃ Vmin Vmax : ℝ, 0 < Vmin ∧ ∀ t ∈ Ico 0 T, Vmin ≤ V t ∧ V t ≤ Vmax := by
  let u : ℝ → ℝ := fun s ↦ Real.log (V s)
  let uC : ℝ → ℝ → ℝ := fun C s ↦ Real.log C + Real.log (V0 / C) * Real.exp (α * s)
  have huC0 : ∀ C > 0, uC C 0 = Real.log V0 := fun C hC ↦ by
    dsimp [uC]; rw [mul_zero, Real.exp_zero, mul_one, Real.log_div hV0.ne' hC.ne']; ring
  have huC_deriv : ∀ C s, HasDerivAt (uC C) (α * (uC C s - Real.log C)) s := fun C s ↦
    (((((hasDerivAt_id' s).const_mul α).exp).const_mul (Real.log (V0 / C))).const_add
      (Real.log C)).congr_deriv (by dsimp [uC]; ring)
  have hud : ∀ s ∈ Ioo 0 T, HasDerivAt u (α * (u s - Real.log (K s))) s := fun s hs ↦ by
    have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
    have hKs_pos : 0 < K s := lt_of_lt_of_le hKmin (hK_bounds s hs_Ico).1
    refine ((hVd s hs).log (hV_pos s hs_Ico).ne').congr_deriv ?_
    dsimp [u]
    rw [Real.log_div (hV_pos s hs_Ico).ne' hKs_pos.ne']
    field_simp [(hV_pos s hs_Ico).ne']
  refine ⟨Real.exp (Real.log Kmax - |Real.log (V0 / Kmax)| * Real.exp (α * T)),
    Real.exp (Real.log Kmin + |Real.log (V0 / Kmin)| * Real.exp (α * T)),
    Real.exp_pos _, fun t ht ↦ ?_⟩
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hu_cont : ContinuousOn u (Icc 0 t) := fun s hs ↦
    ((hV_cont s (hsub hs)).mono hsub).log (hV_pos s (hsub hs)).ne'
  have hlow_u : uC Kmax t ≤ u t :=
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := α)
      (F := fun _ y ↦ α * (y - Real.log Kmax)) hα.le
      (fun s _ ↦ (huC_deriv Kmax s).continuousAt.continuousWithinAt) hu_cont
      (fun s _ ↦ huC_deriv Kmax s) (fun s hs ↦ hud s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun _ _ _ _ _ ↦ by nlinarith) (fun _ _ ↦ le_rfl) (fun s hs ↦ by
        have hs_Ico := hsub (Ioo_subset_Icc_self hs)
        have hlog_le := Real.log_le_log (lt_of_lt_of_le hKmin (hK_bounds s hs_Ico).1)
          (hK_bounds s hs_Ico).2
        nlinarith)
      (by rw [huC0 Kmax hKmax]; dsimp [u]; rw [hV_init]) t ⟨ht.1, le_rfl⟩
  have hhigh_u : u t ≤ uC Kmin t :=
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := α)
      (F := fun _ y ↦ α * (y - Real.log Kmin)) hα.le
      hu_cont (fun s _ ↦ (huC_deriv Kmin s).continuousAt.continuousWithinAt)
      (fun s hs ↦ hud s ⟨hs.1, hs.2.trans ht.2⟩) (fun s _ ↦ huC_deriv Kmin s)
      (fun _ _ _ _ _ ↦ by nlinarith) (fun s hs ↦ by
        have hlog_le := Real.log_le_log hKmin (hK_bounds s (hsub (Ioo_subset_Icc_self hs))).1
        nlinarith)
      (fun _ _ ↦ le_rfl) (by rw [huC0 Kmin hKmin]; dsimp [u]; rw [hV_init]) t ⟨ht.1, le_rfl⟩
  have hbound : ∀ C : ℝ, |Real.log (V0 / C) * Real.exp (α * t)| ≤
      |Real.log (V0 / C)| * Real.exp (α * T) := fun C ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (abs_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_log (hV_pos t ht)]; apply Real.exp_le_exp.mpr
    dsimp [uC, u] at hlow_u; linarith [(abs_le.mp (hbound Kmax)).1]
  · rw [← Real.exp_log (hV_pos t ht)]; apply Real.exp_le_exp.mpr
    dsimp [uC, u] at hhigh_u; linarith [(abs_le.mp (hbound Kmin)).2]

private lemma VK_stay_gt_of_V_ge_B {lam1 lam2 b d T B : ℝ} {V K : ℝ → ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hnull : ∀ v : ℝ, B ≤ v → vasculatureNullcline lam2 b d v < v)
    (hV_pos : ∀ t ∈ Ico 0 T, 0 < V t) (hK_pos : ∀ t ∈ Ico 0 T, 0 < K t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t)
    (hKd : ∀ t ∈ Ico 0 T, HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t)
    {a c : ℝ} (ha0 : 0 ≤ a) (hcT : c < T) (hV_ge : ∀ s ∈ Icc a c, B ≤ V s) (ha_gt : K a < V a) :
    ∀ s ∈ Icc a c, K s < V s := by
  intro s hs
  by_contra hnot; push Not at hnot
  have hsub : Icc a s ⊆ Ico 0 T := fun r hr ↦ ⟨ha0.trans hr.1, (hr.2.trans hs.2).trans_lt hcT⟩
  have hKV_cont : ContinuousOn (fun r ↦ K r - V r) (Icc a s) :=
    ContinuousOn.sub (fun r hr ↦ (hKd r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hVd r (hsub hr)).continuousAt.continuousWithinAt)
  obtain ⟨rstar, hr, hr_eq0, hlt_before⟩ := exists_first_zero_Ioc hKV_cont hs.1
    (sub_neg.mpr ha_gt) (sub_nonneg.mpr hnot)
  have hr_eq : V rstar = K rstar := by linarith
  have hr_Ico : rstar ∈ Ico 0 T := hsub ⟨hr.1.le, hr.2⟩
  have hV'_zero : untreatedTumorRHS lam1 (V rstar) (K rstar) = 0 := by
    rw [untreatedTumorRHS_def, hr_eq, div_self (hK_pos rstar hr_Ico).ne', Real.log_one, mul_zero]
  have hK'_lt : untreatedVasculatureRHS lam2 b d (V rstar) (K rstar) < 0 := by
    rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd (hV_pos rstar hr_Ico)]
    exact mul_neg_of_pos_of_neg
      (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos (hV_pos rstar hr_Ico) _)))
      (by linarith [hnull (V rstar) (hV_ge rstar ⟨hr.1.le, hr.2.trans hs.2⟩)])
  have hKV_nn := deriv_nonneg_of_le_left hr.1 ((hKd rstar hr_Ico).sub (hVd rstar hr_Ico))
    fun r hr' ↦ by
      have h1 : K r - V r < 0 := hlt_before r ⟨hr'.1.le, hr'.2⟩
      change K r - V r ≤ K rstar - V rstar; linarith
  linarith

private lemma neg_lam1_escape_contradiction {lam1 lam2 b d V0 K0 T : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hV0 : 0 < V0) (hK0 : 0 < K0) (hT : 0 < T)
    (hV_init : V 0 = V0) (hK_init : K 0 = K0)
    (hV_pos : ∀ t ∈ Ico 0 T, 0 < V t) (hK_pos : ∀ t ∈ Ico 0 T, 0 < K t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t)
    (hKd : ∀ t ∈ Ico 0 T, HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t)
    (hescape : ∀ Kbox : Set (ℝ × ℝ), IsCompact Kbox → Kbox ⊆ posQuad →
      ∀ᶠ t in 𝓝[<] T, (V t, K t) ∉ Kbox) : False := by
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  have hVd_α : ∀ t ∈ Ico 0 T, HasDerivAt V (α * V t * Real.log (V t / K t)) t := fun t ht ↦
    (hVd t ht).congr_deriv (by rw [untreatedTumorRHS_def])
  by_cases hVb : ∃ MV : ℝ, ∀ t ∈ Ico 0 T, V t ≤ MV
  · obtain ⟨MV, hMV⟩ := hVb
    let M : ℝ := max MV 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right MV 1)
    let Kmin : ℝ := K0 * Real.exp (-(lam2 + d * M ^ ((2 : ℝ) / 3)) * T)
    let Kmax : ℝ := K0 + b * M * T
    have hKmin_pos : 0 < Kmin := mul_pos hK0 (Real.exp_pos _)
    have hKmax_pos : 0 < Kmax := by positivity
    have hK_low := K_lower_of_V_le hlam2 hb hd hK0 hM_pos hK_init hV_pos hK_pos
      (fun s hs ↦ (hMV s hs).trans (le_max_left MV 1)) hKd
    have hK_bounds : ∀ t ∈ Ico 0 T, Kmin ≤ K t ∧ K t ≤ Kmax := fun t ht ↦ by
      have hhigh := le_of_hasDerivAt_nonpos_of_gt_Ico (a := 0) (T := T)
        (y := fun s ↦ K s - b * M * s)
        (y' := fun s ↦ untreatedVasculatureRHS lam2 b d (V s) (K s) - b * M)
        (fun s hs ↦ ((hKd s hs).sub ((hasDerivAt_id' s).const_mul (b * M))).congr_deriv
          (by simp only [mul_one]))
        (by rw [mul_zero, sub_zero, hK_init])
        (fun s hs _ ↦ by
          have hVs_le : V s ≤ M := (hMV s hs).trans (le_max_left MV 1)
          rw [untreatedVasculatureRHS_def]
          nlinarith [mul_nonneg hlam2 (hK_pos s hs).le,
            mul_nonneg (mul_nonneg hd.le (hK_pos s hs).le)
              (rpow_nonneg (hV_pos s hs).le ((2 : ℝ) / 3))]) t ht
      have hbm : b * M * t ≤ b * M * T :=
        mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hb.le hM_pos.le)
      exact ⟨hK_low t ht, by dsimp [Kmax]; linarith⟩
    obtain ⟨Vmin, Vmax, hVmin_pos, hV_bounds⟩ :=
      log_gompertz_comparison_bounds hα hV0 hKmin_pos hKmax_pos hV_init
        (fun s hs ↦ (hVd_α s hs).continuousAt.continuousWithinAt) hV_pos
        (fun s hs ↦ hVd_α s ⟨hs.1.le, hs.2⟩) hK_bounds
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT)
      (hescape (Icc Vmin Vmax ×ˢ Icc Kmin Kmax) (isCompact_Icc.prod isCompact_Icc) fun _ hp ↦
        ⟨lt_of_lt_of_le hVmin_pos hp.1.1, lt_of_lt_of_le hKmin_pos hp.2.1⟩)).exists
    exact ht_notK ⟨hV_bounds t ⟨ht_Ioo.1.le, ht_Ioo.2⟩, hK_bounds t ⟨ht_Ioo.1.le, ht_Ioo.2⟩⟩
  · let BVc : ℝ := if lam2 < b then criticalVolume lam2 b d else 0
    let Bstart : ℝ := max (max V0 K0) (max (Real.exp 2) (BVc + 1))
    have hB_exp : Real.exp 2 ≤ Bstart := (le_max_left _ _).trans (le_max_right (max V0 K0) _)
    have hB_pos : 0 < Bstart := lt_of_lt_of_le (Real.exp_pos 2) hB_exp
    have hnull_lt : ∀ v : ℝ, Bstart ≤ v → vasculatureNullcline lam2 b d v < v := fun v hv ↦ by
      rw [vasculatureNullcline_lt_self_iff hlam2 hd (lt_of_lt_of_le hB_pos hv)]
      by_cases hbl : b ≤ lam2
      · exact Or.inl hbl
      · right; have hbl' : lam2 < b := lt_of_not_ge hbl
        have hBVc_eq : BVc = criticalVolume lam2 b d :=
          ite_eq_left_iff.mpr fun h ↦ absurd hbl' h
        have : BVc + 1 ≤ Bstart := (le_max_right _ _).trans (le_max_right (max V0 K0) _)
        linarith
    push Not at hVb
    obtain ⟨t₁, ht₁, hVt₁_gt⟩ := hVb Bstart
    have hKt₁_lt_Vt₁ : K t₁ < V t₁ := by
      by_contra hnot_lt; push Not at hnot_lt
      have hsub₁ : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
      have hV_cont₁ : ContinuousOn (fun s ↦ V s - Bstart) (Icc 0 t₁) :=
        ContinuousOn.sub (fun s hs ↦ (hVd s (hsub₁ hs)).continuousAt.continuousWithinAt)
          continuousOn_const
      obtain ⟨t₀, ht₀, hVt₀_eq, hV_gt_after⟩ := exists_last_zero_Ico hV_cont₁ ht₁.1
        (by rw [hV_init]; exact sub_nonpos.mpr (le_max_of_le_left (le_max_left V0 K0)))
        (sub_pos.mpr hVt₁_gt)
      have hVt₀_B : V t₀ = Bstart := by linarith
      have hex_pos : ∃ s₀ ∈ Ico t₀ t₁, K s₀ < V s₀ := by
        by_contra hall; push Not at hall
        have hle := le_of_hasDerivAt_nonpos_of_gt_Ico (a := t₀) (T := t₁) (B := Bstart)
          (y := V) (y' := fun s ↦ α * V s * Real.log (V s / K s))
          (fun s hs ↦ hVd_α s ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩) hVt₀_B.le
          (fun s hs _ ↦ by
            have hs_Ico : s ∈ Ico 0 T := ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hV_pos s hs_Ico).le)
              (Real.log_nonpos (div_pos (hV_pos s hs_Ico) (hK_pos s hs_Ico)).le
                ((div_le_one (hK_pos s hs_Ico)).mpr (hall s hs))))
        have hVt₁_le : V t₁ ≤ Bstart := le_of_tendsto (hVd t₁ ht₁).continuousAt.continuousWithinAt
          (mem_of_superset (Ioo_mem_nhdsLT ht₀.2) fun s hs ↦ hle s ⟨hs.1.le, hs.2⟩)
        linarith
      obtain ⟨s₀, hs₀, hs₀_gt⟩ := hex_pos
      have hK_lt := VK_stay_gt_of_V_ge_B hlam2 hd hnull_lt hV_pos hK_pos hVd hKd
        (ht₀.1.trans hs₀.1) ht₁.2 (fun s hs ↦ by
          rcases eq_or_lt_of_le (hs₀.1.trans hs.1) with h0 | hgt
          · rw [← h0, hVt₀_B]
          · have hgt' : 0 < V s - Bstart := hV_gt_after s ⟨hgt, hs.2⟩; linarith)
        hs₀_gt t₁ ⟨hs₀.2.le, le_rfl⟩
      linarith
    have hVK_stay : ∀ t ∈ Ico t₁ T, Bstart < V t ∧ K t < V t := by
      by_contra hnot_stay; push Not at hnot_stay
      obtain ⟨t₂, ht₂, hbad₂⟩ := hnot_stay
      have hsub₂ : Icc t₁ t₂ ⊆ Ico 0 T := fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans_lt ht₂.2⟩
      by_cases hV_cross : ∃ s ∈ Icc t₁ t₂, V s ≤ Bstart
      · obtain ⟨sbad, hsbad, hVs_le⟩ := hV_cross
        have hcont₂ : ContinuousOn (fun s ↦ Bstart - V s) (Icc t₁ sbad) :=
          continuousOn_const.sub fun s hs ↦
            (hVd s (hsub₂ ⟨hs.1, hs.2.trans hsbad.2⟩)).continuousAt.continuousWithinAt
        obtain ⟨tstar, htstar, hVt_eq, hV_gt_before⟩ := exists_first_zero_Ioc hcont₂ hsbad.1
          (sub_neg.mpr hVt₁_gt) (sub_nonneg.mpr hVs_le)
        have htstar_lt_T : tstar < T := lt_of_le_of_lt (htstar.2.trans hsbad.2) ht₂.2
        have hVtstar_B : V tstar = Bstart := by linarith
        have hK_lt_st := VK_stay_gt_of_V_ge_B hlam2 hd hnull_lt hV_pos hK_pos hVd hKd
          ht₁.1 htstar_lt_T (fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · exact hVtstar_B.ge
            · have hlt' : Bstart - V s < 0 := hV_gt_before s ⟨hs.1, hlt⟩; linarith) hKt₁_lt_Vt₁
        have hV_neg_le := le_of_hasDerivAt_nonpos_of_gt_Ico (a := t₁) (T := tstar)
          (y := fun s ↦ -V s) (y' := fun s ↦ -(α * V s * Real.log (V s / K s)))
          (fun s hs ↦ (hVd_α s ⟨ht₁.1.trans hs.1, hs.2.trans htstar_lt_T⟩).neg)
          (B := -V t₁) le_rfl (fun s hs _ ↦ by
            have hs_Ico : s ∈ Ico 0 T := ⟨ht₁.1.trans hs.1, hs.2.trans htstar_lt_T⟩
            have hlog_pos := Real.log_pos ((one_lt_div (hK_pos s hs_Ico)).mpr
              (hK_lt_st s ⟨hs.1, hs.2.le⟩))
            exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hα.le (hV_pos s hs_Ico).le) hlog_pos.le))
        have hle : -V tstar ≤ -V t₁ := le_of_tendsto
          (hVd tstar ⟨ht₁.1.trans htstar.1.le, htstar_lt_T⟩).continuousAt.continuousWithinAt.neg
          (mem_of_superset (Ioo_mem_nhdsLT htstar.1) fun s hs ↦ hV_neg_le s ⟨hs.1.le, hs.2⟩)
        linarith
      · push Not at hV_cross
        have hK_lt_t₂ := VK_stay_gt_of_V_ge_B hlam2 hd hnull_lt hV_pos hK_pos hVd hKd
          ht₁.1 ht₂.2 (fun s hs ↦ (hV_cross s hs).le) hKt₁_lt_Vt₁ t₂ ⟨ht₂.1, le_rfl⟩
        exact absurd hK_lt_t₂ (not_lt.mpr (hbad₂ (hV_cross t₂ ⟨ht₂.1, le_rfl⟩)))
    let m : ℝ := min (K t₁) (b / d)
    let k0 : ℝ := m * Real.exp (-lam2 * T)
    have hm_nn : 0 ≤ m := (lt_min (hK_pos t₁ ht₁) (div_pos hb hd)).le
    have hk0_pos : 0 < k0 := mul_pos (lt_min (hK_pos t₁ ht₁) (div_pos hb hd)) (Real.exp_pos _)
    have hK_lower_t₁ : ∀ t ∈ Ico t₁ T, k0 ≤ K t := fun t ht ↦ by
      by_contra hlt_k0; push Not at hlt_k0
      have hk0_le_m : k0 ≤ m := mul_le_of_le_one_right hm_nn
        (Real.exp_le_one_iff.mpr (by nlinarith [ht₁.1, ht.1, ht.2]))
      have hsub_t : Icc t₁ t ⊆ Ico 0 T := fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans_lt ht.2⟩
      have hK_cont_t : ContinuousOn (fun s ↦ m - K s) (Icc t₁ t) :=
        continuousOn_const.sub fun s hs ↦ (hKd s (hsub_t hs)).continuousAt.continuousWithinAt
      obtain ⟨sstar, hs_mem, hKs_eq, hK_lt⟩ := exists_last_zero_Ico hK_cont_t ht.1
        (show m - K t₁ ≤ 0 by linarith [min_le_left (K t₁) (b / d)]) (by linarith)
      have hKs_m : K sstar = m := by linarith
      have hlow := exp_lower_of_deriv_ge_neg_mul_Ico (a := sstar) (T := t) (c := lam2) (B := m)
        (fun s hs ↦ hKd s ⟨ht₁.1.trans (hs_mem.1.trans hs.1), hs.2.trans ht.2⟩) hKs_m.ge
        (fun s hs ↦ by
          have hs_t₁ : s ∈ Ico t₁ T := ⟨hs_mem.1.trans hs.1, hs.2.trans ht.2⟩
          have hs_Ico : s ∈ Ico 0 T := ⟨ht₁.1.trans hs_t₁.1, hs_t₁.2⟩
          have hKs_le : K s ≤ b / d := by
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · linarith [min_le_right (K t₁) (b / d)]
            · have hlt' : 0 < m - K s := hK_lt s ⟨hgt, hs.2.le⟩
              linarith [min_le_right (K t₁) (b / d)]
          have hVs_gt1 : 1 < V s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_two)
            (hB_exp.trans (hVK_stay s hs_t₁).1.le)
          have hpow_le : V s ^ ((2 : ℝ) / 3) ≤ V s := by
            conv_rhs => rw [← rpow_one (V s)]
            exact rpow_le_rpow_of_exponent_le hVs_gt1.le (by norm_num)
          have hbdK : 0 ≤ b - d * K s := by linarith [(le_div_iff₀ hd).mp hKs_le]
          rw [untreatedVasculatureRHS_def]
          nlinarith [rpow_nonneg (hV_pos s hs_Ico).le ((2 : ℝ) / 3)])
      have htend : Tendsto (fun s ↦ K s - m * Real.exp (-lam2 * (s - sstar))) (𝓝[<] t)
          (𝓝 (K t - m * Real.exp (-lam2 * (t - sstar)))) :=
        (hKd t ⟨ht₁.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt.sub
          ((continuous_const.mul (continuous_exp.comp (continuous_const.mul
            (continuous_id.sub continuous_const)))).continuousWithinAt)
      have hkt_ge : m * Real.exp (-lam2 * (t - sstar)) ≤ K t := by
        have hnn := ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs_mem.2) fun s hs ↦
          sub_nonneg.mpr (hlow s ⟨hs.1.le, hs.2⟩))
        linarith
      have hexp_ge : Real.exp (-lam2 * T) ≤ Real.exp (-lam2 * (t - sstar)) :=
        Real.exp_le_exp.mpr (by nlinarith [show t - sstar ≤ T by linarith [ht₁.1, hs_mem.1, ht.2]])
      linarith [mul_le_mul_of_nonneg_left hexp_ge hm_nn]
    let C1 : ℝ := 1 + |Real.log k0|
    have hC1_pos : 0 < C1 := by dsimp [C1]; linarith [abs_nonneg (Real.log k0)]
    let L : ℝ → ℝ := fun s ↦ Real.log (Real.log (V s))
    have hlogV_gt2 : ∀ s ∈ Ico t₁ T, 2 < Real.log (V s) := fun s hs ↦ by
      have h1 := Real.log_lt_log (Real.exp_pos 2) (lt_of_le_of_lt hB_exp (hVK_stay s hs).1)
      rwa [Real.log_exp] at h1
    have hLd : ∀ s ∈ Ico t₁ T,
        HasDerivAt L ((α * V s * Real.log (V s / K s) / V s) / Real.log (V s)) s := fun s hs ↦ by
      have hs_Ico : s ∈ Ico 0 T := ⟨ht₁.1.trans hs.1, hs.2⟩
      exact ((hVd_α s hs_Ico).log (hV_pos s hs_Ico).ne').log (by linarith [hlogV_gt2 s hs] :
        0 < Real.log (V s)).ne'
    have hV_upper_t₁ : ∀ t ∈ Ico t₁ T,
        V t ≤ Real.exp (Real.exp (L t₁ + (C1 * α) * T)) := fun t ht ↦ by
      have hhigh := le_of_hasDerivAt_nonpos_of_gt_Ico (a := t₁) (T := T)
        (y := fun s ↦ L s - (C1 * α) * (s - t₁))
        (y' := fun s ↦ (α * V s * Real.log (V s / K s) / V s) / Real.log (V s) - C1 * α)
        (fun s hs ↦ ((hLd s hs).sub
          (((hasDerivAt_id' s).sub_const t₁).const_mul (C1 * α))).congr_deriv
          (by simp only [mul_one]))
        (by rw [sub_self, mul_zero, sub_zero])
        (fun s hs _ ↦ by
          have hs_Ico : s ∈ Ico 0 T := ⟨ht₁.1.trans hs.1, hs.2⟩
          have hVs_pos := hV_pos s hs_Ico
          have hlogV_gt := hlogV_gt2 s hs
          have hlogV_pos : 0 < Real.log (V s) := by linarith
          have hlog_div_le : Real.log (V s / K s) ≤ C1 * Real.log (V s) := by
            calc Real.log (V s / K s)
                ≤ Real.log (V s / k0) := Real.log_le_log (div_pos hVs_pos (hK_pos s hs_Ico))
                    (div_le_div_of_nonneg_left hVs_pos.le hk0_pos (hK_lower_t₁ s hs))
              _ = Real.log (V s) - Real.log k0 := Real.log_div hVs_pos.ne' hk0_pos.ne'
              _ ≤ Real.log (V s) + |Real.log k0| * Real.log (V s) := by
                  nlinarith [neg_abs_le (Real.log k0), abs_nonneg (Real.log k0)]
              _ = C1 * Real.log (V s) := by dsimp [C1]; ring
          have hsimp : (α * V s * Real.log (V s / K s) / V s) / Real.log (V s) =
              α * Real.log (V s / K s) / Real.log (V s) := by
            field_simp [hVs_pos.ne', hlogV_pos.ne']
          rw [hsimp, sub_nonpos, div_le_iff₀ hlogV_pos]; nlinarith) t ht
      have hLt_le : L t ≤ L t₁ + (C1 * α) * T := by
        linarith [mul_le_mul_of_nonneg_left (show t - t₁ ≤ T by linarith [ht₁.1, ht.1, ht.2])
          (mul_nonneg hC1_pos.le hα.le)]
      exact (Real.exp_log (hV_pos t ⟨ht₁.1.trans ht.1, ht.2⟩)).symm.trans_le (Real.exp_le_exp.mpr
        ((Real.exp_log (by linarith [hlogV_gt2 t ht])).symm.trans_le (Real.exp_le_exp.mpr hLt_le)))
    have hsub₁ : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun s hs ↦ (hVd s (hsub₁ hs)).continuousAt.continuousWithinAt)
    let MV_all : ℝ := max M₀ (Real.exp (Real.exp (L t₁ + (C1 * α) * T)))
    have hMV_all : ∀ t ∈ Ico 0 T, V t ≤ MV_all := fun t ht ↦ by
      rcases le_or_gt t t₁ with hle | hgt
      · exact ((le_abs_self (V t)).trans (hM₀ t ⟨ht.1, hle⟩)).trans (le_max_left _ _)
      · exact (hV_upper_t₁ t ⟨hgt.le, ht.2⟩).trans (le_max_right _ _)
    obtain ⟨t, ht, hgt⟩ := hVb MV_all
    linarith [hMV_all t ht]

/-- **Global forward well-posedness for `λ₁ < 0`** (Theorem 2): for `λ₁ < 0`,
`λ₂ ≥ 0`, `b, d > 0`, and `(V₀, K₀) ∈ (0, ∞)²`, (Eq. (9)) has a unique `C^∞` solution on
`[0, ∞)` staying in `(0, ∞)²`. -/
theorem existsUnique_global_untreated_neg_lam1 {lam1 lam2 b d V0 K0 : ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hV0 : 0 < V0) (hK0 : 0 < K0) :
    ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧ IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t ∧
        HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V (Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) K (Ici 0) ∧
      ∀ V₁ K₁ : ℝ → ℝ, V₁ 0 = V0 → K₁ 0 = K0 →
        IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₁ K₁ →
        EqOn V₁ V (Ici 0) ∧ EqOn K₁ K (Ici 0) :=
  global_untreated_of_no_escape hV0 hK0 fun _ _ _ hT hV_init hK_init hV_pos hK_pos hVd hKd hescape ↦
    neg_lam1_escape_contradiction hlam1 hlam2 hb hd hV0 hK0 hT hV_init hK_init hV_pos hK_pos
      hVd hKd hescape

/-- **Combined global forward well-posedness for `λ₁ ≠ 0`**: for `λ₁ ≠ 0`, `λ₂ ≥ 0`, `b, d > 0`,
and `(V₀, K₀) ∈ (0, ∞)²`, (Eq. (9)) has a unique `C^∞` solution on `[0, ∞)` in `(0, ∞)²`. -/
theorem existsUnique_global_untreated {lam1 lam2 b d V0 K0 : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hV0 : 0 < V0) (hK0 : 0 < K0) :
    ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧ IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t ∧
        HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V (Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) K (Ici 0) ∧
      ∀ V₁ K₁ : ℝ → ℝ, V₁ 0 = V0 → K₁ 0 = K0 →
        IsUntreatedSolOn lam1 lam2 b d (Ici 0) V₁ K₁ →
        EqOn V₁ V (Ici 0) ∧ EqOn K₁ K (Ici 0) := by
  rcases lt_or_gt_of_ne hlam1 with hneg | hpos
  · exact existsUnique_global_untreated_neg_lam1 hneg hlam2 hb hd hV0 hK0
  · exact existsUnique_global_untreated_pos_lam1 hpos hlam2 hb hd hV0 hK0

/-- **Remark 1(i)** (`arxiv.tex:233`): when `b > λ₂` and `V₀ = K₀ = V_c`, the unique solution of
(Eq. (9)) on `[0, ∞)` is identically `(V(t), K(t)) = (V_c, V_c)`. -/
theorem remark1_equilibrium_const_solution {lam1 lam2 b d : ℝ}
    (hb : lam2 < b) (hd : 0 < d) {V K : ℝ → ℝ}
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K)
    (hV0 : V 0 = criticalVolume lam2 b d) (hK0 : K 0 = criticalVolume lam2 b d) :
    (∀ t ∈ Ici (0 : ℝ), V t = criticalVolume lam2 b d) ∧
    (∀ t ∈ Ici (0 : ℝ), K t = criticalVolume lam2 b d) := by
  have hVc_pos : 0 < criticalVolume lam2 b d := criticalVolume_pos hb hd
  have hcrit := untreatedField_criticalVolume (lam1 := lam1) hb hd
  obtain ⟨heqV, heqK⟩ := untreated_eqOn_Ici hsol
    (fun t _ ↦ ⟨hVc_pos, hVc_pos,
      (hasDerivWithinAt_const t (Ici 0) (criticalVolume lam2 b d)).congr_deriv
        (congrArg Prod.fst hcrit).symm,
      (hasDerivWithinAt_const t (Ici 0) (criticalVolume lam2 b d)).congr_deriv
        (congrArg Prod.snd hcrit).symm⟩) hV0 hK0
  exact ⟨fun t ht ↦ heqV ht, fun t ht ↦ heqK ht⟩

/-- **Remark 1(ii)** (`arxiv.tex:234`): any continuous trajectory `(V, K)` on `[0, ∞)` starting in
`(0, ∞)²` that satisfies (Eq. (9)) whenever `(V(t), K(t)) ∈ (0, ∞)²` (`b ≥ 0`) satisfies
`0 < V(t) ∧ 0 < K(t)` for all `t ≥ 0` (the tumor never vanishes in finite time). -/
theorem remark1_tumor_never_vanishes {lam1 lam2 b d : ℝ} (hb : 0 ≤ b) {V K : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hK_cont : ContinuousOn K (Ici 0))
    (hV0 : 0 < V 0) (hK0 : 0 < K 0)
    (hode : ∀ t ∈ Ici (0 : ℝ), 0 < V t → 0 < K t →
      HasDerivWithinAt V (untreatedTumorRHS lam1 (V t) (K t)) (Ici 0) t ∧
      HasDerivWithinAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), 0 < V t ∧ 0 < K t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hbad₁⟩ := hnot
  have hsub₁ : Icc 0 t₁ ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hmin_cont : ContinuousOn (fun s ↦ -min (V s) (K s)) (Icc 0 t₁) :=
    ((hV_cont.mono hsub₁).inf (hK_cont.mono hsub₁)).neg
  have ht₁_le0 : 0 ≤ -min (V t₁) (K t₁) := by
    rw [neg_nonneg, min_le_iff]
    by_cases hV_pos : 0 < V t₁
    · exact Or.inr (hbad₁ hV_pos)
    · exact Or.inl (not_lt.mp hV_pos)
  obtain ⟨tstar, htstar, hmin_zero, hpos_before⟩ := exists_first_zero_Ioc hmin_cont ht₁
    (neg_lt_zero.mpr (lt_min hV0 hK0)) ht₁_le0
  have hVK_Ico : ∀ s ∈ Ico 0 tstar, 0 < V s ∧ 0 < K s := fun s hs ↦ by
    have hlt := hpos_before s hs
    rwa [neg_lt_zero, lt_min_iff] at hlt
  have hsub_st : Icc 0 tstar ⊆ Ici 0 := fun _ hs ↦ hs.1
  obtain ⟨MV0, hMV0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV_cont.mono hsub_st)
  have hMV_pos : 0 < MV0 := lt_of_lt_of_le (abs_pos.mpr hV0.ne')
    (by simpa [Real.norm_eq_abs] using hMV0 0 ⟨le_rfl, htstar.1.le⟩)
  have hV_le : ∀ s ∈ Ico 0 tstar, V s ≤ MV0 := fun s hs ↦
    (le_abs_self (V s)).trans (by simpa [Real.norm_eq_abs] using hMV0 s ⟨hs.1, hs.2.le⟩)
  let cK : ℝ := |lam2| + |d| * MV0 ^ ((2 : ℝ) / 3)
  have hcK : 0 ≤ cK :=
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (rpow_nonneg hMV_pos.le _))
  have hK_exp := exp_lower_of_hasDerivWithinAt_Ico_zero (T := tstar) (c := cK) (B := K 0)
    (fun s hs ↦ (hode s hs.1 (hVK_Ico s hs).1 (hVK_Ico s hs).2).2) le_rfl (fun s hs ↦ by
      have hVs_pos := (hVK_Ico s hs).1
      have hKs_pos := (hVK_Ico s hs).2
      have hpow_le : V s ^ ((2 : ℝ) / 3) ≤ MV0 ^ ((2 : ℝ) / 3) :=
        rpow_le_rpow hVs_pos.le (hV_le s hs) (by norm_num)
      have hlam2_le : lam2 * K s ≤ |lam2| * K s :=
        mul_le_mul_of_nonneg_right (le_abs_self lam2) hKs_pos.le
      have hd_le : d * K s * V s ^ ((2 : ℝ) / 3) ≤ |d| * MV0 ^ ((2 : ℝ) / 3) * K s := by
        calc d * K s * V s ^ ((2 : ℝ) / 3)
            ≤ |d| * K s * V s ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self d) hKs_pos.le)
                (rpow_nonneg hVs_pos.le _)
          _ ≤ |d| * K s * MV0 ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (abs_nonneg d) hKs_pos.le)
          _ = |d| * MV0 ^ ((2 : ℝ) / 3) * K s := by ring
      rw [untreatedVasculatureRHS_def]; dsimp [cK]
      linarith [mul_nonneg hb hVs_pos.le])
  let Kmin : ℝ := K 0 * Real.exp (-cK * tstar)
  have hKmin_pos : 0 < Kmin := mul_pos hK0 (Real.exp_pos _)
  have hK_ge_Ico : ∀ s ∈ Ico 0 tstar, Kmin ≤ K s := fun s hs ↦ by
    have hexp : Real.exp (-cK * tstar) ≤ Real.exp (-cK * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    exact (mul_le_mul_of_nonneg_left hexp hK0.le).trans (hK_exp s hs)
  have hK_tend : Tendsto K (𝓝[<] tstar) (𝓝 (K tstar)) :=
    (hK_cont tstar htstar.1.le).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT htstar.1) fun s hs ↦ hs.1.le))
  have hKtstar_pos : 0 < K tstar := lt_of_lt_of_le hKmin_pos
    (ge_of_tendsto hK_tend (mem_of_superset (Ioo_mem_nhdsLT htstar.1)
      fun s hs ↦ hK_ge_Ico s ⟨hs.1.le, hs.2⟩))
  have hV_tend : Tendsto V (𝓝[<] tstar) (𝓝 (V tstar)) :=
    (hV_cont tstar htstar.1.le).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT htstar.1) fun s hs ↦ hs.1.le))
  have hVtstar_pos : 0 < V tstar := by
    rcases le_or_gt 0 lam1 with hlam1 | hlam1
    · let B : ℝ := min (V 0) Kmin
      have hB_pos : 0 < B := lt_min hV0 hKmin_pos
      have hneg_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := tstar) (B := -B)
        (y := fun s ↦ -V s) (y' := fun s ↦ -untreatedTumorRHS lam1 (V s) (K s))
        ((hV_cont.mono Ico_subset_Ici_self).neg)
        (fun s hs ↦ ((hode s hs.1 (hVK_Ico s hs).1 (hVK_Ico s hs).2).1.neg).mono
          (Ici_subset_Ici.mpr hs.1))
        (neg_le_neg (min_le_left _ _))
        (fun s hs hgt ↦ by
          have hVs_pos := (hVK_Ico s hs).1
          have hKs_pos := (hVK_Ico s hs).2
          have hVs_lt_Ks : V s < K s := by
            have : V s < B := by linarith
            exact this.trans_le ((min_le_right _ _).trans (hK_ge_Ico s hs))
          have hlog_neg : Real.log (V s / K s) < 0 :=
            Real.log_neg (div_pos hVs_pos hKs_pos) ((div_lt_one hKs_pos).mpr hVs_lt_Ks)
          have hmul_le : lam1 * V s * Real.log (V s / K s) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam1 hVs_pos.le) hlog_neg.le
          rw [untreatedTumorRHS_def]
          linarith)
      exact lt_of_lt_of_le hB_pos
        (ge_of_tendsto hV_tend (mem_of_superset (Ioo_mem_nhdsLT htstar.1)
          fun s hs ↦ neg_le_neg_iff.mp (hneg_le s ⟨hs.1.le, hs.2⟩)))
    · obtain ⟨Kmax, hKmax⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK_cont.mono hsub_st)
      have hKmax_pos : 0 < Kmax := lt_of_lt_of_le (abs_pos.mpr hK0.ne')
        (by simpa [Real.norm_eq_abs] using hKmax 0 ⟨le_rfl, htstar.1.le⟩)
      obtain ⟨Vmin, _, hVmin_pos, hV_bounds⟩ := log_gompertz_comparison_bounds
        (α := -lam1) (V0 := V 0) (Kmin := Kmin) (Kmax := Kmax) (T := tstar)
        (neg_pos.mpr hlam1) hV0 hKmin_pos hKmax_pos rfl
        (hV_cont.mono Ico_subset_Ici_self) (fun s hs ↦ (hVK_Ico s hs).1)
        (fun s hs ↦ ((hode s hs.1.le (hVK_Ico s ⟨hs.1.le, hs.2⟩).1
          (hVK_Ico s ⟨hs.1.le, hs.2⟩).2).1.hasDerivAt (Ici_mem_nhds hs.1)).congr_deriv
          (untreatedTumorRHS_def lam1 (V s) (K s)))
        (fun s hs ↦ ⟨hK_ge_Ico s hs,
          (le_abs_self (K s)).trans (by simpa [Real.norm_eq_abs] using hKmax s ⟨hs.1, hs.2.le⟩)⟩)
      exact lt_of_lt_of_le hVmin_pos
        (ge_of_tendsto hV_tend (mem_of_superset (Ioo_mem_nhdsLT htstar.1)
          fun s hs ↦ (hV_bounds s ⟨hs.1.le, hs.2⟩).1))
  linarith [lt_min hVtstar_pos hKtstar_pos]

end Papers.arxiv_2503_10670

end
