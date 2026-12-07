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

import Papers.arxiv_2503_10670.AsymptoticsNeg
import Papers.arxiv_2503_10670.AsymptoticsPos
import Papers.arxiv_2503_10670.GlobalExistence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constant Drug-Effect Tumor-Vasculature Dynamics and Paradoxical Therapy Response

Analysis of the treated Gompertz-Hahnfeldt-Norton-Simon system (Eq. (10)) under constant
cytotoxic and antiangiogenic drug effects `E_c(t) ≡ E_c ≥ 0`, `E_a(t) ≡ E_a ≥ 0` (Section 2).

## Main declarations

- `Papers.arxiv_2503_10670.IsConstantTreatedSolOn`: constant-therapy solution predicate and
  equivalence with the rescaled untreated system (`isConstantTreatedSolOn_iff_isUntreatedSolOn`).
- `Papers.arxiv_2503_10670.criticalVolumeConst`: treated equilibrium `\hat{V}_c`, upper bound
  `\hat{V}_c ≤ V_c`, and strict antitonicity in `E_a`.
- `Papers.arxiv_2503_10670.constantTherapy_subcritical`,
  `Papers.arxiv_2503_10670.constantTherapy_subcritical_stabilize`,
  `Papers.arxiv_2503_10670.constantTherapy_subcritical_eliminate`: subcritical (`E_c < 1`)
  well-posedness and stabilization/elimination asymptotics.
- `Papers.arxiv_2503_10670.constantTherapy_supercritical_trichotomy`,
  `Papers.arxiv_2503_10670.constantTherapy_supercritical_le`,
  `Papers.arxiv_2503_10670.constantTherapy_supercritical_off_separatrix`: supercritical
  (`E_c > 1`) asymptotics.
- `Papers.arxiv_2503_10670.IsNormalPoint`, `Papers.arxiv_2503_10670.IsAbnormalPoint`,
  `Papers.arxiv_2503_10670.normal_disjoint_abnormal`,
  `Papers.arxiv_2503_10670.exists_abnormal_point`: normal/abnormal initial state
  classification and existence of abnormal points in `(0, V_c)²` for all `E_c > 1`, `E_a ≥ 0`.
- `Papers.arxiv_2503_10670.table1_parameters_valid`: intended-domain validation for Table 1
  and initial points `(P₁)`, `(P₂)`.

## Source correspondence

* `arxiv.tex`: Section 2 (`Constant drug effects`, lines
  238–270), Table 1 (line 281), and initial conditions `(P₁)`, `(P₂)` (lines 291, 330).

## Formalization Notes

See `README.md#formalization-notes` for the missing stable-separatrix branch when
`E_c > 1` and `b / (1 + E_a) > λ₂`.
-/

public section

noncomputable section

open Filter Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_10670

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

/-! ### Constant-therapy solution predicate and rescaled equilibrium -/

/-- Solution predicate for the treated system (Eq. (10)) with constant drug effects
`(E_c, E_a)` on a time set `s ⊆ ℝ`. -/
def IsConstantTreatedSolOn (lam1 lam2 b d Ec Ea : ℝ) (s : Set ℝ) (V K : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, 0 < V t ∧ 0 < K t ∧
    HasDerivWithinAt V (treatedTumorRHS lam1 Ec (V t) (K t)) s t ∧
    HasDerivWithinAt K (treatedVasculatureRHS lam2 b d Ea (V t) (K t)) s t

theorem isConstantTreatedSolOn_iff (lam1 lam2 b d Ec Ea : ℝ) (s : Set ℝ) (V K : ℝ → ℝ) :
    IsConstantTreatedSolOn lam1 lam2 b d Ec Ea s V K ↔
      ∀ t ∈ s, 0 < V t ∧ 0 < K t ∧
        HasDerivWithinAt V (treatedTumorRHS lam1 Ec (V t) (K t)) s t ∧
        HasDerivWithinAt K (treatedVasculatureRHS lam2 b d Ea (V t) (K t)) s t :=
  Iff.rfl

/-- Constant drug effects `(E_c, E_a)` reduce `IsConstantTreatedSolOn` to `IsUntreatedSolOn`
with rescaled growth rate `λ₁ (1 - E_c)` and angiogenic rate `b / (1 + E_a)`. -/
theorem isConstantTreatedSolOn_iff_isUntreatedSolOn (lam1 lam2 b d Ec Ea : ℝ) (s : Set ℝ)
    (V K : ℝ → ℝ) :
    IsConstantTreatedSolOn lam1 lam2 b d Ec Ea s V K ↔
      IsUntreatedSolOn (lam1 * (1 - Ec)) lam2 (b / (1 + Ea)) d s V K := by
  refine forall₂_congr fun t _ ↦ ?_
  have hfst := congrArg Prod.fst
    (treatedField_const_eq_untreatedField lam1 lam2 b d Ec Ea t (V t, K t))
  have hsnd := congrArg Prod.snd
    (treatedField_const_eq_untreatedField lam1 lam2 b d Ec Ea t (V t, K t))
  simp only [treatedField_fst, untreatedField_fst] at hfst
  simp only [treatedField_snd, untreatedField_snd] at hsnd
  rw [hfst, hsnd]

/-- Rescaled positive equilibrium volume `\hat{V}_c = criticalVolume λ₂ (b / (1 + E_a)) d`
under constant antiangiogenic drug effect `E_a`. -/
@[expose] def criticalVolumeConst (lam2 b d Ea : ℝ) : ℝ :=
  criticalVolume lam2 (b / (1 + Ea)) d

theorem criticalVolumeConst_def (lam2 b d Ea : ℝ) :
    criticalVolumeConst lam2 b d Ea = criticalVolume lam2 (b / (1 + Ea)) d := rfl

/-- Explicit algebraic form `\hat{V}_c = ((b - λ₂ (1 + E_a)) / (d (1 + E_a)))^(3/2)` when
`1 + E_a ≠ 0`. -/
theorem criticalVolumeConst_eq {lam2 b d Ea : ℝ} (hEa : 1 + Ea ≠ 0) :
    criticalVolumeConst lam2 b d Ea =
      ((b - lam2 * (1 + Ea)) / (d * (1 + Ea))) ^ ((3 : ℝ) / 2) := by
  rw [criticalVolumeConst_def, criticalVolume_def]
  congr 1
  field_simp [hEa]

/-- For `E_a ≥ 0` and `λ₂ (1 + E_a) < b`, the treated equilibrium never exceeds `V_c`:
`\hat{V}_c ≤ V_c`. -/
theorem criticalVolumeConst_le_criticalVolume {lam2 b d Ea : ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hEa : 0 ≤ Ea) (hbl : lam2 * (1 + Ea) < b) :
    criticalVolumeConst lam2 b d Ea ≤ criticalVolume lam2 b d := by
  have h1Ea : 0 < 1 + Ea := by linarith
  have hb_pos : 0 < b := lt_of_le_of_lt (mul_nonneg hlam2 h1Ea.le) hbl
  have hdiv_gt : lam2 < b / (1 + Ea) := (lt_div_iff₀ h1Ea).mpr hbl
  have hdiv_le : b / (1 + Ea) ≤ b := div_le_self hb_pos.le (by linarith)
  rw [criticalVolumeConst_def, criticalVolume_def, criticalVolume_def]
  refine rpow_le_rpow (div_nonneg (sub_nonneg.mpr hdiv_gt.le) hd.le) ?_ (by norm_num)
  exact div_le_div_of_nonneg_right (sub_le_sub_right hdiv_le lam2) hd.le

/-- Strictly higher antiangiogenic effect `E_a` strictly lowers `\hat{V}_c` while
`λ₂ (1 + E_a₂) < b`. -/
theorem criticalVolumeConst_strictAnti {lam2 b d Ea₁ Ea₂ : ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hEa₁ : 0 ≤ Ea₁) (hlt : Ea₁ < Ea₂)
    (hbl : lam2 * (1 + Ea₂) < b) :
    criticalVolumeConst lam2 b d Ea₂ < criticalVolumeConst lam2 b d Ea₁ := by
  have h1Ea₁ : 0 < 1 + Ea₁ := by linarith
  have h1Ea₂ : 0 < 1 + Ea₂ := by linarith
  have hb_pos : 0 < b := lt_of_le_of_lt (mul_nonneg hlam2 h1Ea₂.le) hbl
  have hdiv_gt : lam2 < b / (1 + Ea₂) := (lt_div_iff₀ h1Ea₂).mpr hbl
  have hdiv_lt : b / (1 + Ea₂) < b / (1 + Ea₁) :=
    div_lt_div_of_pos_left hb_pos h1Ea₁ (by linarith)
  rw [criticalVolumeConst_def, criticalVolumeConst_def, criticalVolume_def, criticalVolume_def]
  refine rpow_lt_rpow (div_nonneg (sub_nonneg.mpr hdiv_gt.le) hd.le) ?_ (by norm_num)
  exact div_lt_div_of_pos_right (sub_lt_sub_right hdiv_lt lam2) hd

/-! ### Subcritical constant therapy (`E_c < 1`) -/

/-- **Subcritical stabilization** (`E_c < 1`, `λ₂ (1 + E_a) < b`, valid for `λ₂ ≥ 0`, hence
`b > 0`): every global forward solution `(V, K)` of constant-effect (Eq. (10)) converges to
`(\hat{V}_c, \hat{V}_c)` as `t → +∞`. -/
theorem constantTherapy_subcritical_stabilize {lam1 lam2 b d Ec Ea : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hd : 0 < d)
    (hEc : Ec < 1) (hEa : 0 ≤ Ea) (hbl : lam2 * (1 + Ea) < b)
    {V K : ℝ → ℝ} (hsol : IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K) :
    Tendsto (fun t ↦ (V t, K t)) atTop
      (𝓝 (criticalVolumeConst lam2 b d Ea, criticalVolumeConst lam2 b d Ea)) := by
  have h1Ea : 0 < 1 + Ea := by linarith
  have hlam1' : 0 < lam1 * (1 - Ec) := mul_pos hlam1 (sub_pos.mpr hEc)
  have hbl' : lam2 < b / (1 + Ea) := (lt_div_iff₀ h1Ea).mpr hbl
  have hsol' :=
    (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K).mp hsol
  obtain ⟨hVt, hKt⟩ := untreated_tendsto_criticalVolume_of_gt hlam1' hlam2 hd hbl' hsol'
  exact hVt.prodMk_nhds hKt

/-- **Subcritical elimination** (`E_c < 1`, `b ≤ λ₂ (1 + E_a)`, valid for `λ₂ ≥ 0`): every
global forward solution `(V, K)` of constant-effect (Eq. (10)) converges to `(0, 0)` as
`t → +∞`. -/
theorem constantTherapy_subcritical_eliminate {lam1 lam2 b d Ec Ea : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hEc : Ec < 1) (hEa : 0 ≤ Ea) (hbl : b ≤ lam2 * (1 + Ea))
    {V K : ℝ → ℝ} (hsol : IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K) :
    Tendsto (fun t ↦ (V t, K t)) atTop (𝓝 (0, 0)) := by
  have h1Ea : 0 < 1 + Ea := by linarith
  have hlam1' : 0 < lam1 * (1 - Ec) := mul_pos hlam1 (sub_pos.mpr hEc)
  have hb' : 0 < b / (1 + Ea) := div_pos hb h1Ea
  have hbl' : b / (1 + Ea) ≤ lam2 := (div_le_iff₀ h1Ea).mpr hbl
  have hsol' :=
    (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K).mp hsol
  obtain ⟨hVt, hKt⟩ := untreated_tendsto_zero_of_le hlam1' hlam2 hb' hd hbl' hsol'
  exact hVt.prodMk_nhds hKt

/-- **Subcritical constant therapy** (`E_c < 1`, in particular `0 ≤ E_c < 1`, `λ₂ > 0`):
given `λ₁, λ₂, b, d > 0`, `E_c < 1`, `0 ≤ E_a`, and `(V₀, K₀) ∈ (0, ∞)²`, constant-effect
(Eq. (10)) has a unique `C^∞` solution `(V, K)` on `[0, ∞)` staying in `(0, ∞)²`,
converging to `(\hat{V}_c, \hat{V}_c)` when `E_a < (b - λ₂) / λ₂` and to `(0, 0)` when
`max {(b - λ₂) / λ₂, 0} ≤ E_a`. -/
theorem constantTherapy_subcritical {lam1 lam2 b d Ec Ea V0 K0 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hb : 0 < b) (hd : 0 < d)
    (hEc : Ec < 1) (hEa : 0 ≤ Ea) (hV0 : 0 < V0) (hK0 : 0 < K0) :
    ∃ V K : ℝ → ℝ,
      V 0 = V0 ∧ K 0 = K0 ∧
      IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt V (treatedTumorRHS lam1 Ec (V t) (K t)) t ∧
        HasDerivAt K (treatedVasculatureRHS lam2 b d Ea (V t) (K t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V (Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) K (Ici 0) ∧
      (∀ V₁ K₁ : ℝ → ℝ, V₁ 0 = V0 → K₁ 0 = K0 →
        IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V₁ K₁ →
        EqOn V₁ V (Ici 0) ∧ EqOn K₁ K (Ici 0)) ∧
      (Ea < (b - lam2) / lam2 →
        Tendsto (fun t ↦ (V t, K t)) atTop
          (𝓝 (criticalVolumeConst lam2 b d Ea, criticalVolumeConst lam2 b d Ea))) ∧
      (max ((b - lam2) / lam2) 0 ≤ Ea → Tendsto (fun t ↦ (V t, K t)) atTop (𝓝 (0, 0))) := by
  have h1Ea : 0 < 1 + Ea := by linarith
  have hlam1' : 0 < lam1 * (1 - Ec) := mul_pos hlam1 (sub_pos.mpr hEc)
  have hb' : 0 < b / (1 + Ea) := div_pos hb h1Ea
  obtain ⟨V, K, hV_init, hK_init, hsol, hderiv, hVs, hKs, huniq, hstab, helim⟩ :=
    theorem1_untreated_pos_lam1 hlam1' hlam2.le hb' hd hV0 hK0
  refine ⟨V, K, hV_init, hK_init,
    (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K).mpr hsol,
    fun t ht ↦ ?_, hVs, hKs, fun V₁ K₁ hV₁ hK₁ hsol₁ ↦ huniq V₁ K₁ hV₁ hK₁
      ((isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V₁ K₁).mp hsol₁),
    fun hEa_lt ↦ hstab ((lt_div_iff₀ h1Ea).mpr (by linarith [(lt_div_iff₀ hlam2).mp hEa_lt])),
    fun hEa_ge ↦ helim ((div_le_iff₀ h1Ea).mpr
      (by linarith [(div_le_iff₀ hlam2).mp ((le_max_left _ _).trans hEa_ge)]))⟩
  have hfst := congrArg Prod.fst
    (treatedField_const_eq_untreatedField lam1 lam2 b d Ec Ea t (V t, K t))
  have hsnd := congrArg Prod.snd
    (treatedField_const_eq_untreatedField lam1 lam2 b d Ec Ea t (V t, K t))
  simp only [treatedField_fst, untreatedField_fst] at hfst
  simp only [treatedField_snd, untreatedField_snd] at hsnd
  obtain ⟨hVd, hKd⟩ := hderiv t ht
  exact ⟨hfst ▸ hVd, hsnd ▸ hKd⟩

/-! ### Supercritical constant therapy (`E_c > 1`) -/

/-- **Supercritical elimination/escape dichotomy** (`E_c > 1`, `b ≤ λ₂ (1 + E_a)`): every global
forward solution of constant-effect (Eq. (10)) satisfies `V(t) → 0` or
`(V(t), K(t)) → (+∞, +∞)`. -/
theorem constantTherapy_supercritical_le {lam1 lam2 b d Ec Ea : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hEc : 1 < Ec) (hEa : 0 ≤ Ea) (hbl : b ≤ lam2 * (1 + Ea))
    {V K : ℝ → ℝ} (hsol : IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K) :
    Tendsto V atTop (𝓝 0) ∨ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  have h1Ea : 0 < 1 + Ea := by linarith
  have hlam1' : lam1 * (1 - Ec) < 0 := mul_neg_of_pos_of_neg hlam1 (sub_neg.mpr hEc)
  have hb' : 0 < b / (1 + Ea) := div_pos hb h1Ea
  have hbl' : b / (1 + Ea) ≤ lam2 := (div_le_iff₀ h1Ea).mpr hbl
  have hsol' :=
    (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K).mp hsol
  exact theorem2_untreated_neg_lam1_le hlam1' hlam2 hb' hd hbl' hsol'

/-- **Supercritical constant-therapy sharp trichotomy** (`E_c > 1`): every global forward solution
`(V, K)` of constant-effect (Eq. (10)) satisfies `V(t) → 0`, `(V(t), K(t)) → (+∞, +∞)`,
or `(V(t), K(t)) → (\hat{V}_c, \hat{V}_c)`. See `README.md#formalization-notes` for why the
stable-separatrix branch cannot be dropped when `λ₂ (1 + E_a) < b`. -/
theorem constantTherapy_supercritical_trichotomy {lam1 lam2 b d Ec Ea : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hEc : 1 < Ec) (hEa : 0 ≤ Ea)
    {V K : ℝ → ℝ} (hsol : IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K) :
    Tendsto V atTop (𝓝 0) ∨
      Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) ∨
      Tendsto (fun t ↦ (V t, K t)) atTop
        (𝓝 (criticalVolumeConst lam2 b d Ea, criticalVolumeConst lam2 b d Ea)) := by
  by_cases hbl : b ≤ lam2 * (1 + Ea)
  · rcases constantTherapy_supercritical_le hlam1 hlam2 hb hd hEc hEa hbl hsol with h0 | hinf
    · exact Or.inl h0
    · exact Or.inr (Or.inl hinf)
  · push Not at hbl
    have h1Ea : 0 < 1 + Ea := by linarith
    have hlam1' : lam1 * (1 - Ec) < 0 := mul_neg_of_pos_of_neg hlam1 (sub_neg.mpr hEc)
    have hb' : 0 < b / (1 + Ea) := div_pos hb h1Ea
    have hbl' : lam2 < b / (1 + Ea) := (lt_div_iff₀ h1Ea).mpr hbl
    have hsol' :=
      (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K).mp hsol
    exact theorem2_untreated_neg_lam1_gt_trichotomy hlam1' hlam2 hb' hd hbl' hsol'

/-- **Supercritical off-separatrix dichotomy** (`E_c > 1`, `λ₂ (1 + E_a) < b`): any global
forward solution of constant-effect (Eq. (10)) not converging to `(\hat{V}_c, \hat{V}_c)`
satisfies `V(t) → 0` or `(V(t), K(t)) → (+∞, +∞)`. -/
theorem constantTherapy_supercritical_off_separatrix {lam1 lam2 b d Ec Ea : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d)
    (hEc : 1 < Ec) (hEa : 0 ≤ Ea) (hbl : lam2 * (1 + Ea) < b)
    {V K : ℝ → ℝ} (hsol : IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K)
    (hoff : ¬ Tendsto (fun t ↦ (V t, K t)) atTop
      (𝓝 (criticalVolumeConst lam2 b d Ea, criticalVolumeConst lam2 b d Ea))) :
    Tendsto V atTop (𝓝 0) ∨ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  have h1Ea : 0 < 1 + Ea := by linarith
  have hlam1' : lam1 * (1 - Ec) < 0 := mul_neg_of_pos_of_neg hlam1 (sub_neg.mpr hEc)
  have hb' : 0 < b / (1 + Ea) := div_pos hb h1Ea
  have hbl' : lam2 < b / (1 + Ea) := (lt_div_iff₀ h1Ea).mpr hbl
  have hsol' :=
    (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K).mp hsol
  exact theorem2_untreated_neg_lam1_gt_off_separatrix hlam1' hlam2 hb' hd hbl' hsol' hoff

/-! ### Normal vs. abnormal initial states and existence of abnormal points -/

/-- An initial state `(V₀, K₀)` is **normal** for constant therapy `(E_c, E_a)` if the
corresponding global forward solution `(V, K)` satisfies `V(t) → 0` and stays strictly below `V_c`
for all `t ≥ 0`. -/
def IsNormalPoint (lam1 lam2 b d Ec Ea V0 K0 : ℝ) : Prop :=
  ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
    IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K ∧
    Tendsto V atTop (𝓝 0) ∧ ∀ t ∈ Ici (0 : ℝ), V t < criticalVolume lam2 b d

theorem isNormalPoint_iff (lam1 lam2 b d Ec Ea V0 K0 : ℝ) :
    IsNormalPoint lam1 lam2 b d Ec Ea V0 K0 ↔
      ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
        IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K ∧
        Tendsto V atTop (𝓝 0) ∧ ∀ t ∈ Ici (0 : ℝ), V t < criticalVolume lam2 b d :=
  Iff.rfl

/-- An initial state `(V₀, K₀)` is **abnormal** for constant therapy `(E_c, E_a)` if the
corresponding global forward solution `(V, K)` satisfies `V(t) → +∞` or reaches `V_c` at some
finite time `t ≥ 0`. -/
def IsAbnormalPoint (lam1 lam2 b d Ec Ea V0 K0 : ℝ) : Prop :=
  ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
    IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K ∧
    (Tendsto V atTop atTop ∨ ∃ t ∈ Ici (0 : ℝ), criticalVolume lam2 b d ≤ V t)

theorem isAbnormalPoint_iff (lam1 lam2 b d Ec Ea V0 K0 : ℝ) :
    IsAbnormalPoint lam1 lam2 b d Ec Ea V0 K0 ↔
      ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
        IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K ∧
        (Tendsto V atTop atTop ∨ ∃ t ∈ Ici (0 : ℝ), criticalVolume lam2 b d ≤ V t) :=
  Iff.rfl

/-- `IsNormalPoint` and `IsAbnormalPoint` are mutually exclusive (on `(0, V_c) × (0, ∞)`, as on
all initial states admitting forward solutions). -/
theorem normal_disjoint_abnormal {lam1 lam2 b d Ec Ea V0 K0 : ℝ} :
    ¬ (IsNormalPoint lam1 lam2 b d Ec Ea V0 K0 ∧ IsAbnormalPoint lam1 lam2 b d Ec Ea V0 K0) := by
  rintro ⟨⟨V₁, K₁, hV₁0, hK₁0, hsol₁, hlim₁, hlt₁⟩, ⟨V₂, K₂, hV₂0, hK₂0, hsol₂, hbad₂⟩⟩
  have h1 := (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V₁ K₁).mp
    hsol₁
  have h2 := (isConstantTreatedSolOn_iff_isUntreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V₂ K₂).mp
    hsol₂
  obtain ⟨heqV, _⟩ := untreated_eqOn_Ici h1 h2 (hV₁0.trans hV₂0.symm) (hK₁0.trans hK₂0.symm)
  rcases hbad₂ with hinf₂ | ⟨t, ht, hge⟩
  · have hinf₁ : Tendsto V₁ atTop atTop :=
      hinf₂.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heqV ht).symm)
    exact not_tendsto_atTop_of_tendsto_nhds hlim₁ hinf₁
  · exact not_le_of_gt (hlt₁ t ht) (by rwa [heqV ht])

/-- **Existence of abnormal initial states in `(0, V_c)²`** (Section 2, Figure 3): for every
`λ₁ > 0`, `λ₂ ≥ 0`, `d > 0`, `b > λ₂`, `E_c > 1`, and `E_a ≥ 0` (including `E_a = 0`), there
exist `(V₀, K₀) ∈ (0, V_c)²` that are abnormal for constant therapy `(E_c, E_a)`. -/
theorem exists_abnormal_point {lam1 lam2 b d Ec Ea : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hbl : lam2 < b)
    (hEc : 1 < Ec) (hEa : 0 ≤ Ea) :
    ∃ V0 K0 : ℝ,
      0 < V0 ∧ V0 < criticalVolume lam2 b d ∧
      0 < K0 ∧ K0 < criticalVolume lam2 b d ∧
      IsAbnormalPoint lam1 lam2 b d Ec Ea V0 K0 := by
  let Vc : ℝ := criticalVolume lam2 b d
  have hVc : 0 < Vc := criticalVolume_pos hbl hd
  have hb : 0 < b := hlam2.trans_lt hbl
  have h1Ea : 0 < 1 + Ea := by linarith
  let bEff : ℝ := b / (1 + Ea)
  have hbEff : 0 < bEff := div_pos hb h1Ea
  let α : ℝ := lam1 * (Ec - 1)
  have hα : 0 < α := mul_pos hlam1 (sub_pos.mpr hEc)
  let c : ℝ := α * Real.log 2
  have hc : 0 < c := mul_pos hα (Real.log_pos (by norm_num))
  let M : ℝ := bEff * Vc + 1
  have hM : 0 < M := by positivity
  let T : ℝ := min 1 (Vc / (8 * M))
  have hT : 0 < T := lt_min zero_lt_one (div_pos hVc (by positivity))
  have hMT : M * T ≤ Vc / 8 := by
    have h1 : T ≤ Vc / (8 * M) := min_le_right _ _
    calc M * T ≤ M * (Vc / (8 * M)) := mul_le_mul_of_nonneg_left h1 hM.le
      _ = Vc / 8 := by field_simp [hM.ne']
  let K0 : ℝ := Vc / 8
  have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
  have hK0_lt : K0 < Vc := by dsimp [K0]; linarith
  let V0 : ℝ := max (Vc * (3 / 4)) (Vc * Real.exp (-c * T / 2))
  have hV0_gt_half : Vc / 2 < V0 := by
    have h1 : Vc / 2 < Vc * (3 / 4) := by linarith
    exact h1.trans_le (le_max_left _ _)
  have hV0_pos : 0 < V0 := lt_trans (half_pos hVc) hV0_gt_half
  have hV0_lt : V0 < Vc := by
    refine max_lt (by linarith) ?_
    have hexp : Real.exp (-c * T / 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith [mul_lt_mul_of_pos_left hexp hVc]
  obtain ⟨V, K, hV_init, hK_init, hsol_unt, hderiv, -, -, -⟩ :=
    existsUnique_global_untreated_neg_lam1 (neg_lt_zero.mpr hα) hlam2 hbEff hd hV0_pos hK0_pos
  have hsol : IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K := by
    rw [isConstantTreatedSolOn_iff_isUntreatedSolOn, show lam1 * (1 - Ec) = -α by dsimp [α]; ring]
    exact hsol_unt
  have hK_bound : ∀ tstar ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc 0 tstar, V s ≤ Vc) → K tstar ≤ Vc / 4 := by
    intro tstar htstar hV_le
    rcases eq_or_lt_of_le htstar.1 with h0 | hpos
    · rw [← h0, hK_init]; dsimp [K0]; linarith
    · have hsub : Icc 0 tstar ⊆ Ici 0 := fun _ hs ↦ hs.1
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ K s - M * s)
        (fun s ↦ untreatedVasculatureRHS lam2 bEff d (V s) (K s) - M) hpos
        (fun s hs ↦ ((hderiv s (hsub hs)).2.sub ((hasDerivAt_id' s).const_mul M)).continuousAt
          |>.continuousWithinAt)
        (fun s hs ↦ (((hderiv s (hsub (Ioo_subset_Icc_self hs))).2).sub
          ((hasDerivAt_id' s).const_mul M)).congr_deriv (by simp only [mul_one]))
      have hξ0 : ξ ∈ Ici (0 : ℝ) := hξ.1.le
      have hξ_le : untreatedVasculatureRHS lam2 bEff d (V ξ) (K ξ) - M ≤ 0 := by
        have hVξ_pos := (hsol_unt ξ hξ0).1
        have hKξ_pos := (hsol_unt ξ hξ0).2.1
        have hVξ_le : V ξ ≤ Vc := hV_le ξ ⟨hξ.1.le, hξ.2.le⟩
        rw [untreatedVasculatureRHS_def]
        dsimp [M]
        nlinarith [mul_nonneg hlam2 hKξ_pos.le,
          mul_nonneg (mul_nonneg hd.le hKξ_pos.le) (rpow_nonneg hVξ_pos.le ((2 : ℝ) / 3))]
      have hslope_le : (K tstar - M * tstar - (K 0 - M * 0)) / (tstar - 0) ≤ 0 := by
        rw [← hξ_eq]; exact hξ_le
      have hKt_le : K tstar ≤ K 0 + M * tstar := by
        have hm := mul_nonpos_of_nonpos_of_nonneg hslope_le hpos.le
        rw [sub_zero, div_mul_cancel₀ _ hpos.ne'] at hm; linarith
      have hMt : M * tstar ≤ M * T := mul_le_mul_of_nonneg_left htstar.2 hM.le
      rw [hK_init] at hKt_le; dsimp [K0] at hKt_le; linarith
  have hex_cross : ∃ t₁ ∈ Icc (0 : ℝ) T, Vc ≤ V t₁ := by
    by_contra hnot; push Not at hnot
    have hK_all : ∀ s ∈ Icc (0 : ℝ) T, K s ≤ Vc / 4 := fun s hs ↦
      hK_bound s hs fun u hu ↦ (hnot u ⟨hu.1, hu.2.trans hs.2⟩).le
    let r : ℝ := (Vc / 2 + V0) / 2
    have hr_gt : Vc / 2 < r := by dsimp [r]; linarith
    have hr_lt : r < V0 := by dsimp [r]; linarith
    have hV_gt_r : ∀ s ∈ Icc (0 : ℝ) T, r < V s := by
      intro s hs
      by_contra hle; push Not at hle
      have hsub : Icc 0 s ⊆ Ici 0 := fun _ hu ↦ hu.1
      have hcont : ContinuousOn (fun u ↦ r - V u) (Icc 0 s) :=
        continuousOn_const.sub fun u hu ↦ (hderiv u (hsub hu)).1.continuousAt.continuousWithinAt
      obtain ⟨ts, hts, hVts_eq0, hlt_before⟩ :=
        exists_first_zero_Ioc hcont hs.1 (by rw [hV_init]; linarith) (by linarith)
      have hts_Icc : ts ∈ Icc (0 : ℝ) T := ⟨hts.1.le, hts.2.trans hs.2⟩
      have hVts_eq : V ts = r := by linarith
      have hnn := deriv_nonneg_of_le_left hts.1 ((hasDerivAt_const ts r).sub (hderiv ts hts.1.le).1)
        fun u hu ↦ by
          have h1 := hlt_before u ⟨hu.1.le, hu.2⟩
          change r - V u ≤ r - V ts
          linarith
      have hKts_le : K ts ≤ Vc / 4 := hK_all ts hts_Icc
      have hKts_pos : 0 < K ts := (hsol_unt ts hts.1.le).2.1
      have hdiv_gt : 1 < V ts / K ts := (one_lt_div hKts_pos).mpr (by linarith)
      have hV'_pos : 0 < untreatedTumorRHS (-α) (V ts) (K ts) := by
        rw [untreatedTumorRHS_def, neg_neg]
        exact mul_pos (mul_pos hα (by linarith)) (Real.log_pos hdiv_gt)
      simp only [zero_sub] at hnn; linarith
    have hV_exp : V0 * Real.exp (c * T) ≤ V T := by
      have hsub : Icc 0 T ⊆ Ici 0 := fun _ hs ↦ hs.1
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ V s * Real.exp (-c * s))
        (fun s ↦ (untreatedTumorRHS (-α) (V s) (K s) - c * V s) * Real.exp (-c * s)) hT
        (fun s hs ↦ ((hderiv s (hsub hs)).1.mul
          (((hasDerivAt_id' s).const_mul (-c)).exp)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (((hderiv s (hsub (Ioo_subset_Icc_self hs))).1.mul
          (((hasDerivAt_id' s).const_mul (-c)).exp)).congr_deriv (by
            simp only [mul_one]; ring)))
      have hξ_Icc : ξ ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hξ
      have hξ0 : ξ ∈ Ici (0 : ℝ) := hξ.1.le
      have hVξ_gt : Vc / 2 < V ξ := hr_gt.trans (hV_gt_r ξ hξ_Icc)
      have hKξ_le : K ξ ≤ Vc / 4 := hK_all ξ hξ_Icc
      have hVξ_pos : 0 < V ξ := (hsol_unt ξ hξ0).1
      have hKξ_pos : 0 < K ξ := (hsol_unt ξ hξ0).2.1
      have hdiv_ge2 : 2 ≤ V ξ / K ξ := (le_div_iff₀ hKξ_pos).mpr (by linarith)
      have hlog_ge : Real.log 2 ≤ Real.log (V ξ / K ξ) := Real.log_le_log zero_lt_two hdiv_ge2
      have hV'_ge : c * V ξ ≤ untreatedTumorRHS (-α) (V ξ) (K ξ) := by
        rw [untreatedTumorRHS_def, neg_neg]
        dsimp [c]
        nlinarith [mul_pos hα hVξ_pos]
      have hslope_nn : 0 ≤ (V T * Real.exp (-c * T) - V 0 * Real.exp (-c * 0)) / (T - 0) := by
        rw [← hξ_eq]; exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have h0_le : V0 ≤ V T * Real.exp (-c * T) := by
        have hm := mul_nonneg hslope_nn hT.le
        rw [sub_zero, div_mul_cancel₀ _ hT.ne', mul_zero, Real.exp_zero, mul_one, hV_init] at hm
        linarith
      calc V0 * Real.exp (c * T)
          ≤ V T * Real.exp (-c * T) * Real.exp (c * T) :=
              mul_le_mul_of_nonneg_right h0_le (Real.exp_pos (c * T)).le
        _ = V T := by
            rw [mul_assoc, ← Real.exp_add, show -c * T + c * T = 0 by ring,
              Real.exp_zero, mul_one]
    have hV0_exp : Vc * Real.exp (-c * T / 2) ≤ V0 := le_max_right _ _
    have hexp_gt1 : 1 < Real.exp (c * T / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have hexp_eq : Real.exp (c * T / 2) = Real.exp (-c * T / 2) * Real.exp (c * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hVT_gt : Vc < V T := by
      calc Vc < Vc * Real.exp (c * T / 2) := by nlinarith
        _ = Vc * Real.exp (-c * T / 2) * Real.exp (c * T) := by rw [hexp_eq]; ring
        _ ≤ V0 * Real.exp (c * T) := mul_le_mul_of_nonneg_right hV0_exp (Real.exp_pos _).le
        _ ≤ V T := hV_exp
    linarith [hnot T ⟨hT.le, le_rfl⟩]
  obtain ⟨t₁, ht₁, hVt₁⟩ := hex_cross
  have hsub₁ : Icc 0 t₁ ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hcont₁ : ContinuousOn (fun s ↦ V s - Vc) (Icc 0 t₁) :=
    ContinuousOn.sub (fun s hs ↦ (hderiv s (hsub₁ hs)).1.continuousAt.continuousWithinAt)
      continuousOn_const
  obtain ⟨tstar, htstar, hVts_eq0, hlt_before⟩ :=
    exists_first_zero_Ioc hcont₁ ht₁.1 (by rw [hV_init]; linarith) (by linarith)
  have hVts_eq : V tstar = Vc := by linarith
  have htstar_0 : tstar ∈ Ici (0 : ℝ) := htstar.1.le
  have hKts_le : K tstar ≤ Vc / 4 :=
    hK_bound tstar ⟨htstar.1.le, htstar.2.trans ht₁.2⟩ fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hVts_eq.le
      · linarith [hlt_before s ⟨hs.1, hlt⟩]
  have hKts_lt_Vts : K tstar < V tstar := by linarith
  have hKV_all : ∀ t ≥ tstar, K t < V t := by
    intro t ht
    by_contra hge; push Not at hge
    have hlt_t : tstar < t := lt_of_le_of_ne ht fun h ↦ by linarith [h ▸ hKts_lt_Vts]
    have hsub_t : Icc tstar t ⊆ Ici 0 := fun s hs ↦ htstar_0.trans hs.1
    have hcont_t : ContinuousOn (fun s ↦ K s - V s) (Icc tstar t) :=
      ContinuousOn.sub (fun s hs ↦ (hderiv s (hsub_t hs)).2.continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (hsub_t hs)).1.continuousAt.continuousWithinAt)
    obtain ⟨sstar, hsstar, heq0, hneg_before⟩ :=
      exists_first_zero_Ioc hcont_t ht (sub_neg.mpr hKts_lt_Vts) (sub_nonneg.mpr hge)
    have hKVs_eq : K sstar = V sstar := by linarith
    have hsstar_0 : sstar ∈ Ici (0 : ℝ) := htstar_0.trans hsstar.1.le
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ untreatedTumorRHS (-α) (V s) (K s)) hsstar.1
      (fun s hs ↦ (hderiv s (htstar_0.trans hs.1)).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (htstar_0.trans hs.1.le)).1)
    have hξ0 : ξ ∈ Ici (0 : ℝ) := htstar_0.trans hξ.1.le
    have hKVξ : K ξ < V ξ := sub_neg.mp (hneg_before ξ ⟨hξ.1.le, hξ.2⟩)
    have hV'_pos : 0 < untreatedTumorRHS (-α) (V ξ) (K ξ) := by
      rw [untreatedTumorRHS_def, neg_neg]
      exact mul_pos (mul_pos hα (hsol_unt ξ hξ0).1)
        (Real.log_pos ((one_lt_div (hsol_unt ξ hξ0).2.1).mpr hKVξ))
    have hV_gt_Vc : Vc < V sstar := by
      rw [hξ_eq, div_pos_iff] at hV'_pos
      rcases hV'_pos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [hsstar.1]
    have hnull_lt : vasculatureNullcline lam2 bEff d (V sstar) < V sstar := by
      rw [vasculatureNullcline_lt_self_iff hlam2 hd (hsol_unt sstar hsstar_0).1]
      by_cases hb_le : bEff ≤ lam2
      · exact Or.inl hb_le
      · push Not at hb_le
        right
        have hVc_le :=
          criticalVolumeConst_le_criticalVolume hlam2 hd hEa ((lt_div_iff₀ h1Ea).mp hb_le)
        rw [criticalVolumeConst_def] at hVc_le
        exact hVc_le.trans_lt hV_gt_Vc
    have hV'_ss : untreatedTumorRHS (-α) (V sstar) (K sstar) = 0 := by
      rw [untreatedTumorRHS_def, hKVs_eq, div_self (hsol_unt sstar hsstar_0).1.ne',
        Real.log_one, mul_zero]
    have hK'_ss : untreatedVasculatureRHS lam2 bEff d (V sstar) (K sstar) < 0 := by
      rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd (hsol_unt sstar hsstar_0).1,
        hKVs_eq]
      exact mul_neg_of_pos_of_neg (add_pos_of_nonneg_of_pos hlam2
        (mul_pos hd (rpow_pos_of_pos (hsol_unt sstar hsstar_0).1 _))) (by linarith)
    have hnn := deriv_nonneg_of_le_left hsstar.1
      ((hderiv sstar hsstar_0).2.sub (hderiv sstar hsstar_0).1)
      fun s hs ↦ by
        have h1 := hneg_before s ⟨hs.1.le, hs.2⟩
        change K s - V s ≤ K sstar - V sstar
        linarith
    linarith
  have hV_strict : ∀ a c, tstar ≤ a → a < c → V a < V c := fun a c ha hac ↦ by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ untreatedTumorRHS (-α) (V s) (K s)) hac
      (fun s hs ↦ (hderiv s (htstar_0.trans (ha.trans hs.1))).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (htstar_0.trans (ha.trans hs.1.le))).1)
    have hξ0 : ξ ∈ Ici (0 : ℝ) := htstar_0.trans (ha.trans hξ.1.le)
    have hV'_pos : 0 < untreatedTumorRHS (-α) (V ξ) (K ξ) := by
      rw [untreatedTumorRHS_def, neg_neg]
      exact mul_pos (mul_pos hα (hsol_unt ξ hξ0).1)
        (Real.log_pos ((one_lt_div (hsol_unt ξ hξ0).2.1).mpr (hKV_all ξ (ha.trans hξ.1.le))))
    rw [hξ_eq, div_pos_iff] at hV'_pos
    rcases hV'_pos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hV_ge_Vc : ∀ t ≥ tstar, Vc ≤ V t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hVts_eq.ge
    · exact (hVts_eq.symm.trans_lt (hV_strict tstar t le_rfl hlt)).le
  have hnot_zero : ¬ Tendsto V atTop (𝓝 0) := fun h0 ↦ by
    have hle := ge_of_tendsto h0 ((eventually_ge_atTop tstar).mono hV_ge_Vc)
    linarith
  have hV_atTop : Tendsto V atTop atTop := by
    by_cases hb_le : bEff ≤ lam2
    · rcases theorem2_untreated_neg_lam1_le (neg_lt_zero.mpr hα) hlam2 hbEff hd hb_le hsol_unt
        with h0 | hinf
      · exact absurd h0 hnot_zero
      · exact tendsto_fst.comp hinf
    · push Not at hb_le
      rcases theorem2_untreated_neg_lam1_gt_trichotomy (neg_lt_zero.mpr hα) hlam2 hbEff hd
          hb_le hsol_unt with h0 | hinf | hVc_lim
      · exact absurd h0 hnot_zero
      · exact tendsto_fst.comp hinf
      · exfalso
        have hVlim : Tendsto V atTop (𝓝 (criticalVolume lam2 bEff d)) :=
          (continuous_fst.tendsto _).comp hVc_lim
        have hVhat_le : criticalVolume lam2 bEff d ≤ Vc := by
          simpa only [criticalVolumeConst_def] using
            criticalVolumeConst_le_criticalVolume hlam2 hd hEa ((lt_div_iff₀ h1Ea).mp hb_le)
        have hV_gt : Vc < V (tstar + 1) :=
          hVts_eq ▸ hV_strict tstar (tstar + 1) le_rfl (by linarith)
        have hV_tail : ∀ t ≥ tstar + 1, V (tstar + 1) ≤ V t := fun t ht ↦ by
          rcases eq_or_lt_of_le ht with rfl | hlt
          · exact le_rfl
          · exact (hV_strict (tstar + 1) t (by linarith) hlt).le
        have hle := ge_of_tendsto hVlim ((eventually_ge_atTop (tstar + 1)).mono hV_tail)
        linarith
  exact ⟨V0, K0, hV0_pos, hV0_lt, hK0_pos, hK0_lt, V, K, hV_init, hK_init, hsol, Or.inl hV_atTop⟩

/-! ### Table 1 parameter validity and `(P₁)`, `(P₂)` containment -/

/-- Intended-domain validity check for Table 1 (`λ₁ = 0.0741`, `λ₂ = 0.0021`, `b = 1.3383`,
`d = 0.002`) and initial conditions `(P₁) = (16300, 1000)`, `(P₂) = (16300, 16500)`: all
parameters are positive with `λ₂ < b`, and `(P₁), (P₂) ∈ (0, V_c)²`. -/
theorem table1_parameters_valid :
    (0 : ℝ) < 0.0741 ∧ (0 : ℝ) < 0.0021 ∧ (0 : ℝ) < 1.3383 ∧ (0 : ℝ) < 0.002 ∧
      (0.0021 : ℝ) < 1.3383 ∧
      ((0 : ℝ) < 16300 ∧ (16300 : ℝ) < criticalVolume 0.0021 1.3383 0.002 ∧
        (0 : ℝ) < 1000 ∧ (1000 : ℝ) < criticalVolume 0.0021 1.3383 0.002) ∧
      ((0 : ℝ) < 16300 ∧ (16300 : ℝ) < criticalVolume 0.0021 1.3383 0.002 ∧
        (0 : ℝ) < 16500 ∧ (16500 : ℝ) < criticalVolume 0.0021 1.3383 0.002) := by
  have h16500_lt_Vc : (16500 : ℝ) < criticalVolume 0.0021 1.3383 0.002 := by
    have hcube : ((16500 : ℝ) ^ (2 : ℝ)) < (((1.3383 : ℝ) - 0.0021) / 0.002) ^ (3 : ℝ) := by
      norm_num
    have hhalf := rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← rpow_mul (by norm_num), ← rpow_mul (by norm_num)] at hhalf
    have hleft : ((16500 : ℝ) ^ ((2 : ℝ) * (1 / 2))) = 16500 := by norm_num
    have hright : (3 : ℝ) * (1 / 2) = (3 : ℝ) / 2 := by norm_num
    rw [hleft, hright, ← criticalVolume_def] at hhalf
    exact hhalf
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by linarith, by norm_num, by linarith⟩,
    ⟨by norm_num, by linarith, by norm_num, h16500_lt_Vc⟩⟩

end Papers.arxiv_2503_10670

end
