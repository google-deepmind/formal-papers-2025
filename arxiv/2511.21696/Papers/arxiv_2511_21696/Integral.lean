module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_21696.Derivative

import PaperLib.Analysis.BoxIntegral.ByParts
import PaperLib.Analysis.BoxIntegral.Functoriality
import PaperLib.Analysis.BoxIntegral.LebesgueCriterion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interval Riemann Integral, Fundamental Theorem of Calculus, Integration by Parts, and Convergence

This module formalizes Section 5 of Liu, Ali, and An, *New Interval Calculus with Application to
Interval Differential Equations* (`arXiv:2511.21696v1`):

- Interval Riemann integral (`HasIRIntegral`, `IRIntegrableOn`, `irIntegral`) defined on canonical
  `BoxIntegral.IntegrationParams.Riemann` over `TauCeti.BoxIntegral.intervalBox a b hab`, with
  `irIntegral f a b = 0` when `b ≤ a`.
- Center-logarithm characterization and integrability of continuous
  IVFs.
- Monotonicity, `RI`-linearity, subinterval integrability, and additivity (`\label{proprop}` and
  mixed real Corollary).
- Fundamental Theorem of Calculus Part I and Newton--Leibniz.
- Product integrability and Integration by Parts.
- Repaired Monotone and Dominated Convergence theorems (`\label{TThem4.1}`, `\label{DCT}` with
  explicit `IRIntegrableOn f a b` hypothesis) and uniform convergence of interval Riemann
  integrals (`irIntegrableOn_of_tendstoUniformlyOn`, `irIntegral_tendstoUniformlyOn`).

Concrete worked examples from Section 5 (quadratic FTC) live in
`Papers/arxiv_2511_21696/IntegralExamples.lean`.

## Main declarations

- `Papers.arxiv_2511_21696.HasIRIntegral`, `Papers.arxiv_2511_21696.IRIntegrableOn`,
  `Papers.arxiv_2511_21696.irIntegral`.
- `Papers.arxiv_2511_21696.irIntegrableOn_iff_c_logw`,
  `Papers.arxiv_2511_21696.irIntegral_eq_ofCR`,
  `Papers.arxiv_2511_21696.irIntegrableOn_of_continuousOn`.
- `Papers.arxiv_2511_21696.irIntegral_mono`,
  `Papers.arxiv_2511_21696.irIntegral_preceq_mono`,
  `Papers.arxiv_2511_21696.irIntegral_const_mul_add_const_mul`,
  `Papers.arxiv_2511_21696.irIntegral_mixed`,
  `Papers.arxiv_2511_21696.irIntegral_add_adjacent`.
- `Papers.arxiv_2511_21696.irIntegral_continuousOn`,
  `Papers.arxiv_2511_21696.irIntegral_hasDerivWithinAt`,
  `Papers.arxiv_2511_21696.irIntegral_eq_sub_of_isPrimitiveOn`.
- `Papers.arxiv_2511_21696.IRIntegrableOn.mul`, `Papers.arxiv_2511_21696.irIntegral_parts`,
  `Papers.arxiv_2511_21696.irIntegral_parts_real`.
- `Papers.arxiv_2511_21696.irIntegral_tendsto_of_monotone_repaired`,
  `Papers.arxiv_2511_21696.irIntegral_tendsto_of_dominated_repaired`,
  `Papers.arxiv_2511_21696.irIntegral_tendstoUniformlyOn`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L1578–1940):
- L1588–1596: `HasIRIntegral`, `IRIntegrableOn`, `irIntegral`.
- `\label{int-1}`–`\label{int-2}` (L1598–1626): `irIntegrableOn_iff_c_logw`, `irIntegral_eq_ofCR`,
  `irIntegrableOn_of_continuousOn`.
- `\label{proprop}` & Corollary (L1631–1698): `irIntegral_mono`,
  `irIntegral_const_mul_add_const_mul`, `irIntegral_mixed`, `IRIntegrableOn.mono`,
  `irIntegral_add_adjacent`.
- `\label{FTC-1}`–`\label{tnb}` (L1707–1753): `irIntegral_continuousOn`,
  `irIntegral_hasDerivWithinAt`, `irIntegral_eq_sub_of_isPrimitiveOn`.
- `\label{lem3.313}`–`\label{fb1}` (L1799–1846): `IRIntegrableOn.mul`, `IRIntegrableOn.mul_real`,
  `irIntegral_parts`, `irIntegral_parts_real`.
- `\label{TThem4.1}`, `\label{DCT}` (L1888–1940): `irIntegral_tendsto_of_monotone_repaired`,
  `irIntegral_tendsto_of_dominated_repaired`.

## Formalization Notes

- Theorems `\label{TThem4.1}` (L1888) and `\label{DCT}` (L1920) omit the Riemann integrability
  assumption `IRIntegrableOn f a b` on the pointwise limit `f`; both are stated and proved here in
  repaired form with `IRIntegrableOn f a b` explicit (disproved without it in
  `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2511_21696

open Filter MeasureTheory TauCeti.BoxIntegral
open scoped Topology

noncomputable section

private theorem ext_clog' {a b : RI} (hc : a.c = b.c) (hlw : Real.log a.w = Real.log b.w) :
    a = b :=
  RI.ext_cr hc ((Real.log_injOn_pos a.w_pos b.w_pos) hlw)

/-! ### Subsection 5.1: Definition, Characterization, and Basic Properties -/

/-- `f : ℝ → RI` has interval Riemann integral `A` on `[a, b]` (L1588–1595) via canonical
`BoxIntegral.IntegrationParams.Riemann` on `TauCeti.BoxIntegral.intervalBox a b hab`, with `A = 0`
for degenerate intervals `b ≤ a`. -/
def HasIRIntegral (f : ℝ → RI) (a b : ℝ) (A : RI) : Prop :=
  (∀ hab : a < b,
    BoxIntegral.HasIntegral (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume A) ∧
  (b ≤ a → A = 0)

theorem hasIRIntegral_iff {f : ℝ → RI} {a b : ℝ} {A : RI} :
    HasIRIntegral f a b A ↔
      (∀ hab : a < b,
        BoxIntegral.HasIntegral (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
          (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume A) ∧
      (b ≤ a → A = 0) :=
  Iff.rfl

/-- `f : ℝ → RI` is interval Riemann integrable on `[a, b]`. -/
def IRIntegrableOn (f : ℝ → RI) (a b : ℝ) : Prop :=
  ∀ hab : a < b,
    BoxIntegral.Integrable (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume

theorem irIntegrableOn_iff {f : ℝ → RI} {a b : ℝ} :
    IRIntegrableOn f a b ↔
      ∀ hab : a < b,
        BoxIntegral.Integrable (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
          (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume :=
  Iff.rfl

theorem irIntegrableOn_of_le (f : ℝ → RI) {a b : ℝ} (hba : b ≤ a) : IRIntegrableOn f a b :=
  fun hab ↦ (not_lt_of_ge hba hab).elim

/-- The interval Riemann integral `(IR) ∫_a^b f(t) dt`, returning `0` when `b ≤ a`. -/
def irIntegral (f : ℝ → RI) (a b : ℝ) : RI :=
  if hab : a < b then
    BoxIntegral.integral (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume
  else 0

theorem irIntegral_of_lt {f : ℝ → RI} {a b : ℝ} (hab : a < b) :
    irIntegral f a b =
      BoxIntegral.integral (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume := by
  dsimp only [irIntegral]
  split_ifs
  rfl

theorem irIntegral_of_le (f : ℝ → RI) {a b : ℝ} (hba : b ≤ a) : irIntegral f a b = 0 := by
  dsimp only [irIntegral]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hba)
  · rfl

@[simp]
theorem irIntegral_self (f : ℝ → RI) (a : ℝ) : irIntegral f a a = 0 :=
  irIntegral_of_le f le_rfl

theorem HasIRIntegral.irIntegrableOn {f : ℝ → RI} {a b : ℝ} {A : RI}
    (h : HasIRIntegral f a b A) : IRIntegrableOn f a b :=
  fun hab ↦ ⟨A, h.1 hab⟩

theorem IRIntegrableOn.hasIRIntegral {f : ℝ → RI} {a b : ℝ} (hf : IRIntegrableOn f a b) :
    HasIRIntegral f a b (irIntegral f a b) := by
  refine ⟨fun hab ↦ ?_, fun hba ↦ irIntegral_of_le f hba⟩
  rw [irIntegral_of_lt hab]
  exact (hf hab).hasIntegral

theorem HasIRIntegral.eq_irIntegral {f : ℝ → RI} {a b : ℝ} {A : RI}
    (h : HasIRIntegral f a b A) : irIntegral f a b = A := by
  rcases lt_or_ge a b with hab | hba
  · rw [irIntegral_of_lt hab]
    exact (h.1 hab).integral_eq
  · rw [irIntegral_of_le f hba, h.2 hba]

theorem irIntegrableOn_iff_exists {f : ℝ → RI} {a b : ℝ} :
    IRIntegrableOn f a b ↔ ∃ A : RI, HasIRIntegral f a b A :=
  ⟨fun h ↦ ⟨irIntegral f a b, h.hasIRIntegral⟩, fun ⟨_, h⟩ ↦ h.irIntegrableOn⟩

/-- Theorem `\label{int-1}` (integrability): `f ∈ IR([a, b], RI)` iff `f_c` and `log ∘ f_w` are
Riemann integrable on `[a, b]`. -/
theorem irIntegrableOn_iff_c_logw {f : ℝ → RI} {a b : ℝ} :
    IRIntegrableOn f a b ↔
      IsRiemannIntegrableOn (fun t ↦ (f t).c) a b ∧
      IsRiemannIntegrableOn (fun t ↦ Real.log (f t).w) a b := by
  simp only [IRIntegrableOn, isRiemannIntegrableOn_iff]
  constructor
  · intro h
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have hp := (BoxIntegral.integrable_comp_iff RI.toProdCLE
        (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mpr (h hab)
      exact ((BoxIntegral.integrable_prod_iff
        (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mp hp).1
    · have hp := (BoxIntegral.integrable_comp_iff RI.toProdCLE
        (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mpr (h hab)
      exact ((BoxIntegral.integrable_prod_iff
        (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mp hp).2
  · rintro ⟨hc, hw⟩ hab
    have hp : BoxIntegral.Integrable (intervalBox a b hab) BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ RI.toProdCLE (f (x 0)))
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul :=
      (BoxIntegral.integrable_prod_iff
        (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mpr ⟨hc hab, hw hab⟩
    exact (BoxIntegral.integrable_comp_iff RI.toProdCLE (I := intervalBox a b hab)
      (l := BoxIntegral.IntegrationParams.Riemann) (f := fun x : Fin 1 → ℝ ↦ f (x 0))
      (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mp hp

/-- Theorem `\label{int-1}` (formula `\label{MI}`): for `a ≤ b` and `IRIntegrableOn f a b`,
`(IR) ∫_a^b f(t) dt = ⟨∫_a^b f_c(t) dt; exp(∫_a^b log f_w(t) dt)⟩`. -/
theorem irIntegral_eq_ofCR {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b) (hf : IRIntegrableOn f a b) :
    irIntegral f a b =
      RI.ofCR (∫ t in a..b, (f t).c) (Real.exp (∫ t in a..b, Real.log (f t).w))
        (Real.exp_pos _) := by
  rcases hab.lt_or_eq with hlt | rfl
  · obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
    have hp : BoxIntegral.integral (intervalBox a b hlt) BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ RI.toProdCLE (f (x 0)))
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul =
        RI.toProdCLE (BoxIntegral.integral (intervalBox a b hlt)
          BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0))
          BoxIntegral.BoxAdditiveMap.volume) :=
      BoxIntegral.integral_comp_equiv RI.toProdCLE (intervalBox a b hlt)
        BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0))
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive
    have hc_eq : BoxIntegral.integral (intervalBox a b hlt) BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ (f (x 0)).c) (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul =
        ∫ t in a..b, (f t).c :=
      hfc.boxIntegral_eq_intervalIntegral hlt
    have hw_eq : BoxIntegral.integral (intervalBox a b hlt) BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ Real.log (f (x 0)).w)
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul =
        ∫ t in a..b, Real.log (f t).w :=
      hfw.boxIntegral_eq_intervalIntegral hlt
    have hpair : BoxIntegral.integral (intervalBox a b hlt) BoxIntegral.IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ ((f (x 0)).c, Real.log (f (x 0)).w))
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul =
        (∫ t in a..b, (f t).c, ∫ t in a..b, Real.log (f t).w) := by
      rw [BoxIntegral.integral_prod (hfc hlt) (hfw hlt), hc_eq, hw_eq]
    have hfn : (fun x : Fin 1 → ℝ ↦ RI.toProdCLE (f (x 0))) =
        fun x : Fin 1 → ℝ ↦ ((f (x 0)).c, Real.log (f (x 0)).w) := rfl
    rw [hfn, hpair] at hp
    rw [irIntegral_of_lt hlt]
    exact RI.toProdCLE.injective (by simpa [RI.toProdCLE_apply] using hp.symm)
  · rw [irIntegral_self]
    apply ext_clog' <;> simp [RI.zero_c]

theorem irIntegral_c {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b) (hf : IRIntegrableOn f a b) :
    (irIntegral f a b).c = ∫ t in a..b, (f t).c := by
  rw [irIntegral_eq_ofCR hab hf, RI.ofCR_c]

theorem irIntegral_log_w {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b) (hf : IRIntegrableOn f a b) :
    Real.log (irIntegral f a b).w = ∫ t in a..b, Real.log (f t).w := by
  rw [irIntegral_eq_ofCR hab hf, RI.ofCR_w, Real.log_exp]

theorem irIntegral_w {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b) (hf : IRIntegrableOn f a b) :
    (irIntegral f a b).w = Real.exp (∫ t in a..b, Real.log (f t).w) := by
  rw [irIntegral_eq_ofCR hab hf, RI.ofCR_w]

theorem IRIntegrableOn.congr {f g : ℝ → RI} {a b : ℝ} (hf : IRIntegrableOn f a b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) : IRIntegrableOn g a b := by
  obtain ⟨hc, hw⟩ := irIntegrableOn_iff_c_logw.mp hf
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨hc.congr (fun x hx ↦ by rw [hfg x hx]), hw.congr (fun x hx ↦ by rw [hfg x hx])⟩

theorem irIntegral_congr {f g : ℝ → RI} {a b : ℝ} (hab : a ≤ b) (hf : IRIntegrableOn f a b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) : irIntegral f a b = irIntegral g a b := by
  have hg := hf.congr hfg
  rw [irIntegral_eq_ofCR hab hf, irIntegral_eq_ofCR hab hg]
  congr 1
  · exact intervalIntegral.integral_congr (fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; rw [hfg x hx])
  · congr 1
    exact intervalIntegral.integral_congr (fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; rw [hfg x hx])

/-- Theorem `\label{int-2}`: every continuous IVF on `[a, b]` is interval Riemann integrable on
`[a, b]`. -/
theorem irIntegrableOn_of_continuousOn {f : ℝ → RI} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IRIntegrableOn f a b := by
  obtain ⟨hc, hw⟩ := continuousOn_ri_iff_c_w.mp hf
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨isRiemannIntegrableOn_of_continuousOn hc,
     isRiemannIntegrableOn_of_continuousOn (hw.log fun x _ ↦ (f x).w_ne_zero)⟩

private theorem ae_restrict_Icc_of_ae_restrict_Ioc {a b : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), P t) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), P t := by
  rcases le_or_gt a b with hab | hba
  · have hsub : Set.Icc a b ⊆ Set.Ioc a b ∪ {a} := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, hx.2⟩
    have hunion : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b ∪ {a})), P t := by
      rw [ae_restrict_union_iff]
      exact ⟨h, by simp⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub hunion
  · rw [Set.Icc_eq_empty (not_le_of_gt hba), Measure.restrict_empty]
    simp

/-- Proposition `\label{proprop}` (1) (**Monotonicity**): if `f(t) ≤ g(t)` on `[a, b]`, then
`(IR) ∫_a^b f(t) dt ≤ (IR) ∫_a^b g(t) dt`. -/
theorem irIntegral_mono {f g : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) (hg : IRIntegrableOn g a b)
    (hle : ∀ t ∈ Set.Icc a b, f t ≤ g t) :
    irIntegral f a b ≤ irIntegral g a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  obtain ⟨hgc, hgw⟩ := irIntegrableOn_iff_c_logw.mp hg
  have hfc_le : ∀ t ∈ Set.Icc a b, (f t).c ≤ (g t).c := fun t ht ↦ by
    rcases (RI.le_iff.mp (hle t ht)) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hint_c_le : (∫ t in a..b, (f t).c) ≤ ∫ t in a..b, (g t).c :=
    intervalIntegral.integral_mono_on hab (hfc.intervalIntegrable hab)
      (hgc.intervalIntegrable hab) hfc_le
  rw [RI.le_iff, irIntegral_c hab hf, irIntegral_c hab hg]
  rcases hint_c_le.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    rw [← Real.exp_log (irIntegral f a b).w_pos, ← Real.exp_log (irIntegral g a b).w_pos,
      Real.exp_le_exp, irIntegral_log_w hab hf, irIntegral_log_w hab hg]
    have hdiff_int : IntervalIntegrable (fun t ↦ (g t).c - (f t).c) volume a b :=
      (hgc.intervalIntegrable hab).sub (hfc.intervalIntegrable hab)
    have hdiff_zero : ∫ t in a..b, ((g t).c - (f t).c) = 0 := by
      rw [intervalIntegral.integral_sub (hgc.intervalIntegrable hab) (hfc.intervalIntegrable hab),
        heq, sub_self]
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc a b ∪ Set.Ioc b a)]
        fun t ↦ (g t).c - (f t).c := by
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.union measurableSet_Ioc) fun t ht ↦ ?_
      have ht_icc : t ∈ Set.Icc a b := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.le, h2⟩
        · linarith
      exact sub_nonneg.mpr (hfc_le t ht_icc)
    have hzero_ae :=
      (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn_ae hdiff_int).mp hdiff_zero
    have heq_Ioc : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), (f t).c = (g t).c := by
      have hr : volume.restrict (Set.Ioc a b) ≤
          volume.restrict (Set.Ioc a b ∪ Set.Ioc b a) :=
        Measure.restrict_mono Set.subset_union_left le_rfl
      filter_upwards [ae_mono hr hzero_ae] with t ht
      exact (sub_eq_zero.mp ht).symm
    have hlog_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        Real.log (f t).w ≤ Real.log (g t).w := by
      have heq_Icc := ae_restrict_Icc_of_ae_restrict_Ioc heq_Ioc
      filter_upwards [ae_restrict_mem measurableSet_Icc, heq_Icc] with t ht hct
      rcases RI.le_iff.mp (hle t ht) with hlt | ⟨_, hwt⟩
      · exact absurd hct hlt.ne
      · exact Real.log_le_log (f t).w_pos hwt
    exact intervalIntegral.integral_mono_ae_restrict hab (hfw.intervalIntegrable hab)
      (hgw.intervalIntegrable hab) hlog_ae

/-- Center-radius monotonicity (`preceq`) for the interval Riemann integral. -/
theorem irIntegral_preceq_mono {f g : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) (hg : IRIntegrableOn g a b)
    (hle : ∀ t ∈ Set.Icc a b, f t ≼ g t) :
    irIntegral f a b ≼ irIntegral g a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  obtain ⟨hgc, hgw⟩ := irIntegrableOn_iff_c_logw.mp hg
  rw [RI.preceq_iff, irIntegral_c hab hf, irIntegral_c hab hg, irIntegral_w hab hf,
    irIntegral_w hab hg, Real.exp_le_exp]
  refine ⟨intervalIntegral.integral_mono_on hab (hfc.intervalIntegrable hab)
      (hgc.intervalIntegrable hab) (fun t ht ↦ (hle t ht).1),
    intervalIntegral.integral_mono_on hab (hfw.intervalIntegrable hab)
      (hgw.intervalIntegrable hab) (fun t ht ↦ Real.log_le_log (f t).w_pos (hle t ht).2)⟩

/-- Norm bound under center-radius bracketing `u ≼ v ≼ w`: `‖v‖ ≤ ‖u‖ + ‖w‖` (indeed
`‖v‖² ≤ ‖u‖² + ‖w‖²`, used in the repaired equicontinuity and self-mapping estimates). -/
theorem norm_le_add_norm_of_preceq_between {u v w : RI} (huv : u ≼ v) (hvw : v ≼ w) :
    ‖v‖ ≤ ‖u‖ + ‖w‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 := by
    have hu2 := RI.norm_sq_eq u
    have hw2 := RI.norm_sq_eq w
    rw [RI.norm_sq_eq]
    have hc2 : v.c ^ 2 ≤ u.c ^ 2 + w.c ^ 2 := by
      rcases le_total 0 v.c with h0 | h0
      · have hle : |v.c| ≤ |w.c| := by
          rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hvw.1)]; exact hvw.1
        have hsq' : v.c ^ 2 ≤ w.c ^ 2 := sq_le_sq.mpr hle
        linarith [sq_nonneg u.c]
      · have hle : |v.c| ≤ |u.c| := by
          rw [abs_of_nonpos h0, abs_of_nonpos (huv.1.trans h0)]; linarith [huv.1]
        have hsq' : v.c ^ 2 ≤ u.c ^ 2 := sq_le_sq.mpr hle
        linarith [sq_nonneg w.c]
    have hlog_uv : Real.log u.w ≤ Real.log v.w := Real.log_le_log u.w_pos huv.2
    have hlog_vw : Real.log v.w ≤ Real.log w.w := Real.log_le_log v.w_pos hvw.2
    have hl2 : (Real.log v.w) ^ 2 ≤ (Real.log u.w) ^ 2 + (Real.log w.w) ^ 2 := by
      rcases le_total 0 (Real.log v.w) with h0 | h0
      · have hle : |Real.log v.w| ≤ |Real.log w.w| := by
          rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hlog_vw)]; exact hlog_vw
        have hsq' : (Real.log v.w) ^ 2 ≤ (Real.log w.w) ^ 2 := sq_le_sq.mpr hle
        linarith [sq_nonneg (Real.log u.w)]
      · have hle : |Real.log v.w| ≤ |Real.log u.w| := by
          rw [abs_of_nonpos h0, abs_of_nonpos (hlog_uv.trans h0)]; linarith
        have hsq' : (Real.log v.w) ^ 2 ≤ (Real.log u.w) ^ 2 := sq_le_sq.mpr hle
        linarith [sq_nonneg (Real.log w.w)]
    have hprod : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg u) (norm_nonneg w)
    nlinarith [hu2, hw2]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

theorem IRIntegrableOn.add {f g : ℝ → RI} {a b : ℝ} (hf : IRIntegrableOn f a b)
    (hg : IRIntegrableOn g a b) : IRIntegrableOn (fun t ↦ f t + g t) a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  obtain ⟨hgc, hgw⟩ := irIntegrableOn_iff_c_logw.mp hg
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨(hfc.add hgc).congr (fun t _ ↦ (RI.add_c (f t) (g t)).symm),
     (hfw.add hgw).congr (fun t _ ↦ (RI.add_log_w (f t) (g t)).symm)⟩

theorem IRIntegrableOn.neg {f : ℝ → RI} {a b : ℝ} (hf : IRIntegrableOn f a b) :
    IRIntegrableOn (fun t ↦ -f t) a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨hfc.neg.congr (fun t _ ↦ (RI.neg_c (f t)).symm),
     hfw.neg.congr (fun t _ ↦ (RI.neg_log_w (f t)).symm)⟩

theorem IRIntegrableOn.sub {f g : ℝ → RI} {a b : ℝ} (hf : IRIntegrableOn f a b)
    (hg : IRIntegrableOn g a b) : IRIntegrableOn (fun t ↦ f t - g t) a b := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IRIntegrableOn.smul_real (k : ℝ) {f : ℝ → RI} {a b : ℝ}
    (hf : IRIntegrableOn f a b) : IRIntegrableOn (fun t ↦ k • f t) a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨(hfc.smul k).congr (fun t _ ↦ (RI.smul_c k (f t)).symm),
     (hfw.smul k).congr (fun t _ ↦ (RI.smul_log_w k (f t)).symm)⟩

theorem IRIntegrableOn.const_mul (c : RI) {f : ℝ → RI} {a b : ℝ}
    (hf : IRIntegrableOn f a b) : IRIntegrableOn (fun t ↦ c * f t) a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨(hfc.smul c.c).congr (fun t _ ↦ (RI.mul_c c (f t)).symm),
     (hfw.smul (Real.log c.w)).congr (fun t _ ↦ (RI.mul_log_w c (f t)).symm)⟩

theorem IRIntegrableOn.const_mul_add_const_mul (c₁ c₂ : RI) {f g : ℝ → RI} {a b : ℝ}
    (hf : IRIntegrableOn f a b) (hg : IRIntegrableOn g a b) :
    IRIntegrableOn (fun t ↦ c₁ * f t + c₂ * g t) a b :=
  (hf.const_mul c₁).add (hg.const_mul c₂)

theorem irIntegral_add {f g : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) (hg : IRIntegrableOn g a b) :
    irIntegral (fun t ↦ f t + g t) a b = irIntegral f a b + irIntegral g a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  obtain ⟨hgc, hgw⟩ := irIntegrableOn_iff_c_logw.mp hg
  apply ext_clog'
  · rw [irIntegral_c hab (hf.add hg), RI.add_c, irIntegral_c hab hf, irIntegral_c hab hg]
    simp_rw [RI.add_c]
    exact intervalIntegral.integral_add (hfc.intervalIntegrable hab) (hgc.intervalIntegrable hab)
  · rw [irIntegral_log_w hab (hf.add hg), RI.add_log_w, irIntegral_log_w hab hf,
      irIntegral_log_w hab hg]
    simp_rw [RI.add_log_w]
    exact intervalIntegral.integral_add (hfw.intervalIntegrable hab) (hgw.intervalIntegrable hab)

theorem irIntegral_smul_real (k : ℝ) {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) :
    irIntegral (fun t ↦ k • f t) a b = k • irIntegral f a b := by
  apply ext_clog'
  · rw [irIntegral_c hab (hf.smul_real k), RI.smul_c, irIntegral_c hab hf]
    simp_rw [RI.smul_c]
    exact intervalIntegral.integral_const_mul k _
  · rw [irIntegral_log_w hab (hf.smul_real k), RI.smul_log_w, irIntegral_log_w hab hf]
    simp_rw [RI.smul_log_w]
    exact intervalIntegral.integral_const_mul k _

theorem irIntegral_const_mul (c : RI) {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) :
    irIntegral (fun t ↦ c * f t) a b = c * irIntegral f a b := by
  apply ext_clog'
  · rw [irIntegral_c hab (hf.const_mul c), RI.mul_c, irIntegral_c hab hf]
    simp_rw [RI.mul_c]
    exact intervalIntegral.integral_const_mul c.c _
  · rw [irIntegral_log_w hab (hf.const_mul c), RI.mul_log_w, irIntegral_log_w hab hf]
    simp_rw [RI.mul_log_w]
    exact intervalIntegral.integral_const_mul (Real.log c.w) _

/-- Proposition `\label{proprop}` (2) (**Linearity** over `RI`): for `c₁, c₂ : RI`,
`(IR) ∫_a^b (c₁ * f + c₂ * g) = c₁ * (IR) ∫_a^b f + c₂ * (IR) ∫_a^b g`. -/
theorem irIntegral_const_mul_add_const_mul (c₁ c₂ : RI) {f g : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) (hg : IRIntegrableOn g a b) :
    irIntegral (fun t ↦ c₁ * f t + c₂ * g t) a b =
      c₁ * irIntegral f a b + c₂ * irIntegral g a b := by
  rw [irIntegral_add hab (hf.const_mul c₁) (hg.const_mul c₂),
    irIntegral_const_mul c₁ hab hf, irIntegral_const_mul c₂ hab hg]

/-- Corollary following `\label{proprop}` (L1694–1698): mixed `RI`-and-real linearity. -/
theorem irIntegrableOn_mixed (c₁ c₂ : RI) {f : ℝ → RI} {g : ℝ → ℝ} {a b : ℝ}
    (hf : IRIntegrableOn f a b) (hg : IsRiemannIntegrableOn g a b) :
    IRIntegrableOn (fun t ↦ c₁ * f t + c₂ * RI.ofReal (g t)) a b := by
  have hofReal : IRIntegrableOn (fun t ↦ RI.ofReal (g t)) a b := by
    rw [irIntegrableOn_iff_c_logw]
    exact ⟨hg.congr (fun t _ ↦ (RI.ofReal_c (g t)).symm),
      hg.congr (fun t _ ↦ (RI.ofReal_log_w (g t)).symm)⟩
  exact hf.const_mul_add_const_mul c₁ c₂ hofReal

theorem irIntegral_mixed (c₁ c₂ : RI) {f : ℝ → RI} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) (hg : IsRiemannIntegrableOn g a b) :
    irIntegral (fun t ↦ c₁ * f t + c₂ * RI.ofReal (g t)) a b =
      c₁ * irIntegral f a b + c₂ * RI.ofReal (∫ t in a..b, g t) := by
  have hofReal : IRIntegrableOn (fun t ↦ RI.ofReal (g t)) a b := by
    rw [irIntegrableOn_iff_c_logw]
    exact ⟨hg.congr (fun t _ ↦ (RI.ofReal_c (g t)).symm),
      hg.congr (fun t _ ↦ (RI.ofReal_log_w (g t)).symm)⟩
  rw [irIntegral_const_mul_add_const_mul c₁ c₂ hab hf hofReal]
  congr 2
  apply ext_clog'
  · rw [irIntegral_c hab hofReal, RI.ofReal_c]; simp_rw [RI.ofReal_c]
  · rw [irIntegral_log_w hab hofReal, RI.ofReal_log_w]; simp_rw [RI.ofReal_log_w]

/-- Proposition `\label{proprop}` (3) (**Subinterval integrability**): if `f ∈ IR([a, b], RI)`
and `[c, d] ⊆ [a, b]`, then `f ∈ IR([c, d], RI)`. -/
theorem IRIntegrableOn.mono {f : ℝ → RI} {a b c d : ℝ} (hf : IRIntegrableOn f a b)
    (hac : a ≤ c) (hdb : d ≤ b) : IRIntegrableOn f c d := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  exact irIntegrableOn_iff_c_logw.mpr ⟨hfc.mono hac hdb, hfw.mono hac hdb⟩

/-- Proposition `\label{proprop}` (4) (**Additivity**): for `c ∈ [a, b]`,
`(IR) ∫_a^b f(t) dt = (IR) ∫_a^c f(t) dt + (IR) ∫_c^b f(t) dt`. -/
theorem irIntegral_add_adjacent {f : ℝ → RI} {a b c : ℝ} (hf : IRIntegrableOn f a b)
    (hc : c ∈ Set.Icc a b) :
    irIntegral f a b = irIntegral f a c + irIntegral f c b := by
  have hab : a ≤ b := hc.1.trans hc.2
  have hfac : IRIntegrableOn f a c := hf.mono le_rfl hc.2
  have hfcb : IRIntegrableOn f c b := hf.mono hc.1 le_rfl
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  apply ext_clog'
  · rw [irIntegral_c hab hf, RI.add_c, irIntegral_c hc.1 hfac, irIntegral_c hc.2 hfcb]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hfc.mono le_rfl hc.2).intervalIntegrable hc.1)
      ((hfc.mono hc.1 le_rfl).intervalIntegrable hc.2)).symm
  · rw [irIntegral_log_w hab hf, RI.add_log_w, irIntegral_log_w hc.1 hfac,
      irIntegral_log_w hc.2 hfcb]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hfw.mono le_rfl hc.2).intervalIntegrable hc.1)
      ((hfw.mono hc.1 le_rfl).intervalIntegrable hc.2)).symm

theorem irIntegral_sub_adjacent {f : ℝ → RI} {a b s t : ℝ} (hf : IRIntegrableOn f a b)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    irIntegral f s t = irIntegral f a t - irIntegral f a s := by
  have hfat : IRIntegrableOn f a t := hf.mono le_rfl ht.2
  have hs_in : s ∈ Set.Icc a t := ⟨hs.1, hst⟩
  exact eq_sub_of_add_eq' (irIntegral_add_adjacent hfat hs_in).symm

/-! ### Subsection 5.2: Fundamental Theorem of Calculus -/

/-- Theorem `\label{FTC-1}` (continuity): `t ↦ (IR) ∫_a^t f(s) ds` is continuous on `[a, b]`
whenever `f ∈ IR([a, b], RI)`. -/
theorem irIntegral_continuousOn {f : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hf : IRIntegrableOn f a b) :
    ContinuousOn (fun t ↦ irIntegral f a t) (Set.Icc a b) := by
  rw [continuousOn_ri_iff_c_w]
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  have hic : HenstockIntervalIntegrable (fun s ↦ (f s).c) a b :=
    (hfc.intervalIntegrable hab).hasHenstockIntervalIntegral.henstockIntervalIntegrable
  have hiw : HenstockIntervalIntegrable (fun s ↦ Real.log (f s).w) a b :=
    (hfw.intervalIntegrable hab).hasHenstockIntervalIntegral.henstockIntervalIntegrable
  have hc_cont : ContinuousOn (fun t ↦ (irIntegral f a t).c) (Set.Icc a b) := by
    have hcont := hic.continuousOn_henstockPrimitive
    rw [Set.uIcc_of_le hab] at hcont
    refine hcont.congr fun t ht ↦ ?_
    rw [irIntegral_c ht.1 (hf.mono le_rfl ht.2),
      ((hfc.mono le_rfl ht.2).intervalIntegrable ht.1).henstockPrimitive_eq_intervalIntegral]
  have hw_cont : ContinuousOn (fun t ↦ (irIntegral f a t).w) (Set.Icc a b) := by
    have hcont := hiw.continuousOn_henstockPrimitive
    rw [Set.uIcc_of_le hab] at hcont
    have hexp : ContinuousOn (fun t ↦ Real.exp (henstockPrimitive (fun s ↦ Real.log (f s).w) a t))
        (Set.Icc a b) := Real.continuous_exp.comp_continuousOn hcont
    refine hexp.congr fun t ht ↦ ?_
    rw [irIntegral_w ht.1 (hf.mono le_rfl ht.2)]
    congr 1
    exact (((hfw.mono le_rfl ht.2).intervalIntegrable
      ht.1).henstockPrimitive_eq_intervalIntegral).symm
  exact ⟨hc_cont, hw_cont⟩

/-- Theorem `\label{FTC-1}` (differentiability at continuity points within `[a, b]`): if
`a < b`, `f ∈ IR([a, b], RI)`, and `f` is continuous within `[a, b]` at `x ∈ [a, b]`, then
`t ↦ (IR) ∫_a^t f(s) ds` has derivative `f x` within `[a, b]` at `x`. -/
theorem irIntegral_hasDerivWithinAt {f : ℝ → RI} {a b x : ℝ} (hab : a < b)
    (hf : IRIntegrableOn f a b) (hx : x ∈ Set.Icc a b)
    (hcont : ContinuousWithinAt f (Set.Icc a b) x) :
    HasDerivWithinAt (fun t ↦ irIntegral f a t) (f x) (Set.Icc a b) x := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  obtain ⟨hcc, hcw⟩ := continuousWithinAt_ri_iff_c_w.mp hcont
  have hcl : ContinuousWithinAt (fun s ↦ Real.log (f s).w) (Set.Icc a b) x :=
    hcw.log (f x).w_ne_zero
  have hic : HenstockIntervalIntegrable (fun s ↦ (f s).c) a b :=
    (hfc.intervalIntegrable hab.le).hasHenstockIntervalIntegral.henstockIntervalIntegrable
  have hiw : HenstockIntervalIntegrable (fun s ↦ Real.log (f s).w) a b :=
    (hfw.intervalIntegrable hab.le).hasHenstockIntervalIntegral.henstockIntervalIntegrable
  rw [hasDerivWithinAt_ri_iff_c_logw]
  refine ⟨?_, ?_⟩
  · have hd := hic.hasDerivWithinAt_henstockPrimitive hab hx hcc
    refine hd.congr (fun t ht ↦ ?_) ?_
    · rw [irIntegral_c ht.1 (hf.mono le_rfl ht.2),
        ((hfc.mono le_rfl ht.2).intervalIntegrable ht.1).henstockPrimitive_eq_intervalIntegral]
    · rw [irIntegral_c hx.1 (hf.mono le_rfl hx.2),
        ((hfc.mono le_rfl hx.2).intervalIntegrable hx.1).henstockPrimitive_eq_intervalIntegral]
  · have hd := hiw.hasDerivWithinAt_henstockPrimitive hab hx hcl
    refine hd.congr (fun t ht ↦ ?_) ?_
    · rw [irIntegral_log_w ht.1 (hf.mono le_rfl ht.2),
        ((hfw.mono le_rfl ht.2).intervalIntegrable ht.1).henstockPrimitive_eq_intervalIntegral]
    · rw [irIntegral_log_w hx.1 (hf.mono le_rfl hx.2),
        ((hfw.mono le_rfl hx.2).intervalIntegrable hx.1).henstockPrimitive_eq_intervalIntegral]

theorem irIntegral_hasDerivAt {f : ℝ → RI} {a b x : ℝ} (hf : IRIntegrableOn f a b)
    (hx : x ∈ Set.Ioo a b) (hcont : ContinuousAt f x) :
    HasDerivAt (fun t ↦ irIntegral f a t) (f x) x :=
  (irIntegral_hasDerivWithinAt (hx.1.trans hx.2) hf (Set.Ioo_subset_Icc_self hx)
    hcont.continuousWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Theorem `\label{tnb}` (Newton--Leibniz formula): if `f` is continuous on `[a, b]` and `F` is a
primitive of `f` on `[a, b]`, then `F b - F a = (IR) ∫_a^b f(t) dt`. -/
theorem irIntegral_eq_sub_of_isPrimitiveOn {F f : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hprim : IsPrimitiveOn F f a b) :
    F b - F a = irIntegral f a b := by
  rcases hab.lt_or_eq with hlt | rfl
  · have hf_int := irIntegrableOn_of_continuousOn hcont
    let G : ℝ → RI := fun t ↦ irIntegral f a t
    have hG_prim : IsPrimitiveOn G f a b := fun t ht ↦
      irIntegral_hasDerivWithinAt hlt hf_int ht (hcont t ht)
    have hc_diff : DifferentiableOn ℝ (fun t ↦ (F t - G t).c) (Set.Icc a b) := by
      intro t ht
      have hFc := (hasDerivWithinAt_ri_iff_c_logw.mp (hprim t ht)).1
      have hGc := (hasDerivWithinAt_ri_iff_c_logw.mp (hG_prim t ht)).1
      have hfn : (fun s ↦ (F s - G s).c) = (fun s ↦ (F s).c) - (fun s ↦ (G s).c) := by
        ext s; simp [RI.sub_c]
      rw [hfn]
      exact (hFc.sub hGc).differentiableWithinAt
    have hlw_diff : DifferentiableOn ℝ (fun t ↦ Real.log (F t - G t).w) (Set.Icc a b) := by
      intro t ht
      have hFw := (hasDerivWithinAt_ri_iff_c_logw.mp (hprim t ht)).2
      have hGw := (hasDerivWithinAt_ri_iff_c_logw.mp (hG_prim t ht)).2
      have hfn : (fun s ↦ Real.log (F s - G s).w) =
          (fun s ↦ Real.log (F s).w) - (fun s ↦ Real.log (G s).w) := by
        ext s; rw [RI.sub_log_w]; rfl
      rw [hfn]
      exact (hFw.sub hGw).differentiableWithinAt
    have hud := uniqueDiffOn_Icc hlt
    have hc_zero : ∀ t ∈ Set.Ico a b, derivWithin (fun s ↦ (F s - G s).c) (Set.Icc a b) t = 0 :=
      fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc a b := ⟨ht.1, ht.2.le⟩
      have hFc := (hasDerivWithinAt_ri_iff_c_logw.mp (hprim t ht_icc)).1
      have hGc := (hasDerivWithinAt_ri_iff_c_logw.mp (hG_prim t ht_icc)).1
      have hsub : HasDerivWithinAt (fun s ↦ (F s - G s).c) ((f t).c - (f t).c) (Set.Icc a b) t :=
        (hFc.sub hGc).congr (fun s _ ↦ RI.sub_c (F s) (G s)) (RI.sub_c (F t) (G t))
      simpa using hsub.derivWithin (hud t ht_icc)
    have hlw_zero : ∀ t ∈ Set.Ico a b,
        derivWithin (fun s ↦ Real.log (F s - G s).w) (Set.Icc a b) t = 0 := fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc a b := ⟨ht.1, ht.2.le⟩
      have hFw := (hasDerivWithinAt_ri_iff_c_logw.mp (hprim t ht_icc)).2
      have hGw := (hasDerivWithinAt_ri_iff_c_logw.mp (hG_prim t ht_icc)).2
      have hsub : HasDerivWithinAt (fun s ↦ Real.log (F s - G s).w)
          (Real.log (f t).w - Real.log (f t).w) (Set.Icc a b) t :=
        (hFw.sub hGw).congr (fun s _ ↦ RI.sub_log_w (F s) (G s)) (RI.sub_log_w (F t) (G t))
      simpa using hsub.derivWithin (hud t ht_icc)
    have hcb := constant_of_derivWithin_zero hc_diff hc_zero b ⟨hlt.le, le_rfl⟩
    have hlwb := constant_of_derivWithin_zero hlw_diff hlw_zero b ⟨hlt.le, le_rfl⟩
    have hFG_eq : F b - G b = F a - G a := ext_clog' hcb hlwb
    have hGa : G a = 0 := irIntegral_self f a
    rw [hGa, sub_zero] at hFG_eq
    calc F b - F a = (F b - G b + G b) - F a := by abel
      _ = (F a + G b) - F a := by rw [hFG_eq]
      _ = G b := by abel
  · simp [irIntegral_self]

/-! ### Subsection 5.3: Integration by Parts -/

private theorem isRiemannIntegrableOn_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsRiemannIntegrableOn f a b) (hg : IsRiemannIntegrableOn g a b) :
    IsRiemannIntegrableOn (fun t ↦ f t * g t) a b := by
  rw [isRiemannIntegrableOn_iff]
  intro hab
  obtain ⟨⟨Cf, hCf⟩, hcontf⟩ :=
    BoxIntegral.integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp (hf hab)
  obtain ⟨⟨Cg, hCg⟩, hcontg⟩ :=
    BoxIntegral.integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp (hg hab)
  refine BoxIntegral.integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mpr
    ⟨⟨max Cf 0 * max Cg 0, fun x hx ↦ ?_⟩, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ((hCf x hx).trans (le_max_left _ _)) ((hCg x hx).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · filter_upwards [hcontf, hcontg] with x hfx hgx
    exact hfx.mul hgx

/-- Lemma `\label{lem3.313}`: product of two interval Riemann integrable IVFs is interval
Riemann integrable. -/
theorem IRIntegrableOn.mul {f g : ℝ → RI} {a b : ℝ} (hf : IRIntegrableOn f a b)
    (hg : IRIntegrableOn g a b) : IRIntegrableOn (fun t ↦ f t * g t) a b := by
  obtain ⟨hfc, hfw⟩ := irIntegrableOn_iff_c_logw.mp hf
  obtain ⟨hgc, hgw⟩ := irIntegrableOn_iff_c_logw.mp hg
  exact irIntegrableOn_iff_c_logw.mpr
    ⟨(isRiemannIntegrableOn_mul hfc hgc).congr (fun t _ ↦ (RI.mul_c (f t) (g t)).symm),
     (isRiemannIntegrableOn_mul hfw hgw).congr (fun t _ ↦ (RI.mul_log_w (f t) (g t)).symm)⟩

/-- Corollary `\label{cor3.313}`: product of an `IR`-integrable IVF with a Riemann-integrable
real function is `IR`-integrable. -/
theorem IRIntegrableOn.mul_real {f : ℝ → RI} {g : ℝ → ℝ} {a b : ℝ}
    (hf : IRIntegrableOn f a b) (hg : IsRiemannIntegrableOn g a b) :
    IRIntegrableOn (fun t ↦ f t * RI.ofReal (g t)) a b := by
  have hof : IRIntegrableOn (fun t ↦ RI.ofReal (g t)) a b := by
    rw [irIntegrableOn_iff_c_logw]
    exact ⟨hg.congr (fun t _ ↦ (RI.ofReal_c (g t)).symm),
      hg.congr (fun t _ ↦ (RI.ofReal_log_w (g t)).symm)⟩
  exact hf.mul hof

theorem IRIntegrableOn.smul_real_fun {f : ℝ → RI} {g : ℝ → ℝ} {a b : ℝ}
    (hf : IRIntegrableOn f a b) (hg : IsRiemannIntegrableOn g a b) :
    IRIntegrableOn (fun t ↦ g t • f t) a b := by
  have h := hf.mul_real hg
  simpa only [RI.mixed_real_mul_eq_smul] using h

private theorem continuousOn_ri_mul {f g : ℝ → RI} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s :=
  RI.isBoundedBilinearMap_mul.continuous.comp_continuousOn (hf.prodMk hg)

/-- Theorem `\label{fb2}` (**Integration by Parts**): if `F, G` have continuous derivatives `F', G'`
on `[a, b]`, then `F b * G b - F a * G a = (IR) ∫_a^b F' * G + (IR) ∫_a^b F * G'`. -/
theorem irIntegral_parts {F F' G G' : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (hF : IsPrimitiveOn F F' a b) (hF'_cont : ContinuousOn F' (Set.Icc a b))
    (hG : IsPrimitiveOn G G' a b) (hG'_cont : ContinuousOn G' (Set.Icc a b)) :
    F b * G b - F a * G a =
      irIntegral (fun t ↦ F' t * G t) a b + irIntegral (fun t ↦ F t * G' t) a b := by
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun t ht ↦ (hF t ht).continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Icc a b) := fun t ht ↦ (hG t ht).continuousWithinAt
  have hprim : IsPrimitiveOn (fun t ↦ F t * G t) (fun t ↦ F' t * G t + F t * G' t) a b :=
    fun t ht ↦ (hasDerivWithinAt_ri_mul (hF t ht) (hG t ht))
  have hsum_cont : ContinuousOn (fun t ↦ F' t * G t + F t * G' t) (Set.Icc a b) :=
    (continuousOn_ri_mul hF'_cont hG_cont).add (continuousOn_ri_mul hF_cont hG'_cont)
  have hFG'_int : IRIntegrableOn (fun t ↦ F t * G' t) a b :=
    irIntegrableOn_of_continuousOn (continuousOn_ri_mul hF_cont hG'_cont)
  have hF'G_int : IRIntegrableOn (fun t ↦ F' t * G t) a b :=
    irIntegrableOn_of_continuousOn (continuousOn_ri_mul hF'_cont hG_cont)
  rw [irIntegral_eq_sub_of_isPrimitiveOn hab hsum_cont hprim, irIntegral_add hab hF'G_int hFG'_int]

/-- Corollary `\label{fb1}` (**Mixed real-interval Integration by Parts**). -/
theorem irIntegral_parts_real {F F' : ℝ → RI} {G G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IsPrimitiveOn F F' a b) (hF'_cont : ContinuousOn F' (Set.Icc a b))
    (hG : ∀ x ∈ Set.Icc a b, HasDerivWithinAt G (G' x) (Set.Icc a b) x)
    (hG'_cont : ContinuousOn G' (Set.Icc a b)) :
    F b * RI.ofReal (G b) - F a * RI.ofReal (G a) =
      irIntegral (fun t ↦ F t * RI.ofReal (G' t)) a b +
      irIntegral (fun t ↦ F' t * RI.ofReal (G t)) a b := by
  have hG_ri : IsPrimitiveOn (fun t ↦ RI.ofReal (G t)) (fun t ↦ RI.ofReal (G' t)) a b :=
    fun x hx ↦ hasDerivWithinAt_ofReal_iff.mpr (hG x hx)
  have hG'_ri_cont : ContinuousOn (fun t ↦ RI.ofReal (G' t)) (Set.Icc a b) := by
    rw [continuousOn_ri_iff_c_w]
    exact ⟨by simpa [RI.ofReal_c] using hG'_cont,
      (Real.continuous_exp.comp_continuousOn hG'_cont).congr
        fun t _ ↦ by simp [RI.ofReal_w]⟩
  rw [irIntegral_parts hab hF hF'_cont hG_ri hG'_ri_cont, add_comm]

/-! ### Subsection 5.4: Repaired Convergence Theorems -/

private theorem intervalIntegral_tendsto_of_riemann_dominated {φ_seq : ℕ → ℝ → ℝ}
    {φ α β : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ_int : ∀ n, IsRiemannIntegrableOn (φ_seq n) a b)
    (hα_int : IsRiemannIntegrableOn α a b) (hβ_int : IsRiemannIntegrableOn β a b)
    (hlim : ∀ t ∈ Set.Icc a b, Tendsto (fun n ↦ φ_seq n t) atTop (𝓝 (φ t)))
    (hle : ∀ n, ∀ t ∈ Set.Icc a b, α t ≤ φ_seq n t ∧ φ_seq n t ≤ β t) :
    Tendsto (fun n ↦ ∫ t in a..b, φ_seq n t) atTop (𝓝 (∫ t in a..b, φ t)) := by
  obtain ⟨C₁, _, hC₁⟩ := hα_int.exists_bound_Icc hab
  obtain ⟨C₂, _, hC₂⟩ := hβ_int.exists_bound_Icc hab
  let C : ℝ := max C₁ C₂
  have hmeas : ∀ n, AEStronglyMeasurable (φ_seq n) (volume.restrict (Set.Ioc a b)) :=
    fun n ↦ (hφ_int n).aestronglyMeasurable_Ioc hab
  have hbound_int : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Set.Ioc a b)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hbound : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), ‖φ_seq n t‖ ≤ C := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_icc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_le]
    have hαt := abs_le.mp (hC₁ t ht_icc)
    have hβt := abs_le.mp (hC₂ t ht_icc)
    exact ⟨le_trans (neg_le_neg (le_max_left C₁ C₂)) (hαt.1.trans (hle n t ht_icc).1),
      le_trans (hle n t ht_icc).2 (hβt.2.trans (le_max_right C₁ C₂))⟩
  have hlim_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      Tendsto (fun n ↦ φ_seq n t) atTop (𝓝 (φ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hlim t (Set.Ioc_subset_Icc_self ht)
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ C)
    hmeas hbound_int hbound hlim_ae
  simpa only [← intervalIntegral.integral_of_le hab.le] using htend

/-- Repaired Theorem `\label{DCT}` (**Dominated Convergence** for the interval Riemann integral,
adding the missing hypothesis `IRIntegrableOn f a b` on the pointwise limit `f`). -/
theorem irIntegral_tendsto_of_dominated_repaired {f_seq : ℕ → ℝ → RI} {f g h : ℝ → RI}
    {a b : ℝ} (hab : a ≤ b) (hf_int : ∀ n, IRIntegrableOn (f_seq n) a b)
    (hlim : ∀ t ∈ Set.Icc a b, Tendsto (fun n ↦ f_seq n t) atTop (𝓝 (f t)))
    (hg_int : IRIntegrableOn g a b) (hh_int : IRIntegrableOn h a b)
    (hle : ∀ n, ∀ t ∈ Set.Icc a b, g t ≼ f_seq n t ∧ f_seq n t ≼ h t)
    (hflim_int : IRIntegrableOn f a b) :
    Tendsto (fun n ↦ irIntegral (f_seq n) a b) atTop (𝓝 (irIntegral f a b)) := by
  rcases hab.lt_or_eq with hlt | rfl
  · obtain ⟨hgc, hgw⟩ := irIntegrableOn_iff_c_logw.mp hg_int
    obtain ⟨hhc, hhw⟩ := irIntegrableOn_iff_c_logw.mp hh_int
    have hc_int : ∀ n, IsRiemannIntegrableOn (fun t ↦ (f_seq n t).c) a b :=
      fun n ↦ (irIntegrableOn_iff_c_logw.mp (hf_int n)).1
    have hw_int : ∀ n, IsRiemannIntegrableOn (fun t ↦ Real.log (f_seq n t).w) a b :=
      fun n ↦ (irIntegrableOn_iff_c_logw.mp (hf_int n)).2
    have hc_tend : Tendsto (fun n ↦ ∫ t in a..b, (f_seq n t).c) atTop
        (𝓝 (∫ t in a..b, (f t).c)) :=
      intervalIntegral_tendsto_of_riemann_dominated hlt hc_int hgc hhc
        (fun t ht ↦ (RI.tendsto_iff_c_w.mp (hlim t ht)).1)
        (fun n t ht ↦ ⟨(hle n t ht).1.1, (hle n t ht).2.1⟩)
    have hlogw_tend : Tendsto (fun n ↦ ∫ t in a..b, Real.log (f_seq n t).w) atTop
        (𝓝 (∫ t in a..b, Real.log (f t).w)) :=
      intervalIntegral_tendsto_of_riemann_dominated hlt hw_int hgw hhw
        (fun t ht ↦ (Real.continuousAt_log (f t).w_ne_zero).tendsto.comp
          (RI.tendsto_iff_c_w.mp (hlim t ht)).2)
        (fun n t ht ↦ ⟨Real.log_le_log (g t).w_pos (hle n t ht).1.2,
          Real.log_le_log (f_seq n t).w_pos (hle n t ht).2.2⟩)
    rw [RI.tendsto_iff_c_w, irIntegral_c hlt.le hflim_int, irIntegral_w hlt.le hflim_int]
    refine ⟨?_, ?_⟩
    · refine hc_tend.congr' (Eventually.of_forall fun n ↦ ?_)
      exact (irIntegral_c hlt.le (hf_int n)).symm
    · have hexp := (Real.continuous_exp.tendsto _).comp hlogw_tend
      refine hexp.congr' (Eventually.of_forall fun n ↦ ?_)
      exact (irIntegral_w hlt.le (hf_int n)).symm
  · simp [irIntegral_self]

/-- Repaired Theorem `\label{TThem4.1}` (**Monotone Convergence** for the interval Riemann
integral, adding the missing hypothesis `IRIntegrableOn f a b` on the pointwise limit `f`). -/
theorem irIntegral_tendsto_of_monotone_repaired {f_seq : ℕ → ℝ → RI} {f : ℝ → RI} {a b : ℝ}
    (hab : a ≤ b) (hf_int : ∀ n, IRIntegrableOn (f_seq n) a b)
    (hlim : ∀ t ∈ Set.Icc a b, Tendsto (fun n ↦ f_seq n t) atTop (𝓝 (f t)))
    (hmono : ∀ n, ∀ t ∈ Set.Icc a b, f_seq n t ≼ f_seq (n + 1) t)
    (hflim_int : IRIntegrableOn f a b) :
    Tendsto (fun n ↦ irIntegral (f_seq n) a b) atTop (𝓝 (irIntegral f a b)) := by
  have hmono_le : ∀ m n, m ≤ n → ∀ t ∈ Set.Icc a b, f_seq m t ≼ f_seq n t := by
    intro m n hmn t ht
    induction hmn with
    | refl => exact RI.preceq_refl _
    | step _ ih => exact RI.preceq_trans ih (hmono _ t ht)
  have hbound : ∀ n, ∀ t ∈ Set.Icc a b, f_seq 0 t ≼ f_seq n t ∧ f_seq n t ≼ f t := by
    intro n t ht
    refine ⟨hmono_le 0 n (Nat.zero_le n) t ht, ?_⟩
    have hcm := (RI.tendsto_iff_c_w.mp (hlim t ht)).1
    have hwm := (RI.tendsto_iff_c_w.mp (hlim t ht)).2
    refine ⟨ge_of_tendsto hcm (eventually_atTop.mpr ⟨n, fun m hm ↦ (hmono_le n m hm t ht).1⟩),
      ge_of_tendsto hwm (eventually_atTop.mpr ⟨n, fun m hm ↦ (hmono_le n m hm t ht).2⟩)⟩
  exact irIntegral_tendsto_of_dominated_repaired hab hf_int hlim (hf_int 0) hflim_int
    hbound hflim_int

/-- Corollary of repaired `\label{TThem4.1}`: if `(IR) ∫_a^b f_n → A` and `f ∈ IR([a, b], RI)`,
then `(IR) ∫_a^b f = A`. -/
theorem irIntegral_eq_of_monotone_tendsto_repaired {f_seq : ℕ → ℝ → RI} {f : ℝ → RI}
    {a b : ℝ} {A : RI} (hab : a ≤ b) (hf_int : ∀ n, IRIntegrableOn (f_seq n) a b)
    (hlim : ∀ t ∈ Set.Icc a b, Tendsto (fun n ↦ f_seq n t) atTop (𝓝 (f t)))
    (hmono : ∀ n, ∀ t ∈ Set.Icc a b, f_seq n t ≼ f_seq (n + 1) t)
    (hflim_int : IRIntegrableOn f a b)
    (hA : Tendsto (fun n ↦ irIntegral (f_seq n) a b) atTop (𝓝 A)) :
    irIntegral f a b = A :=
  tendsto_nhds_unique (irIntegral_tendsto_of_monotone_repaired hab hf_int hlim hmono hflim_int) hA

/-- Uniform convergence on `[a, b]` of interval Riemann integrable functions preserves
interval Riemann integrability. -/
theorem irIntegrableOn_of_tendstoUniformlyOn {α : Type*} {ℱ : Filter α} [NeBot ℱ]
    {F : α → ℝ → RI} {f : ℝ → RI} {a b : ℝ} (hF : TendstoUniformlyOn F f ℱ (Set.Icc a b))
    (hint : ∀ᶠ i in ℱ, IRIntegrableOn (F i) a b) : IRIntegrableOn f a b := by
  intro hab
  have hFbox : TendstoUniformlyOn (fun i (x : Fin 1 → ℝ) ↦ F i (x 0))
      (fun x : Fin 1 → ℝ ↦ f (x 0)) ℱ (BoxIntegral.Box.Icc (intervalBox a b hab)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
    intro ε hε
    filter_upwards [hF ε hε] with i hi x hx
    exact hi (x 0) (mem_Icc_intervalBox.mp hx)
  exact BoxIntegral.integrable_of_tendstoUniformlyOn (fun _ ↦ measureReal_nonneg) hFbox
    (hint.mono fun i hi ↦ hi hab)

/-- Norm estimate for the difference of two interval Riemann integrals over `[a, t]`:
if `‖f s - g s‖ ≤ ε` for all `s ∈ [a, t]`, then `‖(IR) ∫_a^t f - (IR) ∫_a^t g‖ ≤ (t - a) * ε`. -/
theorem norm_irIntegral_sub_irIntegral_le {f g : ℝ → RI} {a t ε : ℝ} (hat : a ≤ t)
    (hf : IRIntegrableOn f a t) (hg : IRIntegrableOn g a t)
    (hle : ∀ s ∈ Set.Icc a t, ‖f s - g s‖ ≤ ε) :
    ‖irIntegral f a t - irIntegral g a t‖ ≤ (t - a) * ε := by
  rcases hat.lt_or_eq with hlt | rfl
  · have hsub_has := (hf.hasIRIntegral.1 hlt).sub (hg.hasIRIntegral.1 hlt)
    have hnorm := hsub_has.norm_le_of_le_const (fun _ ↦ measureReal_nonneg)
      (fun x hx ↦ hle (x 0) (mem_Icc_intervalBox.mp hx))
    have hvol : (volume : Measure (Fin 1 → ℝ)).toBoxAdditive (intervalBox a t hlt) = t - a := by
      rw [Measure.toBoxAdditive_apply, coe_intervalBox,
        (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).measureReal_preimage
          measurableSet_Ioc.nullMeasurableSet,
        Real.volume_real_Ioc_of_le hlt.le]
    rwa [hvol] at hnorm
  · simp

/-- Uniform convergence on `[a, b]` yields uniform convergence of indefinite integrals
`t ↦ (IR) ∫_a^t F_i(s) ds` to `t ↦ (IR) ∫_a^t f(s) ds` on `[a, b]`. -/
theorem irIntegral_tendstoUniformlyOn {α : Type*} {ℱ : Filter α} [NeBot ℱ]
    {F : α → ℝ → RI} {f : ℝ → RI} {a b : ℝ}
    (hF : TendstoUniformlyOn F f ℱ (Set.Icc a b))
    (hint : ∀ᶠ i in ℱ, IRIntegrableOn (F i) a b) :
    TendstoUniformlyOn (fun i t ↦ irIntegral (F i) a t) (fun t ↦ irIntegral f a t)
      ℱ (Set.Icc a b) := by
  have hf_int := irIntegrableOn_of_tendstoUniformlyOn hF hint
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  let M : ℝ := max (b - a) 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hδ : 0 < ε / (2 * M) := div_pos hε (by positivity)
  filter_upwards [hint, hF (ε / (2 * M)) hδ] with i hi_int hi_unif t ht
  rw [dist_eq_norm, norm_sub_rev]
  have hle : ∀ s ∈ Set.Icc a t, ‖F i s - f s‖ ≤ ε / (2 * M) := fun s hs ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact (hi_unif s ⟨hs.1, hs.2.trans ht.2⟩).le
  have hbd := norm_irIntegral_sub_irIntegral_le ht.1 (hi_int.mono le_rfl ht.2)
    (hf_int.mono le_rfl ht.2) hle
  have hta : t - a ≤ M := (sub_le_sub_right ht.2 a).trans (le_max_left _ _)
  calc ‖irIntegral (F i) a t - irIntegral f a t‖
      ≤ (t - a) * (ε / (2 * M)) := hbd
    _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hta hδ.le
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

end

end Papers.arxiv_2511_21696
