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

public import Papers.arxiv_2511_21696.Integral

import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Interval Differential Equations and Peano Existence

This module formalizes the general theory of Section 6 of Liu, Ali, and An, *New Interval
Calculus with Application to Interval Differential Equations* (`arXiv:2511.21696v1`):

- Initial-value problem solutions: `IsIDESolution f a b x₀ x`, requiring
  `IsPrimitiveOn x (fun t ↦ f t (x t)) a b`, continuity of `t ↦ f t (x t)` on `Set.Icc a b`
  (so `x` is continuously differentiable), and the initial condition `x a = x₀`.
- Repaired equivalence with the interval Volterra integral equation:
  `isIDESolution_imp_integralEq` and `isIDESolution_iff_integralEq`.
- Repaired Peano existence theorem: `exists_solution_ivp_repaired`, proved via
  the Volterra integral operator on the closed ball `Metric.closedBall x₀_map (‖G‖ + ‖H‖)` in
  `C(Set.Icc a b, RI)` using `ArzelaAscoli.isCompact_closure_range_of_equicontinuous` and
  `TauCeti.schauderFixedPoint_closedConvex_continuousOn`.

## Main declarations

- `Papers.arxiv_2511_21696.IsIDESolution`, `Papers.arxiv_2511_21696.isIDESolution_iff`,
  `Papers.arxiv_2511_21696.IsIDESolution.continuousOn`.
- `Papers.arxiv_2511_21696.isIDESolution_imp_integralEq`,
  `Papers.arxiv_2511_21696.isIDESolution_iff_integralEq`.
- `Papers.arxiv_2511_21696.exists_solution_ivp_repaired`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L1944–2046):
- `\label{L1.1}` and Definition (L1949–1961): `IsIDESolution`, `isIDESolution_iff`.
- Lemma `\label{L1.12.}` (L1975–1979): `isIDESolution_imp_integralEq`,
  `isIDESolution_iff_integralEq`.
- Theorem `\label{L1.2}` (L1990–2045): `exists_solution_ivp_repaired`.

## Formalization Notes

- Lemma `\label{L1.12.}` (L1975–1979): the backward implication from the integral equation
  `x t = x₀ + (IR) ∫_a^t f(s, x(s)) ds` to `IsIDESolution` requires continuity of
  `s ↦ f s (x s)` on `[a, b]` (beyond `x ∈ C¹([a, b], RI)` alone), supplied explicitly in
  `isIDESolution_iff_integralEq`.
- Theorem `\label{L1.2}` (L1990–2045): hypotheses `(H₁)–(H₃)` only assume separate continuity
  `f(t, ·)`, Riemann integrability on `C¹`, and bounding `g ≼ f(t, x(t)) ≼ h` for `x ∈ C¹`,
  whereas the Schauder fixed-point operator acts on `C([a, b], RI)` and the norm bound requires
  `‖(IR) ∫ g‖ + ‖(IR) ∫ h‖` rather than `max ‖(IR) ∫ g‖ ‖(IR) ∫ h‖`. Repaired in
  `exists_solution_ivp_repaired` using joint continuity on `Set.Icc a b ×ˢ Set.univ` and
  pointwise bracketing `∀ t ∈ Set.Icc a b, ∀ y : RI, g t ≼ f t y ∧ f t y ≼ h t`.
-/

public section

namespace Papers.arxiv_2511_21696

open Filter Set
open scoped Topology

noncomputable section

/-! ### Interval Initial Value Problem and Integral Equivalence -/

/-- Solution of the interval initial value problem `x' = f(t, x)`, `x(a) = x₀` on `[a, b]`: `x`
has derivative `f t (x t)` within `[a, b]` at every `t ∈ [a, b]`,
`t ↦ f t (x t)` is continuous on `[a, b]` (so `x ∈ C¹([a, b], RI)`), and `x a = x₀`. -/
def IsIDESolution (f : ℝ → RI → RI) (a b : ℝ) (x₀ : RI) (x : ℝ → RI) : Prop :=
  IsPrimitiveOn x (fun t ↦ f t (x t)) a b ∧
  ContinuousOn (fun t ↦ f t (x t)) (Set.Icc a b) ∧
  x a = x₀

theorem isIDESolution_iff {f : ℝ → RI → RI} {a b : ℝ} {x₀ : RI} {x : ℝ → RI} :
    IsIDESolution f a b x₀ x ↔
      IsPrimitiveOn x (fun t ↦ f t (x t)) a b ∧
      ContinuousOn (fun t ↦ f t (x t)) (Set.Icc a b) ∧
      x a = x₀ :=
  Iff.rfl

/-- Every solution of the interval differential equation is continuous on `[a, b]`. -/
theorem IsIDESolution.continuousOn {f : ℝ → RI → RI} {a b : ℝ} {x₀ : RI} {x : ℝ → RI}
    (hx : IsIDESolution f a b x₀ x) : ContinuousOn x (Set.Icc a b) :=
  fun t ht ↦ (hx.1 t ht).continuousWithinAt

/-- Repaired Lemma `\label{L1.12.}`: for `a ≤ b` and `x` such that `t ↦ f t (x t)` is
continuous on `[a, b]`, `x` is a solution of the interval initial value problem if and only if
`x t = x₀ + irIntegral (fun s ↦ f s (x s)) a t` for all `t ∈ [a, b]`. -/
theorem isIDESolution_iff_integralEq {f : ℝ → RI → RI} {a b : ℝ} (hab : a ≤ b)
    {x₀ : RI} {x : ℝ → RI} (hcont : ContinuousOn (fun t ↦ f t (x t)) (Set.Icc a b)) :
    IsIDESolution f a b x₀ x ↔
      ∀ t ∈ Set.Icc a b, x t = x₀ + irIntegral (fun s ↦ f s (x s)) a t := by
  refine ⟨fun hx t ht ↦ ?_, fun hint ↦ ?_⟩
  · have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hprim : IsPrimitiveOn x (fun s ↦ f s (x s)) a t :=
      fun s hs ↦ (hx.1 s (hsub hs)).mono hsub
    have hcont_t : ContinuousOn (fun s ↦ f s (x s)) (Set.Icc a t) := hx.2.1.mono hsub
    have hnl := irIntegral_eq_sub_of_isPrimitiveOn ht.1 hcont_t hprim
    rw [← hx.2.2, ← hnl]
    abel
  · have hxa : x a = x₀ := by
      have h := hint a (Set.left_mem_Icc.mpr hab)
      simpa [irIntegral_self] using h
    refine ⟨fun t ht ↦ ?_, hcont, hxa⟩
    rcases hab.lt_or_eq with hlt | rfl
    · have hint_f : IRIntegrableOn (fun s ↦ f s (x s)) a b :=
        irIntegrableOn_of_continuousOn hcont
      have hftc := irIntegral_hasDerivWithinAt hlt hint_f ht (hcont t ht)
      exact (hftc.const_add x₀).congr (fun s hs ↦ hint s hs) (hint t ht)
    · have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.Icc_self, Set.sdiff_self, nhdsWithin_empty]
      exact tendsto_bot

/-- Forward implication of Lemma `\label{L1.12.}`: for `a ≤ b`, every solution of the interval
initial value problem satisfies the Volterra integral equation
`x t = x₀ + irIntegral (fun s ↦ f s (x s)) a t` for all `t ∈ [a, b]`. -/
theorem isIDESolution_imp_integralEq {f : ℝ → RI → RI} {a b : ℝ} (hab : a ≤ b)
    {x₀ : RI} {x : ℝ → RI} (hx : IsIDESolution f a b x₀ x) :
    ∀ t ∈ Set.Icc a b, x t = x₀ + irIntegral (fun s ↦ f s (x s)) a t :=
  (isIDESolution_iff_integralEq hab hx.2.1).mp hx

/-! ### Repaired Peano Existence via Arzelà–Ascoli and Schauder Fixed Point -/

private def extendIcc {a b : ℝ} (x₀ : RI) (x : C(Set.Icc a b, RI)) (t : ℝ) : RI :=
  if ht : t ∈ Set.Icc a b then x ⟨t, ht⟩ else x₀

private lemma extendIcc_of_mem {a b : ℝ} {x₀ : RI} {x : C(Set.Icc a b, RI)}
    {t : ℝ} (ht : t ∈ Set.Icc a b) : extendIcc x₀ x t = x ⟨t, ht⟩ := by
  dsimp only [extendIcc]
  split_ifs
  rfl

private lemma continuousOn_extendIcc {a b : ℝ} (x₀ : RI) (x : C(Set.Icc a b, RI)) :
    ContinuousOn (extendIcc x₀ x) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact x.continuous.congr fun t ↦ (extendIcc_of_mem t.2).symm

private lemma continuousOn_comp_extendIcc {f : ℝ → RI → RI} {a b : ℝ} (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (x : C(Set.Icc a b, RI)) :
    ContinuousOn (fun s ↦ f s (extendIcc x₀ x s)) (Set.Icc a b) := by
  have hpair : ContinuousOn (fun s ↦ (s, extendIcc x₀ x s)) (Set.Icc a b) :=
    continuousOn_id.prodMk (continuousOn_extendIcc x₀ x)
  have hmaps : Set.MapsTo (fun s ↦ (s, extendIcc x₀ x s)) (Set.Icc a b)
      (Set.Icc a b ×ˢ Set.univ) :=
    fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  exact hf_cont.comp hpair hmaps

private lemma irIntegrableOn_comp_extendIcc {f : ℝ → RI → RI} {a b : ℝ} (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (x : C(Set.Icc a b, RI)) :
    IRIntegrableOn (fun s ↦ f s (extendIcc x₀ x s)) a b :=
  irIntegrableOn_of_continuousOn (continuousOn_comp_extendIcc x₀ hf_cont x)

private def volterraOp (f : ℝ → RI → RI) (a b : ℝ) (x₀ : RI) (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (x : C(Set.Icc a b, RI)) : C(Set.Icc a b, RI) :=
  toContinuousMapIcc
    ((continuousOn_const (c := x₀)).add
      (irIntegral_continuousOn hab (irIntegrableOn_comp_extendIcc x₀ hf_cont x)))

private lemma volterraOp_apply (f : ℝ → RI → RI) (a b : ℝ) (x₀ : RI) (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (x : C(Set.Icc a b, RI)) (t : Set.Icc a b) :
    volterraOp f a b x₀ hab hf_cont x t =
      x₀ + irIntegral (fun s ↦ f s (extendIcc x₀ x s)) a t.1 :=
  rfl

private lemma volterraOp_mem_closedBall {f : ℝ → RI → RI} {g h : ℝ → RI} {a b : ℝ}
    (hab : a ≤ b) (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hg_int : IRIntegrableOn g a b) (hh_int : IRIntegrableOn h a b)
    (hbound : ∀ t ∈ Set.Icc a b, ∀ y : RI, g t ≼ f t y ∧ f t y ≼ h t)
    (x : C(Set.Icc a b, RI)) :
    volterraOp f a b x₀ hab hf_cont x ∈
      Metric.closedBall (ContinuousMap.const (Set.Icc a b) x₀)
        (‖toContinuousMapIcc (irIntegral_continuousOn hab hg_int)‖ +
         ‖toContinuousMapIcc (irIntegral_continuousOn hab hh_int)‖) := by
  let G := toContinuousMapIcc (irIntegral_continuousOn hab hg_int)
  let H := toContinuousMapIcc (irIntegral_continuousOn hab hh_int)
  have hM : 0 ≤ ‖G‖ + ‖H‖ := add_nonneg (norm_nonneg G) (norm_nonneg H)
  rw [Metric.mem_closedBall]
  refine (ContinuousMap.dist_le hM).mpr fun t ↦ ?_
  rw [ContinuousMap.const_apply, dist_eq_norm,
    volterraOp_apply f a b x₀ hab hf_cont x t, add_sub_cancel_left]
  have hf_int := irIntegrableOn_comp_extendIcc x₀ hf_cont x
  have hsub : ∀ s ∈ Set.Icc a t.1, s ∈ Set.Icc a b := fun s hs ↦ ⟨hs.1, hs.2.trans t.2.2⟩
  have hlo := irIntegral_preceq_mono t.2.1 (hg_int.mono le_rfl t.2.2)
    (hf_int.mono le_rfl t.2.2) (fun s hs ↦ (hbound s (hsub s hs) _).1)
  have hhi := irIntegral_preceq_mono t.2.1 (hf_int.mono le_rfl t.2.2)
    (hh_int.mono le_rfl t.2.2) (fun s hs ↦ (hbound s (hsub s hs) _).2)
  have hbd := norm_le_add_norm_of_preceq_between hlo hhi
  have hG : ‖irIntegral g a t.1‖ ≤ ‖G‖ := G.norm_coe_le_norm t
  have hH : ‖irIntegral h a t.1‖ ≤ ‖H‖ := H.norm_coe_le_norm t
  exact hbd.trans (add_le_add hG hH)

private lemma volterraOp_dist_le_of_le {f : ℝ → RI → RI} {g h : ℝ → RI} {a b : ℝ}
    (hab : a ≤ b) (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hg_int : IRIntegrableOn g a b) (hh_int : IRIntegrableOn h a b)
    (hbound : ∀ t ∈ Set.Icc a b, ∀ y : RI, g t ≼ f t y ∧ f t y ≼ h t)
    (x : C(Set.Icc a b, RI)) {t₁ t₂ : Set.Icc a b} (ht : t₁.1 ≤ t₂.1) :
    dist (volterraOp f a b x₀ hab hf_cont x t₂) (volterraOp f a b x₀ hab hf_cont x t₁) ≤
      dist (toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₂)
        (toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₁) +
      dist (toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₂)
        (toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₁) := by
  let φ : ℝ → RI := fun s ↦ f s (extendIcc x₀ x s)
  have hφ_int : IRIntegrableOn φ a b := irIntegrableOn_comp_extendIcc x₀ hf_cont x
  have hsub : ∀ s ∈ Set.Icc t₁.1 t₂.1, s ∈ Set.Icc a b :=
    fun s hs ↦ ⟨t₁.2.1.trans hs.1, hs.2.trans t₂.2.2⟩
  have hlo := irIntegral_preceq_mono ht (hg_int.mono t₁.2.1 t₂.2.2)
    (hφ_int.mono t₁.2.1 t₂.2.2) (fun s hs ↦ (hbound s (hsub s hs) _).1)
  have hhi := irIntegral_preceq_mono ht (hφ_int.mono t₁.2.1 t₂.2.2)
    (hh_int.mono t₁.2.1 t₂.2.2) (fun s hs ↦ (hbound s (hsub s hs) _).2)
  have hbd := norm_le_add_norm_of_preceq_between hlo hhi
  have hφ_eq : volterraOp f a b x₀ hab hf_cont x t₂ - volterraOp f a b x₀ hab hf_cont x t₁ =
      irIntegral φ t₁.1 t₂.1 := by
    rw [volterraOp_apply, volterraOp_apply, add_sub_add_left_eq_sub,
      ← irIntegral_sub_adjacent hφ_int t₁.2 t₂.2 ht]
  have hg_eq : toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₂ -
      toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₁ = irIntegral g t₁.1 t₂.1 := by
    simp only [toContinuousMapIcc_apply]
    exact (irIntegral_sub_adjacent hg_int t₁.2 t₂.2 ht).symm
  have hh_eq : toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₂ -
      toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₁ = irIntegral h t₁.1 t₂.1 := by
    simp only [toContinuousMapIcc_apply]
    exact (irIntegral_sub_adjacent hh_int t₁.2 t₂.2 ht).symm
  simpa only [dist_eq_norm, hφ_eq, hg_eq, hh_eq] using hbd

private lemma volterraOp_dist_le {f : ℝ → RI → RI} {g h : ℝ → RI} {a b : ℝ}
    (hab : a ≤ b) (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hg_int : IRIntegrableOn g a b) (hh_int : IRIntegrableOn h a b)
    (hbound : ∀ t ∈ Set.Icc a b, ∀ y : RI, g t ≼ f t y ∧ f t y ≼ h t)
    (x : C(Set.Icc a b, RI)) (t₁ t₂ : Set.Icc a b) :
    dist (volterraOp f a b x₀ hab hf_cont x t₁) (volterraOp f a b x₀ hab hf_cont x t₂) ≤
      dist (toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₁)
        (toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₂) +
      dist (toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₁)
        (toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₂) := by
  rcases le_total t₁.1 t₂.1 with ht | ht
  · rw [dist_comm (volterraOp f a b x₀ hab hf_cont x t₁),
      dist_comm (toContinuousMapIcc (irIntegral_continuousOn hab hg_int) t₁),
      dist_comm (toContinuousMapIcc (irIntegral_continuousOn hab hh_int) t₁)]
    exact volterraOp_dist_le_of_le hab x₀ hf_cont hg_int hh_int hbound x ht
  · exact volterraOp_dist_le_of_le hab x₀ hf_cont hg_int hh_int hbound x ht

private lemma volterraOp_isCompact_closure_image {f : ℝ → RI → RI} {g h : ℝ → RI} {a b : ℝ}
    (hab : a ≤ b) (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hg_int : IRIntegrableOn g a b) (hh_int : IRIntegrableOn h a b)
    (hbound : ∀ t ∈ Set.Icc a b, ∀ y : RI, g t ≼ f t y ∧ f t y ≼ h t) :
    let G := toContinuousMapIcc (irIntegral_continuousOn hab hg_int)
    let H := toContinuousMapIcc (irIntegral_continuousOn hab hh_int)
    let E : Set C(Set.Icc a b, RI) :=
      Metric.closedBall (ContinuousMap.const (Set.Icc a b) x₀) (‖G‖ + ‖H‖)
    IsCompact (closure (volterraOp f a b x₀ hab hf_cont '' E)) := by
  intro G H E
  let T : C(Set.Icc a b, RI) → C(Set.Icc a b, RI) := volterraOp f a b x₀ hab hf_cont
  have hT_equi : Equicontinuous (fun x : E ↦ ⇑(T x.1)) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δg, hδg_pos, hδg⟩ :=
      Metric.continuousAt_iff.mp G.continuous.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨δh, hδh_pos, hδh⟩ :=
      Metric.continuousAt_iff.mp H.continuous.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min δg δh, lt_min hδg_pos hδh_pos, fun t ht x ↦ ?_⟩
    have h1 := hδg (ht.trans_le (min_le_left _ _))
    have h2 := hδh (ht.trans_le (min_le_right _ _))
    have hbd := volterraOp_dist_le hab x₀ hf_cont hg_int hh_int hbound x.1 t₀ t
    rw [dist_comm (G t₀) (G t), dist_comm (H t₀) (H t)] at hbd
    exact hbd.trans_lt (by linarith)
  have hT_pt : ∀ t : Set.Icc a b,
      ∃ Q : Set RI, IsCompact Q ∧ ∀ x : E, T x.1 t ∈ Q := by
    intro t
    refine ⟨Metric.closedBall x₀ (‖G‖ + ‖H‖), isCompact_closedBall x₀ _, fun x ↦ ?_⟩
    have hmem := volterraOp_mem_closedBall hab x₀ hf_cont hg_int hh_int hbound x.1
    rw [Metric.mem_closedBall] at hmem ⊢
    calc dist (T x.1 t) x₀
        = dist (T x.1 t) (ContinuousMap.const (Set.Icc a b) x₀ t) := rfl
      _ ≤ dist (T x.1) (ContinuousMap.const (Set.Icc a b) x₀) :=
        ContinuousMap.dist_apply_le_dist t
      _ ≤ ‖G‖ + ‖H‖ := hmem
  have hcomp := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hT_equi hT_pt
  rwa [← Set.image_eq_range T E] at hcomp

private lemma volterraOp_continuousOn {f : ℝ → RI → RI} {a b : ℝ} (hab : a ≤ b) (x₀ : RI)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ)) (M : ℝ) :
    ContinuousOn (volterraOp f a b x₀ hab hf_cont)
      (Metric.closedBall (ContinuousMap.const (Set.Icc a b) x₀) M) := by
  let E : Set C(Set.Icc a b, RI) := Metric.closedBall (ContinuousMap.const (Set.Icc a b) x₀) M
  let K : Set (ℝ × RI) := Set.Icc a b ×ˢ Metric.closedBall x₀ M
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ M)
  have hf_unif : UniformContinuousOn (Function.uncurry f) K :=
    hK.uniformContinuousOn_of_continuous (hf_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let L : ℝ := max (b - a) 1
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hη_pos : 0 < ε / (2 * L) := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_unif (ε / (2 * L)) hη_pos
  refine ⟨δ, hδ_pos, fun y hy hyx ↦ ?_⟩
  have hdist_le : dist (volterraOp f a b x₀ hab hf_cont y)
      (volterraOp f a b x₀ hab hf_cont x) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (div_nonneg hε.le (by norm_num))).mpr fun t ↦ ?_
    rw [dist_eq_norm, volterraOp_apply, volterraOp_apply, add_sub_add_left_eq_sub]
    have hy_int := (irIntegrableOn_comp_extendIcc x₀ hf_cont y).mono le_rfl t.2.2
    have hx_int := (irIntegrableOn_comp_extendIcc x₀ hf_cont x).mono le_rfl t.2.2
    have hpt : ∀ s ∈ Set.Icc a t.1,
        ‖f s (extendIcc x₀ y s) - f s (extendIcc x₀ x s)‖ ≤ ε / (2 * L) := by
      intro s hs
      have hs_ab : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
      let s' : Set.Icc a b := ⟨s, hs_ab⟩
      rw [extendIcc_of_mem hs_ab, extendIcc_of_mem hs_ab, ← dist_eq_norm]
      have hys' : (s, y s') ∈ K := by
        refine ⟨hs_ab, Metric.mem_closedBall.mpr ?_⟩
        calc dist (y s') x₀ = dist (y s') (ContinuousMap.const (Set.Icc a b) x₀ s') := rfl
          _ ≤ dist y (ContinuousMap.const (Set.Icc a b) x₀) := ContinuousMap.dist_apply_le_dist s'
          _ ≤ M := Metric.mem_closedBall.mp hy
      have hxs' : (s, x s') ∈ K := by
        refine ⟨hs_ab, Metric.mem_closedBall.mpr ?_⟩
        calc dist (x s') x₀ = dist (x s') (ContinuousMap.const (Set.Icc a b) x₀ s') := rfl
          _ ≤ dist x (ContinuousMap.const (Set.Icc a b) x₀) := ContinuousMap.dist_apply_le_dist s'
          _ ≤ M := Metric.mem_closedBall.mp hx
      have hpdist : dist (s, y s') (s, x s') < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact (ContinuousMap.dist_apply_le_dist s').trans_lt hyx
      exact (hδ (s, y s') hys' (s, x s') hxs' hpdist).le
    have hint_bd := norm_irIntegral_sub_irIntegral_le t.2.1 hy_int hx_int hpt
    have hta : t.1 - a ≤ L := (sub_le_sub_right t.2.2 a).trans (le_max_left _ _)
    calc ‖irIntegral (fun s ↦ f s (extendIcc x₀ y s)) a t.1 -
          irIntegral (fun s ↦ f s (extendIcc x₀ x s)) a t.1‖
        ≤ (t.1 - a) * (ε / (2 * L)) := hint_bd
      _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_right hta hη_pos.le
      _ = ε / 2 := by field_simp [hL_pos.ne']
  exact hdist_le.trans_lt (half_lt_self hε)

/-- Repaired Peano existence theorem: if `f : ℝ → RI → RI` is jointly continuous
on `[a, b] × RI` (with `a ≤ b`) and bracketed pointwise by two interval Riemann integrable
functions `g` and `h` on `[a, b]` (`g t ≼ f t y ≼ h t` for all `t ∈ [a, b]` and `y : RI`),
then the interval initial value problem `x' = f(t, x)`, `x(a) = x₀` admits at least one solution on
`[a, b]`. -/
theorem exists_solution_ivp_repaired {f : ℝ → RI → RI} {g h : ℝ → RI} {a b : ℝ} (hab : a ≤ b)
    (x₀ : RI) (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hg_int : IRIntegrableOn g a b) (hh_int : IRIntegrableOn h a b)
    (hbound : ∀ t ∈ Set.Icc a b, ∀ y : RI, g t ≼ f t y ∧ f t y ≼ h t) :
    ∃ x : ℝ → RI, IsIDESolution f a b x₀ x := by
  let G := toContinuousMapIcc (irIntegral_continuousOn hab hg_int)
  let H := toContinuousMapIcc (irIntegral_continuousOn hab hh_int)
  let M : ℝ := ‖G‖ + ‖H‖
  let x₀_map : C(Set.Icc a b, RI) := ContinuousMap.const (Set.Icc a b) x₀
  let E : Set C(Set.Icc a b, RI) := Metric.closedBall x₀_map M
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg G) (norm_nonneg H)
  let T : C(Set.Icc a b, RI) → C(Set.Icc a b, RI) := volterraOp f a b x₀ hab hf_cont
  have hT_cont : ContinuousOn T E := volterraOp_continuousOn hab x₀ hf_cont M
  have hT_maps : Set.MapsTo T E E :=
    fun x _ ↦ volterraOp_mem_closedBall hab x₀ hf_cont hg_int hh_int hbound x
  have hT_comp : IsCompact (closure (T '' E)) :=
    volterraOp_isCompact_closure_image hab x₀ hf_cont hg_int hh_int hbound
  obtain ⟨x_map, _, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    Metric.isClosed_closedBall (convex_closedBall x₀_map M)
    (Metric.nonempty_closedBall.mpr hM_nn) hT_cont hT_maps hT_comp
  let x : ℝ → RI := extendIcc x₀ x_map
  have hcont : ContinuousOn (fun t ↦ f t (x t)) (Set.Icc a b) :=
    continuousOn_comp_extendIcc x₀ hf_cont x_map
  refine ⟨x, (isIDESolution_iff_integralEq hab hcont).mpr fun t ht ↦ ?_⟩
  have hpt : T x_map ⟨t, ht⟩ = x_map ⟨t, ht⟩ := congrArg (fun u ↦ u ⟨t, ht⟩) hfix.eq
  calc x t = x_map ⟨t, ht⟩ := extendIcc_of_mem ht
    _ = T x_map ⟨t, ht⟩ := hpt.symm
    _ = x₀ + irIntegral (fun s ↦ f s (x s)) a t := rfl

end

end Papers.arxiv_2511_21696
